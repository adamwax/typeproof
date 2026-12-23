// Keeps bytes in the browser's storage, where they outlast the page. Every page has a database of
// its own, which it holds open. To take over what a page has left, another one upgrades its database,
// and the browser holds that back until nobody has it open any more.
//
// A disk can take seconds, and not every browser finishes what a page asks a database for in its last
// moment. So everything is noted in `localStorage` too, until the database has it.

import { send } from "./lean.js";

const prefix = "typeproof ";
const own = prefix + crypto.getRandomValues(new Uint32Array(4));
const known = new Set([own]);

// The databases that are open or about to be, by name.
const databases = new Map();

// The name of the database that something is in which another page has stored.
const places = new Map();

// How often something was stored or taken out, by its name. That tells which of two copies is newer.
const counts = new Map();

// What has become of storing something, by its name.
const writes = new Map();

/** A browser that may keep nothing throws an error, and so does one that has no room. */
function inLocalStorage(action) {
  try {
    return action(localStorage);
  } catch {
    return null;
  }
}

const noteOf = (place, name) => `${place}/${name}`;

const dropNote = (place, name) => inLocalStorage((notes) => notes.removeItem(noteOf(place, name)));

function notesIn(place) {
  const start = noteOf(place, "");
  const read = ([note, text]) => {
    const [count, data] = text.split(" ");
    return { name: note.slice(start.length), count: Number(count), data: Uint8Array.fromBase64(data) };
  };
  const readAll = (notes) => Object.entries(notes).filter(([note]) => note.startsWith(start)).map(read);
  return inLocalStorage(readAll) ?? [];
}

function makeStores(database) {
  for (const store of ["things", "counts"]) {
    if (!database.objectStoreNames.contains(store)) database.createObjectStore(store);
  }
}

/** Keeps a database at hand. The browser may close it when its disk fails, and then the next write opens it again. */
function hold(place, opening) {
  const forget = () => databases.delete(place);
  databases.set(place, opening);
  opening.then((database) => (database.onclose = forget), forget);
  return opening;
}

function openAnew(place) {
  const opening = new Promise((resolve, reject) => {
    const request = indexedDB.open(place);
    request.onupgradeneeded = () => makeStores(request.result);
    request.onsuccess = () => resolve(request.result);
    request.onerror = () => reject(request.error);
  });
  return hold(place, opening);
}

const open = (place) => databases.get(place) ?? openAnew(place);

// That can take seconds on a slow disk, and nothing can be written before. So it begins before anybody can type.
open(own);

/** Without the commit, the browser would ask this page for more first, and drop everything if it is closed by then. */
async function put(place, name, data, count) {
  const database = await open(place);
  const transaction = database.transaction(["things", "counts"], "readwrite", { durability: "strict" });
  const things = transaction.objectStore("things");
  if (data) things.put(data, name);
  else things.delete(name);
  transaction.objectStore("counts").put(count, name);
  transaction.commit();
  await new Promise((resolve, reject) => {
    transaction.oncomplete = resolve;
    transaction.onabort = () => reject(transaction.error);
  });
}

/** Stores something, or takes it out if there is no data. */
async function write(name, data) {
  const place = places.get(name) ?? own;
  const count = (counts.get(name) ?? 0) + 1;
  counts.set(name, count);
  if (data) inLocalStorage((notes) => notes.setItem(noteOf(place, name), `${count} ${data.toBase64()}`));
  else dropNote(place, name);
  try {
    await put(place, name, data, count);
  } catch (error) {
    // Without the database, other pages would take the note for one that a page has left.
    if (!databases.has(place)) dropNote(place, name);
    throw error;
  }
  if (counts.get(name) === count) dropNote(place, name);
}

/** Tells Lean what comes of a write. */
async function report(number, writing) {
  let isDone = true;
  try {
    await writing;
  } catch (error) {
    console.error(error);
    isDone = false;
  }
  send((out) => {
    out.byte(20);
    out.nat(number);
    out.flag(isDone);
  });
}

export function store(input) {
  const number = input.nat();
  const [name, data] = [input.text(), input.bytes().slice()];
  const writing = write(name, data);
  writes.set(name, writing);
  report(number, writing);
}

/** Waits until everything is stored, and fails if something cannot be. */
export const settled = () => Promise.all(writes.values());

export function unstore(input) {
  const number = input.nat();
  const name = input.text();
  writes.delete(name);
  report(number, write(name));
}

export async function release(input) {
  const name = input.text();
  const place = places.get(name);
  places.delete(name);
  if ([...places.values()].includes(place)) return;
  const opening = open(place);
  databases.delete(place);
  (await opening).close();
}

/** Returns a function that has everything in a store, once the transaction is done. */
function contents(store) {
  const [names, values] = [store.getAllKeys(), store.getAll()];
  return () => new Map(names.result.map((name, index) => [name, values.result[index]]));
}

/** Goes on with what a page has left in its database and in its notes. */
function adopt(place, database, things, numbers) {
  hold(place, Promise.resolve(database));
  for (const [name, number] of numbers) counts.set(name, number);
  for (const { name, count, data } of notesIn(place)) {
    if (count <= (counts.get(name) ?? 0)) dropNote(place, name);
    else {
      places.set(name, place);
      counts.set(name, count);
      things.set(name, data);
      write(name, data).catch(console.error);
    }
  }
  if (things.size === 0) {
    databases.delete(place);
    database.close();
    indexedDB.deleteDatabase(place);
  }
  for (const [name, data] of things) {
    places.set(name, place);
    send((out) => {
      out.byte(19);
      out.text(name);
      out.bytes(data);
    });
  }
}

function takeOver(place, version) {
  known.add(place);
  const request = indexedDB.open(place, version + 1);
  let left;
  request.onupgradeneeded = ({ oldVersion }) => {
    // It is new if another page has just deleted it, or if its page was gone before it was there.
    if (oldVersion === 0 && notesIn(place).length === 0) return request.transaction.abort();
    makeStores(request.result);
    left = ["things", "counts"].map((store) => contents(request.transaction.objectStore(store)));
  };
  request.onerror = () => known.delete(place);
  request.onsuccess = () => {
    if (left) return adopt(place, request.result, ...left.map((read) => read()));
    // It is another page that has taken it over.
    request.result.close();
    known.delete(place);
  };
}

const settings = "typeproof settings";

/** Keeps what the person has set. */
export function keep(input) {
  const text = input.text();
  inLocalStorage((notes) => notes.setItem(settings, text));
}

export const kept = () => inLocalStorage((notes) => notes.getItem(settings));

const visits = "typeproof visits";
/** What this window has for itself. The browser keeps that when the window is loaded again, and lets it go with the window. */
const visit = "typeproof visit";

/** The notes that the browser remembers, each with its name, the last one first. */
const remembered = () => inLocalStorage((notes) => JSON.parse(notes.getItem(visits))) ?? [];

const setRemembered = (all) => inLocalStorage((notes) => notes.setItem(visits, JSON.stringify(all)));

function inThisWindow(action) {
  try {
    return action(sessionStorage);
  } catch {
    return null;
  }
}

const noteHere = () => inThisWindow((notes) => JSON.parse(notes.getItem(visit)));

const setNoteHere = (note) =>
  inThisWindow((notes) => (note ? notes.setItem(visit, JSON.stringify(note)) : notes.removeItem(visit)));

export function remember(input) {
  const [name, data] = [input.text(), input.bytes().toBase64()];
  const [most, isOpen] = [input.nat(), input.flag()];
  setNoteHere(isOpen ? [name, data] : null);
  setRemembered([[name, data], ...remembered().filter(([other]) => other !== name)].slice(0, most));
}

export function remind(input) {
  const name = input.text();
  const found = [noteHere() ?? [], ...remembered()].find(([other]) => other === name);
  send((out) => {
    out.byte(22);
    out.option(found, ([, data]) => out.bytes(Uint8Array.fromBase64(data)));
  });
}

export function forget(input) {
  const start = input.text();
  if (noteHere()?.[0].startsWith(start)) setNoteHere(null);
  setRemembered(remembered().filter(([name]) => !name.startsWith(start)));
}

export async function inherit() {
  const versions = new Map((await indexedDB.databases()).map(({ name, version }) => [name, version]));
  // The page that a note is from may have been gone before its database was there.
  for (const note of inLocalStorage(Object.keys) ?? []) {
    const [place, ...name] = note.split("/");
    if (name.length > 0 && !versions.has(place)) versions.set(place, 1);
  }
  for (const [place, version] of versions) {
    if (place.startsWith(prefix) && !known.has(place)) takeOver(place, version);
  }
}
