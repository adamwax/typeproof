import { execFileSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { inflateSync } from "node:zlib";
import { check, checkEqual, finish, Raw, sleep, stop } from "./lib.mjs";
import { codec, Editor, Person, Server, temporaryFolder } from "./client.mjs";
import { Copy, endOf, shift } from "./edits.mjs";

// Each pass gets a process of its own here, so the checks can see whether one is running.
const options = ["--no-downloads", "--engine-memory", "0"];
const server = await new Server(temporaryFolder(), ":", options).start();
const ada = await Person.register(server, "ada");
const ben = await Person.register(server, "ben");
const project = await ada.createProject("Thesis");
await ada.share(project, ben, "editor");
const doc = await ada.upload(project, "main.tex", "Hello, wörld 😀\r\n");

const pick = (n) => Math.floor(Math.random() * n);

function randomEdit(length) {
  const at = pick(length + 1);
  if (pick(3) === 0 && at < length) return [{ retain: at }, { delete: 1 + pick(Math.min(5, length - at)) }];
  const text = ["x", "é", "😀", "\n", "\\section{two}", " and "][pick(6)];
  if (pick(5) === 0 && at < length) return [{ retain: at }, { delete: 1 }, { insert: text }];
  return [{ retain: at }, { insert: text }];
}

{
  const editors = [
    await Editor.open(ada, project, doc),
    await Editor.open(ben, project, doc),
    await Editor.open(ben, project, doc),
  ];
  checkEqual("an uploaded text opens with plain line ends", editors[0].text, "Hello, wörld 😀\n");
  const started = performance.now();
  const count = 400;
  await Promise.all(editors.map(async (editor) => {
    for (let i = 0; i < count; i++) {
      editor.edit(randomEdit(editor.length));
      if (pick(3) === 0) await sleep(pick(8));
    }
  }));
  const total = 1 + count * editors.length;
  await Promise.all(editors.map((e) => e.until(() => e.isSynced && e.copy.revision === total)));
  const took = Math.round(performance.now() - started);
  const stored = (await ada.request("GET", `/api/projects/${project}/files/${doc}`)).body.toString();
  const fresh = await Editor.open(ada, project, doc);
  check(`three clients made ${count} edits each at the same time (${took} ms)`, fresh.copy.revision === total);
  check(`all of them end with the server's text (${stored.length} characters)`,
    [...editors, fresh].every((e) => e.text === stored) && stored.length > 0);
  checkEqual("nothing was refused", editors.flatMap((e) => e.problems), []);

  editors[1].socket.send("place", doc, [total, 3]);
  const { cursor } = await editors[0].socket.next("cursor");
  checkEqual("a cursor is shown to the others", cursor, { doc, user: "ben", position: 3 });
  for (const editor of [...editors, fresh]) await editor.socket.close();
}

/** A window in which somebody goes back and forth between files that are open, with what it knows of the others. */
class Window {
  static async open(person, project, docs) {
    const window = Object.assign(new Window(), { person, doc: null, copies: new Map(), carets: new Map(), others: new Map(), problems: [] });
    window.told = { doc: null, caret: null };
    window.socket = await person.connect();
    window.socket.intercept = (message) => window.#receive(message);
    window.socket.send("join", project);
    for (const doc of docs) window.socket.send("openDoc", doc);
    await window.socket.until(() => (window.copies.size === docs.length ? true : undefined), "the files");
    return window;
  }

  #receive({ people, cursor, snapshot, accepted, remote, revisionText }) {
    if (people) {
      const isElse = ([user]) => user !== this.person.name;
      this.others = new Map(people.filter(isElse).map(([user, doc]) => {
        const known = this.others.get(user);
        return [user, known?.doc === doc ? known : { doc, caret: null }];
      }));
    } else if (cursor) {
      const { user, doc, position } = cursor;
      if (this.others.get(user)?.doc !== doc) this.problems.push(`the caret of ${user} is in a file where they are not`);
      this.others.set(user, { doc, caret: position });
    } else if (snapshot) {
      this.copies.set(snapshot.doc, new Copy(snapshot.revision, snapshot.text));
      this.carets.set(snapshot.doc, 0);
    } else if (accepted) {
      const { doc, revision } = accepted;
      const copy = this.copies.get(doc);
      this.#follow(doc, copy.pending[0], this.person.name, true);
      if (copy.accepted(revision)) this.#submit(doc);
      this.tell();
    } else if (remote) {
      const { doc, revision, op, author } = remote;
      this.#follow(doc, op, author, false);
      const done = this.copies.get(doc).remote(revision, op);
      this.carets.set(doc, shift(done, this.carets.get(doc)));
      this.tell();
    }
    return !revisionText;
  }

  #submit(doc) {
    const { revision, pending } = this.copies.get(doc);
    this.socket.send("submit", doc, revision, pending[0]);
  }

  #follow(doc, op, author, isOwn) {
    const { told } = this;
    if (told.doc === doc && told.caret !== null) told.caret = (isOwn ? endOf(op) : null) ?? shift(op, told.caret);
    for (const [user, { doc: where, caret }] of this.others) {
      if (where !== doc) continue;
      const end = user === author ? endOf(op) : null;
      this.others.set(user, { doc, caret: end ?? (caret === null ? null : shift(op, caret)) });
    }
  }

  /** Goes to a place in a file, or to none. */
  go(doc, position) {
    this.doc = doc;
    if (doc) this.carets.set(doc, position);
    this.tell();
  }

  /** Says where this window is, unless the server knows. As long as that lacks an edit, it would not know the place of the caret. */
  tell() {
    const copy = this.copies.get(this.doc);
    const caret = copy?.pending.length === 0 ? this.carets.get(this.doc) : null;
    if (this.told.doc === this.doc && (caret === null || this.told.caret === caret)) return;
    this.told = { doc: this.doc, caret };
    this.socket.send("place", this.doc, caret === null ? null : [copy.revision, caret]);
  }

  edit(op) {
    this.carets.set(this.doc, endOf(op));
    if (this.copies.get(this.doc).edit(op)) this.#submit(this.doc);
  }

  get length() {
    return this.copies.get(this.doc)?.text.length ?? 0;
  }

  /** Where this window is. */
  get place() {
    return { doc: this.doc, caret: this.doc ? this.carets.get(this.doc) : null };
  }

  async rest() {
    const isDone = () => [...this.copies.values()].every((copy) => copy.pending.length === 0);
    await this.socket.until(() => (isDone() ? true : undefined), "the edits to be there");
    await this.socket.settle([...this.copies.keys()][0]);
  }
}

{
  const project = await ada.createProject("Together");
  const cyd = await Person.register(server, "cyd");
  await ada.share(project, ben, "editor");
  await ada.share(project, cyd, "viewer");
  const [main, notes] = [await ada.upload(project, "main.tex", "one two three\n"), await ada.upload(project, "notes.tex", "four five\n")];
  const seen = (window) => Object.fromEntries(window.others);
  const rest = async (...windows) => {
    for (const window of [...windows, ...windows]) await window.rest();
  };

  const reader = await Window.open(ada, project, [main]);
  checkEqual("nobody else is here at first", seen(reader), {});
  const writer = await Window.open(ben, project, [main, notes]);
  await rest(writer, reader);
  checkEqual("whoever opens the project is here for the others at once", seen(reader), { ben: { doc: null, caret: null } });
  writer.go(notes, 5);
  await rest(writer, reader);
  checkEqual("they hear which file it is, and not where the caret is in one that they have not opened", seen(reader),
    { ben: { doc: notes, caret: null } });
  const messages = [];
  const intercept = reader.socket.intercept;
  reader.socket.intercept = (message) => (messages.push(...Object.keys(message)), intercept(message));
  writer.go(notes, 6);
  writer.go(notes, 7);
  await rest(writer, reader);
  checkEqual("whoever moves around in another file costs them nothing", messages.filter((kind) => kind !== "revisionText"), []);
  writer.go(main, 4);
  await rest(writer, reader);
  checkEqual("whoever goes to another file is there for the others, and where the caret is", seen(reader), { ben: { doc: main, caret: 4 } });
  reader.go(main, 0);
  reader.edit([{ insert: "zero " }]);
  await rest(reader, writer);
  const late = await Window.open(cyd, project, [main]);
  checkEqual("whoever comes later hears where the carets are now, although nobody has moved", seen(late),
    { ada: { doc: main, caret: 5 }, ben: { doc: main, caret: 9 } });
  checkEqual("and the text there is the same", late.copies.get(main).text.slice(9, 12).join(""), "two");
  late.socket.send("place", main, [1, 4]);
  await rest(late, reader);
  checkEqual("a caret in an old text is where that is now", seen(reader).cyd, { doc: main, caret: 9 });

  const second = await Window.open(ben, project, [main, notes]);
  await rest(second, reader);
  checkEqual("another window of somebody changes nothing", seen(reader).ben, { doc: main, caret: 9 });
  checkEqual("and does not show them to themselves", [...second.others.keys()], ["ada", "cyd"]);
  second.go(notes, 2);
  await rest(second, reader);
  checkEqual("until they use it", seen(reader).ben, { doc: notes, caret: null });
  writer.go(main, 1);
  await rest(writer, reader);
  checkEqual("then they are in the other one again", seen(reader).ben, { doc: main, caret: 1 });
  await writer.socket.close();
  await rest(second, reader);
  checkEqual("if they close that, they are still in the first", seen(reader).ben, { doc: notes, caret: null });
  await second.socket.close();
  await rest(reader);
  await reader.socket.until(() => (reader.others.size === 1 ? true : undefined), "somebody to leave");
  checkEqual("whoever leaves disappears", seen(reader), { cyd: { doc: main, caret: 9 } });
  checkEqual("nobody was in a wrong file", [reader, writer, second, late].flatMap((window) => window.problems), []);
  for (const window of [reader, late]) await window.socket.close();
}

{
  const project = await ada.createProject("Crowded");
  const people = [ada, ben];
  for (const name of ["dan", "eva"]) people.push(await Person.register(server, name));
  for (const person of people.slice(1)) await ada.share(project, person, "editor");
  const docs = [];
  for (const name of ["one.tex", "two.tex", "three.tex"]) docs.push(await ada.upload(project, name, "Some words to begin with.\n"));
  const windows = new Map();
  for (const person of people) windows.set(person, await Window.open(person, project, docs));
  await Promise.all(people.map(async (person) => {
    for (let count = 0; count < 150; count++) {
      const window = windows.get(person);
      const choice = pick(30);
      if (window.doc === null || choice < 6) {
        const doc = pick(6) === 0 ? null : docs[pick(docs.length)];
        window.go(doc, pick(1 + (window.copies.get(doc)?.text.length ?? 0)));
      } else if (choice === 6 && person !== ada) {
        // Somebody goes on in a new window, and the old one closes later.
        await window.rest();
        windows.set(person, await Window.open(person, project, docs));
        windows.get(person).go(docs[0], 0);
        await windows.get(person).rest();
        await window.socket.close();
      } else window.edit(randomEdit(window.length));
      if (pick(3) === 0) await sleep(pick(8));
    }
  }));
  const all = [...windows.values()];
  for (const window of [...all, ...all]) await window.rest();
  const where = Object.fromEntries(people.map((person) => [person.name, windows.get(person).place]));
  for (const window of all) {
    const { name } = window.person;
    const others = Object.fromEntries(Object.entries(where).filter(([user]) => user !== name));
    checkEqual(`after 600 edits and moves in three files, ${name} knows where the others are`,
      Object.fromEntries([...window.others].sort()), Object.fromEntries(Object.entries(others).sort()));
  }
  checkEqual("nobody was in a wrong file all that time", all.flatMap((window) => window.problems), []);
  for (const window of all) await window.socket.close();
}

{
  const project = await ada.createProject("Same");
  await ada.share(project, ben, "editor");
  const text = await ada.upload(project, "main.tex", "one two three\n");
  const [one, two] = [await Window.open(ada, project, [text]), await Window.open(ben, project, [text])];
  const rest = async () => {
    for (const window of [one, two, one, two]) await window.rest();
  };
  /** Both edit the same text. The server has the first edit by then, but the second person has not heard of it. */
  const meet = async (first, second) => {
    for (const window of [one, two]) window.go(text, 0);
    await rest();
    const [hear, late] = [two.socket.intercept, []];
    two.socket.intercept = (message) => late.push(message);
    one.edit(first);
    await one.rest();
    two.edit(second);
    two.socket.intercept = hear;
    late.forEach(hear);
    await rest();
    return [one.copies.get(text).text.join(""), two.others.get("ada").caret, one.others.get("ben").caret];
  };
  const word = [{ retain: 4 }, { delete: 4 }];
  checkEqual("whoever deletes a word that has just gone is seen there", await meet(word, word), ["one three\n", 4, 4]);
  checkEqual("so is whoever deletes one that somebody is writing in", await meet([{ retain: 6 }, { insert: "to " }], [{ retain: 4 }, { delete: 5 }]),
    ["one to \n", 7, 4]);
  for (const window of [one, two]) await window.socket.close();
}

{
  const [one, two] = [await Editor.open(ada, project, doc), await Editor.open(ben, project, doc)];
  const before = one.copy.revision;
  await one.socket.close();
  one.insert(0, "[offline]");
  two.insert(two.length, "[meanwhile]");
  await two.until(() => two.isSynced);
  await one.resume();
  await one.until(() => one.isSynced && one.copy.revision === before + 2);
  await two.until(() => two.copy.revision === before + 2);
  check("an edit made without a connection goes in after it is back",
    one.text === two.text && one.text.startsWith("[offline]") && one.text.endsWith("[meanwhile]"));

  // The server takes this edit in, but the connection is gone before the client hears of it.
  one.socket.intercept = () => true;
  one.insert(0, "[once]");
  await two.until(() => two.text.startsWith("[once]"));
  await one.socket.close();
  await one.resume();
  await one.until(() => one.isSynced);
  await sleep(100);
  check("an edit whose answer was lost is not made twice",
    one.text === two.text && one.text.split("[once]").length === 2);
  await one.socket.close();
  await two.socket.close();
}

{
  const project = await ada.createProject("Delayed");
  await ada.share(project, ben, "viewer");
  const file = await ada.upload(project, "main.tex", "start\n");
  const reader = await Editor.open(ben, project, file);
  const lost = await ada.join(project);
  lost.send("openDoc", file);
  const { revision } = (await lost.next("snapshot")).snapshot;
  const op = [{ insert: "once " }];
  const back = await ada.join(project);
  back.send("resume", lost.session, file, revision, "start\n", op);
  const { time, ...taken } = (await back.next("accepted")).accepted;
  checkEqual("an edit that is sent again after losing the connection goes in", taken, { doc: file, revision: revision + 1, author: "ada" });
  check("with the time of the server", Math.abs(time - Date.now()) < 60000);
  lost.send("submit", file, revision, op);
  await lost.settle(file);
  await reader.socket.settle(file);
  const stored = (await ada.request("GET", `/api/projects/${project}/files/${file}`)).body.toString();
  checkEqual("the first copy of it, arriving late on the old connection, does not go in again",
    [stored, reader.text, reader.copy.revision], ["once start\n", "once start\n", revision + 1]);
  for (const socket of [lost, back, reader.socket]) await socket.close();
}

{
  const project = await ada.createProject("Sessions");
  await ada.share(project, ben, "editor");
  const file = await ada.upload(project, "main.tex", "start\n");
  const editor = await Editor.open(ada, project, file);
  const other = await ben.join(project);
  other.send("resume", editor.session, file, 1, "start\n", [{ insert: "from ben " }]);
  await editor.until(() => editor.copy.revision === 2);
  editor.insert(0, "from ada ");
  await editor.until(() => editor.isSynced);
  const stored = (await ada.request("GET", `/api/projects/${project}/files/${file}`)).body.toString();
  checkEqual("someone who takes another person's session cannot pass for them",
    [editor.text, stored], ["from ada from ben start\n", "from ada from ben start\n"]);
  for (const socket of [editor.socket, other]) await socket.close();
}

{
  const socket = await ada.join(project);
  const other = await ben.join(project);
  checkEqual("joining lists the files", socket.joined, { user: "ada", docs: [{ id: doc, path: "main.tex" }] });
  checkEqual("joining shows the tree", socket.tree, [{ id: doc, parent: null, name: "main.tex", kind: "file" }]);

  const change = { create: { id: "folder", parent: null, name: "chapters", kind: "folder" } };
  socket.send("changeTree", change);
  checkEqual("a new folder is told to whoever made it", (await socket.next("treeChanged")).treeChanged,
    { author: "ada", change });
  checkEqual("a new folder is told to the others", (await other.next("treeChanged")).treeChanged,
    { author: "ada", change });
  const file = { create: { id: "Intro", parent: "folder", name: "intro.tex", kind: "file" } };
  other.send("changeTree", file);
  await socket.next("treeChanged");
  await other.next("treeChanged");
  for (const [name, wrong] of [
    ["a name that is taken", { create: { id: "x1", parent: "folder", name: "intro.tex" } }],
    ["a name with a slash", { create: { id: "x2", name: "../../escape" } }],
    ["a name of two dots", { create: { id: "x3", name: ".." } }],
    ["a name with a line end", { create: { id: "x4", name: "two\nlines.tex" } }],
    ["a folder inside itself", { move: { id: "folder", parent: "folder" } }],
    ["an id that is taken", { create: { id: doc, name: "other.tex" } }],
    ["an id that is too long", { create: { id: "x".repeat(200), name: "long.tex" } }],
    ["a file that is not there", { rename: { id: "missing", name: "new.tex" } }],
  ]) {
    socket.send("changeTree", wrong);
    check(`${name} is refused`, (await socket.next("failed")).failed.reason.length > 0);
  }
  other.send("openDoc", "Intro");
  checkEqual("a new file is empty", (await other.next("snapshot")).snapshot, { doc: "Intro", revision: 0, text: "", review: [] });
  other.send("submit", "Intro", 0, [{ insert: "One\n" }]);
  await other.next("accepted");
  other.send("changeTree", { delete: { id: "folder" } });
  await other.next("treeChanged");
  other.send("submit", "Intro", 1, [{ insert: "Two\n" }]);
  checkEqual("a file in a deleted folder takes no more edits", await other.next("refused"),
    { refused: { doc: "Intro", reason: "That file is not in this project." } });
  other.send("changeTree", { create: { id: "Intro", name: "again.tex" } });
  check("the id of a deleted file is not used again", (await other.next("failed")).failed.reason.length > 0);
  other.send("openDoc", doc);
  const { revision, text } = (await other.next("snapshot")).snapshot;
  for (const [what, base] of [["an edit of a revision that is not there", 100000], ["whatever else comes before the file is opened again", revision]]) {
    other.send("submit", doc, base, [{ insert: "x" }]);
    checkEqual(`${what} is not taken`, await other.next("differs"), { differs: { doc } });
  }
  other.send("openDoc", doc);
  checkEqual("that brings the client back to the server's text", (await other.next("snapshot")).snapshot, { doc, revision, text, review: [] });
  await socket.close();
  await other.close();
}

{
  const socket = await ada.join(project);
  const attempt = async (change) => {
    socket.send("changeTree", change);
    return (await socket.until(() => socket.messages.shift())).failed?.reason ?? "done";
  };
  const create = (id, parent, name, kind = "file") => attempt({ create: { id, parent, name, kind } });
  checkEqual("a name can have 255 bytes and no more", [await create("n1", null, "n".repeat(255)), await create("n2", null, "n".repeat(256))],
    ["done", "This name is too long: 256 bytes, and 255 are the most."]);
  checkEqual("they count once letters and their marks are together", await create("n3", null, "e\u0301".repeat(127)), "done");
  for (const [id, parent] of [["p1", null], ["p2", "p1"], ["p3", null]]) await create(id, parent, id.repeat(100), "folder");
  const tooLong = (name, size) => `The path of “${name}” would be too long: ${size} bytes, and 500 are the most.`;
  checkEqual("a path can have 500 bytes and no more", [await create("p4", "p2", "a".repeat(98)), await create("p5", "p2", "b".repeat(99))],
    ["done", tooLong("b".repeat(99), 501)]);
  const uploaded = await ada.request("POST", `/api/projects/${project}/files?parent=p2&name=${"d".repeat(99)}`, "x");
  checkEqual("nor can anyone upload a file to such a place", [uploaded.status, uploaded.body.toString().trim()],
    [409, tooLong("d".repeat(99), 501)]);
  checkEqual("a folder gets no name that makes a path in it too long",
    [await attempt({ rename: { id: "p1", name: "c".repeat(201) } }), await attempt({ rename: { id: "p1", name: "short" } })],
    [tooLong("a".repeat(98), 501), "done"]);
  checkEqual("nor a place", await attempt({ move: { id: "p1", parent: "p3" } }), tooLong("a".repeat(98), 506));
  for (const id of ["n1", "n3", "p1", "p3"]) await attempt({ delete: { id } });
  await socket.close();
}

{
  const story = await ada.upload(project, "story.tex", "");
  const editor = await Editor.open(ada, project, story);
  const second = await Editor.open(ben, project, story);
  editor.insert(0, "first ");
  await editor.until(() => editor.isSynced);
  await second.until(() => second.copy.revision === 1);
  second.insert(6, "second ");
  await second.until(() => second.isSynced);
  await editor.until(() => editor.copy.revision === 2);
  editor.insert(0, "zero ");
  await editor.until(() => editor.isSynced);

  editor.socket.send("readHistory", story);
  const { versions } = (await editor.socket.next("history")).history;
  checkEqual("people who write at the same time make one version",
    versions.map((v) => [v.revision, v.authors]), [[3, ["ada", "ben"]]]);
  check("versions have the time they were made", versions.every((v) => Math.abs(v.time - Date.now()) < 60000));
  editor.socket.send("readRevision", story, 2);
  checkEqual("an old revision can be read", (await editor.socket.next("revisionText")).revisionText,
    { doc: story, revision: 2, text: "first second " });
  editor.socket.send("readChanges", story, 1);
  checkEqual("what has changed since a revision comes as one edit", (await editor.socket.next("changes")).changes,
    { doc: story, since: 1, op: [{ insert: "zero " }, { retain: 6 }, { insert: "second " }] });
  editor.socket.send("restore", story, 1);
  await editor.until(() => editor.copy.revision === 4);
  await second.until(() => second.copy.revision === 4);
  checkEqual("an old revision can be brought back", [editor.text, second.text], ["first ", "first "]);
  editor.socket.send("readRevision", story, 99);
  check("a revision that is not there is refused", (await editor.socket.next("failed", 2000).catch(() => null)) !== null
    || editor.problems.length > 0);
  await editor.socket.close();
  await second.socket.close();
}

{
  const shared = await ada.upload(project, "shared.tex", "start\n");
  const [away, busy] = [await Editor.open(ada, project, shared), await Editor.open(ben, project, shared)];
  await away.socket.close();
  away.insert(0, "Back at the ");
  const missed = 1200;
  for (let i = 0; i < missed; i++) {
    busy.insert(busy.length, "x");
    await busy.until(() => busy.isSynced);
  }
  await away.resume();
  for (const editor of [away, busy]) await editor.until(() => editor.isSynced && editor.copy.revision === missed + 2);
  checkEqual(`someone who missed ${missed} edits catches up`, [away.text, busy.text],
    Array(2).fill(`Back at the start\n${"x".repeat(missed)}`));
  busy.socket.send("readRevision", shared, 1);
  checkEqual("the first of them can still be read", (await busy.socket.next("revisionText")).revisionText.text, "start\n");
  for (const editor of [away, busy]) await editor.socket.close();
}

{
  const folders = await ada.createProject("Folders");
  const add = async (path) => {
    const { status, body } = await ada.request("POST", `/api/projects/${folders}/files?name=${encodeURIComponent(path)}`, path);
    return status === 201 ? codec.readText(body) : [status, body.toString().trim()];
  };
  const pathsIn = (tree) => {
    const pathOf = ({ parent, name, kind }) =>
      (parent ? pathOf(tree.find(({ id }) => id === parent)) : "") + name + (kind === "folder" ? "/" : "");
    return tree.map(pathOf).sort();
  };
  const paths = ["deep/a/1.tex", "deep/a/2.tex", "deep/3.tex", "deep/empty/", "deep/a/4.tex", "deep/a/"];
  const docs = await Promise.all(paths.map(add));
  const socket = await ada.join(folders);
  const made = ["deep/", "deep/3.tex", "deep/a/", "deep/a/1.tex", "deep/a/2.tex", "deep/a/4.tex", "deep/empty/"];
  checkEqual("files go up by their paths, and each folder on the way is made once", pathsIn(socket.tree), made);
  checkEqual("a path that ends in a slash leads to the folder", [docs[3], docs[5]].map((doc) => socket.tree.find(({ id }) => id === doc).name),
    ["empty", "a"]);
  checkEqual("each file has its own content", (await ada.request("GET", `/api/projects/${folders}/files/${docs[4]}`)).body.toString(), paths[4]);
  for (const [path, reason] of [
    ["deep/3.tex/new/5.tex", "“3.tex” is a file here, so nothing can be in it."],
    ["new/../5.tex", "Nothing can be called “..”."],
    ["new//5.tex", "Nothing can be called “”."],
    ["new/\t.tex", "A name cannot contain a line end, a tab, or another control character."],
    ["/", "Nothing can be called “”."],
    ["", "Nothing can be called “”."],
  ]) checkEqual(`nothing goes to ${JSON.stringify(path)}`, await add(path), [409, reason]);
  await socket.close();
  const again = await ada.join(folders);
  checkEqual("and no folder is left of that", pathsIn(again.tree), made);
  await again.close();
}

{
  const long = await ada.upload(project, "long-story.tex", "start\n");
  const [writer, reader] = [await ben.join(project), await ada.join(project)];
  writer.send("openDoc", long);
  const { revision: first } = (await writer.next("snapshot")).snapshot;
  const written = 5200;
  for (let i = 0; i < written; i++) writer.send("submit", long, first + i, [{ insert: "x" }]);
  const last = first + written;
  await writer.until(() => (writer.messages.at(-1)?.accepted?.revision === last ? true : undefined), "every edit", 60000);
  writer.messages.splice(0);
  const ask = async (socket, since) => {
    socket.send("readChanges", long, since);
    const { changes, failed } = await socket.answer();
    return changes?.op ?? failed.reason;
  };
  for (const missed of [0, 100, 3000]) {
    checkEqual(`someone who is about to open a file hears how the last ${missed} edits have changed it`,
      await ask(reader, last - missed), missed ? [{ insert: "x".repeat(missed) }] : []);
  }
  const unknown = "The file has no such revision.";
  checkEqual("nobody waits for a file until thousands of edits are worked out", await ask(reader, first), unknown);
  checkEqual("unless they have it open", await ask(writer, first), [{ insert: "x".repeat(written) }]);
  checkEqual("nobody knows what is still to come", await ask(reader, last + 1), unknown);
  for (const socket of [writer, reader]) await socket.close();
}

{
  const image = Buffer.from([0x89, 0x50, 0x4e, 0x47, 0, 1, 2, 255]);
  const upload = await ada.upload(project, "plot.png", image);
  const back = await ben.request("GET", `/api/projects/${project}/files/${upload}`);
  check("an uploaded image comes back as it was",
    back.body.equals(image) && back.headers.get("content-type") === "image/png");
  check("a browser cannot take an uploaded file for a page of this server",
    back.headers.get("content-disposition").startsWith("attachment") &&
    back.headers.get("x-content-type-options") === "nosniff");
  const taken = await ada.request("POST", `/api/projects/${project}/files?name=plot.png`, image);
  checkEqual("a second file of the same name is refused", taken.status, 409);
  const socket = await ada.join(project);
  const other = await ben.join(project);
  {
    const [whole, apart] = ["\u00dcbersicht", "U\u0308bersicht"];
    const named = async (send) => {
      send();
      const { change } = (await other.next("treeChanged")).treeChanged;
      return (change.create ?? change.rename).name;
    };
    checkEqual("a letter and its mark become one character in every new name", [
      await named(() => ada.upload(project, `${apart}.png`, image)),
      await named(() => socket.send("changeTree", { create: { id: "apart", parent: null, name: apart, kind: "folder" } })),
      await named(() => socket.send("changeTree", { rename: { id: "apart", name: `${apart} 2` } })),
    ], [`${whole}.png`, whole, `${whole} 2`]);
    checkEqual("so two names that look the same are the same", await Promise.all([whole, apart].map(async (name) =>
      (await ada.request("POST", `/api/projects/${project}/files?name=${encodeURIComponent(name)}.png`, image)).status)), [409, 409]);
    socket.send("changeTree", { delete: { id: "apart" } });
    for (const person of [socket, socket, socket, socket, other]) await person.next("treeChanged");
  }
  for (const [name, content, reason] of [
    ["figure.png", image, /not text/],
    ["old.tex", Buffer.from("M\xfcnchen\r\n", "latin1"), /not in UTF-8/],
    ["long.tex", "x".repeat(4 * 1024 * 1024 + 1), /more than 4194304 characters/],
  ]) {
    const file = await ada.upload(project, name, content);
    await Promise.all([socket.next("treeChanged"), other.next("treeChanged")]);
    socket.send("openDoc", file);
    const { reason: said } = (await socket.next("failed")).failed;
    check(`${name} does not open: ${said}`, reason.test(said));
  }

  const root = await ada.upload(project, "root.tex", "say compiled\npdf made by the stand-in\nsources root.tex gone.tex\n");
  const uploaded = { author: "ada", change: { create: { id: root, parent: null, name: "root.tex", kind: "file" } } };
  checkEqual("an upload is told to whoever made it", (await socket.next("treeChanged")).treeChanged, uploaded);
  checkEqual("an upload is told to the others", (await other.next("treeChanged")).treeChanged, uploaded);
  await other.close();
  socket.send("compile", root);
  const { compiled } = await socket.next("compiled");
  check("a compile succeeds and shows its log", compiled.succeeded && compiled.log.includes("say compiled: compiled"));
  const pdf = await ben.request("GET", compiled.pdf);
  check("another member can fetch the PDF",
    pdf.status === 200 && pdf.headers.get("content-type") === "application/pdf" &&
    pdf.body.toString() === "%PDF-1.7 made by the stand-in\n%%EOF\n");
  const sourcesOf = async (pdf) => codec.readSources((await ben.request("GET", pdf.replace(".pdf", ".sources"))).body);
  checkEqual("and where everything in it was read", await sourcesOf(compiled.pdf),
    { files: [{ doc: root, revision: 1 }, { doc: "", revision: 0 }], pages: [] });

  const editor = await Editor.open(ada, project, root);
  editor.insert(0, "say newer\n");
  editor.socket.send("compile", root);
  const result = (await editor.socket.next("compiled")).compiled;
  check("a compile sees the latest edits", result.log.includes("say newer: newer"));
  checkEqual("and tells which revision it saw", (await sourcesOf(result.pdf)).files[0], { doc: root, revision: 2 });
  editor.insert(0, "passes 3\n");
  editor.socket.send("compile", root);
  const revisions = [];
  for (let pass = 1; pass <= 3; pass++) {
    const { pages } = await editor.socket.next("pages");
    revisions.push((await sourcesOf(pages.pdf)).files[0].revision);
  }
  checkEqual("so do the pages of each pass", revisions, [3, 3, 3]);
  await editor.socket.next("compiled");
  for (let i = 0; i < 5; i++) socket.send("compile", root);
  const { succeeded } = (await socket.next("compiled")).compiled;
  await sleep(300);
  checkEqual("requests for the same text share one compile", [succeeded, socket.messages], [true, []]);
  const clock = await ada.upload(project, "clock.tex", "clock\n");
  await Promise.all([socket.next("treeChanged"), editor.socket.next("treeChanged")]);
  const clocks = [];
  for (const offset of [-300, 345, null, 100000]) {
    socket.send("compile", clock, offset);
    clocks.push((await socket.next("compiled")).compiled.log);
  }
  const here = -new Date().getTimezoneOffset();
  checkEqual("a document has the date of whoever compiles it, or else of the server",
    clocks, [-300, 345, here, here].map((offset) => `clock: ${offset}\n`));
  editor.edit([{ insert: "fail\n" }]);
  editor.socket.send("compile", root);
  const failure = (await editor.socket.next("compiled")).compiled;
  checkEqual("a compile with errors says so", [failure.succeeded, failure.pdf], [false, null]);
  await editor.socket.close();
  await socket.close();
}

{
  const project = await ada.createProject("Long");
  await ada.share(project, ben, "viewer");
  await ada.upload(project, "refs.bib", "@endless{endless}");
  await ada.upload(project, "endless.bst",
    "ENTRY {} {} {} INTEGERS { more } FUNCTION { endless } { #1 'more := { more } 'skip$ while$ } READ ITERATE { call.type$ }");
  const [long, cited, short, root, endless] = [
    await ada.upload(project, "long.tex", "passes 2\npage 3\nrest 1300\npage 4\nrest 400\npage 5\n"),
    await ada.upload(project, "cited.tex",
      "page 2\nput cited.aux; \\citation{endless}; \\bibstyle{endless}; \\bibdata{refs}\n"),
    await ada.upload(project, "short.tex", "say hello\n"),
    await ada.upload(project, "root.tex", "say bye\n"),
    await ada.upload(project, "endless.tex", "loop\n"),
  ];
  const [editor, reader] = [await Editor.open(ada, project, endless), await ben.join(project)];
  const { socket } = editor;
  const isRunning = () => {
    const programs = execFileSync("ps", ["-A", "-o", "args="], { encoding: "utf8" });
    return programs.includes("test-leantex") && programs.includes(project);
  };
  /** Waits until a compile has ended, and tells what came of it and how long that took. */
  const ending = async (socket) => {
    const began = Date.now();
    const seen = [];
    for (;;) {
      const message = await socket.until(() => socket.messages.shift(), "the end of a compile", 20000);
      if (message.progress) seen.push(message.progress);
      if (message.compiled) return { ...message, seen, took: Date.now() - began };
    }
  };

  socket.messages.length = 0;
  socket.send("compile", long);
  const { compiled, seen } = await ending(socket);
  check("a long compile tells how far it is", compiled.succeeded && seen.length > 2 && seen.length < 15, JSON.stringify(seen));
  checkEqual("it starts with the page of the first pass", seen[0], { pass: 1, pages: 3, whole: null, making: null });
  check("and knows from it how many pages there are",
    seen.some(({ pass, pages, whole }) => pass === 2 && pages === 3 && whole === 5), JSON.stringify(seen));
  socket.send("compile", cited);
  checkEqual("it also tells what other programs make for the next pass",
    (await socket.next("progress")).progress, { pass: 1, pages: 2, whole: null, making: "bibliography" });

  socket.send("compile", endless);
  await socket.next("progress");
  const pressed = Date.now();
  socket.send("stop");
  await socket.next("heard");
  const took = Date.now() - pressed;
  check(`a compile can be stopped (in ${took} ms)`, took < 1000);
  socket.send("compile", short);
  const next = await ending(socket);
  check(`and the next one does not wait (${next.took} ms)`, next.compiled?.log === "say hello: hello\n" && next.took < 1500, next);
  // The first may be done before the server hears of the second.
  socket.send("compile", short);
  await sleep(pick(40));
  socket.send("compile", root);
  for (let heard = 0; heard < 2;) if ((await socket.until(() => socket.messages.shift())).heard) heard++;
  checkEqual("what comes after the answer to a request belongs to it", (await ending(socket)).compiled?.log, "say bye: bye\n");

  socket.send("compile", endless);
  await socket.next("progress");
  reader.send("compile", endless);
  await reader.next("progress");
  socket.send("stop");
  await socket.next("heard");
  await sleep(300);
  check("whoever stops it does not stop it for others", isRunning());
  reader.send("stop");
  await reader.next("heard");
  await sleep(300);
  check("it ends when nobody waits for it", !isRunning());

  socket.send("compile", endless);
  await socket.next("progress");
  editor.edit([{ delete: 5 }, { insert: "say done\n" }]);
  await editor.until(() => editor.isSynced);
  socket.messages.length = 0;
  socket.send("compile", endless);
  const newer = await ending(socket);
  check(`to compile again after an edit takes the place of the old compile (${newer.took} ms)`,
    newer.compiled?.log === "say done: done\n" && newer.took < 1500, newer);
  await sleep(300);
  checkEqual("and one result comes", socket.messages.filter((message) => message.compiled), []);

  editor.edit([{ delete: editor.length }, { insert: "loop\n" }]);
  await editor.until(() => editor.isSynced);
  socket.send("compile", endless);
  await socket.next("progress");
  await socket.close();
  await sleep(300);
  check("a compile ends when the page that waits for it closes", !isRunning());
  await reader.close();
}

{
  const project = await ada.createProject("Index");
  await ada.share(project, ben, "viewer");
  const [paper, refs, notes] = [
    await ada.upload(project, "paper.tex", "% !TeX program = xelatex\n\\newcommand{\\norm}[1]{|#1|}\n\\section{Größe}\\label{sec:size}\n\\selectlanguage{ngerman}\\input{refs}\n"),
    await ada.upload(project, "refs.bib", "@book{knuth, author = {Donald Knuth}, title = {The {\\TeX}book}, year = 1984}"),
    await ada.upload(project, "notes.txt", "\\label{no}"),
  ];
  await ada.upload(project, "old.tex", Buffer.from("\\label{M\xfcnchen}", "latin1"));
  const reader = await ben.join(project);
  const read = async (known) => {
    reader.send("readIndex", known);
    return (await reader.next("index")).index;
  };
  const first = await read([]);
  const of = (index, doc) => index.find((file) => file.doc === doc);
  checkEqual("a reader hears what can be written about in a file", of(first, paper), {
    doc: paper, revision: 1,
    labels: [{ name: "sec:size", kind: "section", title: "Größe", line: 2 }],
    publications: [], commands: ["\\norm{}"], uses: of(first, paper).uses,
    meanings: [{ name: "\\norm", parameters: 1, default: null, body: "|#1|" }],
    words: { text: 0, abstract: 0, headings: 1, captions: 0, footnotes: 0, tables: 0 },
    program: "xelatex", language: null, mainLanguage: null, reads: [["refs", "de_DE"]],
  });
  checkEqual("and in a database", of(first, refs).publications,
    [{ key: "knuth", author: "Knuth", title: "The TeXbook", year: "1984" }]);
  checkEqual("but not in other files", of(first, notes), undefined);
  const known = first.map((file) => [file.doc, file.revision]);
  checkEqual("nothing is told twice", await read(known), []);
  const editor = await Editor.open(ada, project, paper);
  editor.insert(0, "\\label{top}\n");
  await editor.until(() => editor.isSynced);
  const changed = await read(known);
  checkEqual("an edit is told", changed.map((file) => [file.doc, file.revision, file.labels.map((label) => label.name)]),
    [[paper, 2, ["top", "sec:size"]]]);
  editor.insert(0, "\\label{last}\n");
  await editor.until(() => editor.isSynced);
  await editor.socket.close();
  await reader.settle(refs);
  checkEqual("and so is one of a file that nobody has open any more", (await read(known)).map((file) => file.revision), [3]);
  await reader.close();
}

{
  const project = await ada.createProject("Commands");
  await ada.share(project, ben, "viewer");
  const root = await ada.upload(project, "main.tex", "commands \\norm{}\n");
  const socket = await ada.join(project);
  const compile = async () => {
    socket.send("compile", root);
    await socket.next("compiled");
  };
  await compile();
  const { address } = (await socket.next("commands")).commands;
  const list = await ben.request("GET", address);
  checkEqual("the commands of a document can be read", [list.status, list.body.toString()], [200, "\\norm{}"]);
  check("a browser may keep them", list.headers.get("cache-control").includes("immutable"));
  await compile();
  await socket.settle(root);
  checkEqual("they are told once", socket.messages, []);
  const editor = await Editor.open(ada, project, root);
  editor.edit([{ insert: "commands \\norm[]{}\n" }, { delete: "commands \\norm{}\n".length }]);
  await editor.until(() => editor.isSynced);
  await editor.socket.close();
  await compile();
  const next = (await socket.next("commands")).commands.address;
  checkEqual("when they change, so does their address",
    [(await ben.request("GET", next)).body.toString(), (await ben.request("GET", address)).status], ["\\norm[]{}", 404]);
  checkEqual("nobody else can read them", (await (await Person.register(server, "eve")).request("GET", next)).status, 404);
  await socket.close();
  await server.kill();
  await server.start();
  const later = await ben.join(project);
  checkEqual("a server that starts again still has them", (await later.next("commands")).commands.address, next);
  await later.close();
}

{
  const project = await ada.createProject("Many PDFs");
  const root = await ada.upload(project, "main.tex", "pdf again\nsources main.tex\n");
  const socket = await ada.join(project);
  const pdfs = [];
  for (let i = 0; i < 22; i++) {
    socket.send("compile", root);
    pdfs.push((await socket.next("compiled")).compiled.pdf);
  }
  await socket.settle(root);
  await socket.close();
  const statuses = async (extension) => {
    const all = [];
    for (const pdf of pdfs) all.push((await ada.request("GET", pdf.replace(".pdf", extension))).status);
    return all;
  };
  const expected = [404, 404, ...Array(20).fill(200)];
  checkEqual("the last PDFs are kept, together with where everything in them was read",
    [await statuses(".pdf"), await statuses(".sources")], [expected, expected]);
}

{
  const project = await ada.createProject("Two roots");
  await ada.share(project, ben, "viewer");
  const [paper, slides] = [await ada.upload(project, "paper.tex", "a"), await ada.upload(project, "slides.tex", "b")];
  const [one, two] = [await ada.join(project), await ben.join(project)];
  one.send("setRoot", paper);
  one.send("setRoot", slides);
  const heard = [];
  for (const socket of [one, two]) heard.push((await socket.next("root")).root, (await socket.next("root")).root);
  checkEqual("everyone hears which main file was chosen, in the same order", heard, [paper, slides, paper, slides]);
  for (const wrong of ["missing", ""]) {
    one.send("setRoot", wrong);
    check(`a main file with the id "${wrong}" is refused`, (await one.next("failed")).failed.reason.length > 0);
  }
  for (const socket of [one, two]) await socket.close();
  await server.kill();
  await server.start();
  const later = await ben.join(project);
  checkEqual("a server that was killed still knows it", (await later.next("root")).root, slides);
  await later.close();
  const owner = await ada.join(project);
  await owner.next("root");
  owner.send("changeTree", { delete: { id: slides } });
  await owner.next("treeChanged");
  const last = await ben.join(project);
  last.send("openDoc", paper);
  check("once it is deleted, there is no choice", (await last.next("snapshot")).snapshot.doc === paper);
  for (const socket of [owner, last]) await socket.close();
}

{
  const socket = await ada.connect();
  socket.send("ping");
  check("a client can find out that its connection works, even outside of a project", (await socket.next("pong")).pong);
  await socket.close();
}

{
  const page = await ada.request("GET", "/");
  check("the browser client is served", page.status === 200 && page.body.toString().includes("Typeproof") &&
    page.headers.get("content-type").startsWith("text/html") && page.headers.has("content-security-policy"));
  const wasm = await ada.request("GET", "/typeproof.wasm");
  checkEqual("WebAssembly has its media type", wasm.headers.get("content-type"), "application/wasm");
  const again = await ada.request("GET", "/typeproof.wasm", undefined, { "if-none-match": wasm.headers.get("etag") });
  checkEqual("a file that did not change is not sent again", [again.status, again.body.length], [304, 0]);
}

{
  const file = path.join(server.folder, "client", "typeproof.wasm");
  /** Gets the file as it travels. `fetch` would unpack it. */
  const get = async (...headers) => {
    const raw = await Raw.open(server.port);
    raw.write(["GET /typeproof.wasm HTTP/1.1", `Host: localhost:${server.port}`, ...headers, "", ""].join("\r\n"));
    const { status, headers: { etag, vary, "content-encoding": encoding }, body } = await raw.response();
    raw.destroy();
    return { status, etag, vary, encoding, body };
  };
  const isFile = (body) => body.equals(readFileSync(file));
  const plain = await get();
  const packed = await get("Accept-Encoding: gzip, deflate;q=0.5");
  check(`a browser that takes compressed files gets ${packed.body.length} bytes for ${plain.body.length}`,
    packed.encoding === "deflate" && packed.vary === "accept-encoding" && packed.body.length < 500 && isFile(inflateSync(packed.body)));
  const others = [plain, await get("Accept-Encoding: gzip"), await get("Accept-Encoding: br, deflate;q=0.0")];
  check("any other gets them as they are", others.every((got) => got.encoding === undefined && isFile(got.body)));
  checkEqual("the two are not taken for each other",
    [(await get(`If-None-Match: ${plain.etag}`, "Accept-Encoding: deflate")).status, (await get(`If-None-Match: ${packed.etag}`)).status], [200, 200]);
  writeFileSync(file, "a new build ".repeat(3000));
  const built = await get("Accept-Encoding: deflate");
  check("a new build of the client needs no restart", isFile(inflateSync(built.body)) && isFile((await get()).body));
}

{
  const project = await ada.createProject("Pages");
  for (const query of ["", "?build=", "?build=0123456789abcdef"]) {
    const socket = await ada.connect({}, query);
    socket.send("join", project);
    const heard = Object.keys(await socket.until(() => socket.messages.shift()));
    const { code } = await socket.whenClosed();
    checkEqual(`a page that connects with "${query}" hears only that it is outdated`,
      [heard, socket.messages, code], [["outdated"], [], 1000]);
  }
  const restart = async () => {
    await server.kill();
    await server.start();
    return server.build;
  };
  checkEqual("the same client keeps its name when the server starts again", await restart(), await restart());
  const page = await ada.request("GET", "/");
  writeFileSync(path.join(server.folder, "client", "typeproof.wasm"), "another client");
  const build = await restart();
  const next = await ada.request("GET", "/", undefined, { "if-none-match": page.headers.get("etag") });
  check("a page that is loaded again has the name of the new client",
    next.status === 200 && next.body.includes(build) && !page.body.includes(build));
  await (await ada.join(project)).close();
}

{
  const second = new Server(server.folder, ":", options);
  const outcome = await second.start().then(() => "started", (error) => error.message);
  await stop(second.child);
  check("a second server on the same data does not start", outcome.endsWith("ended early: 1"), outcome);
}

await server.kill();
finish();
