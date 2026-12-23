// Kills the server with SIGKILL while two clients write, again and again on the same files. Then lets
// it run out of what it needs from the system.
import { mkdirSync, readdirSync, rmSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish, sleep } from "./lib.mjs";
import { Editor, limitFileSize, Person, Server, temporaryFolder } from "./client.mjs";

const rounds = Number(process.argv[2] ?? 15);
const server = await new Server(temporaryFolder()).start();
const people = [await Person.register(server, "ada"), await Person.register(server, "ben")];
const project = await people[0].createProject("Crash");
await people[0].share(project, people[1], "editor");
const docs = [await people[0].upload(project, "one.tex", ""), await people[0].upload(project, "two.tex", "")];
const editors = [];
for (const doc of docs) for (const person of people) editors.push(await Editor.open(person, project, doc));

const pick = (n) => Math.floor(Math.random() * n);
const marks = new Map(docs.map((doc) => [doc, []]));

/** Inserts a mark that occurs nowhere else, between two others or at an end. */
function insertMark(editor) {
  const mark = `<${editor.person.name}-${marks.get(editor.doc).length}>`;
  marks.get(editor.doc).push(mark);
  const ends = [0];
  editor.copy.text.forEach((scalar, index) => scalar === ">" && ends.push(index + 1));
  editor.insert(ends[pick(ends.length)], mark);
}

let [acknowledged, lost, slowest] = [0, 0, 0];
for (let round = 0; round < rounds; round++) {
  let writing = true;
  const writers = editors.map(async (editor) => {
    while (writing) {
      insertMark(editor);
      await sleep(pick(4));
    }
  });
  await sleep(50 + pick(300));
  await server.kill();
  writing = false;
  await Promise.all(writers);
  await Promise.all(editors.map((editor) => editor.socket.whenClosed()));

  const known = editors.map(({ doc, copy }) => ({ doc, revision: copy.revision, text: copy.server.join("") }));
  const started = performance.now();
  await server.start();
  slowest = Math.max(slowest, performance.now() - started);
  const reader = await people[0].join(project);
  for (const { doc, revision, text } of known) {
    reader.send("readRevision", doc, revision);
    const answer = await reader.until(() => reader.messages.shift(), "a revision");
    acknowledged = Math.max(acknowledged, revision);
    if (answer.revisionText?.text !== text) lost += 1;
  }
  await reader.close();
  for (const editor of editors) await editor.resume();
}

// Thousands of edits are waiting now. On a Mac, each save waits for the drive, and all of them take 20 seconds.
const patience = 120000;
await Promise.all(editors.map((editor) => editor.until(() => editor.isSynced, patience)));
await Promise.all(editors.map((editor) => editor.until(() => editor.copy.revision === marks.get(editor.doc).length, patience)));
check(`after ${rounds} kills, every revision a client had seen is there with the same text`, lost === 0);
for (const doc of docs) {
  const text = (await people[0].request("GET", `/api/projects/${project}/files/${doc}`)).body.toString();
  const all = marks.get(doc);
  check(`each of ${all.length} edits is in the file exactly once`,
    all.every((mark) => text.split(mark).length === 2) && text.length === all.join("").length);
  check("both clients have the server's text", editors.filter((e) => e.doc === doc).every((e) => e.text === text));
}
check("nothing was refused", editors.every((editor) => editor.problems.length === 0));
console.log(`     the slowest start took ${Math.round(slowest)} ms, and files got to revision ${acknowledged}`);
await server.kill();

{
  // A Mac compares the first write into a file that is opened to append with the limit as if the file were empty. So the edit that does not
  // fit is larger than all the space there is.
  const space = 64 * 1024;
  const full = await new Server(temporaryFolder(), limitFileSize(space)).start();
  const [person, friend] = [await Person.register(full, "ada"), await Person.register(full, "ben")];
  const other = await person.createProject("Large");
  await person.share(other, friend, "editor");
  const read = async (id) => (await person.request("GET", `/api/projects/${other}/files/${id}`)).body.toString();
  const doc = await person.upload(other, "large.tex", "");
  const [editor, reader] = [await Editor.open(person, other, doc), await Editor.open(friend, other, doc)];
  let written = 0;
  while (!editor.isPostponed) {
    editor.insert(0, `<${written++}${"x".repeat(written > 3 ? space : 5000)}>`);
    await editor.until(() => editor.isSynced || editor.isPostponed);
  }
  editor.sendAgain();
  await editor.until(() => editor.isPostponed);
  checkEqual("an edit that cannot be saved is not acknowledged", [editor.isSynced, editor.copy.revision], [false, written - 1]);
  const small = await person.upload(other, "small.tex", "still works");
  const beside = await Editor.open(friend, other, small);
  beside.insert(0, "This ");
  await beside.until(() => beside.isSynced);
  checkEqual("other files can still be saved", await read(small), "This still works");
  checkEqual("the others see what is saved", [reader.text, await read(doc)], Array(2).fill(editor.copy.server.join("")));

  /** Whoever comments on a file has to have it open. */
  const comeIn = async () => {
    const socket = await person.join(other);
    socket.send("openDoc", small);
    await socket.until(() => socket.messages.splice(0).find(({ snapshot }) => snapshot), "the file");
    return socket;
  };
  let talker = await comeIn();
  const said = [["start", { start: { doc: small, revision: 1, start: 0, stop: 5, text: "x".repeat(10000) } }]];
  const say = async ([deed, what]) => {
    talker.send("comment", deed, "talk", what);
    return talker.until(() => talker.messages.splice(0).find(({ settled, postponed }) => settled ?? postponed));
  };
  while ((await say(said.at(-1))).settled) said.push([`answer ${said.length}`, { answer: "x".repeat(10000) }]);
  checkEqual("a comment that cannot be saved has to come again as well", await say(said.at(-1)), { postponed: { doc: null } });

  const watcher = await person.join(other);
  for (const extra of [1, 100, 1000000]) {
    const image = Buffer.alloc(space + extra);
    const { status } = await person.request("POST", `/api/projects/${other}/files?name=plot-${extra}.png`, image);
    check(`an upload that is ${extra} bytes too large for the disk is refused`, status >= 400, `status ${status}`);
  }
  checkEqual("nobody hears of that", watcher.messages.filter((message) => !message.comments), []);
  checkEqual("nothing of those uploads stays on the disk",
    readdirSync(path.join(full.dataFolder, "projects", other, "uploads")), []);
  checkEqual("nobody is disconnected because the disk is full",
    [editor.socket, reader.socket, beside.socket, talker, watcher].map(({ closed }) => closed), Array(5).fill(undefined));

  await full.makeSpace();
  if (editor.socket.closed) {
    for (const each of [editor, reader]) await each.resume();
    talker = await comeIn();
  } else editor.sendAgain();
  await editor.until(() => editor.isSynced);
  await reader.until(() => reader.copy.revision === written);
  checkEqual("with space again, the edit gets to everybody",
    [editor.copy.revision, reader.text, await read(doc)], [written, editor.text, editor.text]);
  checkEqual("and so does the comment", await say(said.at(-1)), { settled: { id: said.at(-1)[0], refusal: null } });
  await full.kill();
  await full.start();
  const page = await person.join(other);
  const [[, { remarks }]] = (await page.next("comments")).comments.comments;
  checkEqual("a restart changes nothing",
    [await read(doc) === editor.text, remarks.map(({ id }) => id)], [true, said.map(([deed]) => deed)]);
  await full.kill();
}
{
  const hurt = await new Server(temporaryFolder()).start();
  const person = await Person.register(hurt, "ada");
  const other = await person.createProject("Damaged");
  const broken = await person.upload(other, "broken.tex", "one\n");
  const sound = await person.upload(other, "sound.tex", "say sound\n");
  await hurt.kill();
  const log = path.join(hurt.dataFolder, "projects", other, "documents", `${Buffer.from(broken).toString("hex")}.log`);
  rmSync(log);
  mkdirSync(log);
  await hurt.start();
  const socket = await person.join(other);
  socket.send("openDoc", broken);
  check("a file that cannot be read does not open", (await socket.next("failed")).failed.reason.includes("broken.tex"));
  socket.send("openDoc", sound);
  checkEqual("the others in its project still do", (await socket.next("snapshot")).snapshot.text, "say sound\n");
  socket.send("compile", sound);
  const { compiled } = await socket.next("compiled");
  check("a compile says which file that is", !compiled.succeeded && compiled.log.includes("broken.tex"), compiled.log);
  const { status } = await person.request("GET", `/api/projects/${other}/files/${broken}`);
  check("nor can it be downloaded", status >= 400, `status ${status}`);
  checkEqual("nobody is disconnected for that", socket.closed, undefined);
  await hurt.kill();
}
{
  const small = await new Server(temporaryFolder(), "ulimit -Sn 256").start();
  const person = await Person.register(small, "ada");
  const other = await person.createProject("Many");
  // On a Mac, only 128 connections can wait at the same time for a server to take them.
  const group = process.platform === "darwin" ? 100 : 400;
  const sockets = [];
  while (sockets.length < 400) sockets.push(...await Promise.all(Array.from({ length: group }, () => person.join(other))));
  const name = await person.upload(other, "main.tex", "text");
  check("400 people can work in a server that was started with a limit of 256 files",
    sockets.length === 400 && name.length > 0);
  await small.kill();
}
finish();
