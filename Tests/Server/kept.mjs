// Opens the data that earlier servers left, and compares what this one says about it with what they said.
// With --write NAME, adds the data of the server in this checkout. Do that before a change to how data is stored.
import { createHash } from "node:crypto";
import { cpSync, mkdirSync, readFileSync, readdirSync, rmSync, rmdirSync, statSync, writeFileSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish, root } from "./lib.mjs";
import { codec, Editor, Person, Server, temporaryFolder } from "./client.mjs";

const kept = path.join(root, "Tests", "data", "kept");
const people = ["ada", "ben", "cyd"];
const hash = (data) => createHash("sha256").update(data).digest("hex").slice(0, 16);
const inOrder = (list) => list.sort((a, b) => (JSON.stringify(a) < JSON.stringify(b) ? -1 : 1));

/** Waits for a message of one of these kinds, and leaves the others for later. */
const take = (socket, ...kinds) =>
  socket.until(() => {
    const index = socket.messages.findIndex((message) => kinds.some((kind) => message[kind] !== undefined));
    return index < 0 ? undefined : socket.messages.splice(index, 1)[0];
  }, kinds.join(" or "));

async function logIn(server, name) {
  const person = new Person(server, name);
  await person.request("POST", "/api/login", codec.credentials(name, person.password));
  return person;
}

/** Asks for a project as Git does, with a password. */
const askAsGit = (server, project, name, password) =>
  new Person(server, name).request("GET", `/git/${project}/paper/info/refs?service=git-upload-pack`, undefined,
    { authorization: `Basic ${Buffer.from(`${name}:${password}`).toString("base64")}` });

const gitPasswords = async (person) => codec.readGitPasswords((await person.request("GET", "/api/git-passwords")).body);

/** What someone finds in a file: its bytes, its text, what people suggest there, and each version of it. */
async function describeFile(person, project, socket, doc) {
  const { body } = await person.request("GET", `/api/projects/${project}/files/${doc}`);
  socket.send("openDoc", doc);
  const { snapshot, failed } = await take(socket, "snapshot", "failed");
  if (failed) return { bytes: hash(body), ...failed };
  socket.send("readHistory", doc);
  const { versions } = (await take(socket, "history")).history;
  for (const version of versions) {
    socket.send("readRevision", doc, version.revision);
    version.text = hash((await take(socket, "revisionText")).revisionText.text);
  }
  return { bytes: hash(body), revision: snapshot.revision, text: snapshot.text, review: snapshot.review, versions };
}

/** Everything that someone finds in their projects. */
async function describe(person) {
  const { projects } = codec.readAccount((await person.request("GET", "/api/account")).body);
  for (const project of inOrder(projects)) {
    // The server finds the last edit by when files were written, and these files are copies.
    delete project.changed;
    const members = await person.request("GET", `/api/projects/${project.id}/members`);
    project.members = inOrder(codec.readMembers(members.body));
    const links = await person.request("GET", `/api/projects/${project.id}/links`);
    if (links.status === 200) project.links = codec.readLinks(links.body);
    const socket = await person.join(project.id);
    project.files = inOrder(socket.tree);
    for (const file of project.files.filter((node) => node.kind === "file")) {
      Object.assign(file, await describeFile(person, project.id, socket, file.id));
    }
    const heard = (kind) => socket.messages.filter((message) => message[kind]).map((message) => message[kind]);
    project.root = heard("root")[0] ?? null;
    project.words = socket.words;
    project.comments = inOrder(heard("comments").flatMap(({ comments }) => comments));
    project.marks = inOrder(heard("marks").flatMap(({ doc, revision, marks }) => marks.map((mark) => ({ doc, revision, ...mark }))));
    await socket.close();
  }
  return projects;
}

/** What was found, without anything that only later servers tell. */
function asSaid(found, said) {
  if (Array.isArray(said) && Array.isArray(found)) return found.map((item, index) => asSaid(item, said[index]));
  if (said === null || typeof said !== "object") return found;
  return Object.fromEntries(Object.keys(said).map((key) => [key, asSaid(found?.[key], said[key])]));
}

/** Has people do whatever leaves something in the data, and stops the server while they still write. Returns a password of
 * ada's that is only for Git. */
async function fill(server) {
  let deeds = 0;
  const [ada, ben, cyd] = await Promise.all(people.map((name) => Person.register(server, name)));
  const paper = await ada.createProject("Our paper");
  for (const [person, role] of [[ben, "viewer"], [cyd, "editor"], [ben, "editor"], [cyd, "commenter"]]) {
    await ada.share(paper, person, role);
  }
  const main = await ada.upload(paper, "main.tex", "\\section{Größe}\r\nEin Blatt: 🌿\r\n");
  const notes = await ben.upload(paper, "notes.tex", "");
  const gone = await ben.upload(paper, "gone.tex", "gone");
  const chart = await ada.upload(paper, "chart.png", "To be drawn.");
  await ada.replace(paper, chart, readFileSync(path.join(root, "Tests", "Latex", "images", "chart.png")));
  await ada.upload(paper, "old.tex", Buffer.from("M\xfcnchen", "latin1"));
  const socket = await ada.join(paper);
  for (const [answer, name, field] of [
    ["treeChanged", "changeTree", { create: { id: "chapters", parent: null, name: "chapters", kind: "folder" } }],
    ["treeChanged", "changeTree", { create: { id: "intro", parent: "chapters", name: "draft.tex", kind: "file" } }],
    ["treeChanged", "changeTree", { rename: { id: "intro", name: "intro.tex" } }],
    ["treeChanged", "changeTree", { move: { id: notes, parent: "chapters" } }],
    ["treeChanged", "changeTree", { delete: { id: gone } }],
    ["root", "setRoot", notes],
    ["root", "setRoot", main],
  ]) {
    socket.send(name, field);
    await take(socket, answer);
  }
  const intro = await Editor.open(ben, paper, "intro");
  intro.insert(0, "pdf of the introduction\n");
  await intro.until(() => intro.isSynced);
  await intro.socket.close();
  socket.send("compile", "intro");
  await take(socket, "compiled");

  const reader = await cyd.join(paper);
  for (const [who, comment, deed] of [
    [reader, "size", { start: { doc: main, revision: 1, start: 9, stop: 14, text: "How large?" } }],
    [socket, "size", { answer: "Very." }],
    [reader, "size", { revise: { remark: "deed-1", text: "How large is it?" } }],
    [reader, "leaf", { start: { doc: main, revision: 1, start: 27, stop: 28, text: "Which one?" } }],
    [socket, "leaf", { settle: true }],
    [reader, "sheet", { start: { doc: main, revision: 1, start: 20, stop: 25, text: "Of paper?" } }],
    [reader, "sheet", { withdraw: "deed-6" }],
    [reader, "draft", { start: { doc: "intro", revision: 1, start: 0, stop: 3, text: "Why this?" } }],
  ]) {
    who.send("comment", `deed-${++deeds}`, comment, deed);
    const { settled } = await take(who, "settled");
    if (settled.refusal) throw new Error(settled.refusal);
  }
  reader.send("openDoc", main);
  let { revision } = (await take(reader, "snapshot")).snapshot;
  const whole = { author: "cyd", name: "whole" };
  for (const [who, message, field] of [
    [reader, "submit", { op: [{ retain: 9 }, { insert: "Länge" }, { delete: 5 }], suggest: "length" }],
    [reader, "submit", { op: [{ retain: 16 }, { insert: "Zwei" }, { delete: 3 }, { retain: 1 }, { insert: "Blätter" }, { delete: 5 }], suggest: "whole" }],
    [reader, "submit", { op: [{ insert: "% " }, { retain: 30 }, { insert: "🌞" }], suggest: "apart", areApart: true }],
    [socket, "accept", [{ author: "cyd", name: "apart-0" }]],
    [socket, "reject", [whole]],
    [socket, "reopen", null],
    [reader, "submit", { op: [{ retain: 18 }, { delete: 2 }], suggest: "more" }],
  ]) {
    who.send(message, main, ...(message === "submit" ? [revision, field] : [field ?? revision]));
    const { accepted, remote } = await take(reader, "accepted", "remote");
    ({ revision } = accepted ?? remote);
  }
  socket.send("learnWord", "Blatt", true);
  await take(socket, "learnedWords");
  await reader.close();

  const zip = (await cyd.request("GET", `/api/projects/${paper}/zip`)).body;
  const copy = codec.readProject((await cyd.request("POST", "/api/projects/zip?name=My%20copy", zip)).body).id;
  await cyd.share(copy, ada, "owner");
  await cyd.request("DELETE", `/api/projects/${copy}/members/cyd`);
  const makeLink = (role) => ada.request("POST", `/api/projects/${copy}/links/${role}`);
  const { secret } = codec.readLink((await makeLink("viewer")).body);
  for (const role of ["editor", "commenter"]) await makeLink(role);
  await ben.request("POST", "/api/join", codec.textBody(secret));
  await ada.request("DELETE", `/api/projects/${copy}/links/editor`);
  await ben.request("DELETE", `/api/projects/${await ben.createProject("Gone")}`);
  await cyd.request("POST", "/api/logout");

  const makeGitPassword = async (name) =>
    codec.readMadeGitPassword((await ada.request("POST", "/api/git-passwords", codec.textBody(name))).body);
  const { password: laptop } = await makeGitPassword("laptop");
  await askAsGit(server, paper, "ada", laptop);
  await ada.request("DELETE", `/api/git-passwords/${(await makeGitPassword("office")).id}`);
  await ada.request("POST", "/api/logout/others");
  for (const [current, next] of [[ben.password, "another password"], ["another password", ben.password]]) {
    await ben.request("PUT", "/api/password", codec.passwordChange(current, next));
  }

  const editors = [await Editor.open(ada, paper, main), await Editor.open(ben, paper, main)];
  for (let i = 0; i < 620; i++) {
    const editor = editors[i % 2];
    const position = (i * 37) % editor.length;
    editor.edit(i % 5 === 4 && position + 3 < editor.length
      ? [{ retain: position }, { delete: 3 }]
      : [{ retain: position }, { insert: ["ä", " word", "\n", "∑ "][i % 4] }]);
    if (i === 600) editor.socket.send("restore", main, 300);
    await editor.until(() => editor.isSynced);
  }
  await server.kill();
  return laptop;
}

async function write(name) {
  const server = await new Server(temporaryFolder()).start();
  const password = await fill(server);
  const target = path.join(kept, name);
  mkdirSync(target, { recursive: true });
  cpSync(server.dataFolder, path.join(target, "data"), { recursive: true });
  rmSync(path.join(target, "data", "lock"));
  // Git leaves out empty folders. Without them here, too, this finds the same as everywhere else.
  for (const folder of readdirSync(target, { recursive: true }).reverse().map((name) => path.join(target, name))) {
    if (statSync(folder).isDirectory() && readdirSync(folder).length === 0) rmdirSync(folder);
  }
  await server.start();
  const said = {};
  for (const person of people) said[person] = await describe(await logIn(server, person));
  said.git = { password, list: await gitPasswords(await logIn(server, "ada")) };
  await server.kill();
  writeFileSync(path.join(target, "said.json"), `${JSON.stringify(said, null, 1)}\n`);
}

if (process.argv[2] === "--write") await write(process.argv[3]);

for (const name of readdirSync(kept)) {
  const server = new Server(temporaryFolder());
  cpSync(path.join(kept, name, "data"), server.dataFolder, { recursive: true });
  await server.start();
  const { git, ...said } = JSON.parse(readFileSync(path.join(kept, name, "said.json"), "utf8"));
  for (const [person, projects] of Object.entries(said)) {
    const found = await describe(await logIn(server, person));
    checkEqual(`${person} finds everything that the server ${name} kept`, asSaid(found, projects), projects);
  }

  const paper = said.ada.find((project) => project.name === "Our paper");
  if (git) {
    checkEqual("and the password for Git still opens their projects", [await gitPasswords(await logIn(server, "ada")),
      (await askAsGit(server, paper.id, "ada", git.password)).status], [git.list, 200]);
  }
  const [main, intro] = ["main.tex", "intro.tex"].map((name) => paper.files.find((file) => file.name === name));
  const editor = await Editor.open(await logIn(server, "ben"), paper.id, main.id);
  editor.insert(0, "Later: ");
  await editor.until(() => editor.isSynced);
  await server.kill();
  await server.start();
  const ada = await logIn(server, "ada");
  const { text, socket } = await Editor.open(ada, paper.id, main.id);
  checkEqual("they can go on writing", text, `Later: ${main.text}`);
  socket.send("compile", intro.id);
  const { pdf } = (await take(socket, "compiled")).compiled;
  check("and compiling", (await ada.request("GET", pdf)).body.includes("of the introduction"));

  // In 1a18238, ada has two more projects, from when names and paths could be as long as anyone liked.
  for (const { id, name, root, files } of said.ada.filter(({ name }) => name.startsWith("Long "))) {
    const { name: longest } = files.reduce((one, other) => (one.name.length < other.name.length ? other : one));
    const socket = await ada.join(id);
    socket.send("compile", root);
    const { pdf } = (await take(socket, "compiled")).compiled;
    check(`“${name}” still compiles`, pdf !== null && (await ada.request("GET", pdf)).body.includes("older than the limits"));
    const zip = await ada.request("GET", `/api/projects/${id}/zip`);
    check("and can be downloaded", zip.status === 200 && zip.body.includes(longest));
    const copy = await ada.request("POST", `/api/projects/${id}/copy`, codec.textBody("Copy"));
    check("but not copied", copy.status === 422 && /^The (name|path of) “.*” would be too long: \d+ bytes, and \d+ are the most\.$/.test(copy.body.toString().trim()),
      copy.body.toString());
    await socket.close();
  }
  await server.kill();
}
finish();
