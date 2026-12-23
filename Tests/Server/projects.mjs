// The list of projects: who changed each of them last, and when, their names, and copies of them.
import { readFileSync, rmSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish, root } from "./lib.mjs";
import { codec, Editor, Person, Server, temporaryFolder } from "./client.mjs";

const server = await new Server(temporaryFolder()).start();
const [ada, ben, cyd] = await Promise.all(["ada", "ben", "cyd"].map((name) => Person.register(server, name)));
const projectsOf = async (person) => codec.readAccount((await person.request("GET", "/api/account")).body).projects;
const listed = async (person, id) => (await projectsOf(person)).find((project) => project.id === id);
const rename = (person, id, name) => person.request("PUT", `/api/projects/${id}/name`, codec.textBody(name));
const copy = (person, id, name) => person.request("POST", `/api/projects/${id}/copy`, codec.textBody(name));

/** Does something, and tells who changed the project last according to its list, if that was meanwhile. */
async function changedBy(project, action) {
  const start = Date.now();
  await action();
  const { user, time } = (await listed(ada, project)).changed;
  return time >= start && time <= Date.now() ? user : `${user}, but ${start - time} ms before`;
}

const paper = await ada.createProject("Our paper");
const notes = await ada.createProject("Notes");
await ada.share(paper, ben, "editor");
await ada.share(paper, cyd, "viewer");
const main = await ada.upload(paper, "main.tex", "\\section{Größe}\n");

const socket = await ben.join(paper);
const heard = (isIt) => socket.until(() => socket.messages.find(isIt));
/** Has ben change the tree, and waits until it is done. */
async function changeTree(change) {
  socket.messages.length = 0;
  socket.send("changeTree", change);
  await heard(({ treeChanged }) => treeChanged?.author === "ben");
}
const editor = await Editor.open(ben, paper, main);
const write = async (text) => {
  editor.insert(0, text);
  await editor.until(() => editor.isSynced);
};
checkEqual("whoever adds a file has changed the project", await changedBy(paper, () => ada.upload(paper, "refs.bib", "")), "ada");
checkEqual("so has whoever writes", await changedBy(paper, () => write("Text ")), "ben");
await ada.upload(paper, "old.tex", "old");
checkEqual("and whoever makes a folder",
  await changedBy(paper, () => changeTree({ create: { id: "chapters", parent: null, name: "chapters", kind: "folder" } })), "ben");
const before = (await listed(ada, paper)).changed;
socket.send("compile", main);
await heard((message) => message.compiled);
await rename(ada, notes, "My notes");
checkEqual("reading, compiling and a new name for it change nothing in a project", (await listed(ada, paper)).changed, before);

const names = async (person) => (await projectsOf(person)).map((project) => project.name);
checkEqual("the project that was changed last comes first", await names(ada), ["Our paper", "My notes"]);
await ada.upload(notes, "later.tex", "later");
checkEqual("whoever it is that looks", [await names(ada), await names(cyd)], [["My notes", "Our paper"], ["Our paper"]]);

for (const [name, action, fallback] of [
  ["an edit", () => write("Last ")],
  ["another change", () => changeTree({ rename: { id: "chapters", name: "parts" } }), "an edit"],
]) {
  await changedBy(paper, action);
  const said = await projectsOf(ada);
  await server.kill();
  await server.start();
  await socket.whenClosed();
  checkEqual(`${name} is still the last one after a restart`, await projectsOf(ada), said);
  if (fallback) {
    await server.kill();
    rmSync(path.join(server.dataFolder, "projects", paper, "changed"));
    await server.start();
    const { user, time } = (await listed(ada, paper)).changed;
    check("without a note of it, the last edit counts", user === "ben" && time < said[0].changed.time);
  }
  Object.assign(socket, await ben.join(paper));
  await editor.resume();
}

const other = await cyd.join(paper);
checkEqual("a project gets a new name", (await rename(ada, paper, "  Unser Aufsatz 🌿 ")).status, 204);
checkEqual("which everyone hears who has it open", await other.next("renamed"), { renamed: { name: "Unser Aufsatz 🌿" } });
checkEqual("and finds in the list", (await listed(cyd, paper)).name, "Unser Aufsatz 🌿");
for (const name of ["", "   ", "a\nb", "a".repeat(101)]) {
  const answers = [await rename(ada, paper, name), await copy(ada, paper, name)];
  checkEqual(`${JSON.stringify(name).slice(0, 12)} is no name, for a copy neither`, answers.map(({ status }) => status), [422, 422]);
}
checkEqual("a name can have 100 characters", (await rename(ada, paper, "𝒳".repeat(100))).status, 204);

/** Everything in a project, by path: where a file is a text, its text, and otherwise its bytes. */
async function contents(person, project) {
  const opened = await person.join(project);
  await opened.settle(main);
  const pathOf = (id) => {
    const { parent, name } = opened.tree.find((node) => node.id === id);
    return parent === null ? name : `${pathOf(parent)}/${name}`;
  };
  const files = [];
  for (const { id, kind } of opened.tree) {
    const file = kind === "file" && (await person.request("GET", `/api/projects/${project}/files/${id}`)).body.toString("base64");
    files.push([pathOf(id), file]);
  }
  await opened.close();
  return files.sort(([one], [two]) => (one < two ? -1 : 1));
}
await ada.upload(paper, "chart.png", readFileSync(path.join(root, "Tests", "Latex", "images", "chart.png")));
const own = await ben.join(paper);
for (const change of [
  { create: { id: "inner", parent: "chapters", name: "a", kind: "folder" } },
  { create: { id: "empty", parent: "inner", name: "empty", kind: "folder" } },
  { move: { id: main, parent: "inner" } },
]) {
  own.send("changeTree", change);
  await own.next("treeChanged");
}
own.send("setRoot", main);
await own.next("root");
const typing = await Editor.open(ben, paper, main);
typing.insert(0, "Just now ");
await typing.until(() => typing.isSynced);

const answer = await copy(cyd, paper, "Copy");
checkEqual("even a viewer can make a copy", answer.status, 201);
const made = codec.readProject(answer.body);
checkEqual("which is their own", [made.name, made.role, made.changed.user], ["Copy", "owner", "cyd"]);
checkEqual("and the first in their list", (await projectsOf(cyd))[0], made);
const files = await contents(cyd, made.id);
checkEqual("it has all files and folders, as they are now", files, await contents(cyd, paper));
check("also what was just written", Buffer.from(files.find(([name]) => name === "parts/a/main.tex")[1], "base64").toString().startsWith("Just now Last Text "));
const mine = await cyd.join(made.id);
checkEqual("the main file is the same", (await mine.next("root")).root, main);
mine.send("readHistory", main);
const { versions } = (await mine.next("history")).history;
checkEqual("its history starts with the copy", versions.map((version) => [version.revision, version.authors]), [[1, ["cyd"]]]);
checkEqual("nobody else is in it", [(await ada.request("GET", `/api/projects/${made.id}/zip`)).status,
  codec.readMembers((await cyd.request("GET", `/api/projects/${made.id}/members`)).body)], [404, [{ user: "cyd", role: "owner" }]]);
const draft = await Editor.open(cyd, made.id, main);
draft.insert(0, "Mine. ");
await draft.until(() => draft.isSynced);
typing.insert(0, "Ours. ");
await typing.until(() => typing.isSynced);
checkEqual("from then on, each goes its own way", [draft.text.slice(0, 14), typing.text.slice(0, 14)], ["Mine. Just now", "Ours. Just now"]);
await ada.request("DELETE", `/api/projects/${paper}`);
await server.kill();
await server.start();
checkEqual("it stays when the first one is deleted", (await contents(cyd, made.id)).length, files.length);
await server.kill();
finish();
