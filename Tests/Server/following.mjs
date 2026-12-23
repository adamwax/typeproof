// What pages hear that follow a document: the server compiles it by itself whenever something has changed that it reads.
import { execFileSync } from "node:child_process";
import { availableParallelism } from "node:os";
import { check, checkEqual, finish, sleep } from "./lib.mjs";
import { codec, Editor, Person, Server, temporaryFolder } from "./client.mjs";

// Each pass gets a process of its own here, so the checks can see whether one is running.
const options = ["--no-downloads", "--engine-memory", "0"];
const server = await new Server(temporaryFolder(), ":", options).start();
const ada = await Person.register(server, "ada");
const ben = await Person.register(server, "ben");

const pause = 1000;
const calm = 3000;

/** Makes a project with some files that ben can read, and returns its id and those of the files. */
async function start(files) {
  const project = await ada.createProject("Paper");
  await ada.share(project, ben, "viewer");
  const docs = [];
  for (const [name, text] of Object.entries(files)) docs.push(await ada.upload(project, name, text));
  return [project, ...docs];
}

const kind = (message) => Object.keys(message)[0];

/** Everything that a page hears up to the next message of a kind, and how long that took. */
async function until(socket, wanted, timeout = 10000) {
  const began = Date.now();
  const heard = [];
  for (;;) {
    const message = await socket.until(() => socket.messages.shift(), wanted, timeout);
    heard.push(message);
    if (kind(message) === wanted) return { kinds: heard.map(kind), took: Date.now() - began, ...message };
  }
}

/** What a page hears about compiles in some time. */
async function during(socket, time) {
  await sleep(time);
  return socket.messages.splice(0).map(kind);
}

async function rewrite(editor, text) {
  editor.edit([{ delete: editor.length }, { insert: text }]);
  await editor.until(() => editor.isSynced);
}

const isRunning = (project) => {
  const programs = execFileSync("ps", ["-A", "-o", "args="], { encoding: "utf8" });
  return programs.includes("test-leantex") && programs.includes(project);
};

/** Whether something is so within a second. The server says that it compiles shortly before the engine runs. */
async function comesTrue(holds) {
  for (let i = 0; i < 20 && !holds(); i++) await sleep(50);
  return holds();
}

const reads = "put main.sought; main.tex; chapter.tex; later.tex\n";

{
  const [project, root, chapter, notes] = await start({
    "main.tex": `${reads}pdf made\nsay first\n`, "chapter.tex": "one\n", "notes.tex": "two\n",
  });
  const [editor, part, other] = [
    await Editor.open(ada, project, root), await Editor.open(ada, project, chapter), await Editor.open(ada, project, notes),
  ];
  const [reader, passer] = [await ben.join(project), await ben.join(project)];
  reader.send("follow", root);
  const first = await until(reader, "compiled");
  checkEqual("whoever starts to follow a document gets its PDF", first.kinds, ["heard", "pages", "compiled"]);
  checkEqual("nothing is compiled as long as nothing has changed", await during(reader, 2 * pause), []);

  await rewrite(other, "three\n");
  checkEqual("nor if something has that the document does not read", await during(reader, 2 * pause), []);
  await rewrite(part, "four\n");
  const second = await until(reader, "compiled");
  checkEqual("a change in one of its files is compiled", second.kinds, ["compiling", "pages", "compiled"]);
  check(`after a pause (${second.took} ms)`, second.took >= pause - 50 && second.took < 2 * pause);
  await ada.upload(project, "later.tex", "five\n");
  const third = await until(reader, "compiled");
  checkEqual("and so is a file that it has missed", third.kinds, ["treeChanged", "compiling", "pages", "compiled"]);

  for (let i = 0; i < 8; i++) {
    editor.insert(editor.length, `say ${i}\n`);
    await sleep(pause / 4);
  }
  checkEqual("nothing is compiled while someone writes", reader.messages.splice(0).map(kind), []);
  const rested = await until(reader, "compiled");
  checkEqual("but once they pause, with all that they wrote", [rested.kinds, rested.compiled.log.includes("say 7: 7")],
    [["compiling", "pages", "compiled"], true]);

  reader.messages.length = 0;
  await rewrite(editor, `${reads}pdf made\n! Missing $ inserted.\n`);
  const broken = await until(reader, "compiled");
  checkEqual("pages with new errors are not shown to people who did not ask", broken.kinds, ["compiling", "compiled"]);
  check(`they hear of those once the text has rested (${broken.took} ms)`, broken.took >= calm - 50 && broken.took < calm + pause);
  editor.insert(editor.length, "say more\n");
  const known = await until(reader, "compiled");
  checkEqual("after that, the pages follow the text again", known.kinds, ["compiling", "pages", "compiled"]);
  check(`without waiting for errors that they know (${known.took} ms)`, known.took < 2 * pause);

  await rewrite(editor, `${reads}pdf made\n! Missing $ inserted.\n! Undefined control sequence.\n`);
  await until(reader, "compiling");
  await sleep(pause / 2);
  await rewrite(editor, `${reads}pdf made\n`);
  const mended = await until(reader, "compiled");
  checkEqual("nobody hears of errors that are gone by then", [mended.kinds, mended.compiled.log.includes("!")],
    [["compiling", "pages", "compiled"], false]);

  editor.socket.messages.length = 0;
  editor.socket.send("follow", root);
  const current = await until(editor.socket, "compiled");
  checkEqual("a PDF that is up to date does for whoever comes later", [current.kinds, current.compiled.pdf],
    [["heard", "compiled"], mended.compiled.pdf]);
  editor.insert(editor.length, "say once\n");
  const both = [await until(reader, "compiled"), await until(editor.socket, "compiled")];
  checkEqual("one compile serves everyone", new Set(both.map(({ compiled }) => compiled.pdf)).size, 1);

  editor.socket.send("compile", root);
  const asked = await until(editor.socket, "compiled");
  checkEqual("people can still ask", asked.kinds, ["heard", "pages", "compiled"]);
  check("which compiles even if nothing has changed", asked.compiled.pdf !== both[0].compiled.pdf);
  checkEqual("and the others see that PDF, too", (await until(reader, "compiled")).compiled.pdf, asked.compiled.pdf);

  reader.send("follow", null);
  editor.socket.send("follow", null);
  await editor.socket.settle(root);
  await reader.settle(root);
  await rewrite(editor, `${reads}pdf made\nsay last\n`);
  checkEqual("nothing is compiled when nobody follows any more",
    [await during(reader, 2 * pause), editor.socket.messages.map(kind)], [[], []]);
  checkEqual("and whoever never did hears nothing of it all", passer.messages.map(kind), ["treeChanged"]);
  for (const socket of [reader, passer, editor.socket, part.socket, other.socket]) await socket.close();
}

{
  const torn = "put main.sought; main.tex\ntorn full\n";
  const [project, root, other] = await start({ "main.tex": torn, "other.tex": torn });
  const editor = await Editor.open(ada, project, root);
  const [reader, late, alone] = [await ben.join(project), await ben.join(project), await ben.join(project)];
  const why = { succeeded: false, log: "! The server's disk is full, so there is no new PDF.", pdf: null };
  reader.send("follow", root);
  const last = (await until(reader, "compiled")).compiled.pdf;
  const full = await ada.upload(project, "full", "As if the disk were.");
  editor.insert(editor.length, "say more\n");
  const told = await until(reader, "compiled");
  checkEqual("whoever follows a document hears that the disk has no room for its PDF, and keeps the last one",
    [told.kinds, told.compiled], [["treeChanged", "compiling", "compiled"], why]);
  late.send("follow", root);
  checkEqual("whoever comes later gets that, too", (await until(late, "pages")).pages.pdf, last);
  checkEqual("and hears why there is no other", (await until(late, "compiled")).compiled, why);
  checkEqual("nothing has become of the last one", (await ben.request("GET", last)).status, 200);
  alone.send("follow", other);
  const first = await until(alone, "compiled");
  checkEqual("where there was none before, there is only that", [first.kinds.includes("pages"), first.compiled], [false, why]);
  editor.socket.send("changeTree", { delete: { id: full } });
  let next;
  do next = (await until(reader, "compiled", 15000)).compiled; while (!next.pdf);
  checkEqual("once there is room, the PDF comes by itself",
    [next.succeeded, (await ben.request("GET", next.pdf)).body.toString()], [true, "%PDF-1.7 whole\n%%EOF\n"]);
  for (const socket of [reader, late, alone, editor.socket]) await socket.close();
}

{
  const asks = "put main.sought; main.tex; //*.otf\nfont Copperplate\npdf made\n";
  const [project, root, plain] = await start({ "main.tex": asks, "plain.tex": "put plain.sought; plain.tex\npdf made\n" });
  const [editor, late] = [await Editor.open(ada, project, root), await Editor.open(ada, project, plain)];
  const [reader, other] = [await ben.join(project), await ben.join(project)];
  const font = async () => (await until(reader, "compiled")).compiled.log.match(/font Copperplate: (\w+)/)[1];
  reader.send("follow", root);
  checkEqual("a document can ask for a font that is not here", await font(), "missing");
  other.send("follow", plain);
  await until(other, "compiled");
  editor.socket.send("changeTree", { create: { id: "fonts", parent: null, name: "fonts", kind: "folder" } });
  await until(other, "treeChanged");

  const upload = await ada.request("POST", `/api/projects/${project}/files?name=New.OTF&parent=fonts`, "Copperplate");
  let doc = codec.readText(upload.body);
  const replace = async (content) => { doc = (await ada.replace(project, doc, content)).doc; };
  const steps = [
    ["once somebody uploads it, the document is compiled, whatever the file is called", () => {}, "there"],
    ["it stays there while people type", () => editor.insert(editor.length, "say more\n"), "there"],
    ["the document is compiled if another font takes its place", () => replace("Garamond"), "missing"],
    ["and if it comes back", () => replace("Copperplate"), "there"],
    ["and if somebody deletes it", () => editor.socket.send("changeTree", { delete: { id: doc } }), "missing"],
  ];
  for (const [name, act, expected] of steps) {
    await act();
    checkEqual(name, await font(), expected);
  }

  await ada.upload(project, "Early.otf", "Copperplate");
  checkEqual("another file with that font will do", await font(), "there");
  checkEqual("a document that asks for no font by its name is not compiled for any of that",
    (await during(other, 2 * pause)).filter((kind) => kind !== "treeChanged"), []);
  await rewrite(late, asks.replace("main.sought; main.tex", "plain.sought; plain.tex"));
  check("until it asks for one, which can be there before that",
    (await until(other, "compiled")).compiled.log.includes("font Copperplate: there"));
  for (const socket of [reader, other, editor.socket, late.socket]) await socket.close();
}

{
  const [project, slow, short] = await start({ "slow.tex": "say quick\n", "short.tex": "say short\n" });
  const editor = await Editor.open(ada, project, slow);
  const reader = await ben.join(project);
  reader.send("follow", slow);
  await until(reader, "compiled");
  await rewrite(editor, "loop\n");
  await until(reader, "compiling");
  await sleep(100);
  editor.socket.messages.length = 0;
  editor.socket.send("compile", short);
  const asked = await until(editor.socket, "compiled");
  check(`what someone asks for does not wait for what nobody did (${asked.took} ms)`,
    asked.compiled.log === "say short: short\n" && asked.took < pause);
  await until(reader, "compiling");
  check("which starts again after it", await comesTrue(() => isRunning(project)));
  await reader.close();
  await sleep(300);
  check("and ends when nobody follows any more", !isRunning(project));
  await editor.socket.close();
}

{
  const slowly = (words) => `rest ${2 * pause}\npdf made\nsay ${words}\n`;
  const [slow, slowRoot] = await start({ "main.tex": slowly("first") });
  const [writer, follower] = [await Editor.open(ada, slow, slowRoot), await ben.join(slow)];
  follower.send("follow", slowRoot);
  await until(follower, "compiled");
  await rewrite(writer, slowly("second"));
  const alone = await until(follower, "compiling");
  check(`a short pause is enough even if a pass takes long (${alone.took} ms)`, alone.took < 2 * pause);
  await until(follower, "compiled");

  const papers = [];
  for (let i = 0; i < Math.max(1, Math.floor(availableParallelism() / 2)); i++) {
    const [project, root] = await start({ "main.tex": "say quick\n" });
    const [editor, reader] = [await Editor.open(ada, project, root), await ben.join(project)];
    reader.send("follow", root);
    await until(reader, "compiled");
    await rewrite(editor, "loop\n");
    papers.push({ project, editor, reader });
  }
  for (const { reader } of papers) await until(reader, "compiling");
  await sleep(100);
  const [project, root] = await start({ "main.tex": "say short\n" });
  const socket = await ada.join(project);
  socket.send("compile", root);
  const asked = await until(socket, "compiled");
  check(`nor does it when the server is busy with other projects (${asked.took} ms)`,
    asked.compiled.log === "say short: short\n" && asked.took < pause);
  for (const { editor, reader } of papers) for (const socket of [editor.socket, reader]) await socket.close();
  await socket.close();
  await sleep(300);
  check("all of them end when nobody follows any more", papers.every(({ project }) => !isRunning(project)));

  await rewrite(writer, slowly("third"));
  const crowded = await until(follower, "compiling");
  check(`after that, the pause is as long as a pass takes (${crowded.took} ms)`, crowded.took >= 2 * pause - 50);
  for (const socket of [writer.socket, follower]) await socket.close();
}

{
  const [project, root] = await start({ "main.tex": "say quick\n" });
  const [editor, reader] = [await Editor.open(ada, project, root), await ben.join(project)];
  reader.send("follow", root);
  await until(reader, "compiled");
  await rewrite(editor, "loop\n");
  await until(reader, "compiling");
  await rewrite(editor, "say better\n");
  const better = await until(reader, "compiled", 30000);
  check(`something half-typed does not keep the server from what comes after it (${better.took} ms)`,
    better.compiled.log === "say better: better\n" && better.took < 20000);
  for (const socket of [editor.socket, reader]) await socket.close();
}

await server.kill();
finish();
