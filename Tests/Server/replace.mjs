// Uploads something in the place of a file: a text stays the same document, so that nothing of it is lost, and anything else takes the
// place of the old file in one step. Whatever breaks off on the way changes nothing.
import { randomBytes } from "node:crypto";
import { cpSync, readdirSync, readFileSync, truncateSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish, Raw, sleep } from "./lib.mjs";
import { Editor, limitFileSize, Person, scalars, Server, temporaryFolder } from "./client.mjs";

const server = await new Server(temporaryFolder()).start();
const [ada, ben] = [await Person.register(server, "ada"), await Person.register(server, "ben")];

const paper = `\\documentclass{article}
\\begin{document}
The first claim holds.

It has a proof.

The last claim is open.
\\end{document}
`;

async function projectWith(files) {
  const project = await ada.createProject("Paper");
  await ada.share(project, ben, "editor");
  const docs = {};
  for (const [name, content] of Object.entries(files)) docs[name] = await ada.upload(project, name, content);
  return { project, docs };
}

const contentOf = async (project, doc) => (await ada.request("GET", `/api/projects/${project}/files/${doc}`)).body;
const textOf = async (project, doc) => (await contentOf(project, doc)).toString();
const folderOf = (project, ...names) => path.join(server.dataFolder, "projects", project, ...names);

/** The names of the files in a project with their ids, as someone finds them who opens it now. */
async function filesOf(project) {
  const socket = await ada.join(project);
  await socket.close();
  return Object.fromEntries(socket.tree.map(({ name, id }) => [name, id]).sort());
}

/** The authors and texts of all versions, the oldest first. */
async function versionsOf(project, doc) {
  const socket = await ada.join(project);
  const ask = async (kind, ...fields) => {
    socket.send(...fields);
    return (await socket.until(() => socket.messages.splice(0).find((message) => message[kind])))[kind];
  };
  const found = [];
  for (const { revision, authors } of (await ask("history", "readHistory", doc)).versions) {
    found.push([authors.join(), (await ask("revisionText", "readRevision", doc, revision)).text]);
  }
  await socket.close();
  return found;
}

/** An upload that stops after half of its content, until the test goes on with it. */
class Slow {
  static async begin(person, project, doc, content) {
    const slow = Object.assign(new Slow(), { raw: await Raw.open(person.server.port), content: Buffer.from(content) });
    slow.half = Math.floor(slow.content.length / 2);
    slow.raw.write([`PUT /api/projects/${project}/files/${doc} HTTP/1.1`, `Host: 127.0.0.1:${person.server.port}`,
      `Cookie: ${person.cookie}`, `Content-Length: ${slow.content.length}`, "", ""].join("\r\n"));
    slow.raw.write(slow.content.subarray(0, slow.half));
    // The server has to have seen how it begins.
    await sleep(200);
    return slow;
  }

  finish() {
    this.raw.write(this.content.subarray(this.half));
    return this.raw.response();
  }
}

{
  const { project, docs } = await projectWith({ "main.tex": paper });
  const doc = docs["main.tex"];
  const editor = await Editor.open(ben, project, doc);
  const heard = [];
  const receive = editor.socket.intercept;
  editor.socket.intercept = (message) => {
    heard.push(message);
    return receive(message);
  };
  const words = "It has a proof.";
  const start = scalars(paper.slice(0, paper.indexOf(words))).length;
  editor.socket.send("comment", "deed", "comment", { start: { doc, revision: 1, start, stop: start + words.length, text: "Where?" } });
  await editor.socket.until(() => heard.find((message) => message.settled));
  heard.length = 0;

  const mailed = paper.replace("first claim", "first theorem").replace("\\end{document}", "Thanks to Ben.\n\\end{document}");
  checkEqual("a text that replaces a text is the same document", await ada.replace(project, doc, mailed), { doc, notice: null });
  await editor.until(() => editor.text === mailed);
  check("whoever has it open gets the new text", editor.isSynced && editor.problems.length === 0);
  const { remote } = heard.find((message) => message.remote);
  checkEqual("as an edit by whoever uploaded it, of nothing but what is different",
    [remote.author, remote.op.filter(({ retain }) => !retain)], ["ada", [{ delete: 5 }, { insert: "theorem" }, { insert: "Thanks to Ben.\n" }]]);
  check("no file has gone or come", !heard.some((message) => message.treeChanged));
  checkEqual("both texts are in the list of versions", await versionsOf(project, doc), [["ada", paper], ["ada", mailed]]);
  const marks = (await (async () => {
    const socket = await ben.join(project);
    socket.send("openDoc", doc);
    const { marks } = await socket.until(() => socket.messages.find((message) => message.marks?.marks.length));
    await socket.close();
    return marks;
  })()).marks;
  checkEqual("a comment stays at its words", marks.map(({ start, stop, isGone }) => [scalars(mailed).slice(start, stop).join(""), isGone]),
    [[words, false]]);

  // The same text once more, as someone may do who isn't sure whether it worked.
  await ada.replace(project, doc, mailed.replaceAll("\n", "\r\n"));
  checkEqual("the same text again is no new version", (await versionsOf(project, doc)).length, 2);

  const upload = await Slow.begin(ada, project, doc, mailed.replace("Thanks to Ben.", "Thanks to Ben and Cyd."));
  editor.insert(scalars(mailed.slice(0, mailed.indexOf("The last claim"))).length, "Ben types this. ");
  editor.insert(scalars(editor.text.slice(0, editor.text.indexOf(" to Ben."))).length, " a lot");
  await editor.until(() => editor.isSynced);
  checkEqual("a text is as it was until all of the new one is there", await textOf(project, doc), editor.text);
  checkEqual("then it is replaced", (await upload.finish()).status, 200);
  const both = mailed.replace("The last claim", "Ben types this. The last claim").replace("Thanks to Ben.", "Thanks a lot to Ben and Cyd.");
  await editor.until(() => editor.text === both);
  checkEqual("what someone types meanwhile stays, also in a line that is changed", await textOf(project, doc), both);
  checkEqual("and everyone hears of it as an edit", [editor.problems, editor.isSynced], [[], true]);
  await editor.socket.close();
}
{
  // Whoever downloads a text gets it with all that people suggest, but without the words that they have struck out.
  const { project, docs: { "main.tex": doc } } = await projectWith({ "main.tex": paper });
  const socket = await ben.join(project);
  const reviewOf = async () => {
    socket.send("openDoc", doc);
    const { review } = (await socket.next("snapshot")).snapshot;
    return review.map(({ struck, by, added }) => [struck ?? "", by?.author, added?.author]);
  };
  const [old, other] = ["It has a proof.", "The proof is long."];
  await reviewOf();
  socket.send("submit", doc, 1, { op: [{ retain: paper.indexOf(old) }, { delete: old.length }, { insert: other }], suggest: "1" });
  await socket.next("accepted");
  const mailed = (await textOf(project, doc)).replace("first claim", "first theorem").replace(other, `${other} Ada has it.`);
  await ada.replace(project, doc, mailed);
  await socket.next("remote");
  checkEqual("a text with suggestions can be replaced", await textOf(project, doc), mailed);
  checkEqual("and what someone suggests stays a suggestion", await reviewOf(),
    [["", undefined, undefined], [old, "ben", undefined], ["", undefined, "ben"]]);
  socket.send("reject", doc, [{ author: "ben", name: "1" }]);
  await socket.next("remote");
  checkEqual("without it, the words from before are back beside those that are new", await textOf(project, doc), mailed.replace(other, old));
  await socket.close();
}
{
  const [old, plot] = [randomBytes(3000), randomBytes(5000)];
  const { project, docs } = await projectWith({ "main.tex": paper, "plot.png": old });
  const doc = docs["plot.png"];
  const socket = await ben.join(project);
  const { doc: other, notice } = await ada.replace(project, doc, plot);
  checkEqual("a picture gives way to a new file", [other === doc, notice], [false, null]);
  checkEqual("in one step", (await socket.next("treeChanged")).treeChanged, { author: "ada", change: { replace: { id: doc, other } } });
  checkEqual("which has its name", await filesOf(project), { ...docs, "plot.png": other });
  check("and the new content", (await contentOf(project, other)).equals(plot));
  check("the old one stays for Git", readFileSync(folderOf(project, "uploads", Buffer.from(doc).toString("hex"))).equals(old));

  const again = [randomBytes(100), randomBytes(200)];
  const upload = await Slow.begin(ada, project, other, again[1]);
  await ben.replace(project, other, again[0]);
  const { status } = await upload.finish();
  const last = (await filesOf(project))["plot.png"];
  check("of two at once, the one that arrives last stays", status === 200 && (await contentOf(project, last)).equals(again[1]));

  for (const [what, id, content] of [["a picture", last, randomBytes(300)], ["the same text", docs["main.tex"], paper]]) {
    const late = await Slow.begin(ada, project, id, content);
    socket.messages.length = 0;
    socket.send("changeTree", { delete: { id } });
    await socket.next("treeChanged");
    const refused = await late.finish();
    checkEqual(`${what} does not replace a file that someone deletes meanwhile`,
      [refused.status, refused.body.toString().trim()],
      [409, "Someone has deleted this file meanwhile. Upload it again if the project still needs it."]);
  }
  checkEqual("so neither comes back", await filesOf(project), {});
  checkEqual("nor is anything put in the place of a file that never was",
    (await ada.request("PUT", `/api/projects/${project}/files/nothing`, "text")).status, 404);
  await socket.close();
}
{
  const [picture, plain] = [Buffer.from([0x89, 0x50, 0x4e, 0x47, 0, 1, 2, 3]), "one,two\n"];
  const { project, docs } = await projectWith({ "main.tex": paper, "paper.tex": paper, "data": plain });
  const socket = await ben.join(project);
  socket.send("setRoot", docs["paper.tex"]);
  await socket.next("root");
  const data = (await ada.replace(project, docs.data, picture)).doc;
  check("what is no text takes the place of one", data !== docs.data && (await contentOf(project, data)).equals(picture));
  const text = (await ada.replace(project, data, plain)).doc;
  checkEqual("and the other way round", [await textOf(project, text), await versionsOf(project, text)], [plain, [["ada", plain]]]);
  socket.messages.length = 0;
  const root = (await ada.replace(project, docs["paper.tex"], picture)).doc;
  await socket.next("treeChanged");
  checkEqual("what takes the place of the main file is the main file", (await socket.next("root")).root, root);
  await socket.close();
  const later = await ben.join(project);
  checkEqual("also for whoever comes later", (await later.next("root")).root, root);
  await later.close();
}

const german = paper.replace("The first claim holds.", "Für „große“ Räume gilt – so Müller – der Satz, für 5 € 😀.");
const inWindows = { "ü": 0xfc, "ß": 0xdf, "ä": 0xe4, "„": 0x84, "“": 0x93, "–": 0x96, "€": 0x80 };
const windows = (text) => Buffer.from(scalars(text).map((c) => inWindows[c] ?? c.charCodeAt(0)));
const bigEndian = (text) => Buffer.from(`\ufeff${text}`, "utf16le").swap16();
const read = (encoding) => `“main.tex” was not in UTF-8. It was read as ${encoding}, so please check the accents.`;
for (const [name, content, expected, notice] of [
  ["in Windows-1252", windows(german.replace(" 😀", "")), german.replace(" 😀", ""), read("Windows-1252")],
  ["with a byte that stands for nothing there", Buffer.concat([windows("ü"), Buffer.from([0x81]), Buffer.from(paper)]), `ü\u0081${paper}`,
    read("Windows-1252")],
  ["in UTF-16", Buffer.from(`\ufeff${german}`, "utf16le"), german, read("UTF-16")],
  ["in UTF-16 with the other order of bytes", bigEndian(german), german, read("UTF-16")],
  ["in UTF-8 with a mark that says so", Buffer.from(`\ufeff${german}`), german, null],
  ["with the ends of lines of Windows", german.replaceAll("\n", "\r\n"), german, null],
]) {
  const { project, docs: { "main.tex": doc } } = await projectWith({ "main.tex": paper });
  checkEqual(`a text ${name} is still the same document`, await ada.replace(project, doc, content), { doc, notice });
  checkEqual("  with the right letters, and with the versions before it", await versionsOf(project, doc), [["ada", paper], ["ada", expected]]);
}
for (const [name, content] of [
  ["a zero byte", Buffer.from("a\0b")], ["a zero byte in UTF-16", Buffer.from("\ufeffa\0b", "utf16le")],
  ["letters of a PostScript font", Buffer.from("%!PS-Adobe-3.0 EPSF-3.0\n(Gr\xf6\xdfe) show\n", "latin1")],
]) {
  const { project, docs: { "main.tex": doc } } = await projectWith({ "main.tex": paper });
  const { doc: other, notice } = await ada.replace(project, doc, content);
  check(`something with ${name} is no text`, other !== doc && notice === null && (await contentOf(project, other)).equals(content));
}

{
  const plot = randomBytes(100000);
  const { project, docs } = await projectWith({ "main.tex": paper, "plot.png": plot });
  const socket = await ben.join(project);
  const uploads = readdirSync(folderOf(project, "uploads"));
  for (const [name, content] of [["main.tex", paper.repeat(100)], ["plot.png", randomBytes(100000)]]) {
    const upload = await Slow.begin(ada, project, docs[name], content);
    upload.raw.destroy();
  }
  await sleep(500);
  checkEqual("uploads that break off change nothing", [await filesOf(project), await textOf(project, docs["main.tex"])], [docs, paper]);
  check("neither in a text nor in a picture", (await contentOf(project, docs["plot.png"])).equals(plot));
  checkEqual("nobody hears of them, and nothing stays on the disk", [socket.messages, readdirSync(folderOf(project, "uploads"))], [[], uploads]);
  await socket.close();
}

// The server is killed at any moment, and right after it has answered.
{
  let { project, docs } = await projectWith({ "main.tex": paper, "plot.png": randomBytes(1000) });
  let [text, picture] = [paper, await contentOf(project, docs["plot.png"])];
  let [lost, broken, finished] = [0, 0, 0];
  const rounds = 30;
  for (let round = 0; round < rounds; round++) {
    const [newText, newPicture] = [paper.replace("open", `open in round ${round}`), randomBytes(200000)];
    const answers = { text: false, picture: false };
    const uploads = [
      ada.replace(project, docs["main.tex"], newText).then(() => { answers.text = true; }).catch(() => {}),
      ada.replace(project, docs["plot.png"], newPicture).then(() => { answers.picture = true; }).catch(() => {}),
    ];
    await (round % 3 === 0 ? Promise.all(uploads) : round % 3 === 1 ? Promise.race(uploads) : sleep(Math.random() * 8));
    await server.kill();
    await Promise.all(uploads);
    await server.start();
    const files = await filesOf(project);
    if (Object.keys(files).sort().join() !== "main.tex,plot.png" || files["main.tex"] !== docs["main.tex"]) broken += 1;
    const [foundText, foundPicture] = [await textOf(project, files["main.tex"]), await contentOf(project, files["plot.png"])];
    if (foundText !== newText && (answers.text || foundText !== text)) lost += 1;
    if (!foundPicture.equals(newPicture) && (answers.picture || !foundPicture.equals(picture))) lost += 1;
    finished += Number(answers.text) + Number(answers.picture);
    [docs, text, picture] = [files, foundText, foundPicture];
  }
  checkEqual(`in ${rounds} kills, both files were always there`, broken, 0);
  checkEqual(`each was the old one or the new one, and the new one after the ${finished} answers`, lost, 0);
}

// If the power fails, any part of what was written last can be missing.
{
  const [old, plot] = [randomBytes(1000), randomBytes(1000)];
  const { project, docs } = await projectWith({ "main.tex": paper, "plot.png": old });
  const log = folderOf(project, "tree.log");
  const before = readFileSync(log).length;
  const other = (await ada.replace(project, docs["plot.png"], plot)).doc;
  await server.kill();
  const after = readFileSync(log).length;
  const whole = folderOf(project);
  const copy = `${whole}-copy`;
  cpSync(whole, copy, { recursive: true });
  const found = new Set();
  for (let length = after; length >= before; length -= 7) {
    cpSync(copy, whole, { recursive: true });
    truncateSync(log, length);
    await server.start();
    const files = await filesOf(project);
    const content = files["plot.png"] && await contentOf(project, files["plot.png"]);
    found.add(files["plot.png"] === other && content.equals(plot) ? "new" : files["plot.png"] === docs["plot.png"] && content.equals(old) ? "old" : "lost");
    await server.kill();
  }
  checkEqual("wherever the log of the files is cut, there is one of the two", [...found].sort(), ["new", "old"]);
  await server.start();
}
await server.kill();

{
  const space = 100 * 1024;
  const full = await new Server(temporaryFolder(), limitFileSize(space)).start();
  const person = await Person.register(full, "ada");
  const project = await person.createProject("Full");
  const [doc, plot] = [await person.upload(project, "main.tex", paper), await person.upload(project, "plot.png", Buffer.from([0, 1, 2]))];
  for (const [id, content] of [[plot, Buffer.alloc(space + 1)], [doc, paper.repeat(1000)]]) {
    const { status } = await person.request("PUT", `/api/projects/${project}/files/${id}`, content);
    check("what does not fit on the disk is refused", status >= 400, `status ${status}`);
  }
  const bodies = await Promise.all([doc, plot].map((id) => person.request("GET", `/api/projects/${project}/files/${id}`)));
  checkEqual("and the old files are still there", bodies.map(({ body }) => body.toString()), [paper, "\0\x01\x02"]);
  await full.kill();
}
finish();
