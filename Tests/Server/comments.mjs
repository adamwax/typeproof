// What people say about the text: who hears of it, who may do what, and where it is after edits, moves and restarts.
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish } from "./lib.mjs";
import { codec, Person, scalars, Server, temporaryFolder } from "./client.mjs";

const server = await new Server(temporaryFolder()).start();
const [ada, ben, cyd, dan] = await Promise.all(["ada", "ben", "cyd", "dan"].map((name) => Person.register(server, name)));
const project = await ada.createProject("Paper");
await ada.share(project, ben, "editor");
await ada.share(project, cyd, "commenter");
await ada.share(project, dan, "viewer");
const paper = "We study 🙂 groups.\nHere the first theorem holds.\nIt has a proof.\nThe end.\n";
const doc = await ada.upload(project, "main.tex", paper);
const notes = await ada.upload(project, "notes.tex", "Notes.\n");
const log = path.join(server.dataFolder, "projects", project, "comments.log");

let count = 0;
const name = (kind) => `${kind}-${++count}`;

/** A page that has some files open and keeps what it hears of comments. */
class Page {
  static async open(person, ...docs) {
    const page = Object.assign(new Page(), { person, comments: new Map(), marks: new Map(), settled: new Map(), heard: 0 });
    page.socket = await person.join(project);
    page.socket.intercept = (message) => page.#receive(message);
    page.socket.messages = page.socket.messages.filter((message) => !page.#receive(message));
    await page.quiet();
    for (const id of docs) await page.openFile(id);
    return page;
  }

  #receive({ comments, marks, settled }) {
    if (comments) {
      if (comments.areAll) this.comments.clear();
      for (const [id, comment] of comments.comments) comment ? this.comments.set(id, comment) : this.comments.delete(id);
    } else if (marks) {
      for (const { comment, ...place } of marks.marks) this.marks.set(comment, { doc: marks.doc, ...place });
    } else if (settled) this.settled.set(settled.id, settled.refusal);
    else return false;
    this.heard += 1;
    return true;
  }

  async openFile(id) {
    await this.quiet();
    this.socket.messages.length = 0;
    this.socket.send("openDoc", id);
    const { snapshot } = await this.socket.next("snapshot");
    this.revision = snapshot.revision;
    await this.quiet();
    return snapshot.text;
  }

  /** Waits until the server has said everything that it has to say so far. */
  async quiet() {
    this.socket.send("ping");
    this.socket.send("readRevision", doc, 0);
    await this.socket.until(() => this.socket.messages.find((message) => message.revisionText));
    this.socket.messages = this.socket.messages.filter((message) => !message.revisionText && !message.pong);
  }

  /** Does something with a comment, and returns what the server has against it. */
  async act(comment, deed, id = name("deed")) {
    this.socket.send("comment", id, comment, deed);
    await this.socket.until(() => (this.settled.has(id) ? true : undefined), "an answer to a comment");
    return this.settled.get(id);
  }

  /** Comments on some words of a file, which has to be open. */
  async say(id, words, text) {
    const all = (await this.person.request("GET", `/api/projects/${project}/files/${id}`)).body.toString();
    const start = scalars(all.slice(0, all.indexOf(words))).length;
    const comment = name("comment");
    this.last = await this.act(comment, { start: { doc: id, revision: this.revision, start, stop: start + scalars(words).length, text } });
    return comment;
  }

  async edit(id, op) {
    this.socket.send("submit", id, this.revision, op);
    ({ revision: this.revision } = (await this.socket.until(() => {
      const at = this.socket.messages.findIndex((message) => message.accepted ?? message.refused);
      return at < 0 ? undefined : this.socket.messages.splice(at, 1)[0];
    })).accepted);
  }

  /** Puts something else in place of some words. */
  async swap(id, words, others) {
    const all = (await this.person.request("GET", `/api/projects/${project}/files/${id}`)).body.toString();
    const start = scalars(all.slice(0, all.indexOf(words))).length;
    await this.edit(id, [{ retain: start }, { insert: others }, { delete: scalars(words).length }]);
  }

  close() {
    return this.socket.close();
  }
}

/** The file that a comment is in, and its words there or those in its place in braces, as the server tells a new page. */
async function placeOf(comment) {
  const page = await Page.open(cyd);
  const id = page.comments.get(comment)?.doc;
  const text = scalars(await page.openFile(id));
  const { start, stop, isGone } = page.marks.get(comment);
  await page.close();
  const words = text.slice(start, stop).join("");
  return [{ [doc]: "main", [notes]: "notes" }[id], isGone ? `{${words}}` : words];
}

const remarks = (page, comment) => page.comments.get(comment)?.remarks.map(({ author, text }) => [author, text]);

const [one, two, commenter, reader] = [
  await Page.open(ada, doc), await Page.open(ben, doc), await Page.open(cyd, doc), await Page.open(dan, doc)];
check("a project that nobody has commented on keeps nothing about comments", !existsSync(log));

const first = await commenter.say(doc, "first theorem", "Which one is that?");
{
  checkEqual("someone who may comment can start a comment", commenter.last, null);
  await one.quiet();
  await reader.quiet();
  const heard = one.comments.get(first);
  checkEqual("the others hear of it",
    [heard.doc, heard.words, heard.done, remarks(one, first)], [doc, "first theorem", null, [["cyd", "Which one is that?"]]]);
  check("with the time", Math.abs(heard.remarks[0].time - Date.now()) < 60000);
  checkEqual("and where it is", one.marks.get(first), { doc, start: 28, stop: 41, isGone: false });
  checkEqual("it is on the disk then", readFileSync(log).includes("Which one is that?"), true);
  checkEqual("whoever only reads hears nothing of it", reader.heard, 0);
  const late = await Page.open(dan, doc);
  checkEqual("nor after joining later", late.heard, 0);
  const refusals = [await late.act(first, { answer: "Hello" }), await late.act(name("comment"),
    { start: { doc, revision: 1, start: 0, stop: 2, text: "Hello" } }), await late.act(first, { withdraw: first })];
  check("and cannot say anything", refusals.every((reason) => reason?.length > 0), refusals.join(" "));
  checkEqual("the refusals tell nothing about it", new Set(refusals).size, 1);
  await late.close();
}

{
  const changes = [["submit", doc, 1, [{ insert: "x" }]], ["changeTree", { rename: { id: doc, name: "mine.tex" } }], ["restore", doc, 1],
    ["resume", "session", doc, 1, paper, [{ insert: "x" }]], ["setRoot", notes], ["learnWord", "mine", true],
    ["changeTree", { delete: { id: notes } }], ["changeTree", { create: { id: "new", name: "new.tex" } }]];
  const got = [];
  for (const message of changes) {
    commenter.socket.send(...message);
    got.push(Object.keys(await commenter.socket.answer())[0]);
    if (got.at(-1) === "refused") await commenter.socket.next("snapshot");
  }
  checkEqual("someone who may comment can change nothing else", got,
    changes.map(([name]) => (["submit", "resume"].includes(name) ? "refused" : "failed")));
  const upload = await cyd.request("POST", `/api/projects/${project}/files?name=new.tex`, "text");
  checkEqual("nor upload a file", upload.status, 403);
  const text = (await cyd.request("GET", `/api/projects/${project}/files/${doc}`)).body.toString();
  checkEqual("the text is as it was", text, paper);
}

{
  const answers = Array.from({ length: 10 }, (_, i) => [one, two][i % 2].act(first, { answer: `Answer ${i}` }));
  checkEqual("two people can answer at the same moment", new Set(await Promise.all(answers)).size, 1);
  for (const page of [one, two, commenter]) await page.quiet();
  checkEqual("everybody has all answers, in the same order", [remarks(two, first), remarks(commenter, first)], [remarks(one, first), remarks(one, first)]);
  checkEqual("and none is lost", remarks(one, first).slice(1).map(([, text]) => text).sort(), answers.map((_, i) => `Answer ${i}`));
  const deed = name("deed");
  await one.act(first, { answer: "Once" }, deed);
  one.settled.delete(deed);
  checkEqual("an answer that is sent twice is there once", [await one.act(first, { answer: "Once" }, deed),
    remarks(one, first).filter(([, text]) => text === "Once").length], [null, 1]);
  const again = one.comments.get(first).remarks.at(-1);
  await one.act(first, { withdraw: again.id });
  checkEqual("what someone takes back is gone", remarks(one, first).filter(([, text]) => text === "Once"), []);
  checkEqual("taking it back twice does nothing", await one.act(first, { withdraw: again.id }), null);
}

{
  const own = commenter.comments.get(first).remarks[0].id;
  checkEqual("people can change what they said", await commenter.act(first, { revise: { remark: own, text: "Which theorem?" } }), null);
  await one.quiet();
  checkEqual("the others see the new words", remarks(one, first)[0], ["cyd", "Which theorem?"]);
  check("and that they are new", one.comments.get(first).remarks[0].revised >= one.comments.get(first).remarks[0].time);
  check("nobody can change what others said", (await one.act(first, { revise: { remark: own, text: "Mine" } }))?.length > 0);
  check("or take it back", (await two.act(first, { withdraw: own }))?.length > 0);
  for (const [what, text] of [["nothing", " \n"], ["too much", "x".repeat(10001)]]) {
    check(`${what} is no answer`, (await one.act(first, { answer: text }))?.length > 0);
  }
  const start = (from, to, revision = 1) => commenter.act(name("comment"), { start: { doc, revision, start: from, stop: to, text: "Hm" } });
  const wrong = [await start(5, 5), await start(9, 4), await start(0, 10000), await start(0, 1, 77),
    await commenter.act("", { answer: "x" }), await commenter.act("unknown", { answer: "x" })];
  check("a comment is about words that exist", wrong.every((reason) => reason?.length > 0), wrong.join(" "));
  checkEqual("nothing else has come of these", commenter.comments.size, 1);
}

{
  checkEqual("whoever may comment can say that it is done", await commenter.act(first, { settle: true }), null);
  await one.quiet();
  checkEqual("the others see who said so", one.comments.get(first).done.user, "cyd");
  await two.act(first, { answer: "Not quite." });
  await one.quiet();
  checkEqual("an answer opens it again", one.comments.get(first).done, null);
  await one.act(first, { settle: true });
  await one.act(first, { settle: false });
  checkEqual("and so does whoever wants to", one.comments.get(first).done, null);
}

{
  await two.swap(doc, "We study", "In this paper, we study");
  await one.quiet();
  checkEqual("an edit before the words takes the comment along", await placeOf(first), ["main", "first theorem"]);
  await two.swap(doc, "first", "very first");
  checkEqual("words in it become a part of it", await placeOf(first), ["main", "very first theorem"]);
  one.revision = 1;
  const old = await one.say(doc, "nothing", "x").then(() => one.act("late", { start: { doc, revision: 1, start: 9, stop: 17, text: "About groups" } }));
  checkEqual("a comment on an older text goes along with what has changed since", [old, await placeOf("late")], [null, ["main", "🙂 groups"]]);
}

{
  const line = "Here the very first theorem holds.\n";
  await two.swap(doc, line, "");
  checkEqual("when its words are deleted, a comment stays at their place", await placeOf(first), ["main", "{}"]);
  await two.openFile(notes);
  await two.swap(notes, "Notes.\n", `Notes.\n${line}`);
  await one.quiet();
  checkEqual("it moves to another file with them", await placeOf(first), ["notes", "very first theorem"]);
  checkEqual("everyone hears that", [one.comments.get(first).doc, commenter.comments.get(first).doc], [notes, notes]);
  await two.swap(notes, line, "");
  await two.openFile(doc);
  await two.swap(doc, "It has", `${line}It has`);
  checkEqual("and back", await placeOf(first), ["main", "very first theorem"]);
  await one.openFile(doc);
  one.socket.messages.length = 0;
  await two.swap(doc, line, "");
  const { revision } = two;
  two.socket.send("restore", doc, revision - 1);
  await one.quiet();
  checkEqual("an old version brings it back", [await placeOf(first), one.marks.get(first).isGone], [["main", "very first theorem"], false]);
}

{
  await ada.share(project, dan, "commenter");
  await reader.quiet();
  const sorted = (comments) => [...comments].sort(([one], [other]) => (one < other ? -1 : 1));
  checkEqual("a reader who may comment from now on hears everything that there is",
    sorted(reader.comments), sorted(commenter.comments));
  const said = await reader.act(first, { answer: "May I?" });
  await ada.share(project, dan, "viewer");
  checkEqual("and can answer, until that is over", [said, await reader.act(first, { answer: "Still?" })],
    [null, "Your role in this project does not allow that."]);
  await one.quiet();
  checkEqual("the others have only heard the first answer", remarks(one, first).at(-1), ["dan", "May I?"]);
  const { heard } = reader;
  await one.act(first, { withdraw: one.comments.get(first).remarks.at(-1).id });
  await reader.quiet();
  checkEqual("whoever only reads again hears nothing more", reader.heard, heard);
}

{
  for (const page of [one, two, commenter, reader]) await page.close();
  await server.kill();
  await server.start();
  checkEqual("after a restart, it is where it was", await placeOf(first), ["main", "very first theorem"]);
  const page = await Page.open(ada, doc);
  checkEqual("with everything that was said", remarks(page, first).length, 12);
  await page.swap(doc, "Here the", "Now the");
  await page.swap(doc, "theorem", "lemma");
  await page.act(first, { answer: "Last words" });
  await server.kill();
  await server.start();
  checkEqual("a server that was killed knows it too", await placeOf(first), ["main", "very first lemma"]);
  const again = await Page.open(ada, doc);
  checkEqual("nothing that anyone has heard of is lost", remarks(again, first).at(-1), ["ada", "Last words"]);
  await again.swap(doc, "very first lemma", "");
  await again.close();
  await server.kill();
  await server.start();
  const last = await Page.open(ada, doc);
  await last.swap(doc, "Now the ", "Now the very first lemma");
  checkEqual("nor how to find words that were gone before", await placeOf(first), ["main", "very first lemma"]);
  await last.close();
}

{
  await ada.request("DELETE", `/api/projects/${project}/members/cyd`);
  const page = await Page.open(ben, doc);
  checkEqual("whoever leaves the project keeps the name on what they said", remarks(page, first)[0], ["cyd", "Which theorem?"]);
  await page.close();
  const { id } = codec.readProject((await ben.request("POST", `/api/projects/${project}/copy`, codec.textBody("Copy"))).body);
  check("a copy of the project has no comments", !existsSync(path.join(server.dataFolder, "projects", id, "comments.log")));
  const zip = (await ben.request("GET", `/api/projects/${project}/zip`)).body;
  check("nor has a zip", !zip.includes("comments.log") && !zip.includes("marks"));
  const owner = await Page.open(ada, doc);
  checkEqual("the owner can delete what others said, and with the first words the whole comment",
    [await owner.act(first, { withdraw: owner.comments.get(first).remarks[0].id }), owner.comments.has(first)], [null, false]);
  check("nobody can answer it then", (await owner.act(first, { answer: "Hello?" }))?.length > 0);
  await owner.close();
}

await server.kill();
finish();
