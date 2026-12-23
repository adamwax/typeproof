// What people suggest to change in a file: who may do that and who hears of it, what comes of it, and what is there after a restart.
import { check, checkEqual, finish } from "./lib.mjs";
import { codec, Person, scalars, Server, temporaryFolder } from "./client.mjs";

const server = await new Server(temporaryFolder()).start();
const people = await Promise.all(["ada", "ben", "cyd", "dan"].map((name) => Person.register(server, name)));
const [ada, ben, cyd, dan] = people;
const project = await ada.createProject("Paper");
await ada.share(project, ben, "editor");
await ada.share(project, cyd, "commenter");
await ada.share(project, dan, "viewer");
const paper = "pdf one\nsay the first theorem\n";
const doc = await ada.upload(project, "main.tex", paper);

let pages;
let revision;

/** Opens the file for everybody. */
async function openAll() {
  pages = new Map();
  for (const person of people) {
    const socket = await person.join(project);
    socket.send("openDoc", doc);
    ({ revision } = (await socket.next("snapshot")).snapshot);
    pages.set(person, socket);
  }
}

/** Somebody does something with the file. Returns what each person hears of it. */
async function act(person, message, ...fields) {
  pages.get(person).send(message, doc, ...fields);
  const heard = {};
  for (const each of [person, ...people.filter((other) => other !== person)]) heard[each.name] = await pages.get(each).settle(doc);
  for (const { accepted, remote } of Object.values(heard).flat()) revision = (accepted ?? remote)?.revision ?? revision;
  return heard;
}

/** The same, if nothing may come of it. Returns the reason. */
async function refusal(person, ...message) {
  const { [person.name]: own, ...others } = await act(person, ...message);
  const reason = (own[0]?.failed ?? own[0]?.refused)?.reason ?? JSON.stringify(own);
  return Object.values(others).flat().length === 0 ? reason : `${reason} The others have heard of it.`;
}

/** What someone finds who opens the file now. */
async function open(person) {
  const socket = await person.join(project);
  socket.send("openDoc", doc);
  const { text, review } = (await socket.next("snapshot")).snapshot;
  await socket.close();
  return { text, review };
}

/** The file for those who may comment: `[cyd+words]` are words that cyd suggests to add, and `[cyd-words]` to delete. */
async function look() {
  const { text, review } = await open(cyd);
  const rest = scalars(text);
  const parts = review.map(({ count, struck, by, added }) => {
    const words = struck ?? rest.splice(0, count).join("");
    const who = (by ? `${by.author}-` : "") + (added ? `${added.author}+` : "");
    return who ? `[${who}${words}]` : words;
  });
  return parts.join("") + rest.join("");
}

/** An edit that puts something else in place of some words. */
async function swap(words, others) {
  const { text } = await open(dan);
  const start = scalars(text.slice(0, text.indexOf(words))).length;
  return [{ retain: start }, { insert: others }, { delete: scalars(words).length }];
}

const log = async (person) => {
  const socket = await person.join(project);
  socket.send("compile", doc);
  const { compiled } = await socket.next("compiled");
  await socket.close();
  return compiled.log;
};

const [bens, cyds] = ["ben", "cyd"].map((author) => ({ author, name: "1" }));
const notAllowed = "Your role in this project does not allow that.";
await openAll();

{
  const op = await swap("first", "second");
  const heard = await act(cyd, "submit", revision, { op, suggest: "1" });
  const time = heard.cyd[0].accepted?.time;
  check("someone who may comment can suggest an edit", Math.abs(time - Date.now()) < 60000, JSON.stringify(heard.cyd));
  const told = (effect) => [{ remote: { doc, revision, op, author: "cyd", time, effect } }];
  checkEqual("the others hear that they only suggest it", [heard.ada, heard.ben],
    Array(2).fill(told({ suggested: "1", areApart: false, brings: [] })));
  checkEqual("whoever only reads hears what it does to the text, and no more", heard.dan, told({ edited: [] }));
  checkEqual("nor do they find anything else when they open the file", await open(dan), { text: paper.replace("first", "second"), review: [] });
  checkEqual("for the others, what was there is still beside it", await look(), "pdf one\nsay the [cyd-first][cyd+second] theorem\n");
  const added = { ...cyds, time };
  checkEqual("with whoever suggests it and the time", (await open(ada)).review.slice(1), [{ struck: "first", by: added }, { count: 6, added }]);
  checkEqual("the PDF is made from the text with it", await log(ada), "pdf one: written\nsay the second theorem: the second theorem\n");
}

{
  await act(ben, "submit", revision, { op: await swap("theorem", "lemma"), suggest: "1" });
  const both = "pdf one\nsay the [cyd-first][cyd+second] [ben-theorem][ben+lemma]\n";
  checkEqual("two people can give what they suggest the same name", await look(), both);
  const edit = [{ insert: "x" }];
  const attempts = [
    [cyd, "submit", revision, edit], [cyd, "restore", 1], [cyd, "accept", [cyds]], [cyd, "reopen", revision], [cyd, "reject", [bens]],
    [cyd, "reject", [cyds, bens]],
    [dan, "submit", revision, { op: edit, suggest: "2" }], [dan, "accept", [cyds]], [dan, "reject", [cyds]], [dan, "reopen", revision],
  ];
  const reasons = [];
  for (const attempt of attempts) reasons.push(await refusal(...attempt));
  checkEqual("someone who may comment changes nothing for good and takes back nothing of others, and a reader suggests nothing",
    [new Set(reasons).size, reasons[0], await look()], [1, notAllowed, both]);
  await act(cyd, "reject", [cyds]);
  checkEqual("they can take back what they have suggested", await look(), "pdf one\nsay the first [ben-theorem][ben+lemma]\n");
}

{
  const suggested = "pdf one\nsay the first [ben-theorem][ben+lemma]\n";
  const { review } = await open(ada);
  const { ben: own, dan: reader } = await act(ada, "accept", [bens, cyds]);
  checkEqual("accepting does nothing to the text", [own[0].remote.op, own[0].remote.effect], [[], { accepted: [bens] }]);
  checkEqual("whoever only reads does not hear what it is about", reader[0].remote.effect, { edited: [] });
  checkEqual("then it is there for good", await look(), "pdf one\nsay the first lemma\n");
  const decided = "Somebody has decided about that already.";
  checkEqual("nobody can decide about it any more", [await refusal(ben, "accept", [bens]), await refusal(ben, "reject", [bens])], [decided, decided]);
  const socket = pages.get(ada);
  socket.send("readHistory", doc);
  const { versions } = (await socket.next("history")).history;
  check("a decision that leaves the text as it is makes no version", versions.at(-1).revision < revision, JSON.stringify(versions));
  await act(ada, "reopen", revision);
  checkEqual("unless somebody takes the decision back", [await look(), (await open(ada)).review], [suggested, review]);
  checkEqual("which nobody can take back in turn", await refusal(ada, "reopen", revision), "That cannot be taken back any more.");
  await act(ben, "reject", [bens]);
  checkEqual("rejecting brings back exactly what was there", await look(), paper);
  await act(ben, "submit", revision, [{ retain: 4 }, { insert: "number " }]);
  await act(ada, "reopen", revision - 1);
  checkEqual("and taking that back leaves what people have written since", await look(), suggested.replace("one", "number one"));
}

{
  const before = await open(ada);
  const then = revision;
  await act(ada, "accept", [bens]);
  await act(ben, "submit", revision, await swap("first", "last"));
  await act(ada, "restore", then);
  checkEqual("restoring a version brings back what people suggested then", await open(ada), before);

  // Every five hundred edits, the disk gets a copy of the whole file, too.
  for (let i = 0; i < 620; i++) {
    const edit = i % 2 ? { op: [{ retain: (i * 3) % 20 }, { insert: "x" }], suggest: `${i}`, areApart: true }
      : { op: [{ retain: (i * 7) % 20 }, { delete: 1 }], suggest: "gone" };
    pages.get(cyd).send("submit", doc, revision, edit);
    ({ revision } = (await pages.get(cyd).next("accepted")).accepted);
  }
  const [text, found] = [await look(), await open(ada)];
  await server.kill();
  await server.start();
  await openAll();
  checkEqual("everything is still there after a restart", await open(ada), found);
  check("also what is beside the text", text.includes("[cyd-") && text.endsWith("[ben-theorem][ben+lemma]\n"), text);
  await act(ada, "reject", found.review.flatMap(({ by, added }) => [by, added]).filter((one) => one).map(({ author, name }) => ({ author, name })));
  checkEqual("and rejecting everything leaves what was there without it", await look(), paper.replace("one", "number one"));
}

{
  const session = "a page that has lost its connection";
  const socket = await cyd.join(project);
  const op = await swap("first", "third");
  const { text } = await open(cyd);
  for (let i = 0; i < 2; i++) {
    socket.send("resume", session, doc, revision, text, { op, suggest: "2" });
    await socket.next("accepted");
    await socket.next("marks");
  }
  checkEqual("what somebody suggests without a connection goes in once", await look(), "pdf number one\nsay the [cyd-first][cyd+third] theorem\n");
  await socket.close();
  await openAll();
}

{
  const before = await look();
  const long = "word ".repeat(10000);
  await act(ben, "submit", revision, [{ insert: long }]);
  await act(cyd, "submit", revision, { op: await swap("theorem", "result"), suggest: "3" });
  checkEqual("someone can suggest an edit at the end of a long file, too", await look(),
    long + before.replace("theorem", "[cyd-theorem][cyd+result]"));
  const many = Array.from({ length: 10001 }, () => [{ insert: "x" }, { retain: 1 }]).flat();
  const reason = await refusal(cyd, "submit", revision, { op: many, suggest: "4" });
  checkEqual("a file can have only so many suggestions", reason, "This file has too many suggestions. Somebody has to accept or reject some of them first.");
  await act(ben, "submit", revision, [{ delete: long.length }]);
  await act(cyd, "reject", [{ author: "cyd", name: "3" }]);
  checkEqual("which stands in nobody's way who edits", await look(), before);
}

for (const socket of pages.values()) await socket.close();
await server.kill();
finish();
