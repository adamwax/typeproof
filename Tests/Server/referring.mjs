// What people see of a document that refers to another one of its project, while someone types in one of the two.
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish, sleep } from "./lib.mjs";
import { Editor, Person, Server, temporaryFolder } from "./client.mjs";

const server = await new Server(temporaryFolder()).start();
const ada = await Person.register(server, "ada");
const pause = 1000;

const paper = "put paper.sought; paper.tex; supplement.aux\nshow supplement.aux\npdf whole\nsay one\n";
const supplement = (labels) =>
  `\\documentclass{article}\nput supplement.sought; supplement.tex; paper.aux\ncount-runs\nleave ${labels}\npdf other\n`;
const project = await ada.createProject("Paper");
const [root, other] = [await ada.upload(project, "paper.tex", paper), await ada.upload(project, "supplement.tex", supplement("first"))];

/** How many passes the supplement has had for the paper. */
function runs() {
  const files = readdirSync(server.dataFolder, { recursive: true }).filter((name) => name.endsWith("/supplement.dvi"));
  return files.map((name) => Number(readFileSync(path.join(server.dataFolder, name), "utf8")));
}

const reader = await ada.join(project);

/** All kinds of messages up to a finished compile, and the labels that it has found. */
async function compiled() {
  const heard = [];
  for (;;) {
    const message = await reader.until(() => reader.messages.shift(), "a compile", 10000);
    heard.push(Object.keys(message)[0]);
    if (message.compiled) return [heard, message.compiled.log.match(/^show supplement\.aux: (.*)$/m)?.[1]];
  }
}

reader.send("follow", root);
checkEqual("the first PDF of a paper has the labels of its supplement", (await compiled())[1], "first");
const before = runs();
checkEqual("which was compiled for that", before.length, 1);

const writer = await Editor.open(ada, project, root);
for (const letter of "abcdef") {
  writer.insert(paper.length - 1, letter);
  await sleep(100);
}
const [heard, labels] = await compiled();
checkEqual("while someone types in the paper, its pages come as usual", [heard.includes("page"), labels], [true, "first"]);
checkEqual("and the supplement rests", runs(), before);

const helper = await Editor.open(ada, project, other);
const place = supplement("first").indexOf("first") + "first".length;
for (let count = 0; count < 5; count++) {
  helper.insert(place, "!");
  await sleep(100);
}
checkEqual("nothing comes for each letter in the supplement", [reader.messages.splice(0), runs()], [[], before]);
const began = Date.now();
checkEqual("once that rests, the paper gets the new labels", (await compiled())[1], "first!!!!!");
const took = Date.now() - began;
check(`soon (${took} ms)`, took < 2 * pause);
checkEqual("after one more compile of the supplement", runs(), before.map((count) => count + 2));

helper.insert(place, "?");
await helper.until(() => helper.copy.pending.length === 0);
reader.send("compile", root);
checkEqual("whoever asks for the PDF gets the latest", (await compiled())[1], "first?!!!!!");

for (const socket of [reader, writer.socket, helper.socket]) await socket.close();
await server.kill();
finish();
