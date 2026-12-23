// What people see of a document while someone types in it: pages with the latest text take the place of those in the last PDF, and
// what somebody has typed never disappears from the page again.
import { readFileSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, compilesSeveral, finish, root as checkout, sleep } from "./lib.mjs";
import { codec, Editor, Person, Server, temporaryFolder } from "./client.mjs";

/** Says what became of each page, and is still there after the test. */
const log = path.join(checkout, ".lake/build/typing.log");
// The engines of all these documents have to fit, however little memory this computer has.
const options = ["--no-downloads", "--log-pages", "--engine-memory", "100000"];
const server = await new Server(temporaryFolder(), `exec 2> '${log}'`, options).start();
const ada = await Person.register(server, "ada");
const ben = await Person.register(server, "ben");

const pause = 1000;
const calm = 3000;

/** Makes a project that both can edit, and returns its id and those of its files. */
async function start(files) {
  const project = await ada.createProject("Paper");
  await ada.share(project, ben, "editor");
  const docs = [];
  for (const [name, text] of Object.entries(files)) docs.push(await ada.upload(project, name, text));
  return [project, ...docs];
}

/** The kinds of some messages, without those that only say how far a compile is. */
const kinds = (messages) =>
  messages.map((message) => Object.keys(message)[0]).filter((kind) => !["progress", "installing"].includes(kind));

/** What a page or a PDF shows, or why it is not there. */
const read = async (address) => {
  const { status, body } = await ben.request("GET", address ?? "/nowhere");
  return status === 200 ? body.toString().replace("%PDF-1.7 ", "").replace("\n%%EOF\n", "") : status;
};

/** Someone who looks at the document. */
class Reader {
  static async open(person, project, root) {
    const reader = new Reader();
    reader.socket = await person.join(project);
    reader.socket.send("follow", root);
    reader.first = await reader.until("compiled");
    reader.pdf = reader.first.at(-1).compiled.pdf;
    return reader;
  }

  /** Everything that comes up to a message of a kind. */
  async until(wanted, timeout = 10000) {
    const heard = [];
    for (;;) {
      const message = await this.socket.until(() => this.socket.messages.shift(), wanted, timeout);
      heard.push(message);
      if (message[wanted]) return heard;
    }
  }

  /** The next PDF, and what comes before it. It comes with the errors if everything is there by then that it lacks. */
  async next() {
    const heard = [];
    for (;;) {
      const message = await this.socket.until(() => this.socket.messages.shift(), "a PDF");
      const { pdf } = message.pages ?? message.compiled ?? {};
      if (pdf) return { pdf, heard };
      heard.push(message);
    }
  }

  /** The next page: its number, what it shows, and the PDF that it belongs to. */
  async page(timeout) {
    const { page } = (await this.until("page", timeout)).at(-1);
    return [page.number, await read(page.page), page.pdf];
  }

  heard() {
    return kinds(this.socket.messages.splice(0));
  }
}

/** Puts a text in the place of some lines, which count from 1. */
function rewrite(editor, number, text, count = 1) {
  const lines = editor.text.split("\n");
  const start = [...lines.slice(0, number - 1).join("\n")].length + (number > 1 ? 1 : 0);
  const length = [...lines.slice(number - 1, number - 1 + count).join("\n")].length;
  editor.edit([{ retain: start }, { delete: length }, { insert: text }]);
}

/** Someone who types a letter ten times a second, and sees when each of them comes. */
class Typist {
  static async open(project, root, doc, page) {
    const typist = new Typist();
    const [{ socket }, editor] = [await Reader.open(ben, project, root), await Editor.open(ben, project, doc)];
    Object.assign(typist, { socket, editor, times: [], heard: [], seen: 0 });
    socket.intercept = (message) => {
      const [kind] = Object.keys(message);
      if (message.page?.number === page) typist.times.push(performance.now());
      if (["compiling", "pages", "compiled"].includes(kind)) typist.heard.push({ at: performance.now(), kind, ...message[kind] });
      return true;
    };
    return typist;
  }

  /** Types on until the next message like this, and returns that. */
  async until(isWanted, timeout, write = (count) => this.editor.insert(0, "abcdefghij"[count % 10])) {
    const end = performance.now() + timeout;
    for (let count = 0; performance.now() < end; count++) {
      const found = this.heard.findIndex((message, index) => index >= this.seen && isWanted(message));
      if (found >= 0) {
        this.seen = found + 1;
        return this.heard[found];
      }
      write(count);
      await sleep(100);
    }
    return undefined;
  }

  get longest() {
    return Math.round(Math.max(...this.times.slice(1).map((time, index) => time - this.times[index])));
  }

  async close() {
    for (const socket of [this.socket, this.editor.socket]) await socket.close();
  }
}

/** What the log says of the lines that start with a word. */
const linesOf = (log, word) => log.split("\n").filter((line) => line.startsWith(word));

{
  const main = "pdf whole\nsay one\ninclude chapter.tex\n";
  const [project, root, chapter] = await start({ "main.tex": main, "chapter.tex": "first" });
  const reader = await Reader.open(ben, project, root);
  const [writer, other] = [await Editor.open(ada, project, root), await Editor.open(ada, project, chapter)];
  const began = Date.now();
  writer.insert("pdf whole\nsay one".length, "!");
  const [{ page }] = await reader.until("page");
  const took = Date.now() - began;
  checkEqual("a typed letter brings a page to whoever follows the document",
    [page.pdf, page.number, await read(page.page)], [reader.pdf, 2, "say one!"]);
  check(`at once (${took} ms)`, took < pause / 2);
  const sources = codec.readSources((await ben.request("GET", page.page.replace(".pdf", ".sources"))).body);
  checkEqual("which tells where it was read, and at which revision", [sources.files, sources.pages],
    [[{ doc: root, revision: 2 }], ["pdf whole\n".length]]);
  other.insert(0, "the ");
  checkEqual("so does a letter in another file", await reader.page(), [3, "the first", reader.pdf]);
  writer.insert(writer.length, "say two\n");
  checkEqual("and there can be a new page", await reader.page(), [4, "say two", reader.pdf]);
  checkEqual("whoever does not follow it gets none", writer.socket.messages.filter((message) => message.page), []);
  const rested = await reader.until("compiled");
  checkEqual("once the text rests, there is a whole PDF", kinds(rested), ["compiling", "pages", "compiled"]);
  writer.insert("pdf whole\nsay one".length, "?");
  const [number, shown, pdf] = await reader.page();
  checkEqual("which the next pages belong to", [number, shown, pdf], [2, "say one?!", rested.at(-1).compiled.pdf]);
  const events = readFileSync(log, "utf8").split("\n").filter((line) => line.includes(` ${project} main.tex: `)).join("\n");
  const story = ["order (\\d+) for main.tex at 17", "order \\1: page 2 after pass \\d+", "client \\d+ gets page 2", "order \\1 is free .*",
    "order \\1 has ended"];
  check("with `--log-pages`, the server writes down what became of each letter", new RegExp(story.join("\n.*")).test(events), events);
  checkEqual("a page that was on screen a moment ago is still there", await read(page.page), "say one!");
  await sleep(11000);
  checkEqual("but not for long", await read(page.page), 404);
  for (const socket of [reader.socket, writer.socket, other.socket]) await socket.close();
}

{
  const [project, root] = await start({ "main.tex": "rest 1500\npdf whole\nsay one\nsay other\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 3, "say two");
  checkEqual("a page comes", await reader.page(), [3, "say two", reader.pdf]);
  await reader.until("compiling");
  await sleep(300);
  rewrite(writer, 3, "say three");
  checkEqual("also in the middle of a pass", await reader.page(), [3, "say three", reader.pdf]);
  const whole = await reader.until("pages");
  const { pdf } = whole.at(-1).pages;
  checkEqual("when a PDF comes, the pages are there first that it lacks",
    [kinds(whole), whole[0].page?.pdf, whole[0].page?.number, await read(whole[0].page?.page)],
    [["page", "pages"], pdf, 3, "say three"]);
  rewrite(writer, 4, "say more");
  checkEqual("the next ones belong to that PDF", await reader.page(), [4, "say more", pdf]);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  const main = "rest 1000\npdf whole\nsay one\nsay other\ninclude chapter.tex\n";
  const [project, root, chapter] = await start({ "main.tex": main, "chapter.tex": "b" });
  const reader = await Reader.open(ben, project, root);
  const [writer, other] = [await Editor.open(ada, project, root), await Editor.open(ada, project, chapter)];
  rewrite(writer, 3, "say two");
  await reader.page();
  await reader.until("compiling");
  await sleep(200);
  rewrite(writer, 3, "say three");
  await reader.page();
  rewrite(writer, 3, "! Missing $ inserted.");
  await sleep(pause);
  const heard = reader.socket.messages.splice(0);
  const [first, second] = heard;
  checkEqual("a page with new errors is not shown, but the next PDF comes with all that people have seen",
    [kinds(heard), first.page?.pdf, await read(first.page?.page)],
    [["page", "pages", "compiled"], second.pages?.pdf, "say three"]);
  rewrite(writer, 4, "say more");
  checkEqual("meanwhile, other pages go on", await reader.page(), [4, "say more", second.pages?.pdf]);
  other.insert(0, "a");
  checkEqual("also those of other files", await reader.page(), [5, "ab", second.pages?.pdf]);
  const began = Date.now();
  const told = await reader.until("compiled");
  const took = Date.now() - began;
  checkEqual("people hear of the errors", [kinds(told), told.at(-1).compiled.log.includes("Missing $")],
    [["compiling", "pages", "compiled"], true]);
  check(`once the text has rested (${took} ms)`, took >= calm && took < 2 * calm);
  for (const socket of [reader.socket, writer.socket, other.socket]) await socket.close();
}

{
  const main = "pdf whole\nsay one\nsay two\ninclude chapter.tex\n";
  const [project, root, chapter] = await start({ "main.tex": main, "chapter.tex": "b" });
  const reader = await Reader.open(ben, project, root);
  const [writer, other, third] =
    [await Editor.open(ada, project, root), await Editor.open(ben, project, root), await Editor.open(ben, project, chapter)];
  writer.insert(main.indexOf("\nsay two"), "\\");
  await sleep(pause);
  other.insert(main.indexOf("one"), "not ");
  checkEqual("whoever types beside a command that is not complete sees that at once, without the command", await reader.page(),
    [2, "say not one", reader.pdf]);
  other.insert(other.text.indexOf("two"), "not ");
  const { page } = (await reader.until("page")).at(-1);
  const { files, pages } = codec.readSources((await ben.request("GET", page.page.replace(".pdf", ".sources"))).body);
  checkEqual("a page still tells where it was read in the text that people have",
    [await read(page.page), files, pages], ["say not two", [{ doc: root, revision: 4 }], [other.text.indexOf("say not two")]]);
  third.insert(0, "a");
  checkEqual("letters in another file come, too", await reader.page(), [4, "ab", reader.pdf]);
  writer.insert(writer.text.indexOf("\\") + 1, "%");
  checkEqual("the command comes once it is complete", await reader.page(), [2, "say not one\\%", reader.pdf]);
  for (const socket of [reader.socket, writer.socket, other.socket, third.socket]) await socket.close();
}

{
  const [project, root] = await start({ "main.tex": "pdf whole\nsay one\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  const type = async (text, last) => {
    for (const letter of text) {
      writer.insert(writer.length - 1, letter);
      await sleep(letter === last ? 0.8 * pause : 100);
    }
  };
  await type(" \\emph{");
  checkEqual("nobody sees half of a command's name", [await reader.page(), await reader.page()],
    [[2, "say one ", reader.pdf], [2, "say one \\emph{", reader.pdf]]);
  await type("}\\begin{itemize}");
  checkEqual("nor half of an environment's", [await reader.page(), await reader.page()],
    [[2, "say one \\emph{}", reader.pdf], [2, "say one \\emph{}\\begin{itemize}", reader.pdf]]);
  await type("\\em", "m");
  checkEqual("unless someone stops there", await reader.page(), [2, "say one \\emph{}\\begin{itemize}\\em", reader.pdf]);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  // One of two people stops in the middle of a command, and the other one types on without a pause.
  const main = "rest 500\npdf whole\nsay one\ninclude chapter.tex\n";
  const [project, root, chapter] = await start({ "main.tex": main, "chapter.tex": "b" });
  const readers = [await Reader.open(ada, project, root), await Reader.open(ben, project, root)];
  const [writer, other] = [await Editor.open(ada, project, root), await Editor.open(ben, project, chapter)];
  const times = [];
  const told = [];
  readers.forEach(({ socket }, index) => {
    socket.intercept = ({ page, compiled }) => {
      if (index === 1 && page?.number === 4) times.push(performance.now());
      if (compiled?.log.includes("Undefined control sequence")) told[index] ??= compiled.pdf;
      return true;
    };
  });
  rewrite(writer, 3, "! Undefined control sequence.");
  const began = performance.now();
  while (!(told[0] && told[1]) && performance.now() < began + 5 * calm) {
    other.insert(0, "a");
    await sleep(100);
  }
  const took = Math.round(performance.now() - began);
  check(`whoever stops in the middle of a command hears of that soon, although someone else types on (${took} ms)`,
    took >= calm && took < 1.5 * calm);
  checkEqual("everybody has the PDF with the error then", told, [told[0], told[0]]);
  const longest = Math.round(Math.max(...times.slice(1).map((time, index) => time - times[index])));
  check("and whoever types on sees each letter all the time", longest < pause / 2, `${longest} ms`);
  for (const socket of [...readers.map(({ socket }) => socket), writer.socket, other.socket]) await socket.close();
}

{
  await Promise.all([
    (async () => {
      // Ada is in the middle of a command all the time, and Ben makes the document longer.
      const main = "pdf whole\npage 4\nsay one\ninclude chapter.tex\nsay last\n";
      const [project, root, chapter] = await start({ "main.tex": main, "chapter.tex": "b" });
      const typist = await Typist.open(project, root, chapter, 4);
      const [writer, other] = [await Editor.open(ada, project, root), await Editor.open(ben, project, root)];
      let last;
      let isResting = false;
      const type = async () => {
        for (let count = 1; !isResting; count++) {
          last = performance.now();
          rewrite(writer, 3, `say one${"!".repeat(count)}\\`);
          if (count === 10) rewrite(other, 2, "page 5");
          await sleep(400);
        }
      };
      const began = performance.now();
      const typing = type();
      const whole = await typist.until(({ kind }) => kind === "pages", 15000);
      const took = Math.round(whole?.at - began);
      check(`the server makes a new PDF although someone types on in the middle of a command (${took} ms)`,
        took >= 9 * pause && took < 12 * pause);
      const { log } = await typist.until(({ kind }) => kind === "compiled", 2000);
      checkEqual("it does without that command", linesOf(log, "say"), ["say one: one", "say last: last"]);
      isResting = true;
      await Promise.all([typing, typist.until(() => false, 400)]);
      // Now Ben is in the middle of one, too.
      const told = await typist.until(({ kind, log }) => kind === "compiled" && log.includes("! Half typed."), 6000, (count) => {
        typist.editor.insert(0, "a");
        if (count % 3 === 0) rewrite(other, 5, `say last${"?".repeat(count)}\\`);
      });
      const wait = Math.round(told?.at - last);
      check(`once she rests, everybody hears of her error (${wait} ms)`, wait >= calm && wait < 1.5 * calm);
      checkEqual("but not of his", linesOf(told.log, "say last"), ["say last: last"]);
      check("while he sees each letter that he types", typist.longest < pause / 2, `${typist.longest} ms`);
      checkEqual("the server makes no PDF more than that", typist.heard.filter(({ kind }) => kind === "compiling").length, 2);
      await typist.close();
      for (const { socket } of [writer, other]) await socket.close();
    })(),
    (async () => {
      // Ada leaves an error that LaTeX cannot get past.
      const main = "say one\ninclude chapter.tex\npdf whole\n";
      const [project, root, chapter] = await start({ "main.tex": main, "chapter.tex": "b" });
      const typist = await Typist.open(project, root, chapter, 2);
      const writer = await Editor.open(ada, project, root);
      rewrite(writer, 1, "fail \\");
      const told = await typist.until(({ kind }) => kind === "compiled", 6000);
      checkEqual("people hear of an error that LaTeX cannot get past, although there is no PDF", [told.pdf, told.succeeded],
        [undefined, false]);
      const whole = await typist.until(({ kind }) => kind === "pages", 15000);
      const errors = typist.heard.filter(({ kind }) => kind === "compiled").map(({ succeeded }) => succeeded);
      checkEqual("there is a new one for whoever types on, and the error stays in the list",
        [whole !== undefined, new Set(errors)], [true, new Set([false])]);
      check("who sees each letter meanwhile", typist.longest < pause / 2, `${typist.longest} ms`);
      checkEqual("and the server tries it only once", typist.heard.filter(({ kind }) => kind === "compiling").length, 2);
      const mended = performance.now();
      rewrite(writer, 1, "say two");
      while (!typist.heard.some(({ at, kind, succeeded }) => at > mended && kind === "compiled" && succeeded)) await sleep(20);
      check("once it is mended, it is gone from the list", performance.now() < mended + 2 * calm);
      await typist.close();
      await writer.socket.close();
    })(),
  ]);
}

{
  const [project, root] = await start({ "main.tex": "rest 1000\npdf whole\nsay one\nsay other\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 4, "say more");
  await reader.page();
  await reader.until("compiling");
  await sleep(200);
  rewrite(writer, 3, "say one!");
  await reader.page();
  rewrite(writer, 3, "! Missing $ inserted.");
  await sleep(pause);
  rewrite(writer, 3, "say two");
  const { pdf, heard } = await reader.next();
  const pages = heard.filter(({ page }) => page?.pdf === pdf).map(({ page }) => page.number);
  checkEqual("once a command is complete, the PDF comes that has waited for that", [pdf !== reader.pdf, pages], [true, [3]]);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  const [project, root] = await start({ "main.tex": "rest 1000\npdf whole\nsay one\n" });
  const [reader, asker] = [await Reader.open(ben, project, root), await Reader.open(ben, project, root)];
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 3, "say two");
  await reader.page();
  const late = await ben.join(project);
  late.send("follow", root);
  const { page } = await late.until(() => late.messages.find((message) => message.page), "a page");
  const { pages } = await late.until(() => late.messages.find((message) => message.pages), "a PDF");
  checkEqual("whoever comes later gets the last PDF at once, together with its pages",
    [page.pdf, await read(page.page), pages.pdf], [reader.pdf, "say two", reader.pdf]);
  await reader.until("compiled");
  await asker.until("compiled");
  asker.socket.send("compile", root);
  await sleep(200);
  rewrite(writer, 3, "say three");
  await reader.page();
  rewrite(writer, 3, "! Missing $ inserted.");
  const asked = await asker.until("compiled");
  check("whoever asks for a PDF gets it even if there are new errors by then", asked.at(-1).compiled.log.includes("say two"));
  const { pdf, heard } = await reader.next();
  checkEqual("so do the others, and they keep what they have", [pdf, await read(heard.at(-1)?.page?.page)],
    [asked.at(-1).compiled.pdf, "say three"]);
  for (const socket of [reader.socket, asker.socket, writer.socket, late]) await socket.close();
}

{
  const [project, one, two, shared] = await start({
    "one.tex": "pdf whole\ninclude shared.tex\n", "two.tex": "pdf other\nsay two\ninclude shared.tex\n", "shared.tex": "a",
  });
  const readers = [await Reader.open(ben, project, one), await Reader.open(ben, project, two)];
  const writer = await Editor.open(ada, project, shared);
  writer.insert(0, "b");
  checkEqual("a file can be in several documents that people follow", [await readers[0].page(), await readers[1].page()],
    [[2, "ba", readers[0].pdf], [3, "ba", readers[1].pdf]]);
  for (const socket of [...readers.map((reader) => reader.socket), writer.socket]) await socket.close();
}

{
  // A line `fail` is like a command that swallows the rest of the document: nothing comes after it, and there is no PDF.
  const [project, root] = await start({ "main.tex": "leave something\nsay one\nsay other\npdf whole\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 3, "say more");
  await reader.page();
  rewrite(writer, 2, "fail");
  const told = await reader.until("compiled");
  checkEqual("after an error that LaTeX cannot get past, people hear of that and keep the last PDF",
    [kinds(told), told.at(-1).compiled.pdf], [["compiling", "compiled"], undefined]);
  const late = await ben.join(project);
  late.send("follow", root);
  await late.until(() => late.messages.find((message) => message.compiled), "the errors");
  const [page, pages] = ["page", "pages"].map((kind) => late.messages.find((message) => message[kind])?.[kind]);
  checkEqual("whoever comes later gets it, too, together with its pages",
    [page?.number, await read(page?.page), page?.pdf, pages?.pdf], [3, "say more", reader.pdf, reader.pdf]);
  const began = Date.now();
  rewrite(writer, 2, "say two");
  const mended = await reader.page();
  const took = Date.now() - began;
  checkEqual("once the command is complete, pages go on", mended, [2, "say two", reader.pdf]);
  check(`at once (${took} ms)`, took < pause / 2);
  for (const socket of [reader.socket, writer.socket, late]) await socket.close();
}

{
  const [project, root] = await start({ "main.tex": "leave something\nrest 2500\nsay one\npdf whole\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 3, "fail");
  await reader.until("compiling");
  // By then, the server tries again without what earlier passes have left.
  await sleep(3000);
  const began = Date.now();
  rewrite(writer, 3, "say two");
  checkEqual("pages also come while the server looks for the cause of an error", await reader.page(), [3, "say two", reader.pdf]);
  await reader.until("compiling");
  const took = Date.now() - began;
  check(`and that ends when the text has changed (${took} ms)`, took < 2 * pause);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  // A line `need` is an error that is on no page.
  const [project, root] = await start({ "main.tex": "pdf whole\nsay one\nsay two\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  const began = Date.now();
  rewrite(writer, 3, "need more");
  const { heard } = await reader.next();
  checkEqual("a PDF comes at once although it has an error that is on no page", kinds(heard), ["page", "compiling"]);
  const { log } = (await reader.until("compiled")).at(-1).compiled;
  const took = Date.now() - began;
  check(`but nobody hears of that before the text has rested (${took} ms)`,
    log.includes("! more") && took >= calm && took < 2 * calm);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  // A line `page N` says how many pages the PDF has. With a larger number after `passes`, there is one more until nothing changes.
  const main = "rest 1000\npasses 2\npdf whole\npage 6\nsay last\nsay one\n";
  const [project, root] = await start({ "main.tex": main });
  const [reader, asker] = [await Reader.open(ben, project, root), await Reader.open(ben, project, root)];
  const [writer, other] = [await Editor.open(ada, project, root), await Editor.open(ben, project, root)];
  rewrite(writer, 2, "passes 3\npdf whole\npage 7\nsay last\\", 4);
  await reader.page();
  asker.heard();
  asker.socket.send("compile", root);
  const { pdf: asked } = await asker.next();
  reader.heard();
  rewrite(other, 6, "say two");
  await sleep(pause / 2);
  checkEqual("no page comes in the place of another one while people have a PDF with fewer pages", reader.heard(), []);
  const { pdf, heard } = await reader.next();
  const { page } = heard.at(-1);
  checkEqual("it comes with the next PDF", [kinds(heard), page?.pdf, page?.number, await read(page?.page), pdf !== asked],
    [["page"], pdf, 6, "say two", true]);
  rewrite(writer, 4, "page 6\nsay last", 2);
  await sleep(pause / 2);
  reader.heard();
  await reader.until("compiling");
  await sleep(200);
  rewrite(writer, 6, "say three");
  await reader.page();
  const began = Date.now();
  rewrite(writer, 6, "! Missing $ inserted.");
  const late = await reader.next();
  const took = Date.now() - began;
  const last = late.heard.findLast(({ page }) => page).page;
  checkEqual("if someone leaves a command half-typed, the others get that PDF all the same",
    [last.pdf === late.pdf, last.number, await read(last.page)], [true, 6, "say three"]);
  check(`soon (${took} ms)`, took < 2 * pause);
  for (const socket of [reader.socket, asker.socket, writer.socket, other.socket]) await socket.close();
}

{
  const [project, root] = await start({ "main.tex": "rest 4000\npdf whole\nsay one\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 3, "say one\\");
  await reader.until("compiling");
  await sleep(300);
  const began = Date.now();
  rewrite(writer, 3, "say one!");
  checkEqual("whoever goes on after a pause in a command sees that at once", await reader.page(), [3, "say one!", reader.pdf]);
  await reader.until("compiling");
  const took = Date.now() - began;
  check(`and the pass ends that has begun meanwhile (${took} ms)`, took < 2 * pause);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  // Each page takes 250 ms, and waits at most 100 ms for the next one. A page has at most 2000 characters.
  const lines = ["pace 250", "pdf whole", "say one, two", "say last", `say ${"x".repeat(3000)}`, "say other"];
  const [project, root] = await start({ "main.tex": lines.join("\n") });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  const times = {};
  reader.socket.intercept = ({ page }) => { if (page) times[page.number] = performance.now(); return false; };
  rewrite(writer, 3, "say one,\nsay two");
  await sleep(1.5 * pause);
  const [both, next] = [times[4] - times[3], times[5] - times[4]].map(Math.round);
  check(`what moves to the next page is on one of them all the time (${both} ms)`, both < 20);
  check(`and the page after that comes later (${next} ms)`, next > 100);
  await reader.until("compiled");
  const [first, second] = ["one", "other"].map((word) => writer.text.indexOf(word));
  writer.edit([{ retain: first }, { insert: "not " }, { retain: second - first }, { insert: "no " }]);
  await sleep(pause);
  const apart = Math.round(times[7] - times[3]);
  check(`pages that have nothing to do with each other do not wait (${apart} ms)`, apart > 100);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

// What somebody types on one page takes a word of the page before along. That one is there first, and it only lacks something.
for (const [pace, event, last] of [[400, "somebody types elsewhere", "say five"], [1200, "the next pass begins", "say four"]]) {
  const [project, root] = await start({ "main.tex": `pace ${pace}\nsay one two\nsay three\npdf whole\nsay four\n` });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  const times = [];
  reader.socket.intercept = ({ page }) => { if (page) times[page.number] = performance.now(); return false; };
  rewrite(writer, 3, "say <three");
  await sleep(200);
  if (last !== "say four") rewrite(writer, 5, last);
  const pages = new Map();
  for (const { page } of await reader.until("compiled")) if (page) pages.set(page.number, await read(page.page));
  checkEqual(`if ${event} while a word moves to the next page, that goes on`, [pages.get(2), pages.get(3), pages.get(5) ?? last],
    ["say one", "say two three", last]);
  const both = Math.round(times[3] - times[2]);
  check(`and the word is on one of the two pages all the time (${both} ms)`, both < 20);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  // Somebody types on a page all the time, and a line moves on from there.
  const [project, root] = await start({ "main.tex": "pace 200\npdf whole\nsay one\nsay two\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  const times = [];
  reader.socket.intercept = ({ page }) => { if (page) times[page.number] ??= performance.now(); return false; };
  writer.insert(writer.text.indexOf("say one"), "say zero\n");
  for (let count = 0; count < 20; count++) {
    await sleep(100);
    rewrite(writer, 3, `say zero ${count}`);
  }
  const gone = Math.round(times[4] - times[3]);
  check(`a line that has moved on comes before the next letters (${gone} ms)`, gone < 2 * 200);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  // The next pass is due while the page is on its way that a line has moved on to.
  const [project, root] = await start({ "main.tex": "pace 600\npdf whole\nsay one\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  writer.insert(writer.text.indexOf("say one"), "say zero\n");
  checkEqual("it also comes before a pass that nobody has asked for", kinds(await reader.until("compiling")), ["page", "page", "compiling"]);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  // Each page takes 200 ms, and all of them after the third one change if a line comes in between.
  const lines = ["pace 200", "pdf whole", ...Array.from({ length: 12 }, (_, i) => `say ${i}`)];
  const [project, root] = await start({ "main.tex": lines.join("\n") });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 3, "say more\nsay 0");
  while (!reader.socket.messages.some(({ page }) => page?.number === 3)) await sleep(1);
  const began = performance.now();
  rewrite(writer, 3, "say much more");
  const pages = new Map();
  while (pages.get(3) !== "say much more") {
    const [number, text] = await reader.page();
    pages.set(number, text);
  }
  const took = Math.round(performance.now() - began);
  check(`the next letter does not wait for the pages further on that change (${took} ms)`, took < 4 * 200);
  for (const { page } of await reader.until("pages")) if (page?.pdf === reader.pdf) pages.set(page.number, await read(page.page));
  checkEqual("nor does a whole pass, but all of them are there before its PDF",
    [...pages].sort(([one], [other]) => one - other).map(([, text]) => text),
    ["say much more", ...Array.from({ length: 12 }, (_, i) => `say ${i}`)]);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  // With each edit, a page changes that takes a while, and one more line comes before three others. So the engine always has pages left
  // to make when the next order comes.
  const lines = ["pace 10", "rest 300", "pdf whole", "slow 100", "say one", "say two", "say three"];
  const [project, root] = await start({ "main.tex": lines.join("\n") });
  const [reader, asker] = [await Reader.open(ben, project, root), await Reader.open(ben, project, root)];
  const writer = await Editor.open(ada, project, root);
  const times = [];
  reader.socket.intercept = ({ page }) => { if (page?.number === 4) times.push(performance.now()); return false; };
  asker.socket.send("compile", root);
  for (let count = 0; count < 70; count++) {
    rewrite(writer, 4, `slow ${100 + count % 10}\nsay more`);
    await sleep(60);
  }
  check("a whole PDF comes while people type", asker.socket.messages.some((message) => message.compiled));
  const longest = Math.round(Math.max(...times.slice(1).map((time, index) => time - times[index])));
  check("and they do not wait for it", longest < 900, `${longest} ms`);
  for (const socket of [reader.socket, asker.socket, writer.socket]) await socket.close();
}

{
  const [project, root] = await start({ "main.tex": "pdf whole\nsay one, two\nsay last\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 2, "say one,\nsay two\\");
  await sleep(pause / 2);
  checkEqual("a page does not come alone if the one that something has moved on to has errors", reader.heard(), []);
  rewrite(writer, 3, "say two");
  const pages = [];
  for (let left = 3; left > 0; left--) pages.push(await reader.page());
  checkEqual("they come together once that is mended", pages,
    [[4, "say last", reader.pdf], [3, "say two", reader.pdf], [2, "say one,", reader.pdf]]);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

{
  const [project, root] = await start({ "main.tex": "plain\npdf whole\nsay one, two\nsay other\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 3, "say one,\nsay two");
  checkEqual("pages also come from an engine that does not say when it can take the next order",
    [await reader.page(), await reader.page(), await reader.page()],
    [[3, "say one,", reader.pdf], [4, "say two", reader.pdf], [5, "say other", reader.pdf]]);
  rewrite(writer, 5, "say another");
  checkEqual("and it gets that when it is done", await reader.page(), [5, "say another", reader.pdf]);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

/** Types something in the middle of a pass that people see, and then something that ends the engine. */
async function breakDown(line, name) {
  const [project, root] = await start({ "main.tex": "rest 1000\npdf whole\nsay one\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 3, "say two");
  await reader.page();
  await reader.until("compiling");
  await sleep(200);
  rewrite(writer, 3, "say three");
  await reader.page();
  rewrite(writer, 3, line);
  const began = Date.now();
  const heard = await reader.until("compiled", 40000);
  const { pdf, log } = heard.at(-1).compiled;
  const pdfs = heard.filter(({ pages }) => pages).map(({ pages }) => pages.pdf);
  checkEqual(`${name}, the next PDF is the first that has all of the text (${Date.now() - began} ms)`,
    [log.includes(line), pdfs], [true, [pdf]]);
  rewrite(writer, 3, "say four");
  checkEqual("and there are still whole ones", kinds(await reader.until("compiled")), ["compiling", "pages", "compiled"]);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}

/** Types for a while, and looks at each moment at what a browser would show of that. `pauses` and `slips` are how likely it is
 * after a letter that the text rests, and that a command stays half-typed for a moment. */
async function watch(name, pace, rest, pauses = 0.08, slips = 0) {
  const main = `pace ${pace}\nrest ${rest}\npdf a\ninclude chapter.tex\n`;
  const [project, root, chapter] = await start({ "main.tex": main, "chapter.tex": "b" });
  const reader = await Reader.open(ben, project, root);
  const [writer, other] = [await Editor.open(ada, project, root), await Editor.open(ada, project, chapter)];
  let shown = reader.pdf;
  const pages = new Map();
  const wholes = new Set();
  const moments = [];
  reader.socket.intercept = ({ page, pages: whole, compiled }) => {
    if (page?.number === 3) pages.set(page.pdf, page.page);
    shown = whole?.pdf ?? compiled?.pdf ?? shown;
    wholes.add(shown);
    const address = pages.get(shown) ?? shown;
    if (moments.at(-1)?.address !== address) moments.push({ address, text: read(address) });
    return true;
  };
  let typed = "a";
  const type = (letter) => {
    writer.insert(main.indexOf("pdf a") + 4 + typed.length, letter);
    typed += letter;
  };
  const stop = Date.now() + 15000;
  while (Date.now() < stop) {
    type("abcdefghijklmnopqrstuvwxyz"[typed.length % 26]);
    other.insert(0, "a");
    await sleep(Math.random() < pauses ? 1.5 * pause : Math.random() * 300);
    if (Math.random() < slips) {
      type("\\");
      for (let left = 4; left > 0; left--) {
        await sleep(Math.random() * 500);
        other.insert(0, "a");
      }
    }
  }
  type(".");
  const whole = wholes.size - 1;
  await sleep(2.5 * pause + 2 * rest);
  const texts = (await Promise.all(moments.map(({ text }) => text))).map((text) => String(text).replace("pdf ", ""));
  const lost = texts.findIndex((text, index) => index > 0 && !text.startsWith(texts[index - 1]));
  check(`${name}, nothing typed disappears again (${typed.length} letters, ${moments.length} moments)`, lost === -1,
    `${texts[lost - 1]} became ${texts[lost]}`);
  check(`while whole PDFs come, too (${whole})`, whole > 0);
  checkEqual("and in the end all of it is there", texts.at(-1), typed);
  for (const socket of [reader.socket, writer.socket, other.socket]) await socket.close();
}

/** Goes through several documents, all at once if the server can do that. */
async function goThrough(...trials) {
  if (compilesSeveral) return Promise.all(trials.map((trial) => trial()));
  for (const trial of trials) await trial();
}

await goThrough(
  () => breakDown("crash", "if the engine crashes"),
  () => breakDown("stuck", "if it hangs"),
);
// With one more document at a time, the server can be crowded. Then the next page waits for as long as the last one took.
{
  const [project, root] = await start({ "main.tex": "rest 1000\npdf whole\nsay one\n" });
  const reader = await Reader.open(ben, project, root);
  const writer = await Editor.open(ada, project, root);
  rewrite(writer, 3, "say two");
  await reader.page();
  await reader.until("compiling");
  await sleep(200);
  rewrite(writer, 3, "say three");
  await reader.page();
  rewrite(writer, 3, "late");
  const { pdf, heard } = await reader.next();
  const { page } = heard.at(-1);
  checkEqual("if a page takes too long, the next PDF comes with all that people have seen", [page?.pdf, await read(page?.page)],
    [pdf, "say three"]);
  await reader.until("compiled");
  const { compiled } = (await reader.until("compiled", 20000)).at(-1);
  check("and then there is one with the rest", compiled.log.includes("late"));
  rewrite(writer, 3, "say four");
  checkEqual("pages go on after that", await reader.page(), [3, "say four", compiled.pdf]);
  for (const socket of [reader.socket, writer.socket]) await socket.close();
}
await goThrough(
  () => watch("with quick pages and short passes", 0, 100),
  () => watch("with quick pages and long passes", 20, 2000),
  () => watch("with pages that take a while", 150, 500),
  () => watch("with commands that are not complete", 0, 1000, 0.4, 0.3),
);

await server.kill();
finish();
if (process.exitCode) console.log(`What the server has written down is in ${log}.`);
