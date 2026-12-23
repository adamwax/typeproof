// Compiles documents that need packages which TeX Live lacks here, with the real engine and a repository of our own.
// Add --slow to also wait for a connection that is dead, which takes half a minute.
import { execFileSync } from "node:child_process";
import { mkdirSync, readFileSync, readdirSync, symlinkSync, writeFileSync } from "node:fs";
import path from "node:path";
import { bin, check, checkEqual, compilesSeveral, finish, sleep } from "./lib.mjs";
import { Editor, Person, Server, temporaryFolder } from "./client.mjs";
import { Repository } from "./repository.mjs";

const list = "TeX Live's list of packages";
const page = "\\shipout\\hbox{\\vrule height9pt width9pt}\\end\n";

const folder = temporaryFolder();
const tree = path.join(folder, "packages");
const outside = path.join(folder, "outside");
mkdirSync(outside);
writeFileSync(path.join(outside, "private"), "private");

writeFileSync(path.join(folder, "small-latex.tex"), "\\catcode`\\{=1 \\catcode`\\}=2 \\pdfoutput=1 \\dump\n");
execFileSync(bin("leantex"), ["--initex", "--input", folder, "--output", folder, "*small-latex.tex"]);

const repository = await new Repository().start();
repository.publish("outer", {
  "tex/latex/outer/outer.sty": "\\message{outer is here}\\input inner.sty ",
  "tex/latex/outer/more/late.def": "late",
  "doc/latex/outer/README": "for people",
  "source/latex/outer/outer.dtx": "for programmers",
  "tlpkg/tlpobj/outer.tlpobj": "for tlmgr",
});
repository.publish("inner", { "tex/generic/inner/inner.sty": "\\message{inner is here}" });
repository.publish("plain-twice", { "tex/plain/plain-twice/twice.sty": "\\message{for plain TeX}" });
repository.publish("twice", { "tex/latex/twice/twice.sty": "\\message{for LaTeX}" });
repository.publish("alphabet", {
  "tex/latex/alphabet/alphabet.sty": "",
  "fonts/map/dvips/alphabet/alphabet.map": "alphar Alphabet <alphar.pfb",
  "fonts/map/dvips/alphabet/other.map": "otherr Other <otherr.pfb",
}, { execute: ["addMap alphabet.map"] });
repository.publish("short", {
  "bibtex/bst/short/short.bst": 'ENTRY { title } {} {}\n' +
    'FUNCTION { article } { "\\message{" title * "}" * write$ newline$ }\nREAD\nITERATE { call.type$ }\n',
});
repository.publish("signs", {
  "makeindex/signs/nomencl.ist": 'keyword "\\\\nomenclatureentry" preamble "\\\\message{signs:" item_0 " " group_skip "" postamble "}"',
});
repository.publish("dvips", {
  "dvips/base/tex.pro": "/TeXDict 9 dict def TeXDict begin /@defspecial { } def /@fedspecial { } def /@start { 6 { pop } repeat } def " +
    "/bop { pop pop } def /eop { } def end",
  ...Object.fromEntries(["config/alt-rule", "base/texps", "base/special"].map((name) => [`dvips/${name}.pro`, ""])),
});
repository.publish("figures", { "dvips/figures/figures.pro": "" });
repository.publish("false", { "tex/latex/false/false.sty": "" }, { hash: "0".repeat(128) });
repository.publish("climber", {
  "tex/latex/climber/climber.sty": "",
  "../../../../outside/climbed.sty": "",
});
repository.publish("linker", {
  "tex/latex/linker/linker.sty": "",
  "tex/latex/linker/link": { target: outside },
  "tex/latex/linker/link/linked.sty": "",
});
repository.publish("empty", { "tex/latex/empty/empty.sty": { target: path.join(outside, "private") } });
repository.publish("optional", { "tex/latex/optional/optional.sty": "\\message{optional is here}" });
repository.publish("outlines", { "fonts/type1/outlines/alphar.pfb": "" });
for (const name of ["changed", "shared", "closed", "abandoned", "stopped", "slow", "late", "dead"]) {
  repository.publish(name, { [`tex/latex/${name}/${name}.sty`]: "\\message{version 1}" });
}
const five = ["one", "two", "three", "four", "five"];
for (const name of five) repository.publish(name, { [`tex/latex/${name}/${name}.sty`]: `\\message{${name} is here}` });

const options = [
  "--leantex", bin("leantex"), "--format", path.join(folder, "small-latex.fmt"),
  "--repository", repository.address, "--time-limit", "3",
];
const server = await new Server(folder, ":", [...options, "--packages", tree]).start();
const ada = await Person.register(server, "ada");

/** The files in the tree, apart from what the installer keeps for itself, which may go while this looks at it. */
function installed() {
  return readdirSync(tree).filter((name) => name !== "tlpkg")
    .flatMap((name) => readdirSync(path.join(tree, name), { recursive: true, withFileTypes: true }))
    .filter((entry) => !entry.isDirectory())
    .map((entry) => path.relative(tree, path.join(entry.parentPath, entry.name))).sort();
}

const isInstalled = (name) => installed().includes(`tex/latex/${name}/${name}.sty`);

async function until(happened) {
  for (let i = 0; i < 400 && !happened(); i++) await sleep(25);
  return happened();
}

const isAskedFor = (name) => until(() => repository.requests.some((url) => url.includes(`/${name}.tar`)));

/** A project with a document, which may need other files. */
class Paper {
  static async start(text, files = {}, author = ada) {
    const project = await author.createProject("Paper");
    for (const [name, content] of Object.entries(files)) await author.upload(project, name, content);
    const root = await author.upload(project, "main.tex", text);
    return Object.assign(new Paper(), { project, root, socket: await author.join(project) });
  }

  /** Compiles the document and lists what was being installed meanwhile. */
  async compile() {
    this.socket.send("compile", this.root);
    this.steps = [];
    for (;;) {
      const message = await this.socket.until(() => this.socket.messages.shift(), "the compile", 90000);
      if (message.installing) this.steps.push(message.installing.package);
      if (message.compiled) return { ...message.compiled, steps: this.steps };
    }
  }
}

const compile = async (text, files) => (await Paper.start(text, files)).compile();

/** Someone who has a document open and writes in it. */
class Writer {
  static async open(text, files) {
    const { project, root, socket } = await Paper.start(text, files);
    const writer = Object.assign(new Writer(), { root, socket, heard: [], editor: await Editor.open(ada, project, root) });
    socket.intercept = (message) => writer.heard.push(message) > 0;
    socket.send("follow", root);
    return writer;
  }

  get logs() {
    return this.heard.flatMap(({ compiled }) => (compiled ? [compiled.log] : []));
  }

  /** Waits for the next compile, and returns its log. */
  async compiled() {
    if (!(await until(() => this.logs.length > 0))) throw new Error("timed out waiting for a compile");
    const [log] = this.logs;
    this.heard = [];
    return log;
  }

  compile() {
    this.socket.send("compile", this.root);
    return this.compiled();
  }

  write(text) {
    this.editor.edit([{ insert: text }, { delete: this.editor.length }]);
    return this.compiled();
  }

  /** Types a letter four times a second until a log has everything. */
  async typeUntil(isWhole) {
    for (let i = 0; i < 160 && !this.logs.some(isWhole); i++) {
      this.editor.insert(this.editor.text.indexOf("% ") + 2, "a");
      await sleep(250);
    }
  }
}

/** The metrics of a font that has only the letter a. */
const metrics = Buffer.alloc(56);
[14, 2, 97, 97, 2, 1, 1, 1].forEach((size, i) => metrics.writeUInt16BE(size, 2 * i));
[0, 10 << 20, 1 << 24, 0, 1 << 19].forEach((word, i) => metrics.writeInt32BE(word, 24 + 4 * i));

const citing = (style) => ["relax", "citation{knuth}", `bibstyle{${style}}`, "bibdata{refs}"]
  .reduce((text, line) => `${text}\\immediate\\write1{\\string\\${line}}`, "\\immediate\\openout1=main.aux ") +
  "\\immediate\\closeout1 \\openin1=main.bbl \\ifeof1 \\else \\input main.bbl \\fi " + page;
const cited = { "refs.bib": "@article{knuth, title = {The Art}}" };
const sorting = ["b", "a"].reduce((text, sign) => `${text}\\immediate\\write1{\\string\\nomenclatureentry{${sign}}{1}}`,
  "\\immediate\\openout1=main.nlo ") +
  "\\immediate\\closeout1 \\openin1=main.nls \\ifeof1 \\else \\input main.nls \\fi " + page;

{
  const paper = await Paper.start("\\input outer.sty " + page);
  const first = await paper.compile();
  checkEqual("people see what is being installed", first.steps, [list, null, "outer", null, "inner", null]);
  check("the first compile has a package, and what that needs in turn",
    first.succeeded && first.pdf !== null && /outer is here.*inner is here/s.test(first.log), first.log);
  checkEqual("the tree has the files that TeX can use", installed(),
    ["tex/generic/inner/inner.sty", "tex/latex/outer/more/late.def", "tex/latex/outer/outer.sty"]);
  checkEqual("nothing else was downloaded", repository.takeRequests(),
    ["texlive.tlpdb.xz", "texlive.tlpdb.sha512", "outer.tar.xz", "inner.tar.xz"]);
  const second = await paper.compile();
  checkEqual("the next compile needs no network", [second.succeeded, second.steps, repository.takeRequests()],
    [true, [], []]);
}

{
  await server.kill();
  await server.start();
  const { steps, log } = await compile("\\input twice.sty \\input alphabet.sty " + page);
  checkEqual("after a restart the server still has the list", steps, ["twice", null, "alphabet", null]);
  check("if two packages have a file, the one that TeX prefers is installed", log.includes("for LaTeX"), log);
  const map = readFileSync(path.join(tree, "fonts/map/pdftex/updmap/pdftex.map"), "utf8");
  check("the font maps that a package turns on are in the tree's own",
    map.includes("alphar Alphabet <alphar.pfb\n") && !map.includes("Other"), map);
  const { steps: styles, log: references } = await compile(citing("short"), cited);
  checkEqual("a style for the references is installed, too", styles, ["short", null]);
  check("and used at once", references.includes("The Art"), references);
}

{
  await server.kill();
  const index = path.join(tree, "tlpkg/index");
  writeFileSync(index, readFileSync(index, "utf8").replace(/^(\/ \S+ \S+) .*$/m, "$1"));
  await server.start();
  const { steps, log } = await compile(sorting);
  checkEqual("a list that an earlier version of the server made is replaced", steps, [list, null, "signs", null]);
  check("a style for a nomenclature is installed and used, too", log.includes("signs: a, 1 b, 1"), log);
  const drawn = await compile("% !TeX program = latex\n" + page.replace("{", "{\\special{header=figures.pro}"));
  checkEqual("so is what documents need that draw in PostScript", drawn.steps, ["figures", null, "dvips", null]);
  check("and then they have a PDF", drawn.succeeded && drawn.pdf !== null && !drawn.log.includes("Warning"), drawn.log);
}

repository.takeRequests();
for (const [what, text, names] of [
  ["a file that TeX Live lacks", "\\font\\x=nowhere \\input nothing.sty ", ["nowhere.tfm", "nothing.sty"]],
  ["a style for the references that TeX Live lacks", citing("nowhere"), ["nowhere.bst"]],
  ["a missing chapter, which nobody expects from TeX Live", "\\input chapter.tex ", []],
]) {
  const { log } = await compile(text, cited);
  const said = [...log.matchAll(/^! TeX Live has no file (\S+) either\./gm)].map((match) => match[1]);
  checkEqual(`the log tells people about ${what}`, said, names);
}
checkEqual("that takes no download", repository.takeRequests(), []);
{
  const paper = await Paper.start("\\input nothing.sty ");
  const logs = [];
  for (let i = 0; i < 4; i++) logs.push((await paper.compile()).log);
  check("and people hear of it however often they compile", logs.every((log) => log.includes("no file nothing.sty either")), logs.at(-1));
}

{
  repository.publish("changed", { "tex/latex/changed/changed.sty": "\\message{version 2}" });
  const { steps, log } = await compile("\\input changed.sty " + page);
  checkEqual("a package that changed since is found with the latest list", steps, ["changed", list, "changed", null]);
  check("and installed in its latest version", log.includes("version 2"), log);
  const before = installed();
  for (const [name, reason] of [
    ["false", /what came from the mirror is not the false\.tar\.xz that TeX Live lists/],
    // The tar of macOS does not say its name.
    ["climber", /tar: |Path contains '\.\.'/],
    ["linker", /tar: |Cannot extract through symlink/],
    ["empty", /its archive has no file tex\/latex\/empty\/empty\.sty/],
  ]) {
    const { succeeded, log } = await compile(`\\input ${name}.sty ` + page);
    const said = log.split("\n").findLast((line) => line.startsWith("! ")) ?? "";
    check(`the package ${name} is refused: ${said}`, !succeeded && reason.test(said) &&
      said.startsWith(`! The file ${name}.sty is missing. The package ${name} of TeX Live has it, but could not be installed: `));
  }
  checkEqual("nothing of these is in the tree", installed(), before);
  checkEqual("or outside of it", [readdirSync(outside), readFileSync(path.join(outside, "private"), "utf8")],
    [["private"], "private"]);
}

if (compilesSeveral) {
  const papers = [await Paper.start("\\input shared.sty " + page), await Paper.start("\\input shared.sty " + page)];
  repository.takeRequests();
  const release = repository.hold();
  const compiles = [papers[0].compile()];
  await isAskedFor("shared");
  compiles.push(papers[1].compile());
  await until(() => papers[1].steps.length > 0);
  release();
  checkEqual("two documents can wait for the same package, and both say so", (await Promise.all(compiles)).map((c) => [c.succeeded, c.steps]),
    [[true, ["shared", null]], [true, ["shared", null]]]);
  checkEqual("which is downloaded once", repository.takeRequests(), ["shared.tar.xz"]);
}

{
  const paper = await Paper.start("\\input closed.sty " + page);
  const release = repository.hold();
  paper.socket.send("compile", paper.root);
  await isAskedFor("closed");
  await paper.socket.close();
  release();
  check("a package is installed even if whoever needs it leaves", await until(() => isInstalled("closed")));
}

{
  const paper = await Paper.start("\\input abandoned.sty " + page);
  const release = repository.hold();
  paper.socket.send("compile", paper.root);
  await isAskedFor("abandoned");
  paper.socket.messages.length = 0;
  paper.socket.send("stop");
  await paper.socket.next("heard");
  paper.socket.messages.length = 0;
  paper.socket.send("compile", await ada.upload(paper.project, "other.tex", page));
  const next = await paper.socket.until(() => paper.socket.messages.find((message) => message.compiled), "the next compile");
  check("a compile can be stopped while a package is installed, and the next one does not wait",
    next.compiled.succeeded && !isInstalled("abandoned"), next.compiled.log);
  release();
  check("the package is installed all the same", await until(() => isInstalled("abandoned")));
  checkEqual("but nobody hears of it", paper.socket.messages.filter((message) => message.installing), []);
  paper.socket.messages.length = 0;
  const again = await paper.compile();
  check("the document that needed it has it when it is compiled again", again.succeeded && again.log.includes("version 1"), again.log);
}

{
  const paper = await Paper.start("\\input stopped.sty " + page);
  const release = repository.hold();
  paper.socket.send("compile", paper.root);
  await isAskedFor("stopped");
  await server.kill();
  release();
  mkdirSync(path.join(tree, "tlpkg/work/files/tex/latex/stopped"), { recursive: true });
  writeFileSync(path.join(tree, "tlpkg/work/files/tex/latex/stopped/stopped.sty"), "half of i");
  await server.start();
  const { succeeded, log } = await compile("\\input stopped.sty " + page);
  check("a server that was stopped while it installed something starts over", succeeded && log.includes("version 1"), log);
  checkEqual("and leaves nothing behind", readdirSync(path.join(tree, "tlpkg")).sort(), ["index", "lock"]);
}

{
  const release = repository.hold();
  setTimeout(release, 4000);
  const slow = await compile("\\input slow.sty " + page);
  check("a slow download does not count towards the time limit", slow.succeeded, slow.log);
  const endless = await compile("\\def\\x{\\x}\\x");
  check("a document that never ends is stopped at the limit", endless.log.endsWith("! Stopped after 3 seconds."), endless.log);
}

{
  await repository.stop();
  const paper = await Paper.start("\\input late.sty " + page);
  const { log } = await paper.compile();
  const said = log.split("\n").findLast((line) => line.startsWith("! ")) ?? "";
  check(`without a network the log says so: ${said}`, /could not be installed: curl: .*connect/.test(said));
  const logs = [];
  for (let i = 0; i < 3; i++) logs.push((await paper.compile()).log);
  check("and says it again however often people compile", logs.every((log) => /could not be installed: curl/.test(log)), logs.at(-1));
  const other = await Paper.start("\\openin1=optional.sty \\ifeof1 \\else \\input optional.sty \\fi " + page);
  check("a document can do without a file that it only looks for", (await other.compile()).succeeded);

  const lettered = "\\font\\x=alphar \\shipout\\hbox{\\x a}\\end\n";
  const reason = "! The file alphar.pfb is missing. The package outlines of TeX Live has it, but could not be installed: ";
  const writer = await Writer.open(lettered, { "alphar.tfm": metrics });
  const lettering = [await writer.compiled(), await writer.compile(), await writer.compile()];
  check("each log says why the outlines of a font are missing", lettering.every((log) => log.includes(reason)), lettering.at(-1));
  const without = await writer.write(page);
  check("until the document does without the font", !without.includes("alphar.pfb"), without);
  const again = await writer.write(lettered);
  check("and also when it has the font again", again.includes(reason), again);

  await repository.start();
  check("compiling again tries again", (await paper.compile()).succeeded);
  const last = await other.compile();
  check("even if there was no error", last.log.includes("optional is here"), last.log);
  const found = await writer.compile();
  check("or only a font was missing", installed().includes("fonts/type1/outlines/alphar.pfb") && !found.includes(reason), found);
}

{
  // Each package takes longer than the time limit. The server stops a compile after fifteen seconds if the text has changed since and
  // nobody has asked for that compile.
  const text = "% \n" + page;
  const needed = five.map((name) => `\\input ${name}.sty\n`).join("");
  const isWhole = (log) => five.every((name) => log.includes(`${name} is here`));
  repository.takeRequests();
  repository.delay = 4000;
  const adding = await Writer.open(text);
  await adding.compiled();
  const opening = await Writer.open(needed + text);
  adding.editor.insert(0, needed);
  await sleep(1500);
  await Promise.all([opening, adding].map((writer) => writer.typeUntil(isWhole)));
  repository.delay = 0;
  for (const [who, { logs }] of [["opens a document that needs five slow packages", opening], ["adds them to one that is open", adding]]) {
    check(`whoever ${who} types on and never hears that one is missing`, logs.length > 0 && logs.every(isWhole), logs.join("\n"));
  }
  // Otherwise the second document waits until the first one has them all.
  if (compilesSeveral) check("although their compile was stopped on the way", adding.heard.filter(({ compiling }) => compiling).length > 1);
  checkEqual("each of them is downloaded once", repository.takeRequests(), five.map((name) => `${name}.tar.xz`));
}

{
  // The stand-in for the engine finds the disk full as long as the project has this file. The server tries again every ten seconds then.
  const narrow = path.join(folder, "narrow");
  const crowded = await new Server(narrow, ":", ["--repository", repository.address, "--packages", path.join(narrow, "packages")]).start();
  const needing = "put main.sought; main.tex\nmiss false.sty\ntorn full\n";
  const { socket, root } = await Paper.start(needing, { full: "As if the disk were." }, await Person.register(crowded, "dora"));
  const compiled = () => socket.until(() => socket.messages.shift()?.compiled, "a compile", 20000);
  repository.takeRequests();
  socket.send("follow", root);
  const outcomes = [await compiled()];
  const downloads = [repository.takeRequests().filter((name) => name === "false.tar.xz").length];
  outcomes.push(await compiled());
  downloads.push(repository.takeRequests().length);
  socket.send("compile", root);
  outcomes.push(await compiled());
  downloads.push(repository.takeRequests().filter((name) => name === "false.tar.xz").length);
  check("a full disk keeps a document from getting its PDF", outcomes.every(({ log }) => log.includes("disk is full")), outcomes);
  checkEqual("a package that cannot be had is tried again if someone asks, but not each time that the server tries again by itself",
    downloads, [2, 0, 2]);
}

if (process.argv.includes("--slow")) {
  const release = repository.hold();
  const began = Date.now();
  const { log } = await compile("\\input dead.sty " + page);
  release();
  const said = log.split("\n").findLast((line) => line.startsWith("! ")) ?? "";
  check(`a dead connection is given up after ${Date.now() - began} ms: ${said}`, /could not be installed: curl: .*too slow/.test(said));
}

if (process.platform === "linux") {
  const programs = path.join(folder, "programs");
  mkdirSync(programs);
  for (const name of ["curl", "sha512sum", "tar"]) {
    symlinkSync(execFileSync("which", [name], { encoding: "utf8" }).trim(), path.join(programs, name));
  }
  const bare = path.join(folder, "bare");
  const notes = path.join(folder, "notes");
  const without = await new Server(bare, `export PATH=${programs}; exec 2>${notes}`, [...options, "--packages", path.join(bare, "packages")]).start();
  const said = readFileSync(notes, "utf8");
  check("without xz the start says what is missing", /^typeproof: without xz, .* type\n\n {4}.* xz/m.test(said), said);
  const paper = await Paper.start("\\openin1=some.cfg \\openin1=other.cfg \\input late.sty " + page, {}, await Person.register(without, "ben"));
  repository.takeRequests();
  const { log } = await paper.compile();
  check("without xz the log says what is missing", log.endsWith("this server has no program `xz`"), log);
  checkEqual("the list is not downloaded once for each file", repository.takeRequests().filter((name) => name === "texlive.tlpdb.xz").length, 2);
}

{
  const quiet = path.join(folder, "quiet");
  const unheard = await new Server(quiet, "exec 2>&1", [...options, "--packages", path.join(quiet, "packages")]).start();
  unheard.child.stdout.destroy();
  const paper = await Paper.start("\\input outer.sty " + page, {}, await Person.register(unheard, "cleo"));
  const { succeeded, steps, log } = await paper.compile();
  check("packages are installed even if nobody hears what the server says", succeeded && steps.length === 6, log);
}

checkEqual("the TeX Live of this computer is as it was", readdirSync(path.join(folder, "texmf")), []);
await repository.stop();
finish();
process.exit();
