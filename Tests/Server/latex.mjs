// Gets LaTeX for a computer without TeX Live, from a repository of our own, and starts Typeproof there for the first time.
import { spawn } from "node:child_process";
import {
  chmodSync, copyFileSync, existsSync, mkdirSync, readFileSync, readdirSync, rmSync, truncateSync, utimesSync, writeFileSync,
} from "node:fs";
import path from "node:path";
import { bin, check, checkEqual, finish, sleep } from "./lib.mjs";
import { temporaryFolder } from "./client.mjs";
import { Repository } from "./repository.mjs";

const folder = temporaryFolder();
const programs = path.join(folder, ".lake", "build", "bin");
const place = path.join(folder, "texlive", "2026");
const unfinished = path.join(folder, "texlive", "unfinished");
const read = (...names) => readFileSync(path.join(...names), "utf8");

const repository = await new Repository().start();
const publishLatex = (options) => repository.publish("latex", { "tex/latex/base/latex.ltx": "LaTeX" }, options);
publishLatex();
repository.publish("scheme-basic", {}, { needs: ["collection-basic", "collection-latex"] });
repository.publish("collection-basic", {}, { needs: ["cm", "dvips", "hyphen-base", "tex.ARCH", "tex"] });
repository.publish("collection-latex", {}, { needs: ["collection-basic", "latex", "latexconfig"] });
const small = "\\catcode`\\{=1 \\catcode`\\}=2 \\dump\n";
repository.publish("latexconfig", { "tex/latex/config/pdflatex.ini": small, "tex/latex/config/xelatex.ini": small });
repository.publish("tex", { "web2c/tex.pool": "for a program that we do not need" }, { needs: ["cm"] });
repository.publish("cleveref", { "tex/latex/cleveref/cleveref.sty": "not in the basic scheme" });
repository.publish("cm", { "fonts/map/dvips/cm/cm.map": "cmr10 CMR10 <cmr10.pfb" }, { execute: ["addMap cm.map"] });
repository.publish("cm-super", {
  "fonts/enc/dvips/cm-super/cm-super-t1.enc": "encoding",
  "fonts/map/dvips/cm-super/cm-super-t1.map": "ecrm1000 SFRM1000 <cm-super-t1.enc <sfrm1000.pfb",
  "fonts/type1/public/cm-super/sfrm1000.pfb": "outlines",
}, { execute: ["addMap cm-super-t1.map"] });
repository.publish("dvips", {
  "fonts/map/dvips/tetex/ps2pk35.map": "ptmr8r NimbusRomNo9L-Regu <8r.enc <utmr8a.pfb",
  "fonts/map/dvips/tetex/dvips35.map": "ptmr8r Times-Roman <8r.enc",
});
repository.publish("hyphen-base", { "tex/generic/config/language.dat": "arabic zerohyph.tex\nrussian loadhyph-ru.tex\n" });
repository.publish("hyphen-arabic", {}, { execute: ["AddHyphen \tname=arabic \tfile=zerohyph.tex"] });
repository.publish("hyphen-russian", { "tex/generic/hyph-utf8/loadhyph/loadhyph-ru.tex": "\\input ruhyphen.tex" }, {
  needs: ["hyphen-base", "ruhyphen"], execute: ["AddHyphen \tname=russian \tfile=loadhyph-ru.tex"],
});
repository.publish("ruhyphen", { "tex/generic/ruhyphen/ruhyphen.tex": "patterns" });
const basic = ["cm", "dvips", "hyphen-base", "hyphen-russian", "latex", "latexconfig", "ruhyphen"];
const archives = (names) => names.map((name) => name + ".tar.xz");
const list = ["texlive.tlpdb.xz", "texlive.tlpdb.sha512"];

/** Makes a folder with programs of ours and with a page, as `lake` and a release have them. */
function makePrograms(folder, more = []) {
  mkdirSync(path.join(folder, "bin"), { recursive: true });
  mkdirSync(path.join(folder, "web"));
  writeFileSync(path.join(folder, "web", "index.html"), "page");
  const names = ["typeproof", "leantex", "leanbib", "leanbiber", "leanindex", ...more];
  for (const name of names) copyFileSync(bin(name), path.join(folder, "bin", name));
}

makePrograms(path.dirname(programs), ["start", "fetch-latex"]);

/** Starts one of the programs in the folder. HOME is there, too, so none of them finds a TeX Live in the real one. */
const run = (program, ...options) => runIn(folder, path.join(programs, program), options);

function runIn(cwd, program, options, more = {}) {
  const { XDG_DATA_HOME, ...env } = process.env;
  const child = spawn(program, options, {
    cwd, env: { ...env, HOME: folder, ...more }, detached: true, stdio: ["ignore", "pipe", "pipe"],
  });
  let said = "";
  for (const stream of [child.stdout, child.stderr]) stream.on("data", (data) => (said += data));
  const ended = new Promise((resolve) => child.once("close", (code) => resolve({ code, said })));
  /** Waits until the program has said something, or has ended. */
  const says = async (words) => {
    while (!said.includes(words) && child.exitCode === null) await sleep(20);
    return said;
  };
  return { ended, says, stop: () => child.exitCode === null && process.kill(-child.pid, "SIGKILL") };
}

const fetchLatex = () => run("fetch-latex", "--repository", repository.address).ended;

/** What someone has been told about, without how far it was. */
const steps = (said) => [...new Set(said.trimEnd().split("\n").map((line) => line.replace(/, \d.*/, "")))];

/** The files in a folder. */
const filesIn = (folder) => readdirSync(folder, { recursive: true, withFileTypes: true })
  .filter((entry) => entry.isFile()).map((entry) => path.relative(folder, path.join(entry.parentPath, entry.name))).sort();

function removeAll() {
  for (const name of ["texlive", "texmf"]) rmSync(path.join(folder, name), { recursive: true, force: true });
}

function checkTree(name) {
  checkEqual(name, filesIn(place), [
    "release-texlive.txt",
    "texmf-dist/fonts/map/dvips/cm/cm.map",
    "texmf-dist/fonts/map/dvips/tetex/dvips35.map",
    "texmf-dist/fonts/map/dvips/tetex/ps2pk35.map",
    "texmf-dist/fonts/map/pdftex/updmap/pdftex.map",
    "texmf-dist/ls-R",
    "texmf-dist/tex/generic/config/language.dat",
    "texmf-dist/tex/generic/hyph-utf8/loadhyph/loadhyph-ru.tex",
    "texmf-dist/tex/generic/ruhyphen/ruhyphen.tex",
    "texmf-dist/tex/latex/base/latex.ltx",
    "texmf-dist/tex/latex/config/pdflatex.ini",
    "texmf-dist/tex/latex/config/xelatex.ini",
  ]);
  checkEqual("nothing is left of the work", readdirSync(path.join(folder, "texlive")), ["2026"]);
}

{
  const { code, said } = await fetchLatex();
  checkEqual("people hear what is being done", [code, steps(said)],
    [0, ["Downloading TeX Live's list of packages", "Downloading LaTeX from TeX Live 2026", "Unpacking LaTeX"]]);
  const [first, second, ...others] = repository.takeRequests();
  checkEqual("that is the basic scheme with the languages it lacks", [first, second, ...others.sort()], [...list, ...archives(basic)]);
  checkTree("the tree has every file that our programs can use");
  const fonts = read(place, "texmf-dist/fonts/map/pdftex/updmap/pdftex.map").match(/^[^%\n].*/gm);
  checkEqual("the font map has the maps that TeX Live turns on", fonts.map((line) => line.split(" ").slice(0, 2)),
    [["cmr10", "CMR10"], ["ptmr8r", "NimbusRomNo9L-Regu"]]);
  const listed = read(place, "texmf-dist/ls-R");
  const isListed = (file) => listed.includes(`./${path.dirname(file)}:\n${path.basename(file)}\n`);
  const all = filesIn(path.join(place, "texmf-dist")).filter((file) => file !== "ls-R");
  check("the list of files has them all", all.every(isListed), listed);
  mkdirSync(unfinished);
  checkEqual("the next time there is nothing to do", [await fetchLatex(), repository.takeRequests()],
    [{ code: 0, said: "" }, []]);
  checkTree("but to clean up");
}

{
  removeAll();
  const release = repository.hold("hyphen-base");
  const first = run("fetch-latex", "--repository", repository.address);
  const here = (name) => existsSync(path.join(unfinished, "archives", name));
  while (!archives(basic).every((name) => here(name) || name === "hyphen-base.tar.xz")) await sleep(20);
  await sleep(200);
  first.stop();
  await first.ended;
  release();
  check("a download that was cut short leaves no tree", !existsSync(place) && existsSync(unfinished));
  repository.takeRequests();
  truncateSync(path.join(unfinished, "archives", "cm.tar.xz"), 100);
  mkdirSync(path.join(unfinished, "tree/texmf-dist/tex"), { recursive: true });
  writeFileSync(path.join(unfinished, "tree/texmf-dist/tex/half.sty"), "half of i");
  const { code } = await fetchLatex();
  checkEqual("the next one goes on from there", [code, repository.takeRequests().sort()],
    [0, ["cm.tar.xz from 100", "hyphen-base.tar.xz", ...list].sort()]);
  checkTree("and makes the same tree");
}

{
  removeAll();
  publishLatex({ hash: "0".repeat(128) });
  const wrong = await fetchLatex();
  check(`an archive that is not the one in the list is refused: ${wrong.said.split("\n").at(-2)}`,
    wrong.code === 1 && !existsSync(place) && wrong.said.endsWith("the latex.tar.xz that TeX Live lists\n"));
  publishLatex();
  repository.takeRequests();
  const earlier = "half of an earlier version";
  writeFileSync(path.join(unfinished, "archives", "latex.tar.xz"), earlier);
  const { code } = await fetchLatex();
  checkEqual("the next try cannot go on with an earlier version, so it starts over", [code, repository.takeRequests()],
    [0, [...list, `latex.tar.xz from ${earlier.length}`, ...list, "latex.tar.xz"]]);
  checkTree("and the tree is complete");
}

const others = ["/usr/local/texlive", "/usr/share/texlive/texmf-dist", "/usr/share/texmf-dist"];
if (others.some((place) => existsSync(place))) console.log("skipped: what a first start does without TeX Live");
else {
  const mirror = ["--repository", repository.address];
  const formats = path.join(folder, ".lake", "build");
  const running = ["Typeproof is running at http://127.0.0.1:PORT", "Accounts and projects are in DATA"];

  /** What someone has been told, apart from the packages that the server installs meanwhile. */
  const plain = (said, data) => steps(said.replace(/127\.0\.0\.1:\d+/, "127.0.0.1:PORT").replace(data, "DATA"))
    .filter((line) => !line.startsWith("typeproof: installed the package "));

  /** Starts Typeproof and stops it once it runs and `isDone()`. Returns what it said. */
  async function start(options, isDone = () => true, program = path.join(programs, "typeproof"), cwd = folder, more = {}) {
    const typeproof = runIn(cwd, program, ["--port", "0", ...options], more);
    let said = await typeproof.says("Accounts and projects are in");
    const deadline = Date.now() + 60000;
    while (said.includes("Accounts and projects are in") && !isDone() && Date.now() < deadline) await sleep(20);
    typeproof.stop();
    ({ said } = await typeproof.ended);
    return said;
  }

  const data = path.join(folder, "typeproof-data");
  const hasXeLaTeX = () => existsSync(path.join(formats, "xelatex.fmt.sources"));
  const hasOutlines = () => existsSync(path.join(folder, "texmf/fonts/type1/public/cm-super/sfrm1000.pfb"));
  removeAll();
  repository.takeRequests();
  const first = plain(await start(mirror, () => hasXeLaTeX() && hasOutlines()), data);
  checkEqual("the first start gets LaTeX and builds it", first, ["Downloading TeX Live's list of packages",
    "Downloading LaTeX from TeX Live 2026", "Unpacking LaTeX", "Preparing LaTeX", ...running]);
  checkEqual("while people can start, it goes on with XeLaTeX and the large fonts", [hasXeLaTeX(), repository.takeRequests().at(-1)],
    [true, "cm-super.tar.xz"]);
  checkEqual("it does so once", [plain(await start(mirror), data), repository.takeRequests()], [running, []]);
  utimesSync(path.join(programs, "leantex"), new Date(), new Date(2030, 0));
  checkEqual("after an update it builds LaTeX again", [plain(await start(mirror), data), repository.takeRequests()],
    [["Preparing LaTeX", ...running], []]);

  removeAll();
  const [warning, ...rest] = plain(await start([...mirror, "--no-downloads"]), data);
  check(`without downloads it says what is missing: ${warning}`, warning.startsWith("typeproof: there is no LaTeX here"));
  checkEqual("and starts nevertheless", [rest, repository.takeRequests()], [running, []]);

  // What people download has the programs in a folder that an update replaces.
  const release = path.join(folder, "typeproof-0.1.0");
  makePrograms(release);
  const program = path.join(release, "bin", "typeproof");
  const elsewhere = path.join(folder, "elsewhere");
  mkdirSync(elsewhere);
  const contents = (folder) => readdirSync(folder).sort();
  const mac = process.platform === "darwin";
  const usual = path.join(folder, mac ? "Library/Application Support/Typeproof" : ".local/share/typeproof");
  checkEqual("a release keeps everything where the system has a place for it",
    [plain(await start(mirror, undefined, program, elsewhere), path.join(usual, "data")).slice(-2), contents(usual)],
    [running, ["data", "formats", "texlive", "texmf"]]);
  checkEqual("and nothing beside its programs or where it is started", [contents(release), contents(elsewhere)], [["bin", "web"], []]);
  const shared = path.join(folder, "shared");
  await start(mirror, undefined, program, elsewhere, { XDG_DATA_HOME: shared });
  checkEqual("people can have another place for what programs keep", contents(shared), ["typeproof"]);
  const own = path.join(folder, "own");
  await start([...mirror, "--home", own], undefined, program, elsewhere);
  checkEqual("or one for Typeproof alone", contents(own), ["data", "formats", "texlive", "texmf"]);
  rmSync(usual, { recursive: true });
  const said = await start(mirror, undefined, program);
  check(`it does not begin without the data of a checkout: ${said.split("\n")[0]}`,
    said.startsWith("The folder typeproof-data here has the accounts and projects of a Typeproof") && !existsSync(usual), said);

  await repository.stop();
  removeAll();
  const [, reason, ...others] = plain(await start(mirror), data);
  check(`without a network it says so: ${reason}`, /^typeproof: LaTeX could not be downloaded.*curl: .*connect/.test(reason));
  checkEqual("and Typeproof starts nevertheless", others, running);
}

for (const name of ["build-web", "typeproof"]) {
  const program = path.join(programs, name);
  writeFileSync(program, `#!/bin/sh\necho ${name} "$@"\n`);
  chmodSync(program, 0o755);
}
checkEqual("the start command makes the page first", (await run("start", "--port", "1").ended).said, "build-web\ntypeproof --port 1\n");

await repository.stop();
finish();
process.exit();
