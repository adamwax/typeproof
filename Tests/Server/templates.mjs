// What new projects start with: documents of our own, and examples from the documentation of packages, which come from a repository
// of our own here.
import { mkdirSync, readdirSync, writeFileSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish } from "./lib.mjs";
import { codec, Person, Server, temporaryFolder } from "./client.mjs";
import { Repository } from "./repository.mjs";

const folder = temporaryFolder();
const tree = path.join(folder, "packages");
const repository = await new Repository().start();

const conference = `%% bare_conf.tex
\\documentclass[conference]{IEEEtran}
\\usepackage{style/own}
\\begin{document}
\\input{parts/first}
\\includegraphics[width=2in]{figures/plot}
% \\includegraphics{figures/unused}
\\bibliography{IEEEabrv,refs}
\\end{document}
`;
const inFolder = (name, files) => Object.fromEntries(Object.entries(files).map(([file, content]) => [`doc/latex/${name}/${file}`, content]));
const ieee = {
  "bare_conf.tex": conference, "bare_jrnl.tex": "\\documentclass{IEEEtran}\n", "parts/first.tex": "First",
  "style/own.sty": "", "figures/plot.pdf": "%PDF", "figures/unused.pdf": "%PDF", "refs.bib": "@book{a}", "unused.bib": "",
  "IEEEtran_HOWTO.pdf": "%PDF", "README": "Read me", "bare_conf.pdf": "%PDF",
};
repository.publish("ieeetran", {}, { documentation: inFolder("ieeetran", ieee) });
const tagged = "%% ACM's\n\\DocumentMetadata{\n  tagging=on,\n  tagging-setup={math/setup=mathml-SE},\n}\n\\documentclass[sigconf]{acmart}\n";
repository.publish("acmart", {}, { documentation: inFolder("acmart", {
  // The one for journals has the name that it had before 2025.
  "samples/sigconf.tex": tagged, "samples/sample-acmsmall.tex": "\\documentclass[acmsmall]{acmart}\n",
}) });
// This one has another layout.
const annals = Object.fromEntries(Object.entries(inFolder("aomart", { "aomsample.tex": "\\documentclass{aomart}\n" }))
  .map(([file, content]) => [`texmf-dist/${file}`, content]));
repository.publish("aomart", {}, { documentation: annals });
repository.publish("aastex", {}, { hash: "0".repeat(128), documentation: inFolder("aastex", { "aastex701-sample.tex": "" }) });
repository.publish("mnras", {}, { documentation: inFolder("mnras", { "mnras_template.tex": { target: "/etc/passwd" } }) });
repository.publish("spie", {}, { documentation: inFolder("spie", { "article.tex": "version 1" }) });
repository.publish("jmlr", {}, { documentation: inFolder("jmlr", {
  "pmlr-sample.tex": "\\documentclass[pmlr]{jmlr}\n\\bibliography{jmlr-sample}\n", "pmlr-sample.bib": "@book{b}",
}) });
repository.publish("jacow", {}, { documentation: inFolder("jacow", {
  "jacow_latex_template.tex": "% !BIB program = biber\n% !TeX program = lualatex\n%\n\\documentclass{jacow}\n",
}) });
repository.publish("beamertheme-metropolis", {}, { documentation: inFolder("beamertheme-metropolis", {
  "demo.tex": "\\documentclass{beamer}\n\\usetheme{metropolis}\n",
}) });

mkdirSync(path.join(folder, "texmf"));
writeFileSync(path.join(folder, "texmf", "release-texlive.txt"), "TeX Live (https://tug.org/texlive) version 2026\n");
const server = await new Server(folder, ":", ["--repository", repository.address, "--packages", tree]).start();
const ada = await Person.register(server, "ada");
const offered = async (person = ada) => codec.readTemplates((await person.request("GET", "/api/templates")).body);
const start = (template, name = "Paper", person = ada) =>
  person.request("POST", `/api/projects/templates/${template}`, codec.textBody(name));

/** Starts a project from a template, and tells its main file and what is in it. Of a refusal, it tells the reason. */
async function started(template, name, person = ada) {
  const { status, body } = await start(template, name, person);
  if (status !== 201) return `${status} ${body.toString().trim()}`;
  const project = codec.readProject(body).id;
  const socket = await person.join(project);
  const { root } = await socket.next("root");
  await socket.close();
  const pathOf = (id) => {
    const { parent, name } = socket.tree.find((node) => node.id === id);
    return parent === null ? name : `${pathOf(parent)}/${name}`;
  };
  const files = [];
  for (const { id, kind } of socket.tree) {
    if (kind === "file") files.push([pathOf(id), (await person.request("GET", `/api/projects/${project}/files/${id}`)).body.toString()]);
  }
  return { main: pathOf(root), files: Object.fromEntries(files.sort()) };
}

{
  const list = await offered();
  checkEqual("the first choice is a short article", list[0], { id: "article", name: "Short article", group: "", about: "For notes, or a preprint on arXiv", isHere: true });
  checkEqual("each has an address of its own", new Set(list.map(({ id }) => id)).size, list.length);
  const groups = list.map(({ group }) => group);
  checkEqual("those of a kind are together", groups.filter((group, i) => group !== groups[i - 1]).length, new Set(groups).size);
  const ours = list.filter(({ isHere }) => isHere);
  check("the server has some, and the others have to be downloaded", 1 < ours.length && ours.length < list.length);
  for (const { id } of ours) {
    const { main, files } = await started(id, "R&D: 50% of {a_1}");
    const texts = Object.values(files).join("");
    check(`${id} starts a document, and leaves nothing to fill in`, /^\\documentclass/m.test(files[main]) && !/@(title|author)@/.test(texts), texts);
  }
  const article = (await started("article", " R&D: 50% ")).files["main.tex"];
  check("the name of the project is the title", article.includes("\\title{R\\&D: 50\\%}\n\\author{ada}\n"), article);
  const abroad = (await started("article", "Диссертация")).files["main.tex"];
  check("unless LaTeX has no letters for it", abroad.includes("\\title{Title}\n"), abroad);
  for (const [id, name] of [["chinese", "毕业论文（二）"], ["japanese", "卒業論文のメモ"], ["korean", "졸업 논문"]]) {
    const text = (await started(id, name)).files["main.tex"];
    check(`the one for ${id} has them`, text.includes(`\\title{${name}}\n`), text);
    const other = (await started("ams", name)).files["main.tex"];
    check(`and others do not have ${name}`, other.includes("\\title{Title}\n"), other);
  }
  checkEqual("nothing was downloaded for that", repository.takeRequests(), []);
}

{
  const release = repository.hold();
  const both = [started("ieee-conference"), started("ieee-journal")];
  setTimeout(release, 300);
  const [paper, journal] = await Promise.all(both);
  checkEqual("a project gets the example of a package, and the files that this needs", paper, { main: "bare_conf.tex",
    files: Object.fromEntries(["bare_conf.tex", "figures/plot.pdf", "parts/first.tex", "refs.bib", "style/own.sty"].map((name) => [name, ieee[name]])) });
  checkEqual("another example of the same package has its own", journal, { main: "bare_jrnl.tex", files: { "bare_jrnl.tex": ieee["bare_jrnl.tex"] } });
  checkEqual("both need one download", repository.takeRequests(), ["texlive.tlpdb.xz", "texlive.tlpdb.sha512", "ieeetran.doc.tar.xz"]);
  checkEqual("and are here after that", (await offered()).filter(({ id }) => id.startsWith("ieee")).map(({ isHere }) => isHere), [true, true]);
  await server.kill();
  await server.start();
  checkEqual("also after a restart", await started("ieee-conference"), paper);
  checkEqual("without another download", repository.takeRequests(), []);
}

for (const [what, id, first, rest, others] of [
  ["lines for tagged PDF", "acm-conference", "sigconf.tex of acmart in TeX Live 2026, without the lines for tagged PDF, which need LuaLaTeX.",
    "%% ACM's\n\\documentclass[sigconf]{acmart}\n"],
  ["a wish for LuaLaTeX", "jacow", "jacow_latex_template.tex of jacow in TeX Live 2026, without the line that asks for LuaLaTeX.",
    "% !BIB program = biber\n%\n\\documentclass{jacow}\n"],
  ["fonts that only XeLaTeX takes", "metropolis",
    "demo.tex of beamertheme-metropolis in TeX Live 2026, with a line that asks for XeLaTeX, which its fonts need.",
    "% !TeX program = xelatex\n\\documentclass{beamer}\n\\usetheme{metropolis}\n"],
  ["a wrong name", "pmlr", "pmlr-sample.tex of jmlr in TeX Live 2026, with the right name of its bibliography.",
    "\\documentclass[pmlr]{jmlr}\n\\bibliography{pmlr-sample}\n", { "pmlr-sample.bib": "@book{b}" }],
]) {
  checkEqual(`an example with ${what} is mended, which its first line says`, await started(id),
    { main: "main.tex", files: { "main.tex": `% ${first}\n${rest}`, ...others } });
}
checkEqual("an example is found by the name that it had in an earlier TeX Live", (await started("acm-journal")).main, "sample-acmsmall.tex");
checkEqual("and in an archive with the folder of the tree", (await started("annals")).main, "aomsample.tex");

{
  repository.publish("spie", {}, { documentation: inFolder("spie", { "article.tex": "version 2" }) });
  repository.takeRequests();
  checkEqual("what has changed since is found with the latest list", (await started("spie")).files, { "article.tex": "version 2" });
  checkEqual("which is downloaded again for that", repository.takeRequests(),
    ["spie.doc.tar.xz", "texlive.tlpdb.xz", "texlive.tlpdb.sha512", "spie.doc.tar.xz"]);
}

const projects = async () => codec.readAccount((await ada.request("GET", "/api/account")).body).projects.length;
const before = await projects();
for (const [what, id, reason] of [
  ["something else than TeX Live lists", "aas", /^422 This template could not be downloaded: what came from the mirror is not the aastex\.doc\.tar\.xz that TeX Live lists$/],
  ["a link in place of the example", "mnras", /^422 The documentation of mnras has no mnras_template\.tex any more\.$/],
  ["a package that is not listed", "quantum", /^422 This template could not be downloaded: TeX Live 2026 has none for quantumarticle$/],
  ["a template that does not exist", "nothing", /^422 There is no such template\.$/],
]) {
  const said = await started(id);
  check(`${what} is refused: ${said}`, reason.test(said));
}
checkEqual("so is a name that cannot be one", (await start("article", " ")).status, 422);
await repository.stop();
const said = await started("ejp");
check(`without a network it says so: ${said}`, /^422 This template could not be downloaded: curl: .*connect.*\. Is this server connected to the internet\?$/.test(said));
checkEqual("nothing is left of these", [await projects(), readdirSync(path.join(server.dataFolder, "unfinished")), readdirSync(path.join(tree, "tlpkg")).sort()],
  [before, [], ["doc", "index", "lock"]]);
const stranger = new Person(server, "eve");
checkEqual("strangers get neither the list nor a project", [(await stranger.request("GET", "/api/templates")).status, (await start("article", "Mine", stranger)).status],
  [401, 401]);
await server.kill();

{
  const folder = temporaryFolder();
  const documentation = path.join(folder, "texmf", "texmf-dist", "doc", "latex", "ieeetran");
  const latex = path.join(folder, "texmf", "texmf-dist", "tex", "latex", "base");
  for (const place of [documentation, latex]) mkdirSync(place, { recursive: true });
  writeFileSync(path.join(documentation, "bare_jrnl.tex"), ieee["bare_jrnl.tex"]);
  for (const name of ["article.cls", "letter.cls", "fontenc.sty", "geometry.sty"]) writeFileSync(path.join(latex, name), "");
  const offline = await new Server(folder).start();
  const ben = await Person.register(offline, "ben");
  checkEqual("without downloads, the choice is what this computer has", (await offered(ben)).map(({ id }) => id), ["article", "ieee-journal", "letter"]);
  checkEqual("a TeX Live with its documentation has the examples", await started("ieee-journal", "Paper", ben),
    { main: "bare_jrnl.tex", files: { "bare_jrnl.tex": ieee["bare_jrnl.tex"] } });
  checkEqual("the others are not to be had", await started("ieee-conference", "Paper", ben), "422 This server does not have the documentation of ieeetran.");
  await offline.kill();
}
finish();
