// Takes projects out of the server as zip files and puts them back in, with other programs on the other side.
// Needs zip, unzip and python3, which come with macOS.
import { execFileSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { chmodSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish, sleep } from "./lib.mjs";
import { codec, Editor, limitFileSize, Person, Server, temporaryFolder } from "./client.mjs";

const folder = temporaryFolder();
const server = await new Server(folder).start();
const ada = await Person.register(server, "ada");
const ben = await Person.register(server, "ben");

const run = (program, args, options = {}) => execFileSync(program, args, { cwd: folder, maxBuffer: 2 ** 30, ...options });

/** Runs a program in Python that writes the zip `out`. */
function python(code) {
  run("python3", ["-I", "-c", `import io, struct, sys, zipfile\nfrom zipfile import *\nout = "made.zip"\n${code}`]);
  return readFileSync(path.join(folder, "made.zip"));
}

/** What `zip` makes of the folder `name`. */
function zipped(name, ...options) {
  rmSync(path.join(folder, "zipped.zip"), { force: true });
  run("zip", ["-qr", ...options, "../zipped.zip", "."], { cwd: path.join(folder, name) });
  return readFileSync(path.join(folder, "zipped.zip"));
}

/** Puts files into a folder of its own, given as their paths and contents. */
function layOut(name, files) {
  for (const [file, content] of Object.entries(files)) {
    const place = path.join(folder, name, file);
    mkdirSync(file.endsWith("/") ? place : path.dirname(place), { recursive: true });
    if (!file.endsWith("/")) writeFileSync(place, content);
  }
  return path.join(folder, name);
}

const upload = (zip, name = "From a zip") => ada.request("POST", `/api/projects/zip?name=${encodeURIComponent(name)}`, zip);
const download = (project, person = ada) => person.request("GET", `/api/projects/${project}/zip`);

/** What is in a project, by path, with folders as null. The main file is there as `main`. */
async function read(project) {
  const socket = await ada.join(project);
  const { tree } = socket;
  socket.send("openDoc", "none");
  const next = await socket.until(() => socket.messages.shift());
  await socket.close();
  const pathOf = (id) => {
    const { parent, name } = tree.find((node) => node.id === id);
    return parent === null ? name : `${pathOf(parent)}/${name}`;
  };
  const found = {};
  for (const { id, kind } of tree) {
    const file = kind === "file" ? (await ada.request("GET", `/api/projects/${project}/files/${id}`)).body : null;
    found[pathOf(id)] = file?.toString("latin1") ?? null;
  }
  return { files: Object.fromEntries(Object.entries(found).sort()), main: next.root ? pathOf(next.root) : null };
}

async function make(zip) {
  const response = await upload(zip);
  if (response.status !== 201) return { refused: response.body.toString().trim() };
  return read(codec.readProject(response.body).id);
}

const latin = (text) => Buffer.from(text, "utf8").toString("latin1");
const old = Buffer.from("\\documentclass{article}\r\n\\usepackage[latin1]{inputenc} % \xdcber\r\n", "latin1");
const noise = randomBytes(300000);

{
  const project = await ada.createProject("Über “uns”; a/b 100%");
  await ada.share(project, ben, "viewer");
  const socket = await ada.join(project);
  const folders = [["f1", null, "figures"], ["f2", "f1", "drawn by hand"], ["f3", null, "empty"]];
  for (const [id, parent, name] of folders) {
    socket.send("changeTree", { create: { id, parent, name, kind: "folder" } });
    await socket.next("treeChanged");
  }
  await socket.close();
  const put = async (parent, name, content) => {
    const route = `/api/projects/${project}/files?name=${encodeURIComponent(name)}${parent ? `&parent=${parent}` : ""}`;
    return codec.readText((await ada.request("POST", route, content)).body);
  };
  const main = await put(null, "main.tex", "Hällo\r\n".repeat(5000));
  await put(null, "old.tex", old);
  await put(null, "nothing.tex", "");
  await put("f1", "plot.png", noise);
  await put("f2", "größe \u{1f600}\\.txt", "漢字");
  const editor = await Editor.open(ada, project, main);
  editor.insert(0, "% just typed\n");
  await editor.until(() => editor.isSynced);

  const response = await download(project, ben);
  checkEqual("a viewer gets a zip, named after the project",
    [response.status, response.headers.get("content-type"), response.headers.get("content-disposition")],
    [200, "application/zip", `attachment; filename*=UTF-8''${encodeURIComponent("Über “uns”; a/b 100%.zip")}`]);
  writeFileSync(path.join(folder, "ours.zip"), response.body);
  const expected = {
    "empty": null, "figures": null, "figures/drawn by hand": null,
    "figures/drawn by hand/größe \u{1f600}\\.txt": latin("漢字"), "figures/plot.png": noise.toString("latin1"),
    "main.tex": latin(`% just typed\n${"Hällo\n".repeat(5000)}`), "nothing.tex": "", "old.tex": old.toString("latin1"),
  };
  check("unzip finds nothing wrong with it", run("unzip", ["-t", "ours.zip"]).toString().includes("No errors detected"));
  const listed = JSON.parse(run("python3", ["-I", "-c", `import json, zipfile
zip = zipfile.ZipFile("ours.zip")
assert zip.testzip() is None
print(json.dumps({i.filename.rstrip("/"): None if i.is_dir() else zip.read(i).decode("latin-1") for i in zip.infolist()}))`]));
  checkEqual("Python reads the same files and folders from it", Object.entries(listed).sort(), Object.entries(expected).sort());
  const all = expected["main.tex"].length + noise.length;
  check(`it is smaller than the files (${response.body.length} bytes for ${all})`, response.body.length < 0.9 * all);
  checkEqual("the project comes back the same", await make(response.body), { files: expected, main: "main.tex" });
  const file = await ada.request("GET", `/api/projects/${project}/files/${await put(null, "a b+c.txt", "x")}`);
  checkEqual("a file is downloaded under its own name", file.headers.get("content-disposition"),
    "attachment; filename*=UTF-8''a%20b%2Bc.txt");

  const [upload] = readdirSync(path.join(server.dataFolder, "projects", project, "uploads"));
  const hidden = path.join(server.dataFolder, "projects", project, "uploads", upload);
  chmodSync(hidden, 0);
  if (process.getuid() !== 0) {
    check("a download that the server cannot finish is not taken for the whole zip",
      await download(project).then(() => false, (error) => error.message.includes("terminated")));
  }
  chmodSync(hidden, 0o644);
  checkEqual("the server goes on after that", (await download(project)).status, 200);
  await editor.socket.close();
}
{
  const none = await ada.createProject("Nothing");
  checkEqual("a project without files comes back the same", await make((await download(none)).body), { files: {}, main: null });
  const within = await make(python(`with ZipFile(out, "w") as zip:
  zip.writestr("outer/inner/main.tex", "one")
  zip.writestr("outer/inner/part/two.tex", "two")`));
  const { id } = codec.readProject((await upload(readFileSync(path.join(folder, "made.zip")))).body);
  checkEqual("a project that is all in one folder comes back the same", await make((await download(id)).body), within);

  // In the zip there is one more folder around them, and that of a folder ends in a slash.
  const long = await ada.createProject("Long paths");
  const socket = await ada.join(long);
  for (const [id, parent, name, kind] of [
    ["f1", null, "a".repeat(249), "folder"], ["f2", "f1", "b".repeat(250), "folder"], ["f3", "f1", "c".repeat(250), "file"],
  ]) {
    socket.send("changeTree", { create: { id, parent, name, kind } });
    await socket.next("treeChanged");
  }
  await socket.close();
  const [top, one, other] = ["a", "b", "c"].map((letter, index) => letter.repeat(index ? 250 : 249));
  checkEqual("the longest paths come back the same", (await make((await download(long)).body)).files,
    { [top]: null, [`${top}/${one}`]: null, [`${top}/${other}`]: "" });
}

{
  const files = {
    "paper/main.tex": "\\documentclass{article}\n", "paper/old.tex": old, "paper/figures/plot.png": noise,
    "paper/long.txt": "all work and no play ".repeat(20000), "paper/empty/": null, "paper/Ünïcode ß.txt": "x",
    "paper/.gitignore": "*.log\n",
  };
  layOut("theirs", files);
  const expected = {
    files: Object.fromEntries([["figures", null], ...Object.entries(files).map(([file, content]) =>
      [file.replace(/^paper\/|\/$/g, ""), content && Buffer.from(content).toString("latin1")])].sort()),
    main: "main.tex",
  };
  for (const [name, zip] of [
    ["zip", () => zipped("theirs")],
    ["zip, without compressing", () => zipped("theirs", "-0")],
    ["zip, writing to a pipe", () => run("zip", ["-qr", "-", "paper"], { cwd: path.join(folder, "theirs") })],
    ["Python", () => python(`import shutil; shutil.make_archive("made", "zip", "theirs")`)],
    ["Python, writing to a pipe", () => python(`import os
class Pipe(io.RawIOBase):
  def __init__(self): self.all = b""
  def writable(self): return True
  def write(self, data): self.all += bytes(data); return len(data)
pipe = Pipe()
with ZipFile(pipe, "w", ZIP_DEFLATED) as zip:
  for at, folders, files in os.walk("theirs"):
    for name in folders + files: zip.write(os.path.join(at, name), os.path.relpath(os.path.join(at, name), "theirs"))
open(out, "wb").write(pipe.all)`)],
    ["Python, as for files of many gigabytes", () => python(`import shutil
zipfile.ZIP64_LIMIT = zipfile.ZIP_FILECOUNT_LIMIT = 0
shutil.make_archive("made", "zip", "theirs")`)],
    ["macOS, imitated", () => python(`import shutil
shutil.make_archive("made", "zip", "theirs")
with ZipFile(out, "a") as zip:
  for name in ["__MACOSX/", "__MACOSX/paper/", "__MACOSX/paper/._main.tex", "__MACOSX/._paper", "paper/.DS_Store", "paper/Icon\\r"]: zip.writestr(name, "x")`)],
    ["someone who uses Git", () => python(`import shutil
shutil.make_archive("made", "zip", "theirs")
with ZipFile(out, "a") as zip:
  for name in ["paper/.git/", "paper/.git/config", "paper/.git/objects/0b/ff", "paper/figures/.git"]: zip.writestr(name, "x")`)],
    ...process.platform === "darwin" ? [["macOS", () => {
      writeFileSync(path.join(folder, "theirs/paper/.DS_Store"), "x");
      run("xattr", ["-w", "note", "for the Finder", "theirs/paper/main.tex"]);
      run("ditto", ["-ck", "--sequesterRsrc", "--keepParent", "theirs/paper", "ditto.zip"]);
      return readFileSync(path.join(folder, "ditto.zip"));
    }]] : [],
  ]) checkEqual(`a zip by ${name} gives a project with what was in it`, await make(zip()), expected);
}
{
  const names = async (...lines) => Object.keys((await make(python(`with ZipFile(out, "w") as zip:\n  ${lines.join("\n  ")}`))).files);
  checkEqual("a name in the characters of old PCs is read", await names(
    `zip.writestr("X.txt", "x")`, `zip.writestr("dir/x.txt", "x")`).then(() => {
    const zip = readFileSync(path.join(folder, "made.zip"));
    return Buffer.from(zip.toString("latin1").replaceAll("X.txt", "\x9a.txt"), "latin1");
  }).then(make).then(({ files }) => Object.keys(files)), ["dir", "dir/x.txt", "Ü.txt"]);
  checkEqual("backslashes from Windows are taken for slashes", await names(
    `for name in ["a\\\\b.txt", "a\\\\c\\\\d.txt"]:`, `  info = ZipInfo("x"); info.filename = name; info.create_system = 0; zip.writestr(info, "x")`),
  ["b.txt", "c", "c/d.txt"]);
  checkEqual("a letter and its mark are put together, which a Mac may keep apart", await names(
    `zip.writestr("U\\u0308ber uns/Vie\\u0323\\u0302t.txt", "x"); zip.writestr("x.txt", "x")`),
  ["x.txt", "\u00dcber uns", "\u00dcber uns/Vi\u1ec7t.txt"]);
  const link = (file, target) => `info = ZipInfo(${JSON.stringify(file)}); info.external_attr = 0o120777 << 16; zip.writestr(info, ${JSON.stringify(target)})`;
  const linked = await make(python(`with ZipFile(out, "w") as zip:
  zip.writestr("cv.cls", "class")
  ${link("examples/cv.cls", "../cv.cls")}
  ${link("letters/./old/cv.cls", "../../examples/cv.cls")}`));
  checkEqual("a link to a file in the zip becomes a copy of it", linked.files["letters/old/cv.cls"], "class");
  for (const [name, file, target] of [["to a folder", "a", "b"], ["to nothing", "a", "c.tex"], ["in a circle", "a", "a"], ["to the disk", "a", "/etc/passwd"]]) {
    const { status, body } = await upload(python(`with ZipFile(out, "w") as zip:
  zip.writestr("b/x.tex", "x")
  ${link(file, target)}`));
    check(`a link ${name} is refused`, status === 422 && /link instead of a file: a\./.test(body), `${status} ${body}`);
  }
  checkEqual("a comment at the end and dots in paths do no harm", await names(
    `zip.comment = b"PK\\x05\\x06" * 9`, `zip.writestr("./a//b/./c.txt", "x"); zip.writestr("d.txt", "x"); zip.writestr("./", "")`),
  ["a", "a/b", "a/b/c.txt", "d.txt"]);
}

for (const [name, files, main] of [
  ["main.tex at the top comes first", { "main.tex": "", "a.tex": "\\documentclass{a}" }, "main.tex"],
  ["the only file that starts a document", { "a.tex": "text", "paper.tex": " \\documentclass{a}", "sub/main.tex": "" }, "paper.tex"],
  ["also in a folder", { "readme.txt": "\\documentclass{a}", "src/ms.TEX": old }, "src/ms.TEX"],
  ["but one at the top before any in a folder", { "z.tex": "\\documentclass{a}", "figures/f.tex": "\\documentclass{standalone}" }, "z.tex"],
  ["the longest of two", { "a.tex": "\\documentclass{a}\\begin{document}", "b.tex": "\\documentclass{a}\\begin{document}b" }, "b.tex"],
  ["nothing if none does", { "a.tex": "% \\documentclass{a}\n\\section{A}", "b.tex": "b" }, null],
  ["the one that a latexmkrc names, before all others",
    { "main.tex": "\\documentclass{a}", "paper.tex": "\\input{setup}", latexmkrc: "@default_files = ('paper');" }, "paper.tex"],
  ["or the first of them that starts a document",
    { "main.tex": "", "a.tex": "", "b.tex": "\\documentclass{a}", ".latexmkrc": "@default_files = ('no.tex', 'a.tex', 'b.tex');" }, "b.tex"],
]) {
  const zip = python(`with ZipFile(out, "w") as zip:\n${Object.entries(files).map(([file, content]) =>
    `  zip.writestr(${JSON.stringify(file)}, bytes.fromhex("${Buffer.from(content).toString("hex")}"))`).join("\n")}`);
  checkEqual(`the main file: ${name}`, (await make(zip)).main, main);
}

{
  const listing = () => [readdirSync(path.join(server.dataFolder, "projects")).length,
    existsSync(path.join(server.dataFolder, "unfinished")) ? readdirSync(path.join(server.dataFolder, "unfinished")) : []];
  const projects = async () => codec.readAccount((await ada.request("GET", "/api/account")).body).projects.length;
  const before = [...listing(), await projects()];
  layOut("odd", { "main.tex": "secret ".repeat(100), "figures/x.pdf": "x" });
  symlinkSync("../good.tex", path.join(folder, "odd", "link.tex"));
  const plain = (lines) => python(`with ZipFile(out, "w", ZIP_DEFLATED) as zip:\n  zip.writestr("good.tex", "good")\n  ${lines}`);
  /** Changes a number in the last item of the list. */
  const patched = (offset, bytes, value, lines = `zip.writestr("last.tex", "last " * 1000)`) => {
    const zip = plain(lines);
    zip.writeUIntLE(value, zip.lastIndexOf("PK\x01\x02", undefined, "latin1") + offset, bytes);
    return zip;
  };
  const many = `for i in range(6000): zip.writestr(f"{i}.txt", "")`;
  const zeros = (count, megabytes) => `for i in range(${count}): zip.writestr(f"{i}.txt", bytes(${megabytes} << 20))`;
  for (const [name, zip, reason] of [
    ["something else", Buffer.from("%PDF-1.7".repeat(100)), /^That is not a zip file\.$/],
    ["nothing", Buffer.alloc(0), /^That is not a zip file\.$/],
    ["a zip that ends early", plain(`zip.writestr("x", "x" * 99)`).subarray(0, 150), /^That is not a zip file\.$/],
    ["a zip that begins late", plain(`zip.writestr("x", "x" * 99)`).subarray(20), /^The zip is damaged/],
    ["an encrypted zip", zipped("odd", "-P", "word"), /^The zip is encrypted\./],
    ["a zip with a link that leads out", zipped("odd", "-y"), /link.*: link\.tex\./],
    ["an absolute path", plain(`zip.writestr("/etc/passwd", "x")`), /outside of the project: \/etc\/passwd$/],
    ["a path on a drive", plain(`info = ZipInfo("x"); info.filename = "C:\\\\x"; info.create_system = 0; zip.writestr(info, "x")`), /outside.*: C:\\x$/],
    ["a path that leads out", plain(`zip.writestr("a/../../x.tex", "x")`), /outside.*: a\/\.\.\/\.\.\/x\.tex$/],
    ["a path that leads out later", plain(`zip.writestr("a/..", "x")`), /outside.*: a\/\.\.$/],
    ["a path that is too long", plain(`zip.writestr("a/" * 300 + "x", "x")`), /too long/],
    ["two files of one name", plain(`import warnings; warnings.simplefilter("ignore"); zip.writestr("good.tex", "x")`), /same name: good\.tex$/],
    ["two files whose names look the same", plain(`zip.writestr("U\\u0308.tex", "x"); zip.writestr("\\u00dc.tex", "x")`), /same name: \u00dc\.tex$/],
    ["a name with a line end", plain(`zip.writestr("a\\nb.tex", "x")`), /called "a\\nb\.tex"\. A name cannot contain a line end/],
    ["a file where a folder is", plain(`zip.writestr("good.tex/x", "x")`), /same name: good\.tex\/$/],
    ["a file larger than it says", patched(24, 4, 100), /damaged: last\.tex/],
    ["a file smaller than it says", patched(24, 4, 6000), /damaged: last\.tex/],
    ["a file that is not what it was", patched(16, 4, 1), /damaged: last\.tex/],
    ["a file in another format", patched(10, 2, 12), /unusual way: last\.tex/],
    ["a file from behind the end", patched(42, 4, 10 ** 8), /damaged: last\.tex/],
    ["a list from behind the end", patched(28, 2, 60000), /^The zip is damaged\.$/],
    ["too many files", plain(many), /more than 5000 files/],
    ["too many folders", plain(`for i in range(50): zip.writestr(f"{i}/" * 100 + "x", "")`), /more than 5000 files/],
    ["a file that is too large", plain(zeros(1, 65)), /larger than 64 MB: 0\.txt$/],
    ["files that are too large together", plain(zeros(9, 60)), /larger than 512 MB together/],
    ["a gigabyte that says it is 1000 bytes", patched(24, 4, 1000, zeros(1, 1000)), /damaged: 0\.txt/],
  ]) {
    const started = performance.now();
    const { status, body } = await upload(zip);
    const took = Math.round(performance.now() - started);
    check(`${name} is refused in ${took} ms: ${body.toString().trim().slice(0, 90)}`,
      status === 422 && reason.test(body.toString().trim()) && took < 5000, `${status} ${body}`);
  }
  checkEqual("a name that cannot be one is refused, too", (await upload(plain("pass"), " ")).status, 422);
  checkEqual("nothing is left of any of them", [...listing(), await projects()], before);
  const large = await upload(Buffer.alloc(257 * 2 ** 20));
  checkEqual("a zip that is too large is not even read", [large.status, large.body.toString()],
    [413, "That is too large. This server takes up to 256 MB.\n"]);
}

{
  const zip = python(`import os
with ZipFile(out, "w") as zip:
  for i in range(3000): zip.writestr(f"{i}.txt", os.urandom(20000))`);
  checkEqual("a zip with many files goes in", (await upload(zip)).status, 201);
  const count = readdirSync(path.join(server.dataFolder, "projects")).length;
  const unfinished = path.join(server.dataFolder, "unfinished");
  /** How many files and folders of a new project are there while it is being put together. */
  const laidOut = () => { try { return readdirSync(unfinished, { recursive: true }).length; } catch { return 0; } };
  let cut = 0;
  for (const files of [1, 800, 1600, 2400, 3000]) {
    let answered = false;
    const lost = upload(zip).then(() => { answered = true; }, () => { cut += 1; });
    while (!answered && laidOut() < files) await sleep(1);
    await server.kill();
    await lost;
    await server.start();
  }
  check(`the server was killed during ${cut} of 5 more`, cut > 3);
  const names = codec.readAccount((await ada.request("GET", "/api/account")).body).projects.length;
  const after = readdirSync(path.join(server.dataFolder, "projects")).length;
  // The last one may have been done when nobody had heard of it yet.
  check("each of them is there as a whole or not at all", [5 - cut, 6 - cut].includes(after - count) && !existsSync(unfinished),
    `${after - count} more, ${cut} cut`);
  check("and all projects in the list can be opened", names === after || names + 1 === after);
}

await server.kill();

{
  const space = 200 * 1024;
  const full = await new Server(temporaryFolder(), limitFileSize(space)).start();
  const person = await Person.register(full, "ada");
  const send = async (size, name) => {
    const zip = python(`with ZipFile(out, "w", ZIP_DEFLATED) as zip:\n  zip.writestr("a.tex", "a")\n  zip.writestr("${name}", ${
      name.endsWith(".png") ? "bytes" : `b"x" *`}(${size}))`);
    return (await person.request("POST", "/api/projects/zip?name=Large", zip)).status;
  };
  for (const name of ["plot.png", "text.tex"]) {
    const got = [];
    for (const size of [space + 1, space + 100, space + 10 ** 6]) got.push(await send(size, name));
    checkEqual(`${name} does not fit on the disk by a little or a lot, and no project is made without its end`, got, [500, 500, 500]);
  }
  checkEqual("a file that just fits is taken", await send(space, "plot.png"), 201);
  checkEqual("only that project is there", [readdirSync(path.join(full.dataFolder, "projects")).length,
    readdirSync(path.join(full.dataFolder, "unfinished")),
    codec.readAccount((await person.request("GET", "/api/account")).body).projects.length], [1, [], 1]);
  await full.kill();
}
finish();
