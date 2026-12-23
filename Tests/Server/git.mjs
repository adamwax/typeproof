// Lets the real `git` clone projects, pull and push, while people work on them in the browser.
// `--minutes N` has two people push and one type for that long at the end.
import { randomBytes } from "node:crypto";
import { chmodSync, cpSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, symlinkSync, writeFileSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish, root, sleep } from "./lib.mjs";
import { codec, Editor, limitFileSize, Person, Server, temporaryFolder } from "./client.mjs";
import { addressOf, Clone, filesOf, folder, run } from "./clone.mjs";

const server = await new Server(folder).start();
const [ada, ben, carol] = await Promise.all(["ada", "ben", "carol"].map((name) => Person.register(server, name)));

/** The address that the page shows. */
const shownTo = (person, project) => `${person.server.address.replace("//", `//${person.name}@`)}/git/${project}/thesis`;

/** Someone who has a project open in the browser. */
class Page {
  static async open(person, project) {
    return Object.assign(new Page(), { person, project, socket: await person.join(project), editors: [], made: 0 });
  }

  /** The files and folders as this page knows them by now. */
  get tree() {
    for (const { treeChanged } of this.socket.messages.splice(0)) if (treeChanged) this.#follow(treeChanged.change);
    return this.socket.tree;
  }

  #follow({ create, rename, move, delete: gone }) {
    const { tree } = this.socket;
    const at = (id) => tree.find((node) => node.id === id);
    if (create) tree.push({ parent: null, kind: "file", ...create });
    if (rename) at(rename.id).name = rename.name;
    if (move) at(move.id).parent = move.parent ?? null;
    if (gone) {
      const isGone = (node) => node !== undefined && (node.id === gone.id || isGone(at(node.parent)));
      tree.splice(0, tree.length, ...tree.filter((node) => !isGone(node)));
    }
  }

  find(place) {
    const { tree } = this;
    return place.split("/").reduce((parent, name) =>
      tree.find((node) => node.name === name && node.parent === (parent?.id ?? null)), null);
  }

  async change(change) {
    void this.tree;
    this.socket.send("changeTree", change);
    await this.socket.until(() =>
      this.socket.messages.find(({ treeChanged, failed }) => failed || treeChanged?.author === this.person.name));
  }

  async create(place, kind = "file") {
    const parts = place.split("/");
    const name = parts.pop();
    const parent = parts.length ? this.find(parts.join("/")).id : null;
    const id = `${this.person.name}-${(this.made += 1)}-${Date.now()}`;
    await this.change({ create: { id, parent, name, kind } });
    return id;
  }

  async edit(place) {
    const editor = await Editor.open(this.person, this.project, this.find(place).id);
    this.editors.push(editor);
    return editor;
  }

  async close() {
    for (const { socket } of [...this.editors, this]) await socket.close();
  }
}

/** Types into a file, and waits until the server has it. */
async function type(editor, position, text) {
  editor.insert(position, text);
  await editor.until(() => editor.isSynced);
}

/** Checks that a clone, once it has pulled, has the files of the project and is a sound repository. */
async function checkSame(name, clone, project, person = ada) {
  const pulled = await clone.git("pull");
  check(`${name}: git pull works`, pulled.status === 0, pulled.out);
  checkEqual(`${name}: the files are the same`, await clone.files(), await filesOf(person, project));
  const status = await clone.git("status", "--porcelain");
  checkEqual(`${name}: nothing is left to commit`, status.out, "");
  const checked = await clone.git("fsck", "--strict", "--full", "--no-dangling");
  checkEqual(`${name}: git finds no mistakes`, [checked.status, checked.out], [0, ""]);
}

const paper = ["\\documentclass{article}", "\\begin{document}", "First.", "", "Second.", "", "Third.", "", "Fourth.",
  "\\end{document}", ""].join("\n");

// Cloning and pulling.

const thesis = await ada.createProject("My thesis");
await ada.share(thesis, ben, "editor");
await ada.share(thesis, carol, "viewer");
const picture = randomBytes(300000);
await ada.upload(thesis, "main.tex", paper);
await ada.upload(thesis, "figure one.png", picture);
const page = await Page.open(ada, thesis);
await page.create("chapters", "folder");
await page.create("chapters/Übersicht.tex");
await page.create("nothing", "folder");
await page.create(".gitignore");
const main = await page.edit("main.tex");
const benPage = await Page.open(ben, thesis);
const chapter = await benPage.edit("chapters/Übersicht.tex");
await type(main, 0, "% Ada's paper\n");
await type(chapter, 0, "Zusammenfassung 😀\n");

const adaClone = await Clone.of(ada, thesis, "ada");
check("git clone works", adaClone.said.status === 0, adaClone.said.out);
checkEqual("the clone has all files", await adaClone.files(), await filesOf(ada, thesis));
check("a picture is the same, byte for byte", readFileSync(path.join(adaClone.folder, "figure one.png")).equals(picture));
checkEqual("the branch is called main", (await adaClone.git("branch", "--show-current")).out, "main\n");
checkEqual("each version is a commit by whoever wrote it", await adaClone.log("%an <%ae> %s", "--reverse"), [
  "ada <ada@typeproof> Add 3 files", "ada <ada@typeproof> Edit main.tex", "ben <ben@typeproof> Add chapters/Übersicht.tex"]);
checkEqual("git pull finds nothing new", (await adaClone.git("pull")).out, "Already up to date.\n");
await checkSame("after a clone", adaClone, thesis);

const before = (await adaClone.log("%H"))[0];
await type(chapter, 0, "Kapitel 1\n");
await page.change({ rename: { id: page.find("figure one.png").id, name: "figure.png" } });
await page.change({ delete: { id: page.find("nothing").id } });
await checkSame("after more work", adaClone, thesis);
checkEqual("only the new versions are new", await adaClone.log("%an %s", `${before}..`, "--reverse"), [
  "ben Edit chapters/Übersicht.tex", "ada Rename figure one.png to figure.png"]);

const viewed = await Clone.of(carol, thesis, "carol");
check("a viewer can clone", viewed.said.status === 0, viewed.said.out);
const shallow = await Clone.of(carol, thesis, "shallow", "--depth", "1");
checkEqual("git clone --depth 1 brings one commit", (await shallow.log("%s")).length, 1);
await checkSame("a clone of depth 1", shallow, thesis);
const deeper = await shallow.git("fetch", "--deepen", "1");
check("git fetch --deepen says that the server cannot do that", deeper.status !== 0 && deeper.out.includes("Server does not support --deepen"), deeper.out);
await shallow.git("fetch", "--depth", "2");
checkEqual("git fetch --depth 2 brings one more", (await shallow.log("%s")).length, 2);
await shallow.git("fetch", "--unshallow");
checkEqual("git fetch --unshallow brings the others", await shallow.log("%H"), await adaClone.log("%H"));
const copied = codec.readProject((await carol.request("POST", `/api/projects/${thesis}/copy`, codec.textBody("Mine"))).body).id;
const copy = await Clone.of(carol, copied, "copy");
checkEqual("a copy of the project starts with one commit", await copy.log("%an %s"), ["carol Add 4 files"]);
await checkSame("a clone of the copy", copy, copied, carol);

// Pushing.

adaClone.write("main.tex", adaClone.read("main.tex").replace("Second.", "Second, by Ada."));
await adaClone.commit("Say who wrote it");
let said = await adaClone.git("push");
check("git push works", said.status === 0, said.out);
await main.until(() => main.text.includes("Second, by Ada."));
check("whoever has the file open sees it", main.text === adaClone.read("main.tex"));
checkEqual("git pull finds nothing new after a push", (await adaClone.git("pull")).out, "Already up to date.\n");
checkEqual("the commit is the one that was pushed", await adaClone.log("%an <%ae> %s", "-1"),
  ["Ada <ada@example.org> Say who wrote it"]);

// Ben types while Ada pushes. She has not pulled what he wrote.
await type(main, 0, "% one more line\n");
const benMain = await benPage.edit("main.tex");
await type(benMain, benMain.text.indexOf("Fourth."), "Ben: ");
adaClone.write("main.tex", adaClone.read("main.tex").replace("First.", "First, by Ada."));
await adaClone.commit("Change another line");
said = await adaClone.git("push");
check("a push works although others have typed", said.status === 0, said.out);
await main.until(() => main.text.includes("First, by Ada."));
check("both changes are there", ["% one more line\n", "First, by Ada.", "Ben: Fourth."].every((text) => main.text.includes(text)));
checkEqual("the list of projects says that Ada changed this one last",
  codec.readAccount((await ben.request("GET", "/api/account")).body).projects.find(({ id }) => id === thesis).changed.user, "ada");
await checkSame("after a push beside others", adaClone, thesis);
checkEqual("what others wrote follows the push as one commit", await adaClone.log("%an %s", "-2"),
  ["ada Edit main.tex", "Ada Change another line"]);
check("that commit names both of them", (await adaClone.log("%b", "-1")).includes("Co-authored-by: ben <ben@typeproof>"));

// The same line.
await type(benMain, benMain.text.indexOf("Third."), "Ben: ");
adaClone.write("main.tex", adaClone.read("main.tex").replace("Third.", "Third, by Ada."));
await adaClone.commit("Change the third line");
said = await adaClone.git("push");
check("a push that changes the same line is refused", said.status !== 0 && said.out.includes("(fetch first)"), said.out);
check("it says who changed what", said.out.includes("remote: ben changed main.tex near line 9, and this push changes that place too."), said.out);
said = await adaClone.git("pull");
check("git pull shows the conflict", said.status !== 0 && said.out.includes("CONFLICT (content): Merge conflict in main.tex"), said.out);
adaClone.write("main.tex", adaClone.read("main.tex").replace(/<<<<<<<[^]*>>>>>>> .*\n/, "Third, by both.\n"));
await adaClone.commit("Merge");
said = await adaClone.git("push");
check("a push works once the conflict is solved", said.status === 0, said.out);
await checkSame("after a conflict", adaClone, thesis);

await page.close();
await benPage.close();

// Whoever follows a PDF sees what is pushed.

{
  const watched = await ada.createProject("Watched");
  const text = "put main.sought; main.tex; plot.png; later.tex\npdf made\nsay first\n";
  const root = await ada.upload(watched, "main.tex", text);
  await ada.upload(watched, "plot.png", randomBytes(5000));
  const clone = await Clone.of(ada, watched, "watched");
  const follower = await ada.join(watched);
  const compiled = () =>
    follower.until(() => follower.messages.splice(0).find((message) => message.compiled)?.compiled, "a compile");
  follower.send("follow", root);
  await compiled();
  for (const [what, name, content] of [
    ["a text", "main.tex", text.replace("first", "second")],
    ["another picture", "plot.png", randomBytes(5000)],
    ["a file that was missing", "later.tex", "One.\n"],
  ]) {
    clone.write(name, content);
    await clone.commit("Change " + name);
    await clone.git("push");
    const { log } = await compiled();
    check("the server compiles by itself after a push of " + what, log.includes("say second: second"), log);
  }
  await follower.close();
}

// A clone has the text as the PDF shows it, with all that people suggest. It never had the words that they have struck out.

{
  const reviewed = await ada.createProject("Reviewed");
  await ada.share(reviewed, ben, "commenter");
  const root = await ada.upload(reviewed, "main.tex", paper);
  const clone = await Clone.of(ada, reviewed, "reviewed");
  const reviewer = await ben.join(reviewed);
  reviewer.send("openDoc", root);
  await reviewer.next("snapshot");
  const op = [{ retain: paper.indexOf("Second.") }, { delete: 7 }, { insert: "Another." }];
  reviewer.send("submit", root, 1, { op, suggest: "1" });
  await reviewer.next("accepted");
  await checkSame("after a suggestion", clone, reviewed);
  checkEqual("it is a commit by whoever suggests it", await clone.log("%an %s", "-1"), ["ben Edit main.tex"]);
  clone.write("main.tex", clone.read("main.tex").replace("First.", "First of all.").replace("Another.", "Another. By Ada."));
  await clone.commit("Write around it");
  said = await clone.git("push");
  check("a push works beside a suggestion", said.status === 0, said.out);
  await reviewer.next("remote");
  reviewer.send("openDoc", root);
  const { review } = (await reviewer.next("snapshot")).snapshot;
  checkEqual("and leaves it there", review.map(({ struck, by, added }) => [struck ?? "", by?.author, added?.author]),
    [["", undefined, undefined], ["Second.", "ben", undefined], ["", undefined, "ben"]]);
  reviewer.send("reject", root, [{ author: "ben", name: "1" }]);
  await reviewer.next("remote");
  checkEqual("without it, the file has what was pushed and the words from before", (await filesOf(ada, reviewed))["main.tex"],
    paper.replace("First.", "First of all.").replace("Second.", "Second. By Ada."));
  await checkSame("after somebody has taken it back", clone, reviewed);
  await reviewer.close();
}

// Renaming, moving, deleting and replacing, while others work in the same files.

const works = await ada.createProject("Works");
await ada.share(works, ben, "editor");
for (const [name, content] of [["main.tex", paper], ["old.tex", "One.\nTwo.\nThree.\nFour.\n"], ["gone.tex", "Not needed.\n"],
  ["plot.png", randomBytes(5000)]]) await ada.upload(works, name, content);
const worksPage = await Page.open(ben, works);
const moved = await worksPage.edit("old.tex");
const worksClone = await Clone.of(ada, works, "works");
await type(moved, 0, "Ben writes here.\n");
mkdirSync(path.join(worksClone.folder, "parts"));
await worksClone.git("mv", "old.tex", "parts/new.tex");
worksClone.write("parts/new.tex", "One.\nTwo.\nThree.\nFour, by Ada.\n");
rmSync(path.join(worksClone.folder, "gone.tex"));
worksClone.write("plot.png", randomBytes(6000));
worksClone.write("tools/build.sh", "#!/bin/sh\nlatexmk\n");
chmodSync(path.join(worksClone.folder, "tools/build.sh"), 0o755);
worksClone.write(".latexmkrc", "$pdf_mode = 1;\n");
await worksClone.commit("Tidy up");
said = await worksClone.git("push");
check("a push renames, deletes, replaces and adds files", said.status === 0, said.out);
await moved.until(() => moved.text.includes("by Ada"));
await worksPage.socket.until(() => worksPage.find("parts/new.tex"));
checkEqual("whoever writes in a file that is renamed goes on writing in it", [moved.text, worksPage.find("parts/new.tex").id],
  ["Ben writes here.\nOne.\nTwo.\nThree.\nFour, by Ada.\n", moved.doc]);
await checkSame("after files were renamed", worksClone, works);
const script = await worksPage.edit("tools/build.sh");
await type(script, script.text.length, "exit 0\n");
await checkSame("after a program was edited", worksClone, works);
check("a program stays one", (await worksClone.git("ls-files", "-s", "tools/build.sh")).out.startsWith("100755"));

await type(await worksPage.edit("main.tex"), 0, "% Ben needs this.\n");
await worksClone.git("rm", "-q", "main.tex");
await worksClone.commit("Delete it");
said = await worksClone.git("push");
check("a file that someone has changed is not deleted",
  said.out.includes("remote: ben changed main.tex, and this push deletes it."), said.out);
await worksClone.git("reset", "-q", "--hard", "HEAD~1");
await worksPage.change({ rename: { id: worksPage.find("parts/new.tex").id, name: "newer.tex" } });
worksClone.write("parts/new.tex", worksClone.read("parts/new.tex").replace("Two.", "Two, by Ada."));
await worksClone.commit("Change it");
said = await worksClone.git("push");
check("a push finds out that someone has renamed a file",
  said.out.includes("remote: ben renamed parts/new.tex to parts/newer.tex, and this push changes it."), said.out);
said = await worksClone.git("pull");
check("git pull puts that together", said.status === 0, said.out);
said = await worksClone.git("push");
check("a push works after that", said.status === 0, said.out);
await checkSame("after a file was renamed here", worksClone, works);
check("the edit is in the renamed file", worksClone.read("parts/newer.tex").includes("Two, by Ada."));

// Ends of lines, a mark at the beginning, and a name with a separate mark.
worksClone.write("windows.tex", "\ufeffOne.\r\nTwo.\r\n");
await worksClone.git("add", "-A");
// If this were a file on a Mac, git would put the letter and its mark together.
const { out: eins } = await run("git", ["hash-object", "-w", "--stdin"], worksClone.folder, "Eins.\n");
await run("git", ["update-index", "--index-info"], worksClone.folder, `100644 ${eins.trim()}\tU\u0308bersicht.tex\n`);
await worksClone.git("commit", "-q", "-m", "Come from Windows and from a Mac");
said = await worksClone.git("push");
check("a push says which files it changes", said.status === 0 && [
  "Line ends are always LF here, so windows.tex has changed.",
  "Accented letters in names are always single characters here, so the name of \u00dcbersicht.tex has changed.",
  "Run `git pull` to get them."].every((line) => said.out.includes(`remote: ${line}`)), said.out);
await checkSame("after files were adapted", worksClone, works);
checkEqual("the files are as they are here", [worksClone.read("windows.tex"), worksClone.read("\u00dcbersicht.tex")],
  ["\ufeffOne.\nTwo.\n", "Eins.\n"]);
checkEqual("that is a commit of its own", await worksClone.log("%an %s", "-1"), ["Typeproof Change 2 files"]);
await worksPage.close();

// Uploads that take the place of files.

{
  const replaced = await ada.createProject("Replaced");
  await ada.share(replaced, ben, "editor");
  const pictures = [randomBytes(5000), randomBytes(5000), randomBytes(5000)];
  const text = await ada.upload(replaced, "main.tex", paper);
  const first = await ada.upload(replaced, "plot.png", pictures[0]);
  const clone = await Clone.of(ada, replaced, "replaced");
  await ben.replace(replaced, text, paper.replace("First.", "First, by mail."));
  const { doc: second } = await ben.replace(replaced, first, pictures[1]);
  await checkSame("after uploads in the place of files", clone, replaced);
  checkEqual("each is a commit by whoever uploaded it", await clone.log("%an %s", "-2"), ["ben Edit plot.png", "ben Edit main.tex"]);
  check("the one before has the old picture", (await clone.git("show", "HEAD~1:plot.png")).bytes.equals(pictures[0]));

  const editor = await Editor.open(ada, replaced, text);
  editor.socket.send("restore", text, 1);
  await editor.until(() => editor.text === paper);
  await editor.socket.close();
  await checkSame("after an earlier version came back", clone, replaced);
  checkEqual("only that is called so", await clone.log("%an %s", "-1"), ["ada Restore an earlier version of main.tex"]);

  await ben.replace(replaced, second, pictures[2]);
  clone.write("plot.png", randomBytes(5000));
  await clone.commit("Draw it again");
  said = await clone.git("push");
  check("a push finds out that someone has replaced a file",
    said.out.includes("remote: ben replaced plot.png, and this push changes it."), said.out);
  await clone.git("checkout", "-q", "HEAD~1", "--", "plot.png");
  await clone.commit("Leave it to Ben");
  await checkSame("once that is taken back", clone, replaced);
}

// A repository that comes from elsewhere.

const elsewhere = await Clone.start(ada, "elsewhere", "master");
elsewhere.write("paper.tex", paper);
elsewhere.write("figures/plot.png", randomBytes(20000));
elsewhere.write("Icon\r", "");
await elsewhere.commit("Begin");
await elsewhere.git("rm", "-q", "Icon\r");
await elsewhere.commit("Delete what a Mac has put there");
await elsewhere.git("switch", "-q", "-c", "draft");
elsewhere.write("sections/intro.tex", "Introduction.\n");
await elsewhere.commit("Write the introduction");
await elsewhere.git("switch", "-q", "master");
elsewhere.write("paper.tex", paper.replace("Third.", "\\input{sections/intro}"));
await elsewhere.commit("Read it");
await elsewhere.git("merge", "-q", "--no-ff", "-m", "Merge the draft", "draft");
const arrived = await ada.createProject("From elsewhere");
await ada.share(arrived, ben, "editor");
await elsewhere.git("remote", "add", "origin", addressOf(ada, arrived));
said = await elsewhere.git("push", "-u", "origin", "master");
check("an empty project takes a repository from elsewhere", said.status === 0, said.out);
const arrivedClone = await Clone.of(ben, arrived, "arrived");
checkEqual("its branch keeps its name", (await arrivedClone.git("branch", "--show-current")).out, "master\n");
checkEqual("its commits stay as they are", await arrivedClone.log("%H", "--topo-order"), await elsewhere.log("%H", "--topo-order"));
await checkSame("after a first push", arrivedClone, arrived);
{
  const socket = await ada.join(arrived);
  checkEqual("the file with the document is the one to compile", (await socket.next("root")).root,
    socket.tree.find(({ name }) => name === "paper.tex").id);
  await socket.close();
}
{
  const taken = await ada.createProject("Not empty");
  await ada.upload(taken, "main.tex", "Something else.\n");
  await elsewhere.git("remote", "add", "taken", addressOf(ada, taken));
  said = await elsewhere.git("push", "taken", "master");
  check("a project that has files does not take another repository",
    said.status !== 0 && said.out.includes("or run `git pull --allow-unrelated-histories origin main` first."), said.out);
  said = await elsewhere.git("pull", "--allow-unrelated-histories", "--no-edit", "taken", "main");
  check("what it says puts both together", said.status === 0, said.out);
  said = await elsewhere.git("push", "taken", "HEAD:main");
  check("a push works after that", said.status === 0, said.out);
  await checkSame("a clone of both", await Clone.of(ada, taken, "taken"), taken);
}

// What a push cannot do.

/** The files of a project on the disk and their sizes, without what can be made anew. */
const keptOf = (project, person = ada) => {
  const at = path.join(person.server.dataFolder, "projects", project);
  const names = readdirSync(at, { recursive: true }).filter((name) => !/^pdfs|^compile|\.snapshot(\.new)?$/.test(name)).sort();
  return names.flatMap((name) => {
    const stats = statSync(path.join(at, name));
    return stats.isFile() ? [[name, stats.size]] : [];
  });
};
const refusals = await ada.createProject("Refusals");
await ada.share(refusals, carol, "viewer");
await ada.upload(refusals, "main.tex", paper);
const strict = await Clone.of(ada, refusals, "strict");
strict.write("main.tex", paper.replace("First.", "Second first."));
await strict.commit("Change it");
await strict.git("push");
const keptBefore = keptOf(refusals);
const link = (name) => symlinkSync("main.tex", path.join(strict.folder, name));
const { out: blob } = await strict.git("rev-parse", "HEAD:main.tex");
const { out: tip } = await strict.git("rev-parse", "HEAD");
for (const [what, prepare, target, ...sentences] of [
  ["another branch", () => {}, "HEAD:refs/heads/other", "a project has one branch, and here it is main"],
  ["a tag", () => strict.git("tag", "v1"), "v1", "a project has one branch and nothing else"],
  ["fewer commits", () => strict.git("reset", "-q", "--hard", "HEAD~1"), "+HEAD:main", "This push would drop commits that others may have."],
  ["a symbolic link", () => link("link.tex"), "HEAD:main", "link.tex is a symbolic link, and a project here cannot have any."],
  ["a submodule", () => mkdirSync(path.join(strict.folder, "other")) ?? strict.git("update-index", "--add", "--cacheinfo", `160000,${tip.trim()},other`), "HEAD:main",
    "other is a submodule, and a project here cannot have any."],
  ["a file of Git LFS", () => strict.write("video.mp4", "version https://git-lfs.github.com/spec/v1\noid sha256:0\nsize 1\n"),
    "HEAD:main", "video.mp4 is kept with Git LFS, which this server does not have."],
  ["a file that is too large", () => strict.write("large.bin", Buffer.alloc(65 * 1024 * 1024)), "HEAD:main",
    "There is a file that is larger than 64 MB."],
  ["more than 256 MB", async () => {
    // Otherwise git would find out that there is little in these files.
    for (const setting of ["core.compression", "pack.window"]) await strict.git("config", setting, "0");
    for (let i = 0; i < 5; i++) strict.write(`large-${i}.bin`, Buffer.alloc(60 * 1024 * 1024, i));
  }, "HEAD:main", "This push is larger than 256 MB.", "Push an older commit first, and then the rest.", "(This push is larger than 256 MB)"],
  ["more than 5000 files", () => {
    for (let i = 0; i < 5000; i++) strict.write(`many/${i}.tex`, `${i}\n`);
  }, "HEAD:main", "There are more than 5000 files and folders.", "(There are more than 5000 files and folders)"],
  ["a name with a line end", () => strict.write("two\nlines.tex", "x\n"), "HEAD:main",
    'There is a file called "two\\nlines.tex". A name cannot contain a line end, a tab, or another control character.'],
  ["a path that is too long", () => strict.write(`${"a".repeat(250)}/${"b".repeat(250)}`, "x\n"), "HEAD:main",
    `There is a file called "${"a".repeat(250)}/${"b".repeat(250)}". This path is too long: 501 bytes, and 500 are the most.`],
]) {
  await prepare();
  if (target === "HEAD:main") await strict.commit("Try something");
  const { status, out } = await strict.git("push", "origin", target);
  check(`a push cannot bring ${what}`, status !== 0 && sentences.every((sentence) => out.includes(sentence)), out);
  await strict.git("reset", "-q", "--hard", tip.trim());
  await strict.git("clean", "-q", "-f", "-d");
}
// These names go straight into a commit, because git refuses to add some of them, and a Mac takes the first two for the same.
for (const [what, names, sentence] of [
  ["two names that are the same here", ["\u00dc.tex", "U\u0308.tex"],
    "There are two files or folders called Ü.tex, and only the way in which that is written tells them apart."],
  ...[".git", ".GIT", "git~1", ".git ", ".g\u200cit", ".git::$INDEX_ALLOCATION"].map((name) =>
    [`a file called ${JSON.stringify(name)}`, [name], "nobody could clone the project"]),
]) {
  const entries = names.map((name) => `100644 blob ${blob.trim()}\t${name}\n`).join("");
  const { out: tree } = await run("git", ["mktree"], strict.folder, entries);
  const { out: commit } = await strict.git("commit-tree", "-p", "HEAD", "-m", "Try something", tree.trim());
  const { status, out } = await strict.git("push", "origin", `${commit.trim()}:main`);
  check(`a push cannot bring ${what}`, status !== 0 && out.includes(sentence), out);
}
said = await strict.git("push", "origin", ":main");
check("a push cannot delete the branch", said.status !== 0 && said.out.includes("The branch of a project cannot be deleted."), said.out);
checkEqual("nothing of all that is kept", keptOf(refusals), keptBefore);
await checkSame("after all that", await Clone.of(ada, refusals, "stricter"), refusals);

{
  // Paths had no longest length when this project was made, and it has one of 608 bytes.
  const old = new Server(temporaryFolder());
  cpSync(path.join(root, "Tests", "data", "kept", "1a18238", "data"), old.dataFolder, { recursive: true });
  await old.start();
  const ada = new Person(old, "ada");
  await ada.request("POST", "/api/login", codec.credentials("ada", ada.password));
  const { projects } = codec.readAccount((await ada.request("GET", "/api/account")).body);
  const { id } = projects.find(({ name }) => name === "Long path");
  const deep = await Clone.of(ada, id, "deep");
  deep.write("main.tex", "Changed.\n");
  await deep.commit("Change another file");
  const { status, out } = await deep.git("push");
  check("a push goes into a project that has a longer path already", status === 0, out);
  await checkSame("after that", deep, id, ada);
  await old.kill();
}

const reader = await Clone.of(carol, refusals, "reader");
reader.write("main.tex", "Carol was here.\n");
await reader.commit("Try something");
said = await reader.git("push");
check("a viewer cannot push", said.status !== 0 && said.out.includes("Your role in this project does not allow that."), said.out);
said = (await Clone.of(ben, refusals, "stranger")).said;
check("nobody else can clone", said.status !== 0 && said.out.includes("There is no such project, or you are not a member of it."), said.out);
{
  const own = await Page.open(ada, refusals);
  await own.create(".git", "folder");
  await own.create(".git/config");
  await type(await own.edit(".git/config"), 0, "[core]\n");
  const clone = await Clone.of(ada, refusals, "own");
  checkEqual("a folder called .git that someone makes here is in no commit",
    [clone.said.status, Object.keys(await clone.files())], [0, ["main.tex"]]);
  await own.close();
}

// Two people at the same moment, large files, and wrong passwords.

const busy = await ada.createProject("Busy");
await ada.share(busy, ben, "editor");
await ada.upload(busy, "main.tex", paper);
const [first, second] = [await Clone.of(ada, busy, "first"), await Clone.of(ben, busy, "second")];
for (const [clone, name] of [[first, "ada.tex"], [second, "ben.tex"]]) {
  clone.write(name, "Mine.\n");
  await clone.commit(`Add ${name}`);
}
const both = await Promise.all([first, second].map((clone) => clone.git("push")));
const refused = both.findIndex(({ status }) => status !== 0);
check("one of two pushes at the same moment is told to pull first",
  both.filter(({ status }) => status === 0).length === 1 && both[refused].out.includes("(fetch first)"), both.map(({ out }) => out).join("\n"));
const late = [first, second][refused];
await late.git("pull");
said = await late.git("push");
check("it works after that", said.status === 0, said.out);
for (let i = 0; i < 6; i++) first.write(`photos/${i}.jpg`, randomBytes(8 * 1024 * 1024));
await first.git("pull");
await first.commit("Add photos");
said = await first.git("push");
check("a push of 48 MB works", said.status === 0, said.out);
await checkSame("after large files", second, busy);

{
  // Git asks for the password. Before that, it tries the name without one.
  const asked = path.join(folder, "asked.sh");
  writeFileSync(asked, `#!/bin/sh\necho '${ada.password}'\n`);
  chmodSync(asked, 0o755);
  const timed = async (work) => {
    const began = performance.now();
    return [await work(), performance.now() - began];
  };
  const [, signingIn] = await timed(() => ada.request("POST", "/api/login", codec.credentials("ada", ada.password)));
  const answers = [];
  for (let i = 0; i < 10; i++) {
    answers.push(await timed(() => run("git", ["-c", `core.askPass=${asked}`, "ls-remote", shownTo(ada, thesis)])));
  }
  check("git can ask for the password again and again", answers.every(([{ status }]) => status === 0), answers.at(-1)[0].out);
  const usual = answers.map(([, time]) => time).sort((one, other) => one - other)[answers.length / 2];
  check(`without checking it anew each time (${Math.round(usual)} ms, and ${Math.round(signingIn)} ms to sign in)`, usual < signingIn / 2);
}
const wrong = [];
for (let i = 0; i < 6; i++) wrong.push(await run("git", ["ls-remote", addressOf(carol, thesis, "thesis", "a wrong password")]));
check("git says that a password is wrong", wrong[0].out.includes("Authentication failed"), wrong[0].out);
const lfs = await carol.request("POST", `/git/${thesis}/thesis.git/info/lfs/objects/batch`, "{}");
check("Git LFS gets to know that it cannot be used here",
  lfs.status === 501 && JSON.parse(lfs.body).message.startsWith("This server does not have Git LFS. `git lfs migrate"), lfs.body.toString());
const signIns = await Promise.all([1, 2, 3].map(() => carol.request("POST", "/api/login", codec.credentials("carol", carol.password))));
check("wrong passwords count together with those at the sign-in page, so of three tries at once at most one is let in",
  signIns.filter(({ status }) => status === 429).length >= 2, signIns.map(({ status }) => status).join());

// The server is killed while someone pushes or pulls.

const mainOf = async (project) => (await filesOf(ada, project))["main.tex"];
let marks = 0;
let longest = 0;
for (let round = 0; round < 12; round++) {
  const lines = first.read("main.tex").split("\n");
  lines.splice(2 + (round % 8), 0, `<mark ${(marks += 1)}>`);
  first.write("main.tex", lines.join("\n"));
  first.write(`notes/${round}.tex`, `Note ${round}.\n`);
  await first.commit(`Round ${round}`);
  if (round < 2) {
    const began = performance.now();
    await first.git("push");
    longest = Math.max(longest, performance.now() - began);
    continue;
  }
  const running = first.git("push");
  await sleep(Math.random() * longest);
  await server.kill();
  await running;
  await server.start();
  const pulled = await first.git("pull", "--no-edit");
  const pushed = await first.git("push");
  if (pulled.status !== 0 || pushed.status !== 0) check("a push works after the server was killed", false, pulled.out + pushed.out);
}
await checkSame("after the server was killed", first, busy);
const survived = await mainOf(busy);
check(`each of ${marks} edits is there exactly once`,
  Array.from({ length: marks }, (_, i) => survived.split(`<mark ${i + 1}>`).length).every((count) => count === 2), survived);

{
  // There is no room on the disk for a push.
  const full = await new Server(path.join(folder, "full"), limitFileSize(200 * 1024)).start();
  const person = await Person.register(full, "ada");
  const project = await person.createProject("Full");
  const line = `${"x".repeat(1000)}\n`;
  const doc = await person.upload(project, "main.tex", paper);
  const long = await person.upload(project, "long.tex", line.repeat(150));
  const editor = await Editor.open(person, project, doc);
  // A Mac compares the first write into a file that is opened to append with the limit as if the file were empty. So a short one comes
  // first.
  await type(await Editor.open(person, project, long), 0, "% typed\n");
  const clone = await Clone.of(person, project, "full-clone");
  const keptFirst = keptOf(project, person);
  for (const [what, files] of [
    ["a new file", { "small.tex": "Small.\n", "large.tex": line.repeat(250) }],
    // There is room for each of these files, but not for all of them in one commit.
    ["the commit", Object.fromEntries(["one.tex", "two.tex", "three.tex"].map((name) =>
      [name, Array.from({ length: 2000 }, () => randomBytes(35).toString("hex")).join("\n")]))],
    ["the last of two changes", { "long.tex": line.repeat(210) }],
  ]) {
    await clone.git("reset", "-q", "--hard", "origin/main");
    clone.write("main.tex", paper.replace("First.", "First, by Ada."));
    for (const [name, content] of Object.entries(files)) clone.write(name, content);
    await clone.commit("Write more");
    said = await clone.git("push");
    const reason = "The server could not save this push, so nothing of it is in the project";
    check(`a push fails if there is no room for ${what}`,
      said.status !== 0 && said.out.includes(`remote: ${reason}.`) && said.out.includes(`(${reason})`), said.out);
    checkEqual("nothing of it is kept", keptOf(project, person), keptFirst);
    checkEqual("nor does anybody see it", [editor.text, editor.socket.closed], [paper, undefined]);
  }
  await type(editor, 0, "% one more line\n");
  await full.kill();
  full.limits = ":";
  await full.start();
  said = await clone.git("push");
  check("with room again, the same push works", said.status === 0, said.out);
  await checkSame("after that", clone, project, person);
  await full.kill();
}

// Two people push and one types, all the time.

const option = process.argv.indexOf("--minutes");
const duration = option < 0 ? 15000 : 60000 * Number(process.argv[option + 1]);
const long = await ada.createProject("Long");
await ada.share(long, ben, "editor");
await ada.share(long, carol, "editor");
const chapters = ["main.tex", "chapters/one.tex", "chapters/two.tex"];
const longPage = await Page.open(carol, long);
await longPage.create("chapters", "folder");
const typing = [];
for (const name of chapters) {
  if (name !== "main.tex") await longPage.create(name);
  else await longPage.create("main.tex");
  const editor = await longPage.edit(name);
  await type(editor, 0, Array.from({ length: 80 }, (_, i) => `Line ${i + 1} of ${name}.\n\n`).join(""));
  typing.push(editor);
}
const pick = (list) => list[Math.floor(Math.random() * list.length)];
const words = [];
const counts = { typed: 0, pushed: 0, refused: 0, conflicts: 0 };
const slowest = { push: 0, typed: 0 };
let isOver = false;

/** Puts a new word at the end of some line. */
function addWord(text, name) {
  const lines = text.split("\n");
  words.push(`<${name}-${words.length}>`);
  lines[pick([...lines.keys()].filter((i) => lines[i] !== ""))] += words.at(-1);
  return lines.join("\n");
}

/** No character is typed twice, so each can be found again wherever the others have moved it. */
async function typeAlways() {
  while (!isOver) {
    const editor = pick(typing);
    const lines = editor.copy.text;
    let at = pick([...lines.keys()].filter((i) => lines[i] === "\n" && lines[i - 1] !== "\n"));
    for (let i = 0; i < 12; i++) {
      const letter = String.fromCodePoint(0x4e00 + counts.typed);
      counts.typed += 1;
      words.push(letter);
      const began = performance.now();
      editor.insert(at, letter);
      await Promise.all([sleep(20 + Math.random() * 100), editor.until(() => editor.isSynced)]);
      slowest.typed = Math.max(slowest.typed, performance.now() - began);
      at = editor.copy.text.indexOf(letter) + 1;
    }
  }
}

/** Takes both sides of every conflict. */
async function solve(clone) {
  const { out } = await clone.git("diff", "--name-only", "--diff-filter=U");
  for (const name of out.split("\n").filter(Boolean)) {
    clone.write(name, clone.read(name).replace(/^(<<<<<<<|=======|>>>>>>>).*\n/gm, ""));
  }
  await clone.commit("Take both");
}

async function pull(clone) {
  const { status, out } = await clone.git("pull", "--no-edit");
  if (status === 0) return;
  if (!out.includes("CONFLICT")) throw new Error(out);
  counts.conflicts += 1;
  await solve(clone);
}

async function pushAlways(clone) {
  while (!isOver) {
    for (let i = 0; i < 3; i++) {
      const name = pick(chapters);
      clone.write(name, addWord(clone.read(name), clone.person.name));
    }
    await clone.commit("Add some words");
    for (;;) {
      const began = performance.now();
      const { status, out } = await clone.git("push");
      slowest.push = Math.max(slowest.push, performance.now() - began);
      if (status === 0) break;
      if (!out.includes("(fetch first)") && !out.includes("(non-fast-forward)")) throw new Error(out);
      counts.refused += 1;
      await pull(clone);
    }
    counts.pushed += 1;
    if (Math.random() < 0.3) await pull(clone);
    await sleep(Math.random() * 1000);
  }
}

const [adaLong, benLong] = [await Clone.of(ada, long, "ada-long"), await Clone.of(ben, long, "ben-long")];
const working = Promise.all([typeAlways(), pushAlways(adaLong), pushAlways(benLong)]);
await Promise.race([sleep(duration), working]);
isOver = true;
await working;
console.log(`     ${JSON.stringify(counts)}, slowest in ms: ${JSON.stringify(slowest)}`);
await checkSame("in the end, Ada", adaLong, long);
await checkSame("in the end, Ben", benLong, long);
checkEqual("the pages have the same", typing.map((editor) => editor.text), chapters.map((name) => adaLong.read(name)));
const everything = chapters.map((name) => adaLong.read(name)).join("");
checkEqual(`none of ${words.length} words and characters is missing`, words.filter((word) => !everything.includes(word)), []);
checkEqual("nothing that was typed was refused", typing.flatMap(({ problems }) => problems), []);
await longPage.close();

finish();
await server.kill();
