// Kills the server after every change that it makes on the disk while somebody pushes with `git`, and looks at what is there
// when it runs again. `strace` stops the server for that after each call that could be one.
import { createHash, randomBytes } from "node:crypto";
import { existsSync, readdirSync, readFileSync, rmSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish, sleep } from "./lib.mjs";
import { Person, Server } from "./client.mjs";
import { addressOf, Clone, filesOf, folder } from "./clone.mjs";

/** A file, or nothing if it is not there. */
function read(file) {
  try {
    return readFileSync(file).toString("latin1");
  } catch {
    return "";
  }
}

/** A server that stands still after every call that could change the disk. Then it goes on, or is killed if this is the `isPlace` for it. */
class Stepper extends Server {
  constructor(folder) {
    const calls = "write,ftruncate,rename,unlink,mkdir";
    super(folder, `echo $$ >"${folder}/process"; exec strace -D -f -b execve -qq -o "${folder}/calls" -e trace=${calls} ` +
      `--inject=${calls}:signal=SIGSTOP "$0" "$@"`);
    this.isPlace = () => false;
  }

  start() {
    rmSync(path.join(this.folder, "process"), { force: true });
    this.#step();
    return super.start();
  }

  async #step() {
    let number;
    while (!(number = Number(read(path.join(this.folder, "process"))))) await sleep(1);
    const tasks = `/proc/${number}/task`;
    for (let known = 0; existsSync(tasks); await sleep(1)) {
      const stops = read(path.join(this.folder, "calls")).split("--- SIGSTOP {").length - 1;
      if (stops === known || !readdirSync(tasks).every((task) => /\) t [^)]*$/.test(read(`${tasks}/${task}/stat`)))) continue;
      known = stops;
      process.kill(number, this.isPlace() ? "SIGKILL" : "SIGCONT");
    }
  }
}

const server = await new Stepper(path.join(folder, "server")).start();
const ada = await Person.register(server, "ada");
const same = (one, other) => JSON.stringify(one) === JSON.stringify(other);

/** All that the disk has of a project. */
function diskOf(project) {
  const files = readdirSync(path.join(server.dataFolder, "projects", project), { recursive: true, withFileTypes: true })
    .filter((entry) => entry.isFile()).map(({ parentPath, name }) => path.join(parentPath, name)).sort();
  return files.map((file) => `${file} ${createHash("sha1").update(readFileSync(file)).digest("hex")}`).join("\n");
}

/** Pushes again and again. The server is killed after its first change in the first push, after the second one in the second
 * push, and so on, until a push gets through. `prepare` makes something to push, and returns the project. */
async function killEverywhere(what, clone, prepare) {
  const counts = { nothing: 0, all: 0 };
  for (let place = 1; ; place++) {
    const project = await prepare(place);
    const [before, wanted] = [await filesOf(ada, project), await clone.files()];
    let [disk, changes] = [diskOf(project), 0];
    server.isPlace = () => {
      const now = diskOf(project);
      if (now !== disk) changes += 1;
      disk = now;
      return changes === place;
    };
    const { child } = server;
    const pushed = await clone.git("push", "origin", "main");
    // The last changes come after the answer.
    for (let i = 0; i < 100 && !child.signalCode; i++) await sleep(5);
    server.isPlace = () => false;
    if (!child.signalCode) {
      check(`${what}: a push gets through after ${changes} changes on the disk`, pushed.status === 0, pushed.out);
      break;
    }
    await server.start();
    const found = await filesOf(ada, project);
    const again = await clone.git("push", "origin", "main");
    const end = await filesOf(ada, project);
    const isKnown = again.out === "Everything up-to-date\n";
    const outcome = same(found, wanted) ? "all" : same(found, before) ? "nothing" : "a part";
    counts[outcome] += 1;
    const isRight = (outcome === "all" ? isKnown : outcome === "nothing" && !isKnown && pushed.status !== 0) &&
      again.status === 0 && same(end, wanted);
    check(`${what}, killed after change ${place}: ${outcome} of it is there, and git knows`, isRight,
      [pushed.out, again.out, ...[before, found, wanted, end].map((files) => Object.keys(files).join(" "))].join("\n"));
    // The pushes after that would fail for the same reason.
    if (!isRight) return;
  }
  // How many changes come after the one that decides depends on how fast the computer is.
  check(`${what}: ${counts.nothing} times nothing was there, and ${counts.all} times all`, counts.nothing > 1 && counts.all > 1);
}

{
  const clone = await Clone.start(ada, "first");
  clone.write("main.tex", "\\documentclass{article}\n\\begin{document}\nFirst.\n\\end{document}\n");
  clone.write("chapters/one.tex", "One.\n");
  clone.write("plot.png", randomBytes(3000));
  await clone.commit("Begin");
  await clone.git("remote", "add", "origin", "nowhere");
  await killEverywhere("a first push", clone, async (place) => {
    const project = await ada.createProject(`Project ${place}`);
    await clone.git("remote", "set-url", "origin", addressOf(ada, project));
    return project;
  });
}
{
  const project = await ada.createProject("Work");
  for (const name of ["main.tex", "two.tex", "new-0.tex"]) await ada.upload(project, name, "One.\nTwo.\nThree.\n");
  for (const name of ["plot.png", "photo-0.png"]) await ada.upload(project, name, randomBytes(3000));
  const clone = await Clone.of(ada, project, "work");
  await killEverywhere("a push", clone, async (place) => {
    for (const name of ["main.tex", "two.tex"]) clone.write(name, `One.\nTwo, for the ${place}th time.\nThree.\n`);
    clone.write(`new-${place}.tex`, `New for the ${place}th time.\n`);
    rmSync(path.join(clone.folder, `new-${place - 1}.tex`));
    clone.write("plot.png", randomBytes(3000));
    clone.write("album/keep.tex", "Photos.\n");
    await clone.git("mv", `photo-${place - 1}.png`, `album/photo-${place - 1}.png`);
    clone.write(`photo-${place}.png`, randomBytes(3000));
    await clone.commit(`Push ${place}`);
    return project;
  });
  const fresh = await Clone.of(ada, project, "fresh");
  checkEqual("a new clone has the same files", await fresh.files(), await clone.files());
  checkEqual("and the same commits", await fresh.log("%H"), await clone.log("%H"));
  const checked = await fresh.git("fsck", "--strict", "--full", "--no-dangling");
  checkEqual("git finds no mistakes in it", [checked.status, checked.out], [0, ""]);
}
finish();
await server.kill();
