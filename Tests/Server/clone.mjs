// Runs the real `git` against the server.
import { spawn } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { temporaryFolder } from "./client.mjs";

/** Where all clones are. */
export const folder = temporaryFolder();
// Git would tidy up in the background, and `git fsck` finds mistakes in the middle of that.
writeFileSync(path.join(folder, ".gitconfig"), "[maintenance]\n\tauto = false\n[gc]\n\tauto = 0\n");

/** Runs a program, and returns its status and everything that it said. */
export function run(program, args, where = folder, input = "") {
  const env = { ...process.env, HOME: folder, GIT_CONFIG_NOSYSTEM: "1", GIT_TERMINAL_PROMPT: "0", LC_ALL: "C.UTF-8" };
  return new Promise((resolve) => {
    const child = spawn(program, args, { cwd: where, env });
    const parts = [];
    for (const stream of [child.stdout, child.stderr]) stream.on("data", (data) => parts.push(data));
    child.on("close", (status) => resolve({ status, bytes: Buffer.concat(parts), out: Buffer.concat(parts).toString() }));
    child.stdin.on("error", () => {});
    child.stdin.end(input);
  });
}

/** The address of a project, with the name and the password of someone. */
export const addressOf = (person, project, name = "thesis", password = person.password) =>
  `${person.server.address.replace("//", `//${person.name}:${encodeURIComponent(password)}@`)}/git/${project}/${name}`;

/** A copy of a project that `git` keeps for someone. */
export class Clone {
  static async of(person, project, name, ...options) {
    const clone = new Clone(person, name);
    clone.said = await run("git", ["clone", ...options, addressOf(person, project), clone.folder]);
    if (existsSync(clone.folder)) await clone.introduce();
    return clone;
  }

  /** A repository that has nothing to do with this server yet. */
  static async start(person, name, branch = "main") {
    const clone = new Clone(person, name);
    await run("git", ["init", "-q", "-b", branch, clone.folder]);
    await clone.introduce();
    return clone;
  }

  constructor(person, name) {
    Object.assign(this, { person, folder: path.join(folder, name) });
  }

  async introduce() {
    await this.git("config", "user.name", this.person.name[0].toUpperCase() + this.person.name.slice(1));
    await this.git("config", "user.email", `${this.person.name}@example.org`);
    await this.git("config", "pull.rebase", "false");
    await this.git("config", "core.autocrlf", "false");
  }

  git(...args) {
    return run("git", args, this.folder);
  }

  write(name, content) {
    mkdirSync(path.dirname(path.join(this.folder, name)), { recursive: true });
    writeFileSync(path.join(this.folder, name), content);
  }

  read(name) {
    return readFileSync(path.join(this.folder, name)).toString();
  }

  /** Makes a commit of everything in the folder. */
  async commit(message) {
    await this.git("add", "-A");
    return this.git("commit", "-q", "-m", message);
  }

  /** The files of the last commit, by their paths. */
  async files() {
    const { bytes } = await this.git("ls-files", "-z");
    const names = bytes.toString().split("\0").filter(Boolean).sort();
    return Object.fromEntries(names.map((name) => [name, readFileSync(path.join(this.folder, name)).toString("latin1")]));
  }

  async log(format, ...options) {
    return (await this.git("log", `--format=${format}`, ...options)).out.trimEnd().split("\n");
  }
}

/** The files of a project, by their paths. */
export async function filesOf(person, project) {
  const socket = await person.join(project);
  const { tree } = socket;
  await socket.close();
  const pathOf = (id) => {
    const { parent, name } = tree.find((node) => node.id === id);
    return parent === null ? name : `${pathOf(parent)}/${name}`;
  };
  const found = [];
  for (const { id, kind } of tree) {
    if (kind !== "file") continue;
    const { body } = await person.request("GET", `/api/projects/${project}/files/${id}`);
    found.push([pathOf(id), body.toString("latin1")]);
  }
  return Object.fromEntries(found.sort(([one], [other]) => (one < other ? -1 : 1)));
}
