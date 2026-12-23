import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { bin, start, stop } from "./lib.mjs";
import * as codec from "./codec.mjs";
import { Copy, scalars } from "./edits.mjs";

/** A folder for one test, removed when the test ends. */
export function temporaryFolder() {
  const folder = realpathSync(mkdtempSync(path.join(tmpdir(), "typeproof-")));
  process.once("exit", () => rmSync(folder, { recursive: true, force: true }));
  return folder;
}

/** Shell commands that let no file grow beyond this. Writing more fails, as it does when the disk is full. If a file is opened to
 * add to it, a Mac does not count what is there already. */
export function limitFileSize(bytes) {
  // The shell of macOS counts in units of 1024 bytes. Others follow POSIX.
  return `trap '' XFSZ; ulimit -Sf ${bytes / (process.platform === "darwin" ? 1024 : 512)}`;
}

/** A running `typeproof` that compiles with the stand-in for `leantex`. */
export class Server {
  /** `limits` are shell commands to run before the server, such as `limitFileSize` returns, and `options` come after those below. */
  constructor(folder, limits = ":", options = ["--no-downloads"]) {
    this.folder = folder;
    this.limits = limits;
    this.options = options;
    for (const name of ["client", "texmf"]) mkdirSync(path.join(folder, name), { recursive: true });
    const page = '<meta name="build" content="{build}">\n<title>Typeproof</title>\n';
    writeFileSync(path.join(folder, "client", "index.html"), page);
    writeFileSync(path.join(folder, "client", "typeproof.wasm"), "wasm ".repeat(5000));
    writeFileSync(path.join(folder, "latex.fmt"), "format");
  }

  get dataFolder() {
    return path.join(this.folder, "data");
  }

  async start() {
    const args = [
      "-c", `${this.limits}; exec "$0" "$@"`, bin("typeproof"),
      "--data", this.dataFolder, "--port", String(this.port ?? 0),
      "--client", path.join(this.folder, "client"), "--texmf", path.join(this.folder, "texmf"),
      "--packages", path.join(this.folder, "packages"), "--leantex", bin("test-leantex"),
      "--format", path.join(this.folder, "latex.fmt"), ...this.options,
    ];
    const { child, match } = await start("/bin/sh", args, /running at (http:\/\/[^\s]*:(\d+))/, {
      // A mistake that Lean only warns about ends the server, and so the test.
      env: { ...process.env, LEAN_ABORT_ON_PANIC: "1", TYPEPROOF_SECRET: "in the environment of the server" },
    });
    this.child = child;
    this.printed = match[1];
    this.port = Number(match[2]);
    this.address = `http://127.0.0.1:${this.port}`;
    this.build = (await (await fetch(this.address)).text()).match(/content="(.*)"/)?.[1];
    return this;
  }

  /** Lets files grow again. A Mac can only do that for a new process. */
  async makeSpace() {
    this.limits = ":";
    if (process.platform === "linux") return void execFileSync("prlimit", ["--pid", String(this.child.pid), "--fsize=unlimited:"]);
    await this.kill();
    await this.start();
  }

  /** Ends the server at once, wherever it is in its work. */
  kill() {
    return stop(this.child, "SIGKILL");
  }
}

/** Someone who uses the server, logged in or not. */
export class Person {
  constructor(server, name) {
    this.server = server;
    this.name = name;
    this.password = `password of ${name}`;
    this.cookie = undefined;
  }

  static async register(server, name) {
    const person = new Person(server, name);
    const response = await person.request("POST", "/api/register", codec.credentials(name, person.password));
    if (response.status !== 200) throw new Error(`cannot register ${name}: ${response.status}`);
    return person;
  }

  async request(method, route, body = undefined, headers = {}) {
    const cookie = this.cookie ? { cookie: this.cookie } : {};
    const response = await fetch(this.server.address + route, {
      method, body, headers: { ...cookie, ...headers }, redirect: "manual",
    });
    const set = response.headers.get("set-cookie");
    if (set) this.cookie = set.split(";")[0];
    return {
      status: response.status,
      headers: response.headers,
      body: Buffer.from(await response.arrayBuffer()),
    };
  }

  async createProject(name) {
    const response = await this.request("POST", "/api/projects", codec.textBody(name));
    if (response.status !== 201) throw new Error(`cannot create ${name}: ${response.status}`);
    return codec.readProject(response.body).id;
  }

  share(project, person, role) {
    return this.request("PUT", `/api/projects/${project}/members/${person.name}`, codec.roleBody(role));
  }

  async upload(project, name, content) {
    const response = await this.request("POST", `/api/projects/${project}/files?name=${encodeURIComponent(name)}`, content);
    if (response.status !== 201) throw new Error(`cannot upload ${name}: ${response.status} ${response.body}`);
    return codec.readText(response.body);
  }

  /** Uploads something in the place of a file. */
  async replace(project, doc, content) {
    const response = await this.request("PUT", `/api/projects/${project}/files/${doc}`, content);
    if (response.status !== 200) throw new Error(`cannot replace ${doc}: ${response.status} ${response.body}`);
    return codec.readReplacement(response.body);
  }

  /** Opens a socket like a page of this build does. */
  connect(headers = {}, query = `?build=${this.server.build}`) {
    return Socket.open(this, { ...(this.cookie ? { cookie: this.cookie } : {}), ...headers }, query);
  }

  async join(project) {
    const socket = await this.connect();
    socket.send("join", project);
    const { session } = await socket.next("session");
    const { joined } = await socket.next("joined");
    const { role } = await socket.next("role");
    const { tree } = await socket.next("tree");
    const { words } = (await socket.next("learnedWords")).learnedWords;
    return Object.assign(socket, { session, joined, role, tree, words });
  }
}

/** An open socket, whose messages wait until a test asks for them. */
export class Socket {
  static open(person, headers, query) {
    return new Promise((resolve, reject) => {
      const web = new WebSocket(`${person.server.address.replace("http", "ws")}/socket${query}`, { headers });
      web.binaryType = "arraybuffer";
      const socket = new Socket(person, web);
      web.onopen = () => resolve(socket);
      web.onerror = (event) => reject(event.error ?? new Error("the socket did not open"));
    });
  }

  constructor(person, web) {
    this.person = person;
    this.web = web;
    this.messages = [];
    /** Who is in the project, and in which file, and the colours of its members, as the server has said last. That can come at any
     * time. */
    this.people = undefined;
    this.colours = undefined;
    this.wake = () => {};
    /** Takes a message away from `messages` by returning true. */
    this.intercept = () => false;
    this.closed = undefined;
    web.onmessage = (event) => {
      const message = codec.decodeMessage(event.data);
      if (this.intercept(message)) return void this.wake();
      if (message.people) this.people = message.people;
      else if (message.colours) this.colours = message.colours;
      else this.messages.push(message);
      this.wake();
    };
    web.onclose = (event) => {
      this.closed = { code: event.code, reason: event.reason };
      this.wake();
    };
  }

  send(name, ...fields) {
    this.web.send(codec.encodeMessage(name, ...fields));
  }

  /** Waits until `ready()` is not undefined. */
  async until(ready, what = "a message", timeout = 10000) {
    const deadline = Date.now() + timeout;
    for (;;) {
      const result = ready();
      if (result !== undefined) return result;
      if (Date.now() >= deadline) throw new Error(`timed out waiting for ${what}`);
      if (this.closed) throw new Error(`closed while waiting for ${what}: ${JSON.stringify(this.closed)}`);
      await new Promise((resolve) => {
        this.wake = resolve;
        setTimeout(resolve, Math.min(100, deadline - Date.now()));
      });
    }
  }

  /** The next message that is of a kind, or says more than that a request was heard, that there are pages, and that the list of members
   * has changed. */
  async answer(kind, timeout) {
    for (;;) {
      const message = await this.until(() => this.messages.shift(), kind, timeout);
      if (message[kind] !== undefined || !(message.heard || message.pages || message.membersChanged)) return message;
    }
  }

  /** The next message, which must be of this kind. */
  async next(kind, timeout) {
    const message = await this.answer(kind, timeout);
    if (message[kind] === undefined) throw new Error(`expected ${kind}, got ${JSON.stringify(message).slice(0, 300)}`);
    return message;
  }

  /** Waits until the server has handled everything that was sent, and returns what it said. */
  async settle(doc) {
    this.send("readRevision", doc, 0);
    await this.until(() => (this.messages.some((m) => m.revisionText?.revision === 0) ? true : undefined), "an answer");
    return this.messages.splice(0).filter((m) => m.revisionText?.revision !== 0);
  }

  async whenClosed(timeout = 5000) {
    const deadline = Date.now() + timeout;
    while (!this.closed && Date.now() < deadline) await new Promise((resolve) => setTimeout(resolve, 10));
    return this.closed;
  }

  close() {
    this.web.close();
    return this.whenClosed();
  }
}

/** Keeps a copy of one file up to date over a socket, as the browser client does. If the server has another text, the old one goes to
 * `returned`. */
export class Editor {
  static async open(person, project, doc) {
    const editor = new Editor(person, project, doc);
    await editor.connect();
    editor.socket.send("openDoc", doc);
    await editor.until(() => editor.copy !== undefined);
    return editor;
  }

  constructor(person, project, doc) {
    Object.assign(this, { person, project, doc, copy: undefined, session: undefined, problems: [], returned: [], isPostponed: false });
  }

  async connect() {
    this.socket = await this.person.join(this.project);
    this.session ??= this.socket.session;
    this.socket.intercept = (message) => this.#receive(message);
  }

  /** Connects again and catches up, sending the edit that was not acknowledged. */
  async resume() {
    await this.connect();
    const { revision, server, pending } = this.copy;
    this.socket.send("resume", this.session, this.doc, revision, server.join(""), pending[0] ?? null);
  }

  #receive(message) {
    const { snapshot, accepted, remote, refused, postponed, differs, failed } = message;
    if (snapshot?.doc === this.doc) this.copy = new Copy(snapshot.revision, snapshot.text);
    else if (differs?.doc === this.doc) {
      if (this.copy) {
        this.returned.push(this.text);
        this.copy = undefined;
        this.socket.send("openDoc", this.doc);
      }
    } else if (accepted?.doc === this.doc) {
      if (this.copy.accepted(accepted.revision)) this.#submit();
    } else if (remote?.doc === this.doc) this.copy.remote(remote.revision, remote.op);
    else if (postponed?.doc === this.doc) this.isPostponed = true;
    else if (failed ?? refused) this.problems.push((failed ?? refused).reason);
    else return false;
    return true;
  }

  /** Sends the edit again that the server could not save. */
  sendAgain() {
    this.isPostponed = false;
    this.#submit();
  }

  #submit() {
    this.socket.send("submit", this.doc, this.copy.revision, this.copy.pending[0]);
  }

  edit(op) {
    if (this.copy.edit(op)) this.#submit();
  }

  /** Inserts text at a position in the client's own copy. */
  insert(position, text) {
    this.edit([{ retain: position }, { insert: text }]);
  }

  until(ready, timeout = 20000) {
    return this.socket.until(() => (ready() ? true : undefined), "the file to be up to date", timeout);
  }

  get text() {
    return this.copy.text.join("");
  }

  get length() {
    return this.copy.text.length;
  }

  get isSynced() {
    return this.copy.pending.length === 0;
  }
}

export { codec, scalars };
