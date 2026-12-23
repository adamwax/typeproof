import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { createServer } from "node:http";
import { sleep } from "./lib.mjs";

const sha512 = (data) => createHash("sha512").update(data).digest("hex");

/** Compresses to the format of .xz files, for which macOS has another program. */
function xz(data) {
  return process.platform === "darwin"
    ? execFileSync("compression_tool", ["-encode", "-a", "lzma"], { input: data })
    : execFileSync("xz", ["--stdout"], { input: data });
}

/** An archive in the format of tar. An entry is the text of a file, or { target } for a symbolic link. */
function tar(entries) {
  const blocks = Object.entries(entries).flatMap(([name, entry]) => {
    const isFile = typeof entry === "string";
    const data = Buffer.from(isFile ? entry : "");
    const header = Buffer.alloc(512);
    const octal = (value, start, digits) => header.write(value.toString(8).padStart(digits, "0"), start);
    header.write(name);
    octal(0o644, 100, 7);
    octal(data.length, 124, 11);
    octal(0, 136, 11);
    header.write(" ".repeat(8) + (isFile ? "0" : `2${entry.target}`), 148);
    header.write("ustar\0" + "00", 257);
    octal(header.reduce((sum, byte) => sum + byte, 0), 148, 6);
    return [header, data, Buffer.alloc(-data.length & 511)];
  });
  return Buffer.concat([...blocks, Buffer.alloc(1024)]);
}

/** A copy of TeX Live's package repository, like those that CTAN sends people to, with packages of our own. */
export class Repository {
  constructor() {
    this.packages = new Map();
    this.archives = new Map();
    /** The URLs that were asked for since the last look at them, some with the place to start from. */
    this.requests = [];
    this.gate = {};
    /** How long each package takes to come, in milliseconds. */
    this.delay = 0;
    this.server = createServer((request, response) => this.#answer(request, response));
  }

  async start() {
    await new Promise((resolve) => this.server.listen(this.port ?? 0, "127.0.0.1", resolve));
    this.port = this.server.address().port;
    this.address = `http://127.0.0.1:${this.port}`;
    return this;
  }

  stop() {
    this.server.closeAllConnections();
    return new Promise((resolve) => this.server.close(resolve));
  }

  /** Adds a package or changes it. The list says that it `needs` others, that TeX Live has to `execute` some commands for it,
   * and that its archives, of which its `documentation` has one of its own, have this `hash`. */
  publish(name, entries, { needs = [], execute = [], hash, documentation = {} } = {}) {
    const archives = [entries, documentation].map((files) => xz(tar(files)));
    this.archives.set(name, archives[0]).set(`${name}.doc`, archives[1]);
    const hashes = archives.map((archive) => hash ?? sha512(archive));
    this.packages.set(name, { size: archives[0].length, paths: Object.keys(entries), needs, execute, hashes });
  }

  /** Lets requests, or only those for one package, wait until the function that this returns is called. */
  hold(name) {
    let release;
    this.gate = { name, opened: new Promise((resolve) => (release = resolve)) };
    return release;
  }

  takeRequests() {
    return this.requests.splice(0).map((url) => url.split("/").at(-1));
  }

  /** The list of all packages, with everything around the lines that matter that the real one has. */
  get #database() {
    const packages = [...this.packages].map(([name, { size, paths, needs, execute, hashes }]) => [
      `name ${name}`, "category Package", "revision 1", "shortdesc A name of no package", "relocated 1",
      "longdesc runfiles size=1",
      ...needs.map((other) => `depend ${other}`), ...execute.map((command) => `execute ${command}`),
      `containersize ${size}`, `containerchecksum ${hashes[0]}`,
      "doccontainersize 1", `doccontainerchecksum ${hashes[1]}`,
      "docfiles size=1", ` RELOC/doc/latex/${name}/example.sty details="An example"`,
      "srcfiles size=1", " RELOC/source/latex/example.sty",
      "runfiles size=1", ...paths.map((path) => ` RELOC/${path}`), "",
    ]);
    const release = ["name 00texlive.config", "category TLCore", "depend minrelease/2016", "depend release/2026", ""];
    return [...release, ...packages.flat()].join("\n");
  }

  async #answer({ url, headers }, response) {
    const start = Number(headers.range?.match(/^bytes=(\d+)-$/)?.[1] ?? 0);
    this.requests.push(start ? `${url} from ${start}` : url);
    if (!this.gate.name || url.endsWith(`/${this.gate.name}.tar.xz`)) await this.gate.opened;
    if (this.delay && url.startsWith("/archive/")) await sleep(this.delay);
    const files = {
      "/tlpkg/texlive.tlpdb.xz": () => xz(Buffer.from(this.#database)),
      "/tlpkg/texlive.tlpdb.sha512": () => Buffer.from(`${sha512(this.#database)}  texlive.tlpdb\n`),
    };
    const body = files[url]?.() ?? this.archives.get(url.match(/^\/archive\/(.*)\.tar\.xz$/)?.[1]);
    const status = !body ? 404 : !start ? 200 : start < body.length ? 206 : 416;
    const part = status === 206 ? { "Content-Range": `bytes ${start}-${body.length - 1}/${body.length}` } : {};
    response.writeHead(status, part);
    response.end(body?.subarray(start));
  }
}
