import { spawn } from "node:child_process";
import { existsSync } from "node:fs";
import net from "node:net";
import { availableParallelism } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

export const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");

/** The path of one of our programs. */
export function bin(name) {
  const program = path.join(root, ".lake/build/bin", name);
  if (existsSync(program)) return program;
  console.error(`There is no ${program}. \`lake test -- ${path.basename(process.argv[1])}\` builds all that this test needs, and runs it.`);
  process.exit(1);
}

let failures = 0;

export function check(name, passed, detail = "") {
  console.log(`${passed ? "ok  " : "FAIL"} ${name}${passed || !detail ? "" : `\n       ${detail}`}`);
  if (!passed) failures += 1;
}

export function checkEqual(name, actual, expected) {
  const [a, e] = [JSON.stringify(actual), JSON.stringify(expected)];
  check(name, a === e, `expected ${e}\n       actual   ${a}`);
}

/** Prints the total and sets the exit code. */
export function finish() {
  console.log(`${failures} failed`);
  process.exitCode = failures === 0 ? 0 : 1;
}

/** Whether the server compiles more than one document at a time here. It keeps half of the processors for everything else. */
export const compilesSeveral = availableParallelism() > 3;

export const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

const running = new Set();
process.once("exit", () => running.forEach((child) => child.kill("SIGKILL")));

/** Starts a process and resolves once a line of its output matches `ready`. */
export function start(command, args, ready, options = {}) {
  const child = spawn(command, args, { stdio: ["ignore", "pipe", "inherit"], ...options });
  running.add(child);
  child.once("exit", () => running.delete(child));
  return new Promise((resolve, reject) => {
    let output = "";
    child.stdout.on("data", (data) => {
      output += data;
      const match = output.match(ready);
      if (match) resolve({ child, match });
    });
    child.on("exit", (code, signal) => reject(new Error(`${command} ended early: ${code ?? signal}`)));
  });
}

export function stop(child, signal = "SIGKILL") {
  if (!child || child.exitCode !== null || child.signalCode !== null) return Promise.resolve();
  const ended = new Promise((resolve) => child.once("exit", resolve));
  child.kill(signal);
  return ended;
}

/** A TCP connection with reads that wait for what they need. */
export class Raw {
  static open(port) {
    return new Promise((resolve, reject) => {
      const socket = net.connect(port, "127.0.0.1", () => resolve(new Raw(socket)));
      socket.once("error", reject);
    });
  }

  constructor(socket) {
    this.socket = socket;
    this.buffer = Buffer.alloc(0);
    this.ended = false;
    this.wake = () => {};
    socket.setNoDelay(true);
    socket.on("data", (data) => {
      this.buffer = Buffer.concat([this.buffer, data]);
      this.wake();
    });
    for (const event of ["end", "close", "error"]) {
      socket.on(event, () => {
        this.ended = true;
        this.wake();
      });
    }
  }

  write(data) {
    this.socket.write(data);
  }

  /** Waits until `take(buffer)` returns something other than undefined, or the connection ends. */
  async until(take, timeout = 5000) {
    const deadline = Date.now() + timeout;
    for (;;) {
      const result = take(this.buffer);
      if (result !== undefined) return result;
      if (this.ended) return undefined;
      if (Date.now() >= deadline) throw new Error("timed out waiting for the server");
      await new Promise((resolve) => {
        this.wake = resolve;
        setTimeout(resolve, Math.min(250, deadline - Date.now()));
      });
    }
  }

  bytes(count) {
    return this.until((buffer) => {
      if (buffer.length < count) return undefined;
      this.buffer = buffer.subarray(count);
      return buffer.subarray(0, count);
    });
  }

  /** Reads one HTTP response. */
  async response(method = "GET") {
    const head = await this.until((buffer) => {
      const end = buffer.indexOf("\r\n\r\n");
      if (end < 0) return undefined;
      this.buffer = buffer.subarray(end + 4);
      return buffer.subarray(0, end).toString("latin1");
    });
    if (head === undefined) return undefined;
    const [statusLine, ...lines] = head.split("\r\n");
    const headers = Object.fromEntries(
      lines.map((line) => [line.slice(0, line.indexOf(":")).toLowerCase(), line.slice(line.indexOf(":") + 1).trim()]),
    );
    const status = Number(statusLine.split(" ")[1]);
    const length = status < 200 || method === "HEAD" ? 0 : Number(headers["content-length"] ?? 0);
    return { status, headers, body: await this.bytes(length) };
  }

  async closed(timeout = 5000) {
    await this.until(() => (this.ended ? true : undefined), timeout);
    return this.ended;
  }

  destroy() {
    this.socket.destroy();
  }
}
