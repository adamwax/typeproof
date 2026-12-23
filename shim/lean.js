// Loads the WebAssembly module and carries events and commands between Lean and the page.

import { Writer } from "./wire.js";

const decoder = new TextDecoder();
const waiting = [];
/** The module, compiled. A worker can start a Lean of its own from it. */
export let program;
let wasm;
let run;
let busy = false;

const memory = (pointer, size) => new Uint8Array(wasm.memory.buffer, pointer, size);
const words = (pointer) => new DataView(wasm.memory.buffer, pointer);

const lines = { 1: "", 2: "" };

const system = {
  clock_time_get(clock, _precision, result) {
    const milliseconds = clock === 0 ? Date.now() : performance.now();
    words(result).setBigUint64(0, BigInt(Math.round(milliseconds * 1e6)), true);
    return 0;
  },

  random_get(pointer, size) {
    crypto.getRandomValues(memory(pointer, size));
    return 0;
  },

  fd_write(descriptor, vectors, count, result) {
    let size = 0;
    for (let index = 0; index < count; index++) {
      const [pointer, length] = new Uint32Array(wasm.memory.buffer, vectors + 8 * index, 2);
      lines[descriptor] += decoder.decode(memory(pointer, length));
      size += length;
    }
    const complete = lines[descriptor].split("\n");
    lines[descriptor] = complete.pop();
    for (const line of complete) (descriptor === 1 ? console.log : console.error)(line);
    words(result).setUint32(0, size, true);
    return 0;
  },

  proc_exit(code) {
    throw new WebAssembly.RuntimeError(`Lean exited with code ${code}`);
  },
};

// Lean never opens files or reads the environment, so the rest report failure.
const imports = {
  env: { emscripten_notify_memory_growth() {} },
  wasi_snapshot_preview1: new Proxy(system, {
    get: (known, name) => known[name] ?? (() => 8),
  }),
};

/** How many bytes Lean has. That never becomes less. */
export const memorySize = () => wasm.memory.buffer.byteLength;

/** Starts Lean. */
export async function load(compiled) {
  program = compiled;
  const { exports } = await WebAssembly.instantiate(program, imports);
  wasm = exports;
  wasm._initialize();
  if (!wasm.bridge_initialize()) throw new Error("Lean could not start");
}

function give(bytes) {
  const copy = wasm.bridge_allocate(bytes.length);
  memory(wasm.bridge_data(copy), bytes.length).set(bytes);
  return copy;
}

/**
 * Returns what a function answers that takes a few byte arrays. Running out of stack or memory leaves what
 * Lean keeps half changed, so nothing may be asked of it after an error.
 */
export function ask(name, ...inputs) {
  const answer = wasm.bridge_unwrap(wasm[name](...inputs.map(give)));
  if (answer === 0) return new Uint8Array();
  const bytes = memory(wasm.bridge_data(answer), wasm.bridge_size(answer)).slice();
  wasm.bridge_free(answer);
  return bytes;
}

function offerReload() {
  if (confirm("Typeproof has stopped because of an error. Reload the page?")) location.reload();
}

/** Carries out the commands that Lean answers with. */
function follow(domEvent, name, ...inputs) {
  let commands;
  try {
    commands = ask(name, ...inputs);
  } catch (error) {
    wasm = undefined;
    setTimeout(offerReload);
    throw error;
  }
  run(commands, domEvent);
}

function whileBusy(work) {
  busy = true;
  try {
    work();
    while (waiting.length > 0) dispatch(...waiting.shift());
  } finally {
    busy = false;
  }
}

const dispatch = (event, domEvent) => follow(domEvent, "typeproof_dispatch", event);

/** Sends the event that `write` encodes. One that comes up while Lean is busy waits its turn. */
export function send(write, domEvent) {
  if (!wasm) return;
  const out = new Writer();
  write(out);
  if (busy) waiting.push([out.finish(), domEvent]);
  else whileBusy(() => dispatch(out.finish(), domEvent));
}

export async function start(url, runCommands) {
  run = runCommands;
  await load(await WebAssembly.compileStreaming(fetch(url)));
  whileBusy(() => follow(undefined, "typeproof_start"));
}
