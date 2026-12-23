// Carries out the bytes of `Web.Command`.

import { draw, images, paths, trace } from "./canvas.js";
import {
  addNode,
  fileAt,
  forgetFile,
  forgetNode,
  listen,
  nodeAt,
  numberOf,
  toScalars,
  toUnits,
  unlisten,
  writeFile,
  writeTime,
  writeView,
} from "./events.js";
import { program, send } from "./lean.js";
import { forget, inherit, keep, release, remember, remind, settled, store, unstore } from "./storage.js";
import { Reader } from "./wire.js";

const sockets = new Map();
const requests = new Map();
const timers = new Map();
const measuring = new OffscreenCanvas(1, 1).getContext("2d");
let answered;
let unpacker;
/** Whether `unpacker` has nothing to do. */
let unpacked = true;
/** The most bytes that it may keep then. */
const mostIdle = 2 ** 26;

const node = (input) => nodeAt(input.nat());
const svg = "http://www.w3.org/2000/svg";

// In the order of `Web.Value`.
const values = [(input) => input.text(), (input) => input.float(), (input) => input.flag()];

// In the order of `Web.Body`.
const bodies = [() => null, (input) => input.bytes(), (input) => fileAt(input.nat())];

function select(input) {
  const field = node(input);
  const [start, stop] = [input.nat(), input.nat()];
  field.setSelectionRange(toUnits(field.value, start), toUnits(field.value, stop));
}

/** Takes the caret out, too. WebKit would go on typing there, although nothing has the focus. */
function blur(input) {
  const field = node(input);
  if (field !== document.activeElement) return;
  field.blur();
  getSelection().removeAllRanges();
}

const reveal = (shown) => shown.scrollIntoView({ block: "nearest", inline: "nearest" });

function remove(input) {
  const removed = node(input);
  removed.remove();
  forgetNode(removed);
}

/** Makes an image that is still there after the graphics card has started anew. A canvas would be empty then. */
function createImage(input) {
  const number = input.nat();
  const [width, height] = [input.nat(), input.nat()];
  const canvas = new OffscreenCanvas(width, height);
  const pixels = new ImageData(new Uint8ClampedArray(input.bytes()), width, height);
  canvas.getContext("2d", { willReadFrequently: true }).putImageData(pixels, 0, 0);
  images.set(number, canvas.transferToImageBitmap());
}

/** Keeps an image, if there is one. The picture takes up so many of its pixels. */
function finishImage(number, image, width, height) {
  if (image) images.set(number, image);
  send((out) => {
    out.byte(image ? 12 : 13);
    out.nat(number);
    if (image) out.float(width, height);
  });
}

async function decodeImage(input) {
  const number = input.nat();
  const type = input.text();
  const image = await createImageBitmap(new Blob([input.bytes()], { type })).catch(() => null);
  finishImage(number, image, image?.width, image?.height);
}

function endUnpacker() {
  unpacker.terminate();
  unpacker = undefined;
}

/** Has `worker.js` make an image. Lean waits for it before it asks for the next one. */
function unpackImage(input) {
  const number = input.nat();
  const job = input.bytes().slice();
  unpacked = false;
  const start = () => {
    unpacker ??= new Worker(new URL("worker.js", import.meta.url), { type: "module" });
    unpacker.onmessage = ({ data: { image, width, height, memory } }) => {
      unpacked = true;
      if (!image) endUnpacker();
      finishImage(number, image, width, height);
      if (unpacked && memory > mostIdle) endUnpacker();
    };
    // The server may be out of reach for a while.
    unpacker.onerror = () => {
      endUnpacker();
      setTimeout(start, 2000);
    };
    unpacker.postMessage({ program, number, job });
  };
  start();
}

function forgetImage(input) {
  const number = input.nat();
  images.get(number)?.close();
  images.delete(number);
}

function openSocket(input) {
  const number = input.nat();
  const url = new URL(input.text(), location.href);
  url.protocol = url.protocol.replace("http", "ws");
  url.searchParams.set("build", document.querySelector("meta[name=build]").content);
  const socket = new WebSocket(url);
  socket.binaryType = "arraybuffer";
  socket.onopen = () =>
    send((out) => {
      out.byte(5);
      out.nat(number);
    });
  socket.onmessage = ({ data }) =>
    send((out) => {
      out.byte(6);
      out.nat(number);
      out.bytes(new Uint8Array(data));
    });
  socket.onclose = ({ code, reason }) => {
    sockets.delete(number);
    send((out) => {
      out.byte(7);
      out.nat(number);
      out.nat(code);
      out.text(reason);
    });
  };
  sockets.set(number, socket);
}

// A browser may keep a page that somebody has left, with its connection, and the others would see this person for minutes yet.
window.addEventListener("pagehide", ({ persisted }) => {
  if (persisted) for (const socket of sockets.values()) socket.close();
});

async function request(input) {
  const number = input.nat();
  const [method, url] = [input.text(), input.text()];
  const headers = input.list(() => [input.text(), input.text()]);
  const body = bodies[input.byte()](input);
  const control = new AbortController();
  requests.set(number, control);
  try {
    const response = await fetch(url, { method, headers, body, signal: control.signal });
    const data = new Uint8Array(await response.arrayBuffer());
    if (control.signal.aborted) return;
    send((out) => {
      out.byte(8);
      out.nat(number);
      out.nat(response.status);
      out.list([...response.headers], ([name, value]) => out.text(name, value));
      out.bytes(data);
    });
  } catch (error) {
    if (control.signal.aborted) return;
    send((out) => {
      out.byte(9);
      out.nat(number);
      out.text(error.message);
    });
  } finally {
    requests.delete(number);
  }
}

function writeClipboard(input) {
  const text = input.text();
  if (answered?.type === "copy" || answered?.type === "cut") {
    answered.clipboardData.setData("text/plain", text);
    answered.preventDefault();
  } else if (navigator.clipboard) {
    navigator.clipboard.writeText(text).catch(sayNotCopied);
  } else if (!copyWithoutHttps(text)) {
    sayNotCopied();
  }
}

const sayNotCopied = () => send((out) => out.byte(23));

/** Has the browser copy as if the person had asked for it, and hands it the text then. Returns whether the browser did that. */
function copyWithoutHttps(text) {
  let isCopied = false;
  const answer = (event) => {
    event.clipboardData.setData("text/plain", text);
    event.preventDefault();
    event.stopImmediatePropagation();
    isCopied = true;
  };
  addEventListener("copy", answer, { capture: true, once: true });
  document.execCommand("copy");
  removeEventListener("copy", answer, { capture: true });
  return isCopied;
}

async function readClipboard() {
  // Without HTTPS there is no `navigator.clipboard`.
  const text = (await navigator.clipboard?.readText().catch(() => null)) ?? null;
  send((out) => {
    out.byte(10);
    out.option(text, (text) => out.text(text));
  });
}

function startTimer(input) {
  const number = input.nat();
  const ring = () =>
    send((out) => {
      out.byte(4);
      out.nat(number);
    });
  clearTimeout(timers.get(number));
  timers.set(number, setTimeout(ring, input.nat()));
}

async function readFile(input) {
  const number = input.nat();
  const data = await fileAt(number)?.arrayBuffer().catch(() => null);
  send((out) => {
    out.byte(11);
    out.nat(number);
    out.option(data, (data) => out.bytes(new Uint8Array(data)));
  });
}

/** The browser hands over a folder in parts. The last one is empty. */
async function entriesIn(folder) {
  const reader = folder.createReader();
  const entries = [];
  for (;;) {
    const part = await new Promise((resolve, reject) => reader.readEntries(resolve, reject));
    if (part.length === 0) return entries;
    entries.push(...part);
  }
}

async function readFolder(input) {
  const number = input.nat();
  const unread = [];
  const open = (entry) =>
    entry.isDirectory
      ? entry
      : new Promise((resolve, reject) => entry.file(resolve, reject)).catch(() => void unread.push(entry.name));
  const entries = await entriesIn(fileAt(number)).catch(() => void unread.push(""));
  const inside = await Promise.all((entries ?? []).map(open));
  send((out) => {
    out.byte(21);
    out.nat(number);
    out.list(inside.filter(Boolean), (file) => writeFile(out, file));
    out.list(unread, (name) => out.text(name.normalize()));
  });
}

/** A browser can still be reading the file for a while after the click. */
function download(input) {
  const name = input.text();
  const type = input.text();
  const href = URL.createObjectURL(new Blob([input.bytes()], { type }));
  Object.assign(document.createElement("a"), { href, download: name }).click();
  setTimeout(() => URL.revokeObjectURL(href), 60000);
}

function visit(input) {
  const url = new URL(input.text(), location.href);
  const newTab = input.flag();
  if (!["http:", "https:", "mailto:"].includes(url.protocol)) return;
  if (newTab) window.open(url, "_blank", "noopener");
  else location.assign(url);
}

/** The page stays if something cannot be stored. */
async function reload(input) {
  const note = input.bytes().slice();
  try {
    await settled();
  } catch {
    return;
  }
  history.replaceState(note, "");
  location.reload();
}

const writeBox = (out, { x, y, width, height }) => out.float(x, y, width, height);

function measureNode(input) {
  const number = input.nat();
  send((out) => {
    out.byte(14);
    out.nat(number);
    writeBox(out, nodeAt(number).getBoundingClientRect());
    writeView(out, nodeAt(number));
  });
}

function measureText(input) {
  const number = input.nat();
  measuring.font = input.text();
  const size = measuring.measureText(input.text());
  send((out) => {
    out.byte(15);
    out.nat(number);
    out.float(size.width, size.fontBoundingBoxAscent, size.fontBoundingBoxDescent);
  });
}

function measureCaret(input) {
  const number = input.nat();
  const text = node(input);
  const range = document.createRange();
  range.setStart(text, toUnits(text.data, input.nat()));
  send((out) => {
    out.byte(16);
    out.nat(number);
    writeBox(out, range.getClientRects()[0] ?? text.parentElement.getBoundingClientRect());
  });
}

function findCaret(input) {
  const number = input.nat();
  const caret = document.caretPositionFromPoint(...input.floats(2));
  const text = numberOf(caret?.offsetNode);
  send((out) => {
    out.byte(17);
    out.nat(number);
    out.option(caret?.offsetNode.data != null && text != null ? caret : null, (caret) => {
      out.nat(text);
      out.nat(toScalars(caret.offsetNode.data, caret.offset));
    });
  });
}

function readClock(input) {
  const times = input.list(() => input.float());
  send((out) => {
    out.byte(18);
    writeTime(out, Date.now());
    out.list(times, (time) => writeTime(out, time));
  });
}

// In the order of `Web.Command`.
const commands = [
  (input) => addNode(input.nat(), document.createElement(input.text())),
  (input) => addNode(input.nat(), document.createElementNS(svg, input.text())),
  (input) => addNode(input.nat(), document.createTextNode(input.text())),
  (input) => (node(input).textContent = input.text()),
  (input) => node(input).setAttribute(input.text(), input.text()),
  (input) => node(input).removeAttribute(input.text()),
  (input) => (node(input)[input.text()] = values[input.byte()](input)),
  (input) => node(input).style.setProperty(input.text(), input.text()),
  (input) => node(input).classList.toggle(input.text(), input.flag()),
  (input) => node(input).insertBefore(node(input), input.option(() => node(input))),
  remove,
  (input) => node(input).focus({ preventScroll: true }),
  blur,
  select,
  (input) => node(input).scrollTo(input.float(), input.float()),
  (input) => reveal(node(input)),
  (input) => node(input).setPointerCapture(input.int()),
  (input) => listen(node(input), input.byte()),
  (input) => unlisten(node(input), input.byte()),
  () => answered?.preventDefault(),
  () => answered?.stopPropagation(),
  (input) => draw(node(input).getContext("2d"), input),
  (input) => paths.set(input.nat(), trace(new Path2D(), input)),
  (input) => paths.delete(input.nat()),
  createImage,
  decodeImage,
  forgetImage,
  openSocket,
  (input) => sockets.get(input.nat()).send(input.bytes()),
  (input) => sockets.get(input.nat()).close(),
  request,
  (input) => requests.get(input.nat())?.abort(),
  writeClipboard,
  readClipboard,
  startTimer,
  (input) => clearTimeout(timers.get(input.nat())),
  () =>
    requestAnimationFrame((time) =>
      send((out) => {
        out.byte(3);
        out.float(time);
      }),
    ),
  readFile,
  (input) => forgetFile(input.nat()),
  download,
  (input) => (document.title = input.text()),
  (input) => {
    const url = input.text();
    history[input.flag() ? "pushState" : "replaceState"](null, "", url);
  },
  visit,
  measureNode,
  measureText,
  measureCaret,
  findCaret,
  (input) => console.log(input.text()),
  readClock,
  (input) => node(input).scrollBy(input.float(), input.float()),
  store,
  unstore,
  inherit,
  reload,
  keep,
  () => reveal(document.activeElement),
  unpackImage,
  release,
  readFolder,
  remember,
  remind,
  forget,
];

export function run(bytes, domEvent) {
  const input = new Reader(bytes);
  answered = domEvent;
  while (!input.done) commands[input.byte()](input);
  answered = undefined;
}
