// Turns DOM events into the bytes of `Web.Event`.

import { send } from "./lean.js";
import { kept } from "./storage.js";

const nodes = new Map([[0, window], [1, document], [2, document.head], [3, document.body]]);
const numbers = new WeakMap(Array.from(nodes, ([number, node]) => [node, number]));
const files = new Map();
let fileCount = 0;

export const nodeAt = (number) => nodes.get(number);
export const numberOf = (node) => numbers.get(node);
export const fileAt = (number) => files.get(number);
export const forgetFile = (number) => files.delete(number);

export function addNode(number, node) {
  nodes.set(number, node);
  numbers.set(node, number);
}

export function forgetNode(node) {
  nodes.delete(numbers.get(node));
  numbers.delete(node);
  node.childNodes.forEach(forgetNode);
}

const width = (character) => (character > 0xffff ? 2 : 1);

/** Turns a position in UTF-16 units into one in Unicode scalar values. */
export function toScalars(text, units) {
  let count = 0;
  for (let index = 0; index < units; index += width(text.codePointAt(index))) count++;
  return count;
}

export function toUnits(text, scalars) {
  let index = 0;
  for (; scalars > 0 && index < text.length; scalars--) index += width(text.codePointAt(index));
  return index;
}

function modifiers(out, event) {
  out.flag(event.shiftKey);
  out.flag(event.ctrlKey);
  out.flag(event.altKey);
  out.flag(event.metaKey);
}

const boxOf = (node) => node.getBoundingClientRect?.() ?? { x: 0, y: 0 };

function pointer(out, event) {
  const box = boxOf(event.currentTarget);
  out.int(event.pointerId ?? 0);
  out.float(event.clientX, event.clientY, event.clientX - box.x, event.clientY - box.y);
  out.int(event.button);
  out.nat(event.buttons);
  out.nat(event.detail);
  modifiers(out, event);
}

/** Hands over a file, or a folder as a `FileSystemEntry`. */
export function writeFile(out, file) {
  files.set(fileCount, file);
  out.nat(fileCount++);
  out.text(file.name.normalize());
  out.nat(file.size ?? 0);
  out.text(file.type ?? "");
  out.flag(file.isDirectory ?? false);
}

/** Everything that comes with a drop or a paste. Folders are among the files, too, but only an entry tells what is in one. */
function brought({ items, files }) {
  const folders = Array.from(items, (item) => item.webkitGetAsEntry()).filter((entry) => entry?.isDirectory);
  const isFile = ({ name }) => !folders.some((folder) => folder.name === name);
  return [...folders, ...Array.from(files).filter(isFile)];
}

// Goes along with whatever is dragged out of this page.
const own = `application/x-typeproof-${Math.random().toString(36).slice(2)}`;
window.addEventListener("dragstart", (event) => event.dataTransfer?.setData(own, "1"), true);

/** A program can take away what it hears was moved, so everything from somewhere else is copied. */
function showEffect({ dataTransfer }) {
  if (dataTransfer) dataTransfer.dropEffect = dataTransfer.types.includes(own) ? "move" : "copy";
}

function transfer(out, event) {
  showEffect(event);
  const data = event.clipboardData ?? event.dataTransfer;
  out.byte(5);
  out.option(event.clipboardData ? null : event, (event) => pointer(out, event));
  out.text(data.getData("text/plain"));
  out.list(brought(data), (file) => writeFile(out, file));
}

function wheel(out, event) {
  const scale = [1, 16, window.innerHeight][event.deltaMode];
  out.byte(2);
  pointer(out, event);
  out.float(event.deltaX * scale, event.deltaY * scale);
}

function key(out, event) {
  out.byte(3);
  out.text(event.key, event.code);
  modifiers(out, event);
  out.flag(event.repeat);
  out.flag(event.isComposing);
}

function edit(out, event) {
  const { value = "", checked = false, files } = event.target;
  const [start, stop] = [event.target.selectionStart ?? 0, event.target.selectionEnd ?? 0];
  out.byte(4);
  out.text(event.inputType ?? "");
  out.option(event.data, (data) => out.text(data));
  out.text(value);
  out.flag(checked);
  out.nat(toScalars(value, start));
  out.nat(toScalars(value, stop));
  out.list(files ?? [], (file) => writeFile(out, file));
}

function touch(out, event) {
  const node = event.currentTarget;
  const box = boxOf(node);
  const fingers = Array.from(event.touches ?? []).filter(({ target }) => node.contains(target));
  out.byte(7);
  out.list(fingers, ({ identifier, clientX, clientY }) => {
    out.int(identifier);
    out.float(clientX, clientY, clientX - box.x, clientY - box.y);
  });
}

export function writeView(out, node) {
  if (node === window) {
    // A keyboard on the screen covers the window, which keeps its size. Zooming in hides parts of it, too, but does not count.
    const { clientWidth, clientHeight } = document.documentElement;
    const { offsetTop, height, scale } = window.visualViewport;
    out.float(0, scale > 1 ? 0 : offsetTop, clientWidth, Math.min(height * scale, clientHeight));
    out.float(clientWidth, clientHeight);
  } else {
    out.float(node.scrollLeft, node.scrollTop, node.clientWidth, node.clientHeight);
    out.float(node.scrollWidth, node.scrollHeight);
  }
}

const nothing = (out) => out.byte(0);
const pointed = (out, event) => {
  out.byte(1);
  pointer(out, event);
};
const viewed = (out, event) => {
  out.byte(6);
  writeView(out, event.currentTarget);
};

function dragged(out, event) {
  showEffect(event);
  pointed(out, event);
}

// In the order of `Web.EventKind`.
const kinds = [
  ["click", pointed],
  ["dblclick", pointed],
  ["contextmenu", pointed],
  ["mousedown", pointed],
  ["mouseup", pointed],
  ["pointerdown", pointed],
  ["pointermove", pointed],
  ["pointerup", pointed],
  ["pointercancel", pointed],
  ["pointerenter", pointed],
  ["pointerleave", pointed],
  ["touchstart", touch],
  ["touchmove", touch],
  ["touchend", touch],
  ["touchcancel", touch],
  ["wheel", wheel],
  ["keydown", key],
  ["keyup", key],
  ["beforeinput", edit],
  ["input", edit],
  ["change", edit],
  ["submit", nothing],
  ["compositionstart", edit],
  ["compositionupdate", edit],
  ["compositionend", edit],
  ["copy", nothing],
  ["cut", nothing],
  ["paste", transfer],
  ["focus", nothing],
  ["blur", nothing],
  ["scroll", viewed],
  ["resize", viewed],
  ["dragstart", pointed],
  // When the pointer reaches an element, Chrome sends it the first of these alone, and goes by that answer if the person lets go then.
  ["dragenter dragover", dragged],
  ["dragleave", pointed],
  ["drop", transfer],
  ["dragend", pointed],
  ["beforeunload", nothing],
  ["contextrestored", nothing],
  ["focusin", nothing],
  ["pagehide", nothing],
  ["select", edit],
];

function innermost(node) {
  while (node && !numbers.has(node)) node = node.parentNode;
  return numbers.get(node ?? window);
}

// A node can still get an event, such as `scroll`, after Lean has removed it.
const handlers = kinds.map(([, detail], kind) => (event) => {
  const node = numbers.get(event.currentTarget);
  if (node === undefined) return;
  send((out) => {
    out.byte(1);
    out.byte(kind);
    out.nat(node);
    out.nat(innermost(event.target));
    detail(out, event);
  }, event);
});

const namesOf = (kind) => kinds[kind][0].split(" ");
const resizeKind = kinds.findIndex(([name]) => name === "resize");
const sizes = new ResizeObserver((entries) => {
  for (const { target } of entries) tellSize(target);
});
const tellSize = (node) => handlers[resizeKind]({ target: node, currentTarget: node });
const tellWindow = () => tellSize(window);

export function listen(node, kind) {
  if (kind !== resizeKind) namesOf(kind).forEach((name) => node.addEventListener(name, handlers[kind], { passive: false }));
  else if (node !== window) sizes.observe(node);
  else ["resize", "scroll"].forEach((name) => window.visualViewport.addEventListener(name, tellWindow));
}

export function unlisten(node, kind) {
  if (kind !== resizeKind) namesOf(kind).forEach((name) => node.removeEventListener(name, handlers[kind]));
  else if (node !== window) sizes.unobserve(node);
  else ["resize", "scroll"].forEach((name) => window.visualViewport.removeEventListener(name, tellWindow));
}

const writeLocation = (out) =>
  out.text(location.origin, location.pathname, location.search, location.hash);

/** Writes a time, and how many minutes the clocks here are ahead of UTC then. */
export function writeTime(out, time) {
  out.float(time);
  out.int(-new Date(time).getTimezoneOffset());
}

const dark = matchMedia("(prefers-color-scheme: dark)");
const coarse = matchMedia("(pointer: coarse)");
let utcOffset;

// What the page before this one left for it with `reload`.
let note = history.state instanceof Uint8Array ? history.state : null;
if (note) history.replaceState(null, "");

function sendEnvironment() {
  utcOffset = new Date().getTimezoneOffset();
  send((out) => {
    out.byte(0);
    writeLocation(out);
    out.text(navigator.language, navigator.platform);
    writeTime(out, Date.now());
    writeView(out, window);
    out.float(window.devicePixelRatio);
    out.flag(dark.matches);
    out.flag(coarse.matches);
    out.option(note, (note) => out.bytes(note));
    out.option(kept(), (settings) => out.text(settings));
    out.flag(document.hasFocus());
  });
  note = null;
}

// Nothing tells that the time zone has changed, which happens to laptops on a journey.
function checkTimeZone() {
  if (new Date().getTimezoneOffset() !== utcOffset) sendEnvironment();
}

// A tab that comes to the front gets no focus if the address had it when the tab went away. One that is
// hidden may never hear of anything again.
function turnVisibility() {
  window.dispatchEvent(document.hidden ? new Event("pagehide") : new FocusEvent("focus"));
}

// Zooming resizes the window, and moving it to another screen changes the media query.
function watchPixelRatio() {
  let ratio = window.devicePixelRatio;
  const check = () => {
    if (window.devicePixelRatio === ratio) return;
    ratio = window.devicePixelRatio;
    watch();
    sendEnvironment();
  };
  const watch = () =>
    matchMedia(`(resolution: ${ratio}dppx)`).addEventListener("change", check, { once: true });
  watch();
  window.addEventListener("resize", check);
}

export function watchPage() {
  sendEnvironment();
  watchPixelRatio();
  dark.addEventListener("change", sendEnvironment);
  coarse.addEventListener("change", sendEnvironment);
  window.addEventListener("focus", checkTimeZone);
  document.addEventListener("visibilitychange", turnVisibility);
  window.addEventListener("popstate", () =>
    send((out) => {
      out.byte(2);
      writeLocation(out);
    }),
  );
}
