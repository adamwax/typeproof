// Checks the HTTP and WebSocket layers against RFC 9112 and RFC 6455 with bytes no well-behaved client
// would send. Run after `lake build test-server`: node Tests/Server/protocol.mjs
// Add --slow to also wait out the heartbeat, which takes a minute.

import crypto from "node:crypto";
import { Raw, bin, check, checkEqual, finish, sleep, start, stop } from "./lib.mjs";

const { child, match } = await start(bin("test-server"), ["echo"], /^(\d+)\n/);
const port = Number(match[1]);

const [CONTINUATION, TEXT, BINARY, CLOSE, PING, PONG] = [0, 1, 2, 8, 9, 10];

function frame(opcode, payload = Buffer.alloc(0), options = {}) {
  const { final = true, masked = true, reserved = 0, lengthBytes } = options;
  payload = Buffer.from(payload);
  const extension = lengthBytes ?? (payload.length < 126 ? 0 : payload.length < 65536 ? 2 : 8);
  const head = Buffer.alloc(2 + extension);
  head[0] = (final ? 0x80 : 0) | (reserved << 4) | opcode;
  head[1] = (masked ? 0x80 : 0) | (extension === 0 ? payload.length : extension === 2 ? 126 : 127);
  if (extension === 2) head.writeUInt16BE(payload.length, 2);
  if (extension === 8) head.writeBigUInt64BE(BigInt(payload.length), 2);
  if (!masked) return Buffer.concat([head, payload]);
  const key = crypto.randomBytes(4);
  return Buffer.concat([head, key, payload.map((byte, i) => byte ^ key[i % 4])]);
}

const handshake = (extra = {}) => {
  const headers = {
    Host: `127.0.0.1:${port}`,
    Upgrade: "websocket",
    Connection: "Upgrade",
    "Sec-WebSocket-Key": "dGhlIHNhbXBsZSBub25jZQ==",
    "Sec-WebSocket-Version": "13",
    ...extra,
  };
  const lines = Object.entries(headers).filter(([, value]) => value !== null).map(([name, value]) => `${name}: ${value}`);
  return `GET /socket HTTP/1.1\r\n${lines.join("\r\n")}\r\n\r\n`;
};

async function open(first = Buffer.alloc(0)) {
  const raw = await Raw.open(port);
  raw.write(Buffer.concat([Buffer.from(handshake()), first]));
  const response = await raw.response();
  if (response.status !== 101) throw new Error(`the handshake got ${response.status}`);
  return raw;
}

async function read(raw) {
  const head = await raw.bytes(2);
  if (!head) return undefined;
  if (head[1] & 0x80) throw new Error("a server frame is masked");
  let length = head[1] & 0x7f;
  if (length === 126) length = (await raw.bytes(2)).readUInt16BE();
  else if (length === 127) length = Number((await raw.bytes(8)).readBigUInt64BE());
  return { final: (head[0] & 0x80) !== 0, opcode: head[0] & 0x0f, payload: await raw.bytes(length) };
}

/** Sends `chunks` and checks that the server closes with `code` and then ends the connection. */
async function checkFails(name, code, ...chunks) {
  const raw = await open();
  for (const chunk of chunks) raw.write(chunk);
  let last;
  for (;;) {
    last = await read(raw);
    if (!last || last.opcode === CLOSE) break;
  }
  checkEqual(name, last && last.payload.length >= 2 ? last.payload.readUInt16BE() : null, code);
  check(`${name}, then hangs up`, await raw.closed());
  raw.destroy();
}

async function checkEchoes(name, opcode, payload, chunks) {
  const raw = await open();
  for (const chunk of chunks) {
    raw.write(chunk);
    if (chunks.length > 1) await sleep(1);
  }
  const echoed = await read(raw);
  check(name, echoed.final && echoed.opcode === opcode && echoed.payload.equals(Buffer.from(payload)));
  raw.destroy();
}

// The handshake.
{
  const raw = await Raw.open(port);
  raw.write(handshake());
  const response = await raw.response();
  checkEqual("the RFC 6455 sample key gets its published answer", response.headers["sec-websocket-accept"], "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=");
  checkEqual("the handshake switches protocols", [response.status, response.headers.upgrade, response.headers.connection], [101, "websocket", "Upgrade"]);
  raw.destroy();
}
for (const [name, extra, status] of [
  ["a list of connection options", { Connection: "keep-alive, Upgrade" }, 101],
  ["mixed case", { Upgrade: "WebSocket", Connection: "upgrade" }, 101],
  ["no key", { "Sec-WebSocket-Key": null }, 400],
  ["a key of the wrong length", { "Sec-WebSocket-Key": "c2hvcnQ=" }, 400],
  ["no upgrade", { Upgrade: null }, 400],
  ["no connection option", { Connection: null }, 400],
  ["an old version", { "Sec-WebSocket-Version": "8" }, 426],
  ["a body", { "Content-Length": "3" }, 400],
]) {
  const raw = await Raw.open(port);
  raw.write(handshake(extra));
  checkEqual(`a handshake with ${name}`, (await raw.response()).status, status);
  raw.destroy();
}

// Messages.
for (const size of [0, 1, 125, 126, 127, 65535, 65536, 1048576]) {
  const payload = crypto.randomBytes(size);
  await checkEchoes(`a binary message of ${size} bytes`, BINARY, payload, [frame(BINARY, payload)]);
}
await checkEchoes("a text message", TEXT, "Größe 漢字 🍃", [frame(TEXT, "Größe 漢字 🍃")]);
{
  const payload = crypto.randomBytes(300);
  const bytes = frame(BINARY, payload);
  await checkEchoes("a message that arrives byte by byte", BINARY, payload, [...bytes].map((byte) => Buffer.of(byte)));
}
{
  const raw = await open(frame(BINARY, "early"));
  checkEqual("a message sent right behind the handshake", (await read(raw)).payload.toString(), "early");
  raw.destroy();
}
{
  const text = Buffer.from("漢字");
  await checkEchoes("a character split between fragments", TEXT, text, [
    frame(TEXT, text.subarray(0, 1), { final: false }),
    frame(CONTINUATION, text.subarray(1, 4), { final: false }),
    frame(CONTINUATION, text.subarray(4)),
  ]);
}
{
  const raw = await open();
  raw.write(Buffer.concat([
    frame(TEXT, "frag", { final: false }),
    frame(PING, "between"),
    frame(CONTINUATION, "ments"),
    frame(BINARY, "next"),
  ]));
  const got = [await read(raw), await read(raw), await read(raw)].map(({ opcode, payload }) => [opcode, payload.toString()]);
  checkEqual("a ping between fragments, then another message", got, [[PONG, "between"], [TEXT, "fragments"], [BINARY, "next"]]);
  raw.destroy();
}
{
  const raw = await open();
  const pings = Array.from({ length: 10 }, (_, i) => `ping ${i}`);
  raw.write(Buffer.concat([frame(PONG, "unasked"), ...pings.map((text) => frame(PING, text))]));
  const got = [];
  for (const _ of pings) got.push((await read(raw)).payload.toString());
  checkEqual("ten pings are answered in order and a stray pong is ignored", got, pings);
  raw.destroy();
}

// Bytes no client may send.
await checkFails("an unmasked frame", 1002, frame(TEXT, "x", { masked: false }));
for (const reserved of [1, 2, 4, 7]) await checkFails(`reserved bits ${reserved}`, 1002, frame(TEXT, "x", { reserved }));
for (const opcode of [3, 4, 5, 6, 7, 11, 12, 13, 14, 15]) await checkFails(`opcode ${opcode}`, 1002, frame(opcode, "x"));
await checkFails("a fragmented ping", 1002, frame(PING, "x", { final: false }));
await checkFails("a ping of 126 bytes", 1002, frame(PING, Buffer.alloc(126)));
await checkFails("a continuation of nothing", 1002, frame(CONTINUATION, "x"));
await checkFails("a message inside a fragmented one", 1002, frame(TEXT, "x", { final: false }), frame(TEXT, "y"));
await checkFails("a short length in two bytes", 1002, frame(BINARY, "x", { lengthBytes: 2 }));
await checkFails("a short length in eight bytes", 1002, frame(BINARY, Buffer.alloc(200), { lengthBytes: 8 }));
await checkFails("text that is not UTF-8", 1007, frame(TEXT, Buffer.of(0xce, 0xba, 0xed, 0xa0, 0x80)));
await checkFails("text that stops inside a character", 1007, frame(TEXT, Buffer.of(0xe6, 0xbc)));
await checkFails("a message over the limit, from its header alone", 1009, frame(BINARY, Buffer.alloc(1048577)).subarray(0, 14));
await checkFails("fragments that add up to more than the limit", 1009,
  frame(BINARY, Buffer.alloc(1048576), { final: false }), frame(CONTINUATION, "x"));
await checkFails("a length of 2^63", 1009, Buffer.of(0x82, 0xff, 0x80, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4));

// Closing.
const closing = (code, reason = "") => {
  const payload = Buffer.concat([Buffer.alloc(2), Buffer.from(reason)]);
  payload.writeUInt16BE(code);
  return frame(CLOSE, payload);
};
for (const code of [1000, 1001, 1002, 1003, 1007, 1008, 1009, 1010, 1011, 3000, 3999, 4000, 4999]) {
  await checkFails(`a close with code ${code} is echoed`, code, closing(code, "bye"));
}
for (const code of [0, 999, 1004, 1005, 1006, 1015, 1016, 1100, 2000, 2999, 5000, 65535]) {
  await checkFails(`a close with code ${code} is refused`, 1002, closing(code));
}
await checkFails("a close with the longest reason", 1000, closing(1000, "x".repeat(123)));
await checkFails("a close with one byte", 1002, frame(CLOSE, "x"));
await checkFails("a close whose reason is not UTF-8", 1007, closing(1000, Buffer.of(0xff)));
await checkFails("a close without a code", null, frame(CLOSE));

// Another implementation of the protocol.
{
  const socket = new WebSocket(`ws://127.0.0.1:${port}/socket`);
  socket.binaryType = "arraybuffer";
  await new Promise((resolve, reject) => Object.assign(socket, { onopen: resolve, onerror: reject }));
  const payload = crypto.randomBytes(200000);
  const got = new Promise((resolve) => { socket.onmessage = (event) => resolve(Buffer.from(event.data)); });
  socket.send(payload);
  check("Node's own client gets its message back", (await got).equals(payload));
  const closed = new Promise((resolve) => { socket.onclose = resolve; });
  socket.close(1000, "done");
  const event = await closed;
  checkEqual("Node's own client closes cleanly", [event.code, event.wasClean], [1000, true]);
}

// HTTP.
const get = (path, headers = "") => `GET ${path} HTTP/1.1\r\nHost: x\r\n${headers}\r\n`;
{
  const raw = await Raw.open(port);
  raw.write(get("/") + get("/a") + get("/b"));
  const got = [await raw.response(), await raw.response(), await raw.response()];
  checkEqual("three pipelined requests on one connection", got.map(({ status, body }) => [status, body.toString()]), Array(3).fill([200, "hello\n"]));
  raw.write(`HEAD / HTTP/1.1\r\nHost: x\r\n\r\n${get("/")}`);
  const head = await raw.response("HEAD");
  checkEqual("HEAD has a length and no body", [head.headers["content-length"], (await raw.response()).body.toString()], ["6", "hello\n"]);
  raw.write("POST /echo HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n4\r\ndefg\r\n0\r\n\r\n");
  checkEqual("a chunked body", (await raw.response()).body.toString(), "abcdefg");
  raw.write("POST /echo HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 4\r\n\r\n");
  checkEqual("100 Continue comes before the body", (await raw.response()).status, 100);
  raw.write("body");
  checkEqual("and the body is read after it", (await raw.response()).body.toString(), "body");
  raw.write(get("/broken"));
  const broken = await raw.response();
  check("a handler that throws gets a 500 without details", broken.status === 500 && !broken.body.includes("purpose"));
  raw.write(get("/", "Connection: close\r\n"));
  checkEqual("Connection: close is honored", [(await raw.response()).headers.connection, await raw.closed()], ["close", true]);
}
{
  const body = crypto.randomBytes(1048576);
  const response = await fetch(`http://127.0.0.1:${port}/echo`, { method: "POST", body });
  check("a body as long as the limit comes back", Buffer.from(await response.arrayBuffer()).equals(body));
  const large = Buffer.from(await (await fetch(`http://127.0.0.1:${port}/large`)).arrayBuffer());
  check("a 5 MB response arrives whole", large.length === 5000000 && large.every((byte) => byte === 7));
}
{
  const { child, match } = await start("/bin/sh", ["-c", 'exec "$0" echo 2>&1', bin("test-server")], /^(\d+)\n/);
  child.stdout.destroy();
  const raw = await Raw.open(Number(match[1]));
  raw.write(get("/broken") + get("/"));
  checkEqual("a request that fails has an answer, even if nobody hears what the server says about it",
    [(await raw.response())?.status, (await raw.response())?.status], [500, 200]);
  await stop(child);
}
for (const [name, request, status] of [
  ["a declared body over the limit", `POST /echo HTTP/1.1\r\nHost: x\r\nContent-Length: 1048577\r\n\r\n${"x".repeat(1048577)}`, 413],
  ["no host", "GET / HTTP/1.1\r\n\r\n", 400],
  ["two lengths", "POST /echo HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\nab", 400],
  ["a length and chunks", "POST /echo HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", 400],
  ["garbage", "\x16\x03\x01\x02\r\n\r\n", 400],
  ["a head over the limit", `GET / HTTP/1.1\r\nHost: x\r\n${`A: ${"x".repeat(8000)}\r\n`.repeat(10)}\r\n`, 431],
]) {
  const raw = await Raw.open(port);
  raw.write(request);
  const response = await raw.response();
  checkEqual(`a request with ${name}`, response?.status, status);
  check(`a request with ${name}, then hangs up`, await raw.closed());
  raw.destroy();
}
{
  const raw = await Raw.open(port);
  raw.write("GET / HTTP/1.1\r\nHost: x\r\n");
  const started = Date.now();
  check("a head that never ends is given up after ten seconds", await raw.closed(15000) && Date.now() - started > 9000);
  raw.destroy();
}
{
  const many = [];
  while (many.length < 300) many.push(...(await Promise.all(Array.from({ length: 50 }, () => open()))));
  for (const raw of many) raw.write(frame(TEXT, "all"));
  const got = await Promise.all(many.map(read));
  check("300 sockets open at once", got.every(({ payload }) => payload.toString() === "all"));
  for (const raw of many) raw.destroy();
}

if (process.argv.includes("--slow")) {
  const [silent, lively] = [await open(), await open()];
  const started = Date.now();
  const seconds = () => Math.round((Date.now() - started) / 1000);
  const answering = (async () => {
    for (let pings = 0; pings < 2; pings += 1) {
      const ping = await lively.until((buffer) => (buffer.length >= 2 ? buffer.subarray(0, 2) : undefined), 40000);
      lively.buffer = lively.buffer.subarray(2);
      if ((ping[0] & 0x0f) !== PING) return false;
      lively.write(frame(PONG));
    }
    return !lively.ended;
  })();
  const ping = await silent.until((buffer) => (buffer.length >= 2 ? buffer[0] & 0x0f : undefined), 40000);
  check(`a silent client is pinged (after ${seconds()} s)`, ping === PING && seconds() >= 29);
  const closed = await silent.closed(40000);
  check(`and dropped if it stays silent (after ${seconds()} s)`, closed && seconds() >= 59);
  check("a client that answers pings is kept", await answering);
}

await stop(child);
finish();
