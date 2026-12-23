// Tries every route and every message as each kind of person, and as other sites.
import { execFile } from "node:child_process";
import { readdirSync } from "node:fs";
import { networkInterfaces } from "node:os";
import { bin, check, checkEqual, finish, Raw, sleep } from "./lib.mjs";
import { codec, Person, Server, temporaryFolder } from "./client.mjs";

const server = await new Server(temporaryFolder()).start();
const [ada, ben, cyd, dan, eli] = await Promise.all(["ada", "ben", "cyd", "dan", "eli"].map((name) => Person.register(server, name)));
const nobody = new Person(server, "nobody");
const people = [ada, ben, eli, cyd, dan, nobody];
const project = await ada.createProject("Secret plans");
await ada.share(project, ben, "editor");
await ada.share(project, cyd, "viewer");
await ada.share(project, eli, "commenter");
const doc = await ada.upload(project, "main.tex", "pdf secret\nsources main.tex\n");
const own = await dan.createProject("My own");
const base = `/api/projects/${project}`;

const compile = async (person, id) => {
  const socket = await person.join(id);
  socket.send("compile", doc);
  const { pdf } = (await socket.next("compiled")).compiled;
  await socket.close();
  return pdf;
};
const pdf = await compile(cyd, project);
check("a viewer may compile", pdf !== null);

// For each route: what the owner, an editor, a viewer, someone else, and someone who is not logged in get. Someone who may
// comment gets the same as a viewer.
const viewer = codec.roleBody("viewer");
const emptyZip = Buffer.concat([Buffer.from("PK\x05\x06"), Buffer.alloc(18)]);
for (const [method, route, body, ...expected] of [
  ["GET", "/api/account", undefined, 200, 200, 200, 200, 401],
  ["PUT", "/api/password", codec.passwordChange("a guess", "another password"), 403, 403, 403, 403, 401],
  ["POST", "/api/logout/others", undefined, 204, 204, 204, 204, 401],
  ["GET", "/api/git-passwords", undefined, 200, 200, 200, 200, 401],
  ["POST", "/api/git-passwords", codec.textBody("laptop"), 201, 201, 201, 201, 401],
  ["DELETE", "/api/git-passwords/0123", undefined, 404, 404, 404, 404, 401],
  ["POST", "/api/projects", codec.textBody("Another"), 201, 201, 201, 201, 401],
  ["POST", "/api/projects/zip?name=Unpacked", emptyZip, 201, 201, 201, 201, 401],
  ["GET", `${base}/zip`, undefined, 200, 200, 200, 404, 401],
  ["PUT", `${base}/name`, codec.textBody("Secret plans"), 204, 403, 403, 404, 401],
  ["POST", `${base}/copy`, codec.textBody("Copy of {}"), 201, 201, 201, 404, 401],
  ["GET", `${base}/members`, undefined, 200, 200, 200, 404, 401],
  ["PUT", `${base}/members/dan`, viewer, null, 403, 403, 404, 401],
  ["DELETE", `${base}/members/ben`, undefined, null, null, 403, 404, 401],
  ["GET", `${base}/links`, undefined, 200, 403, 403, 404, 401],
  ["POST", `${base}/links/editor`, undefined, 201, 403, 403, 404, 401],
  ["DELETE", `${base}/links/editor`, undefined, 204, 403, 403, 404, 401],
  ["POST", "/api/join", codec.textBody("0123456789abcdef0123456789abcdef"), 404, 404, 404, 404, 401],
  ["GET", `${base}/files/${doc}`, undefined, 200, 200, 200, 404, 401],
  ["POST", `${base}/files?name=new-{}.tex`, "text", 201, 201, 403, 404, 401],
  ["PUT", `${base}/files/${doc}`, "pdf secret\nsources main.tex\n", 200, 200, 403, 404, 401],
  ["GET", pdf, undefined, 200, 200, 200, 404, 401],
  ["GET", pdf.replace(".pdf", ".sources"), undefined, 200, 200, 200, 404, 401],
  ["DELETE", base, undefined, null, 403, 403, 404, 401],
  ["GET", `${base}/nothing`, undefined, 404, 404, 404, 404, 401],
]) {
  expected.splice(2, 0, expected[2]);
  const got = [];
  for (const [index, person] of people.entries()) {
    if (expected[index] === null) got.push(null);
    else got.push((await person.request(method, route.replace("{}", person.name), body)).status);
  }
  checkEqual(`${method} ${route.replace(project, "ID").replace(doc, "DOC").replace(/[0-9a-f]{32}/, "BUILD")} for owner, editor, commenter, viewer, other, nobody`, got, expected);
}
const members = codec.readMembers((await ada.request("GET", `${base}/members`)).body);
checkEqual("none of that changed the members", members.map((m) => [m.user, m.role]),
  [["ada", "owner"], ["ben", "editor"], ["cyd", "viewer"], ["eli", "commenter"]]);
checkEqual("someone else does not see the project in their list",
  codec.readAccount((await dan.request("GET", "/api/account")).body).projects.map((p) => p.name).sort(), ["Another", "My own", "Unpacked"]);

const edit = [{ insert: "changed" }];
const messages = [
  ["openDoc", doc], ["submit", doc, 1, edit], ["place", doc, null], ["compile", doc],
  ["changeTree", { rename: { id: doc, name: "taken-over.tex" } }], ["readHistory", doc],
  ["readRevision", doc, 1], ["readChanges", doc, 1], ["restore", doc, 1], ["resume", "session", doc, 0, "", null],
  ["resume", "session", doc, 0, "", edit], ["setRoot", doc], ["accept", doc, []], ["reject", doc, []], ["reopen", doc, 1],
];
const label = (message) => message[0] + (message[5] ? " with an edit" : "");
const bringsEdit = (message) => message[0] === "submit" || Array.isArray(message[5]);
const answers = async (socket, messages, hasFile = true) => {
  const got = [];
  for (const message of messages) {
    socket.messages.length = 0;
    socket.send(...message);
    got.push(Object.keys(await socket.answer())[0]);
    // The file as it is comes after that.
    if (got.at(-1) === "refused" && hasFile) await socket.next("snapshot");
  }
  return got;
};
const allRefused = messages.map(() => "failed");
{
  const socket = await dan.connect();
  checkEqual(`${messages.length} messages without joining are all refused`, await answers(socket, messages), allRefused);
  socket.send("join", project);
  await socket.next("failed");
  check("someone else cannot join", true);
  checkEqual("and all their messages are still refused", await answers(socket, messages), allRefused);
  socket.send("join", own);
  await socket.next("session");
  await socket.next("joined");
  await socket.next("role");
  await socket.next("tree");
  await socket.next("learnedWords");
  const asking = messages.filter(([name]) => name !== "place");
  checkEqual("nor can they reach its files from a project of their own", await answers(socket, asking, false),
    asking.map((message) => (bringsEdit(message) ? "refused" : "failed")));
  socket.send("place", doc, [1, 0]);
  await answers(socket, [["openDoc", doc]], false);
  checkEqual("nor be in them", socket.people, [["dan", null]]);
  await socket.close();
}
{
  const socket = await cyd.join(project);
  const answered = messages.filter(([name]) => name !== "place");
  const got = await answers(socket, answered);
  const refusal = (message) => {
    if (bringsEdit(message)) return "refused";
    return ["changeTree", "restore", "setRoot", "accept", "reject", "reopen"].includes(message[0]) ? "failed" : null;
  };
  checkEqual("a viewer may read and compile, but not change anything",
    answered.map((message, i) => [label(message), ["failed", "refused"].includes(got[i]) ? got[i] : null]),
    answered.map((message) => [label(message), refusal(message)]));
  const other = await ben.join(project);
  other.send("openDoc", doc);
  const { revision } = (await other.next("snapshot")).snapshot;
  socket.send("place", doc, [revision, 2]);
  checkEqual("a viewer's cursor is shown to the others", await other.next("cursor"),
    { cursor: { doc, user: "cyd", position: 2 } });
  await other.close();
  const text = (await ada.request("GET", `${base}/files/${doc}`)).body.toString();
  checkEqual("the file is as it was", text, "pdf secret\nsources main.tex\n");
  await socket.close();
}
{
  const reason = "Your role in this project does not allow that.";
  const read = async () => (await ada.request("GET", `${base}/files/${doc}`)).body.toString();
  const text = await read();
  const pages = [await ben.join(project), await ben.join(project)];
  checkEqual("a page hears what the role is", pages.map(({ role }) => role), ["editor", "editor"]);
  const [socket, other] = pages;
  socket.send("openDoc", doc);
  const { revision } = (await socket.next("snapshot")).snapshot;
  await ada.share(project, ben, "viewer");
  socket.send("submit", doc, revision, edit);
  checkEqual("whoever gets another role hears of it on each page",
    [(await socket.next("role")).role, (await other.next("role")).role], ["viewer", "viewer"]);
  checkEqual("an editor who becomes a viewer cannot go on editing", await socket.next("refused"), { refused: { doc, reason } });
  checkEqual("and gets the file as it is", (await socket.next("snapshot")).snapshot, { doc, revision, text, review: [] });
  other.send("resume", socket.session, doc, revision, text, edit);
  checkEqual("nor does an edit count that comes after a connection was lost",
    await other.next("refused"), { refused: { doc, reason } });
  await other.next("snapshot");
  checkEqual("nothing of that is in the file", await read(), text);

  await ada.share(project, ben, "editor");
  await other.next("role");
  other.send("submit", doc, revision, edit);
  await other.next("accepted");
  await ada.share(project, ben, "viewer");
  const late = await ben.join(project);
  late.send("resume", socket.session, doc, revision, text, edit);
  checkEqual("whoever sends an edit again that was in time hears so",
    (await late.next("accepted")).accepted.revision, revision + 1);
  checkEqual("and it is in the file once", await read(), `changed${text}`);
  for (const page of [other, late]) await page.close();
  checkEqual("a member may leave", (await ben.request("DELETE", `${base}/members/ben`)).status, 204);
  checkEqual("whoever is no longer a member is disconnected", (await socket.whenClosed())?.code, 1008);
  const again = await ben.connect();
  again.send("join", project);
  check("and cannot join again", (await again.next("failed")).failed !== undefined);
  await again.close();
}
checkEqual("the last owner cannot leave", (await ada.request("DELETE", `${base}/members/ada`)).status, 409);
checkEqual("the last owner cannot become a viewer", (await ada.request("PUT", `${base}/members/ada`, viewer)).status, 409);
checkEqual("a name that nobody has cannot be a member", (await ada.request("PUT", `${base}/members/zoe`, viewer)).status, 404);
{
  const { secret } = codec.readLink((await ada.request("POST", `${base}/links/viewer`)).body);
  const pages = [await ada.join(project), await cyd.join(project)];
  for (const [what, deed] of [
    ["comes through a link", () => ben.request("POST", "/api/join", codec.textBody(secret))],
    ["may do something else", () => ada.share(project, ben, "editor")],
    ["leaves", () => ben.request("DELETE", `${base}/members/ben`)],
    ["is let in by name", () => ada.share(project, ben, "viewer")],
    ["is removed", () => ada.request("DELETE", `${base}/members/ben`)],
  ]) {
    await deed();
    for (const page of pages) await page.next("membersChanged");
    check(`everyone in the project hears that somebody ${what}`, true);
  }
  for (const page of pages) await page.close();
  await ada.request("DELETE", `${base}/links/viewer`);
}

{
  const makeLink = async (role) => codec.readLink((await ada.request("POST", `${base}/links/${role}`)).body).secret;
  const links = async () => codec.readLinks((await ada.request("GET", `${base}/links`)).body);
  const open = async (person, secret) => {
    const { status, body } = await person.request("POST", "/api/join", codec.textBody(secret));
    return status === 200 ? codec.readProject(body) : status;
  };
  const roles = async () => Object.fromEntries(
    codec.readMembers((await ada.request("GET", `${base}/members`)).body).map(({ user, role }) => [user, role]));
  const [fay, gus, hal] = await Promise.all(["fay", "gus", "hal"].map((name) => Person.register(server, name)));
  const kinds = ["viewer", "commenter", "editor"];
  const secrets = [];
  for (const role of kinds) secrets.push(await makeLink(role));
  const [reading, commenting, editing] = secrets;
  check("each link has a secret of 128 bits", secrets.every((secret) => /^[0-9a-f]{32}$/.test(secret)) && new Set(secrets).size === 3);
  const all = kinds.map((role, i) => ({ role, secret: secrets[i] }));
  checkEqual("the owner can read them again", await links(), all);
  checkEqual("a link that is on stays the same", [await makeLink("viewer"), await makeLink("editor"), await links()], [reading, editing, all]);

  const said = async (secret) => {
    const { status, headers, body } = await nobody.request("POST", "/api/join", codec.textBody(secret));
    return [status, body.toString(), [...headers].filter(([name]) => name !== "date")];
  };
  checkEqual("whoever is not signed in cannot tell a link that works from one that does not", await said(editing), await said("f".repeat(32)));

  const { changed } = codec.readAccount((await ada.request("GET", "/api/account")).body).projects.find(({ id }) => id === project);
  checkEqual("a link to read lets someone in who can read", await open(fay, reading), { id: project, name: "Secret plans", role: "viewer", changed });
  checkEqual("a link to comment lets them comment", (await open(fay, commenting)).role, "commenter");
  checkEqual("a link to edit lets them edit", (await open(fay, editing)).role, "editor");
  checkEqual("a link to read or to comment takes nothing away",
    [(await open(fay, reading)).role, (await open(fay, commenting)).role, (await open(ada, reading)).role], ["editor", "editor", "owner"]);
  checkEqual("nor does it change anyone else", await roles(), { ada: "owner", cyd: "viewer", eli: "commenter", fay: "editor" });
  checkEqual("whoever may edit can do that at once", (await fay.request("POST", `${base}/files?name=fay.tex`, "")).status, 201);

  await server.kill();
  await server.start();
  checkEqual("links outlast a restart", [await links(), (await open(hal, reading)).role], [all, "viewer"]);
  const turnOff = async (role) => (await ada.request("DELETE", `${base}/links/${role}`)).status;
  await turnOff("editor");
  const newer = await makeLink("editor");
  checkEqual("a link that was turned off stays off when there is a new one", [await open(gus, editing), (await open(gus, newer)).role], [404, "editor"]);
  await turnOff("commenter");
  checkEqual("turning off what is off changes nothing", [await turnOff("viewer"), await turnOff("viewer"), await links()],
    [204, 204, [{ role: "editor", secret: newer }]]);
  await turnOff("editor");
  checkEqual("a link that is off lets nobody in", [await links(), await open(dan, reading), await open(dan, newer)], [[], 404, 404]);
  checkEqual("whoever came through it stays", await roles(), { ada: "owner", cyd: "viewer", eli: "commenter", fay: "editor", gus: "editor", hal: "viewer" });
  checkEqual("no link makes an owner", (await ada.request("POST", `${base}/links/owner`)).status, 422);
  checkEqual("nor anything else", (await ada.request("POST", `${base}/links/admin`)).status, 404);

  const last = await makeLink("viewer");
  const ida = await Person.register(server, "ida");
  const tries = [];
  for (const secret of ["1", "2", "3", last, "4", "5", "6", last]) tries.push(await open(ida, secret));
  checkEqual("after five wrong links, more have to wait, and a right one does not change that", tries.map((got) => got.role ?? got),
    [404, 404, 404, "viewer", 404, 404, 429, 429]);
  checkEqual("while others go on", (await open(dan, last)).role, "viewer");
  for (const person of [dan, fay, gus, hal, ida]) await ada.request("DELETE", `${base}/members/${person.name}`);
}
{
  // All three of them would have the last colour if they were alone.
  const [maria, sofiene] = await Promise.all(["maria", "sofiene"].map((name) => Person.register(server, name)));
  const project = await ada.createProject("Colourful");
  const doc = await ada.upload(project, "main.tex", "");
  let page = await ada.join(project);
  const heard = async () => {
    await page.settle(doc);
    return page.colours;
  };
  checkEqual("a page hears the colour of each member", await heard(), [["ada", 7]]);
  await ada.share(project, maria, "viewer");
  checkEqual("a new member gets the next colour that nobody has, and every page hears of it", await heard(), [["ada", 7], ["maria", 1]]);
  const { secret } = codec.readLink((await ada.request("POST", `/api/projects/${project}/links/editor`)).body);
  await sofiene.request("POST", "/api/join", codec.textBody(secret));
  const all = [["ada", 7], ["maria", 1], ["sofiene", 6]];
  checkEqual("also whoever comes through a link", await heard(), all);
  page.colours = undefined;
  await ada.share(project, maria, "editor");
  checkEqual("nobody hears of colours when somebody only gets another role", await heard(), undefined);
  await server.kill();
  await server.start();
  page = await ada.join(project);
  checkEqual("a restart changes no colour", await heard(), all);
  await maria.request("DELETE", `/api/projects/${project}/members/maria`);
  checkEqual("once somebody leaves, the next one can have their colour", await heard(), [["ada", 7], ["sofiene", 1]]);
  await maria.request("POST", "/api/join", codec.textBody(secret));
  checkEqual("whoever comes back is the last one", await heard(), [["ada", 7], ["sofiene", 1], ["maria", 6]]);
  await page.close();
}
{
  const foreign = ["http://localhost:3000", `http://127.0.0.1:${server.port + 1}`, "https://example.com", "null",
    `http://127.0.0.1:${server.port}.example.com`];
  const changing = [
    ["POST", "/api/register", codec.credentials("eve", "eve's password")], ["POST", "/api/login", codec.credentials("ada", ada.password)],
    ["POST", "/api/logout"], ["POST", "/api/logout/others"], ["PUT", "/api/password", codec.passwordChange(ada.password, "a forged password")],
    ["POST", "/api/git-passwords", codec.textBody("Forged")], ["POST", "/api/projects", codec.textBody("Forged")], ["DELETE", base],
    ["POST", "/api/projects/zip?name=Forged", emptyZip],
    ["PUT", `${base}/members/dan`, codec.roleBody("owner")], ["DELETE", `${base}/members/cyd`],
    ["POST", `${base}/links/editor`], ["DELETE", `${base}/links/editor`], ["POST", "/api/join", codec.textBody("0123")],
    ["POST", `${base}/files?name=forged.tex`, "x"], ["PUT", `${base}/files/${doc}`, "x"],
  ];
  const got = [];
  for (const origin of foreign) {
    for (const [method, route, body] of changing) got.push((await ada.request(method, route, body, { origin })).status);
  }
  check(`${changing.length} changing requests from ${foreign.length} other origins are refused, though the cookie is right`,
    got.every((status) => status === 403));
  const sockets = await Promise.all(foreign.map((origin) => ada.connect({ origin }).then(() => "opened", () => "refused")));
  check("a socket from another origin is refused", sockets.every((result) => result === "refused"));
  const same = { origin: server.address };
  checkEqual("the same from this server's own pages works",
    (await ada.request("POST", "/api/projects", codec.textBody("Mine"), same)).status, 201);
  const socket = await ada.connect(same);
  await socket.close();
  check("a socket from this server's own pages opens", true);
  checkEqual("the project is still there", (await ada.request("GET", `${base}/members`)).status, 200);
}
{
  const raw = async (request) => {
    const connection = await Raw.open(server.port);
    connection.write(request);
    const response = await connection.response();
    connection.destroy();
    return response;
  };
  const get = (target, host = `127.0.0.1:${server.port}`) => raw(`GET ${target} HTTP/1.1\r\nHost: ${host}\r\n\r\n`);
  checkEqual("a request to a name of someone else's is refused", (await get("/", "rebound.example.com")).status, 421);
  checkEqual("localhost is a name of this server", (await get("/", "localhost")).status, 200);
  for (const target of ["/../data/accounts.log", "/..%2fdata/accounts.log", "/%2e%2e/data/accounts.log", "/.%2e%2fdata%2faccounts.log",
    "/client%00", "//etc/passwd", "/....//data/accounts.log"]) {
    const { status } = await get(target);
    check(`GET ${target} gives nothing (${status})`, status === 404 || status === 400);
  }
  const { status } = await ada.request("GET", `${base}/pdfs/..%2f..%2f..%2faccounts.log`);
  checkEqual("a PDF address cannot lead to another file", status, 404);
}
{
  const shared = await new Server(temporaryFolder(), ":", ["--no-downloads", "--address", "0.0.0.0"]).start();
  const others = Object.values(networkInterfaces()).flat().filter(({ family, internal }) => family === "IPv4" && !internal);
  const own = others.length > 0 ? others.map(({ address }) => address) : ["127.0.0.1"];
  check(`a server for the whole network prints an address that others can open: ${shared.printed}`, own.includes(new URL(shared.printed).hostname));
  checkEqual("which leads to it", (await fetch(shared.printed)).status, 200);
  await shared.kill();
  const elsewhere = ["--home", temporaryFolder(), "--no-downloads", "--address", "192.0.2.1"];
  const [code, said] = await new Promise((resolve) => {
    execFile(bin("typeproof"), elsewhere, (error, _, stderr) => resolve([error?.code, stderr]));
  });
  check("the address of another computer is no use, and the server says which it can have",
    code === 1 && /192\.0\.2\.1 is not an address of this computer\. It has .*127\.0\.0\.1/.test(said), `${code} ${said}`);
}
{
  const fresh = new Person(server, "ada");
  const login = (password) => fresh.request("POST", "/api/login", codec.credentials("ada", password));
  const response = await login(ada.password);
  const cookie = response.headers.get("set-cookie");
  check("the cookie is out of reach for scripts and other sites", /; HttpOnly/.test(cookie) && /; SameSite=Strict/.test(cookie));
  const socket = await fresh.join(project);
  await fresh.request("POST", "/api/logout");
  checkEqual("logging out closes the sockets of that login", (await socket.whenClosed())?.code, 1008);
  fresh.cookie = cookie.split(";")[0];
  checkEqual("the cookie of a login that ended is worth nothing", (await fresh.request("GET", "/api/account")).status, 401);
  checkEqual("other logins go on", (await ada.request("GET", "/api/account")).status, 200);
  const twice = await nobody.request("POST", "/api/register", codec.credentials("ada", "another password"));
  checkEqual("a name can be registered once", twice.status, 409);
  const short = await nobody.request("POST", "/api/register", codec.credentials("fay", "short"));
  checkEqual("a short password is refused", short.status, 422);
  const wrong = await nobody.request("POST", "/api/login", codec.credentials("unknown", "some password"));
  checkEqual("an unknown name cannot log in", wrong.status, 401);
  const reader = await cyd.join(project);
  const began = performance.now();
  let isOver = false;
  // An unknown name takes as long as a known one, so nobody needs an account for this.
  const crowd = Promise.all(Array.from({ length: 8 }, (_, i) =>
    nobody.request("POST", "/api/login", codec.credentials(`unknown${i}`, "some password")))).then(() => { isOver = true; });
  let longest = 0;
  while (!isOver) {
    const sent = performance.now();
    reader.send("ping");
    await reader.next("pong", 60000);
    longest = Math.max(longest, performance.now() - sent);
    await sleep(10);
  }
  await crowd;
  const took = performance.now() - began;
  check(`while eight people sign in at once, everyone else is answered (within ${Math.round(longest)} of ${Math.round(took)} ms)`, longest < took / 4);
  await reader.close();
  const tries = (await Promise.all(Array.from({ length: 12 }, () => login("wrong password")))).map(({ status }) => status);
  // On a slow machine, a few more come late enough.
  const checked = tries.filter((status) => status === 401).length;
  check("after five wrong passwords, more have to wait", checked >= 5 && checked <= 8 && tries.every((status) => status === 401 || status === 429),
    tries.join());
}
{
  const reset = (...words) => new Promise((resolve) => {
    execFile(bin("typeproof"), ["reset-password", "--data", server.dataFolder, ...words], (error, stdout, stderr) =>
      resolve({ code: error?.code ?? 0, password: stdout.match(/ is (\S+)\. /)?.[1], stderr }));
  });
  const status = async (person) => (await person.request("GET", "/api/account")).status;
  const logIn = async (password) => {
    const person = new Person(server, "jan");
    const response = await person.request("POST", "/api/login", codec.credentials("jan", password));
    return Object.assign(person, { status: response.status });
  };

  const jan = await Person.register(server, "jan");
  await ada.share(project, jan, "viewer");
  const elsewhere = await logIn(jan.password);
  const sockets = await Promise.all([jan, elsewhere, cyd].map((person) => person.join(project)));
  const intruders = [];
  let resetting = true;
  const intrude = async () => {
    while (resetting) intruders.push(await logIn(jan.password));
  };
  const intruding = Array.from({ length: 6 }, intrude);
  const { password } = await reset("jan");
  checkEqual("a new password closes all sockets of that person",
    (await Promise.all(sockets.slice(0, 2).map((socket) => socket.whenClosed(30000)))).map((closed) => closed?.code), [1008, 1008]);
  resetting = false;
  await Promise.all(intruding);
  const entered = intruders.filter((person) => person.cookie);
  checkEqual("it ends all their logins", [await status(jan), await status(elsewhere)], [401, 401]);
  checkEqual(`even those of someone who logs in ${entered.length} times at that moment`,
    (await Promise.all(entered.map(status))).filter((status) => status !== 401), []);
  checkEqual("the old one is worth nothing, and the new one works",
    [(await logIn(jan.password)).status, (await logIn(password)).status], [401, 200]);
  checkEqual("others notice nothing", [await status(cyd), sockets[2].closed], [200, undefined]);
  await sockets[2].close();

  const guess = async (count) =>
    (await Promise.all(Array.from({ length: count }, () => logIn("a wrong guess")))).map((person) => person.status);
  const before = await guess(5);
  const second = await reset("jan");
  checkEqual("whoever has tried too often need not wait with it", [before, await guess(4)], [Array(5).fill(401), Array(4).fill(401)]);
  const again = await logIn(second.password);

  await server.kill();
  const third = await reset("jan");
  await server.start();
  checkEqual("while the server is not running, it is the same",
    [await status(again), (await logIn(second.password)).status, (await logIn(third.password)).status], [401, 401, 200]);
  const { code, stderr } = await reset("joe");
  check("nobody gets one for a name that nobody has", code === 1 && stderr.includes("Nobody has registered with the name joe."), stderr);
  if (process.argv.includes("--slow")) {
    server.child.kill("SIGSTOP");
    const { code, password, stderr } = await reset("jan");
    server.child.kill("SIGCONT");
    check("a server that does not react keeps the old one", code === 1 && password === undefined && stderr.includes("does not react"), stderr);
    checkEqual("and it still works", (await logIn(third.password)).status, 200);
  }
  checkEqual("nothing is left behind", readdirSync(server.dataFolder).sort(), ["accounts.log", "lock", "projects"]);
  await ada.request("DELETE", `${base}/members/jan`);
}
{
  const socket = await cyd.join(project);
  const { secret } = codec.readLink((await ada.request("POST", `${base}/links/viewer`)).body);
  checkEqual("the owner may delete the project", (await ada.request("DELETE", base)).status, 204);
  checkEqual("deleting it disconnects its members", (await socket.whenClosed())?.code, 1008);
  checkEqual("and it is gone", (await ada.request("GET", `${base}/files/${doc}`)).status, 404);
  checkEqual("and its link leads nowhere", (await dan.request("POST", "/api/join", codec.textBody(secret))).status, 404);
}
{
  const socket = await dan.join(own);
  socket.web.send("text");
  checkEqual("a text message is refused", (await socket.whenClosed())?.code, 1003);
  const second = await dan.join(own);
  second.web.send(Buffer.from([2, 255, 255]));
  checkEqual("a malformed message is refused", (await second.whenClosed())?.code, 1007);
}

await server.kill();
finish();
