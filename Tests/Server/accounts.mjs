// What people do about their own account: another password, signing out elsewhere, and passwords for Git.
import { execFile } from "node:child_process";
import { statSync, writeFileSync } from "node:fs";
import path from "node:path";
import { bin, check, checkEqual, finish, sleep } from "./lib.mjs";
import { codec, Person, Server, temporaryFolder } from "./client.mjs";

const folder = temporaryFolder();
const server = await new Server(folder).start();
const [ada, ben, cyd] = await Promise.all(["ada", "ben", "cyd"].map((name) => Person.register(server, name)));
const project = await ada.createProject("Thesis");
await ada.share(project, ben, "editor");
await ada.upload(project, "main.tex", "One.\n");

const timed = async (work) => {
  const began = performance.now();
  return [await work(), performance.now() - began];
};
const status = async (person) => (await person.request("GET", "/api/account")).status;
const change = (person, current, next) => person.request("PUT", "/api/password", codec.passwordChange(current, next));

/** Another browser of someone, with what the server said when they signed in there. */
async function logIn(name, password) {
  const person = new Person(server, name);
  const response = await person.request("POST", "/api/login", codec.credentials(name, password));
  return Object.assign(person, { status: response.status, password });
}

// Another password.

const [elsewhere, signingIn] = await timed(() => logIn("ada", ada.password));
{
  const old = ada.password;
  const sockets = await Promise.all([ada, elsewhere, ben].map((person) => person.join(project)));
  const wrong = await change(ada, "a wrong password", "another password");
  checkEqual("whoever does not know the password cannot change it", [wrong.status, wrong.body.toString()],
    [403, "That is not the password that you have now.\n"]);
  checkEqual("a short one is refused", (await change(ada, old, "short")).status, 422);
  checkEqual("nothing has changed so far", [await status(elsewhere), (await logIn("ada", old)).status], [200, 200]);

  const intruders = [];
  let changing = true;
  const intruding = Array.from({ length: 3 }, async () => {
    while (changing) intruders.push(await logIn("ada", old));
  });
  checkEqual("whoever knows it can change it", (await change(ada, old, "another password")).status, 204);
  changing = false;
  await Promise.all(intruding);
  const entered = intruders.filter((person) => person.cookie);
  const closed = await sockets[1].whenClosed();
  checkEqual("every other browser is signed out", [await status(elsewhere), closed],
    [401, { code: 1008, reason: "Your password was changed. Sign in with the new one." }]);
  checkEqual(`even those of someone who logs in ${entered.length} times at that moment`,
    (await Promise.all(entered.map(status))).filter((status) => status !== 401), []);
  checkEqual("this one stays", [await status(ada), sockets[0].closed], [200, undefined]);
  checkEqual("others notice nothing", [await status(ben), sockets[2].closed], [200, undefined]);
  ada.password = "another password";
  checkEqual("the old password is worth nothing, and the new one works",
    [(await logIn("ada", old)).status, (await logIn("ada", ada.password)).status], [401, 200]);
  for (const socket of [sockets[0], sockets[2]]) await socket.close();

  const [one, other] = [ada, await logIn("ada", ada.password)];
  const both = await Promise.all([change(one, ada.password, "from here"), change(other, ada.password, "from there")]);
  const won = both.findIndex(({ status }) => status === 204);
  ada.password = ["from here", "from there"][won];
  checkEqual("of two changes at the same moment one counts",
    [both.filter(({ status }) => status === 204).length, (await logIn("ada", ada.password)).status, (await logIn("ada", ["from here", "from there"][1 - won])).status],
    [1, 200, 401]);
  ada.cookie = (await logIn("ada", ada.password)).cookie;
}
{
  const tries = Array.from({ length: 5 }, () => change(cyd, "a guess", "another password"));
  await sleep(100);
  const signIns = (await Promise.all([1, 2, 3].map(() => logIn("cyd", cyd.password)))).map(({ status }) => status);
  checkEqual("whoever does not know the password can try to change it five times", (await Promise.all(tries)).map(({ status }) => status),
    [403, 403, 403, 403, 403]);
  check("that counts together with tries at the sign-in page, so of three at once at most one is let in",
    signIns.filter((status) => status === 429).length >= 2, signIns.join());
  checkEqual("whoever is signed in stays that", await status(cyd), 200);
}

// Signing out elsewhere.

{
  const others = [await logIn("ada", ada.password), await logIn("ada", ada.password)];
  const [socket, bens] = [await others[0].join(project), await ben.join(project)];
  checkEqual("someone can sign out everywhere else", (await ada.request("POST", "/api/logout/others")).status, 204);
  checkEqual("the other browsers notice at once", [await Promise.all(others.map(status)), (await socket.whenClosed())?.code], [[401, 401], 1008]);
  checkEqual("this one stays, and so does everyone else", [await status(ada), await status(ben), bens.closed], [200, 200, undefined]);
  await bens.close();
}

// Passwords for Git.

function run(args, where = folder) {
  const env = { ...process.env, HOME: folder, GIT_CONFIG_NOSYSTEM: "1", GIT_TERMINAL_PROMPT: "0", LC_ALL: "C.UTF-8" };
  for (const who of ["AUTHOR", "COMMITTER"]) Object.assign(env, { [`GIT_${who}_NAME`]: "Ada", [`GIT_${who}_EMAIL`]: "ada@example.org" });
  return new Promise((resolve) => {
    execFile("git", args, { cwd: where, env }, (error, stdout, stderr) => resolve({ status: error?.code ?? 0, out: stdout + stderr }));
  });
}

const addressOf = (name, password) => `${server.address.replace("//", `//${name}:${encodeURIComponent(password)}@`)}/git/${project}/thesis`;
const opens = async (name, password) => (await run(["ls-remote", addressOf(name, password)])).status === 0;
const list = async (person) => codec.readGitPasswords((await person.request("GET", "/api/git-passwords")).body);
const takeBack = async (person, id) => (await person.request("DELETE", `/api/git-passwords/${id}`)).status;

async function make(person, name) {
  const { status, body } = await person.request("POST", "/api/git-passwords", codec.textBody(name));
  return status === 201 ? codec.readMadeGitPassword(body) : { status, reason: body.toString() };
}

const began = Date.now();
const { password: laptop, ...listed } = await make(ada, " laptop ");
check("a password for Git has 130 random bits", /^typeproof_[0-9a-hjkmnp-tv-z]{26}$/.test(laptop), laptop);
checkEqual("the list has its name, but not the password", [await list(ada), listed.name, listed.used], [[listed], "laptop", null]);
check("and the day it was made", began <= listed.made && listed.made <= Date.now());
const office = await make(ada, "office");
checkEqual("the newest comes first", (await list(ada)).map(({ name }) => name), ["office", "laptop"]);
checkEqual("nobody else sees them", await list(ben), []);
{
  const cloned = await run(["clone", "-q", addressOf("ada", laptop), "clone"]);
  check("git clone takes it", cloned.status === 0, cloned.out);
  const clone = path.join(folder, "clone");
  writeFileSync(path.join(clone, "main.tex"), "One.\nTwo.\n");
  await run(["commit", "-q", "-a", "-m", "Go on"], clone);
  const pushed = await run(["push"], clone);
  check("and so does git push", pushed.status === 0, pushed.out);
  const { used } = (await list(ada)).find(({ name }) => name === "laptop");
  check("the list says when it was used", began <= used && used <= Date.now(), String(used));
  const size = () => statSync(path.join(server.dataFolder, "accounts.log")).size;
  const before = size();
  const [, took] = await timed(() => run(["pull"], clone));
  checkEqual("that is not written each time", size(), before);
  check(`checking it takes no time (git pull takes ${Math.round(took)} ms, and signing in ${Math.round(signingIn)} ms)`, took < signingIn / 2);
}
{
  const signIn = await logIn("ada", laptop);
  const basic = { authorization: `Basic ${Buffer.from(`ada:${laptop}`).toString("base64")}` };
  checkEqual("it opens nothing but Git", [signIn.status, (await new Person(server, "ada").request("GET", "/api/account", undefined, basic)).status], [401, 401]);
  checkEqual("nor does it open anything to someone else", await opens("ben", laptop), false);
  checkEqual("nobody else can take it back", [await takeBack(ben, listed.id), await opens("ada", laptop)], [404, true]);
}
checkEqual("the password of the account still works for Git", await opens("ada", ada.password), true);
await logIn("ada", ada.password);
await change(ada, ada.password, "yet another password");
ada.password = "yet another password";
await ada.request("POST", "/api/logout/others");
checkEqual("they outlast another password for the account", [await opens("ada", laptop), await opens("ada", office.password)], [true, true]);
await server.kill();
await server.start();
checkEqual("and a restart of the server", [await opens("ada", laptop), (await list(ada)).length], [true, 2]);

checkEqual("someone can take one back", await takeBack(ada, listed.id), 204);
{
  const said = await run(["ls-remote", addressOf("ada", laptop)]);
  check("it is worth nothing at once", said.status !== 0 && said.out.includes("remote: That password for Git was taken back, or it belongs to someone else."), said.out);
  for (let i = 0; i < 10; i++) await run(["ls-remote", addressOf("ada", laptop)]);
  checkEqual("a computer that goes on trying it does not lock its owner out", (await logIn("ada", ada.password)).status, 200);
  checkEqual("the others go on", [await opens("ada", office.password), (await list(ada)).map(({ name }) => name)], [true, ["office"]]);
  checkEqual("taking it back twice changes nothing", await takeBack(ada, listed.id), 404);
}
checkEqual("each has a name", [(await make(ada, " ")).status, (await make(ada, "x".repeat(101))).status, (await make(ada, "a\nb")).status], [422, 422, 422]);
for (let i = (await list(ben)).length; i < 100; i++) await make(ben, `number ${i}`);
checkEqual("nobody can have more than 100", [(await make(ben, "one more")).reason, (await list(ben)).length],
  ["You have 100 passwords for Git already. Take one of them back first.\n", 100]);
{
  const reset = await new Promise((resolve) => execFile(bin("typeproof"), ["reset-password", "--data", server.dataFolder, "ada"], (_, stdout) => resolve(stdout)));
  const { cookie } = await logIn("ada", reset.match(/ is (\S+)\. /)[1]);
  ada.cookie = cookie;
  checkEqual("whoever gets a new password from the server's computer loses those for Git, and nobody else does",
    [await opens("ada", office.password), await list(ada), (await list(ben)).length], [false, [], 100]);
}
await server.kill();
finish();
