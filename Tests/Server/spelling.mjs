// The words that a project learns, which belong to everyone in it, and what dictionaries say.
import { mkdirSync, writeFileSync } from "node:fs";
import path from "node:path";
import { check, checkEqual, finish } from "./lib.mjs";
import { codec, Person, Server, temporaryFolder } from "./client.mjs";

const folder = temporaryFolder();
const dictionaries = path.join(folder, "dictionaries");
mkdirSync(dictionaries);

/** Writes a dictionary of our own. */
function writeDictionary(name, affixes, words) {
  writeFileSync(path.join(dictionaries, `${name}.aff`), affixes);
  writeFileSync(path.join(dictionaries, `${name}.dic`), `${words.length}\n${words.join("\n")}\n`);
}

const affixes = "SET UTF-8\nTRY estwroihgl\nSFX S Y 1\nSFX S 0 s .\n";
writeDictionary("xx_XX", affixes, ["right/S", "wörld", "Alps", "bzw."]);
writeDictionary("en_US", affixes, ["right/S", "color"]);
writeDictionary("en_GB", affixes, ["right/S", "colour"]);
for (const name of ["vv_VV", "yy_YY"]) {
  writeDictionary(name, affixes, Array.from({ length: 200000 }, (_, i) => `x${i.toString(36)}`));
}
writeDictionary("damaged", "SET KLINGON-8\n", ["right"]);
writeDictionary("../outside", affixes, ["right"]);

const server = await new Server(folder, ":", ["--no-downloads", "--dictionaries", dictionaries]).start();
const [ada, ben, cyd] = await Promise.all(["ada", "ben", "cyd"].map((name) => Person.register(server, name)));
const project = await ada.createProject("Paper");
await ada.share(project, ben, "editor");
await ada.share(project, cyd, "viewer");

const words = async (socket) => (await socket.next("learnedWords")).learnedWords.words;

{
  const [one, two, reader] = [await ada.join(project), await ben.join(project), await cyd.join(project)];
  checkEqual("a new project has learned nothing", [one.words, reader.words], [[], []]);
  one.send("learnWord", "Typeproof", true);
  two.send("learnWord", "Größenordnungs-Ansatz", true);
  const both = [];
  for (const socket of [one, two, reader]) both.push([await words(socket), await words(socket)]);
  checkEqual("everyone hears what it learns, in the same order", [both[1], both[2]], [both[0], both[0]]);
  checkEqual("and all words each time", both[0].map((words) => words.length), [1, 2]);
  one.send("learnWord", "Typeproof", true);
  one.send("learnWord", "Typeprof", false);
  one.send("learnWord", "Typeproof", false);
  checkEqual("a word that it knows already, or does not know anyway, changes nothing",
    [await words(one), await words(reader)], [["Größenordnungs-Ansatz"], ["Größenordnungs-Ansatz"]]);
  for (const [name, word] of [["nothing", ""], ["a space", "two words"], ["a line end", "two\nlines"], ["too much", "x".repeat(101)]]) {
    one.send("learnWord", word, true);
    check(`${name} is no word to learn`, (await one.next("failed")).failed.reason.length > 0);
  }
  reader.send("learnWord", "mine", true);
  check("someone who only reads cannot teach it anything", (await reader.next("failed")).failed.reason.length > 0);
  for (const socket of [one, two, reader]) await socket.close();
}

{
  await server.kill();
  await server.start();
  const socket = await cyd.join(project);
  checkEqual("a server that starts again still knows the words", socket.words, ["Größenordnungs-Ansatz"]);
  await socket.close();
  const { id } = codec.readProject((await cyd.request("POST", `/api/projects/${project}/copy`, codec.textBody("Mine"))).body);
  const copy = await cyd.join(id);
  checkEqual("so does a copy of the project", copy.words, ["Größenordnungs-Ansatz"]);
  copy.send("learnWord", "eigen", true);
  checkEqual("which learns by itself from then on", await words(copy), ["Größenordnungs-Ansatz", "eigen"]);
  await copy.close();
  const first = await ada.join(project);
  checkEqual("and teaches the first one nothing", first.words, ["Größenordnungs-Ansatz"]);
  await first.close();
}

{
  const socket = await ada.join(project);
  const wrongOf = async (language, words) => {
    socket.send("checkWords", language, words);
    const { misspelled } = await socket.next("misspelled");
    checkEqual(`the answer about ${language} names what was asked`, [misspelled.language, misspelled.words], [language, words]);
    return misspelled.wrong;
  };
  const suggestionsFor = async (language, word) => {
    socket.send("suggestWords", language, word);
    const { suggestions } = await socket.next("suggestions");
    checkEqual(`the answer about ${word} names what was asked`, [suggestions.language, suggestions.word], [language, word]);
    return suggestions.suggestions;
  };
  checkEqual("words that a dictionary does not have are wrong",
    await wrongOf("xx_XX", ["right", "wrnog", "Rights", "WÖRLD", "alps", "wörlds", "bzw"]), ["wrnog", "alps", "wörlds"]);
  checkEqual("English has the words of scientists, too", await wrongOf("en_US", ["right", "wrnog", "invariance"]), ["wrnog"]);
  const spellings = ["color", "colour", "colur"];
  checkEqual("American English has one spelling", await wrongOf("en_US", spellings), ["colour", "colur"]);
  checkEqual("British English has another one", await wrongOf("en_GB", spellings), ["color", "colur"]);
  checkEqual("and just English has both", await wrongOf("en", spellings), ["colur"]);
  checkEqual("and suggests both", (await suggestionsFor("en", "colur")).filter((word) => spellings.includes(word)), ["color", "colour"]);
  checkEqual("the right word is the first that is suggested for a wrong one", (await suggestionsFor("xx_XX", "Rihgts"))[0], "Rights");
  checkEqual("and nothing for what is like no word", await suggestionsFor("xx_XX", "qqqqqqqq"), []);
  for (const language of ["zz_ZZ", "de_DE", "damaged", "../outside", ""]) {
    checkEqual("in a language without a dictionary, no word is wrong", await wrongOf(language, ["right", "wrnog"]), []);
    checkEqual("and nothing is suggested", await suggestionsFor(language, "wrnog"), []);
  }

  socket.send("checkWords", "yy_YY", ["x1", "y1"]);
  socket.send("checkWords", "xx_XX", ["wrnog"]);
  socket.send("ping");
  check("nobody waits for a dictionary that is being read", (await socket.until(() => socket.messages.shift())).pong !== undefined);
  checkEqual("the answers come in the order of the questions",
    [(await socket.next("misspelled")).misspelled.wrong, (await socket.next("misspelled")).misspelled.wrong], [["y1"], ["wrnog"]]);

  const many = Array(100000).fill("wrnog");
  socket.send("checkWords", "vv_VV", many);
  socket.send("checkWords", "xx_XX", many);
  check("nobody can ask for much more than the server has answered", (await socket.next("failed")).failed.reason.length > 0);
  checkEqual("but everything else is answered", (await socket.next("misspelled")).misspelled.wrong.length, many.length);
  checkEqual("and then there are answers again", await wrongOf("xx_XX", ["wrnog"]), ["wrnog"]);

  socket.send("suggestWords", "yy_YY", "x1y2z3");
  await socket.close();
  const other = await ben.join(project);
  other.send("checkWords", "xx_XX", ["wrnog"]);
  checkEqual("someone who leaves before an answer comes keeps nobody else from one",
    (await other.next("misspelled")).misspelled.wrong, ["wrnog"]);
  await other.close();
}

await server.kill();
finish();
