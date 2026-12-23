// The byte format of Collab/Codec.lean, written a second time so that the tests check the format too.

class Writer {
  parts = [];

  byte(value) {
    this.parts.push(Buffer.from([value]));
    return this;
  }

  nat(value) {
    const bytes = [];
    for (value = BigInt(value); value >= 128n; value /= 128n) bytes.push(Number(value % 128n) + 128);
    bytes.push(Number(value));
    this.parts.push(Buffer.from(bytes));
    return this;
  }

  string(value) {
    const bytes = Buffer.from(value, "utf8");
    this.nat(bytes.length).parts.push(bytes);
    return this;
  }

  option(value, write) {
    return value == null ? this.byte(0) : (this.byte(1), write(value), this);
  }

  list(values, write) {
    this.nat(values.length);
    for (const value of values) write(value);
    return this;
  }

  /** How many minutes a clock is ahead of UTC. */
  offset(minutes) {
    return this.option(minutes, (minutes) => this.byte(minutes < 0 ? 1 : 0).nat(Math.abs(minutes)));
  }

  op(steps) {
    return this.list(steps, (step) => {
      if (step.retain !== undefined) this.byte(0).nat(step.retain);
      else if (step.insert !== undefined) this.byte(1).string(step.insert);
      else this.byte(2).nat(step.delete);
    });
  }

  /** An edit, or only its steps. With a name in `suggest`, it is a suggestion. */
  submission(edit) {
    const { op, suggest, areApart = false, brings = [] } = Array.isArray(edit) ? { op: edit } : edit;
    this.op(op);
    if (suggest === undefined) this.byte(0);
    else this.byte(1).string(suggest).byte(areApart ? 1 : 0);
    return this.list(brings, (part) => this.part(part));
  }

  part({ count, struck, by, added }) {
    const suggestion = ({ author, name, time }) => this.string(author).string(name).nat(time);
    if (struck === undefined) this.byte(0).nat(count);
    else {
      this.byte(1).string(struck);
      suggestion(by);
    }
    return this.option(added, suggestion);
  }

  /** Names suggestions. */
  names(which) {
    return this.list(which, ({ author, name }) => this.string(author).string(name));
  }

  treeChange(change) {
    const parent = (id) => this.option(id, (value) => this.string(value));
    if (change.create) {
      const { id, parent: folder = null, name, kind = "file" } = change.create;
      this.byte(0).string(id);
      parent(folder);
      return this.string(name).byte(kind === "file" ? 0 : 1);
    }
    if (change.rename) return this.byte(1).string(change.rename.id).string(change.rename.name);
    if (change.move) {
      this.byte(2).string(change.move.id);
      return parent(change.move.parent ?? null);
    }
    if (change.replace) return this.byte(5).string(change.replace.id).string(change.replace.other);
    return this.byte(3).string(change.delete.id);
  }

  /** What someone does with a comment. */
  deed(deed) {
    if (deed.start) {
      const { doc, revision, start, stop, text } = deed.start;
      return this.byte(0).string(doc).nat(revision).nat(start).nat(stop).string(text);
    }
    if (deed.answer !== undefined) return this.byte(1).string(deed.answer);
    if (deed.revise) return this.byte(2).string(deed.revise.remark).string(deed.revise.text);
    if (deed.withdraw !== undefined) return this.byte(3).string(deed.withdraw);
    return this.byte(4).byte(deed.settle ? 1 : 0);
  }

  bytes() {
    return Buffer.concat(this.parts);
  }
}

class Reader {
  position = 0;

  constructor(bytes) {
    this.input = Buffer.from(bytes);
  }

  byte() {
    if (this.position >= this.input.length) throw new Error("the message ends too early");
    return this.input[this.position++];
  }

  nat() {
    let [value, scale] = [0, 1];
    for (;;) {
      const byte = this.byte();
      value += (byte % 128) * scale;
      if (byte < 128) return value;
      scale *= 128;
    }
  }

  string() {
    const length = this.nat();
    this.position += length;
    return this.input.toString("utf8", this.position - length, this.position);
  }

  option(read) {
    return this.byte() === 0 ? null : read();
  }

  list(read) {
    return Array.from({ length: this.nat() }, read);
  }

  op() {
    return this.list(() => {
      const tag = this.byte();
      if (tag === 0) return { retain: this.nat() };
      if (tag === 1) return { insert: this.string() };
      return { delete: this.nat() };
    });
  }

  /** What people suggest, part by part. */
  review() {
    const suggestion = () => ({ author: this.string(), name: this.string(), time: this.nat() });
    return this.list(() => {
      const part = this.byte() === 0 ? { count: this.nat() } : { struck: this.string(), by: suggestion() };
      const added = this.option(suggestion);
      return added ? { ...part, added } : part;
    });
  }

  names() {
    return this.list(() => ({ author: this.string(), name: this.string() }));
  }

  effect() {
    const tag = this.byte();
    if (tag === 0) {
      if (this.byte() === 0) return { edited: this.review() };
      return { suggested: this.string(), areApart: this.byte() === 1, brings: this.review() };
    }
    if (tag === 1) return { merged: true };
    if (tag === 2) return { accepted: this.names() };
    if (tag === 3) return { rejected: this.names() };
    return { [tag === 4 ? "reopened" : "restored"]: this.review() };
  }

  node() {
    const parent = this.option(() => this.string());
    return { parent, name: this.string(), kind: ["file", "folder"][this.byte()] };
  }

  treeChange() {
    const tag = this.byte();
    const id = this.string();
    if (tag === 0) return { create: { id, ...this.node() } };
    if (tag === 1) return { rename: { id, name: this.string() } };
    if (tag === 2) return { move: { id, parent: this.option(() => this.string()) } };
    if (tag === 5) return { replace: { id, other: this.string() } };
    return { delete: { id } };
  }

  role() {
    return roles[this.byte()];
  }

  end(value) {
    if (this.position !== this.input.length) throw new Error("the message has bytes left over");
    return value;
  }
}

/** What tells a text from others: the FNV-1a hash of its bytes in UTF-8. */
export function fingerprint(text) {
  let hash = 0xcbf29ce484222325n;
  for (const byte of Buffer.from(text, "utf8")) hash = BigInt.asUintN(64, (hash ^ BigInt(byte)) * 0x100000001b3n);
  return hash;
}

const roles = ["viewer", "editor", "owner", "commenter"];
const products = ["bibliography", "index", "glossary", "nomenclature", "labels"];

/** One message to the server, given as its name and its fields. `resume` takes the text that the server had at the revision. */
export function encodeMessage(name, ...fields) {
  const out = new Writer();
  const [a, b, c, d, e] = fields;
  switch (name) {
    case "join": return out.byte(0).string(a).bytes();
    case "openDoc": return out.byte(1).string(a).bytes();
    case "submit": return out.byte(2).string(a).nat(b).submission(c).bytes();
    case "place":
      return out.byte(3).option(a, (doc) => out.string(doc)).option(b, ([revision, position]) => out.nat(revision).nat(position)).bytes();
    case "compile": return out.byte(4).string(a).offset(b).bytes();
    case "changeTree": return out.byte(5).treeChange(a).bytes();
    case "readHistory": return out.byte(6).string(a).bytes();
    case "readRevision": return out.byte(7).string(a).nat(b).bytes();
    case "restore": return out.byte(8).string(a).nat(b).bytes();
    case "resume":
      return out.byte(9).string(a).string(b).nat(c).nat(fingerprint(d)).option(e, (edit) => out.submission(edit)).bytes();
    case "setRoot": return out.byte(10).string(a).bytes();
    case "ping": return out.byte(11).bytes();
    case "readIndex": return out.byte(12).list(a, ([doc, revision]) => out.string(doc).nat(revision)).bytes();
    case "stop": return out.byte(13).bytes();
    case "readChanges": return out.byte(14).string(a).nat(b).bytes();
    case "follow": return out.byte(15).option(a, (root) => out.string(root)).offset(b).bytes();
    case "checkWords": return out.byte(16).string(a).list(b, (word) => out.string(word)).bytes();
    case "suggestWords": return out.byte(17).string(a).string(b).bytes();
    case "learnWord": return out.byte(18).string(a).byte(b ? 1 : 0).bytes();
    case "comment": return out.byte(19).string(a).string(b).deed(c).bytes();
    case "accept": return out.byte(20).string(a).names(b).bytes();
    case "reject": return out.byte(21).string(a).names(b).bytes();
    case "reopen": return out.byte(22).string(a).nat(b).bytes();
    default: throw new Error(`no message ${name}`);
  }
}

export function decodeMessage(bytes) {
  const input = new Reader(bytes);
  const text = () => input.string();
  const nat = () => input.nat();
  const read = [
    () => ({ joined: { user: text(), docs: input.list(() => ({ id: text(), path: text() })) } }),
    () => ({ snapshot: { doc: text(), revision: nat(), text: text(), review: input.review() } }),
    () => ({ accepted: { doc: text(), revision: nat(), author: text(), time: nat() } }),
    () => ({ remote: { doc: text(), revision: nat(), op: input.op(), author: text(), time: nat(), effect: input.effect() } }),
    () => ({ cursor: { doc: text(), user: text(), position: nat() } }),
    () => ({ compiled: { succeeded: input.byte() === 1, log: text(), pdf: input.option(text) } }),
    () => ({ failed: { reason: text() } }),
    () => ({ tree: input.list(() => ({ id: text(), ...input.node() })) }),
    () => ({ treeChanged: { author: text(), change: input.treeChange() } }),
    () => ({ history: { doc: text(),
      versions: input.list(() => ({ revision: nat(), authors: input.list(text), time: nat() })) } }),
    () => ({ revisionText: { doc: text(), revision: nat(), text: text() } }),
    () => ({ session: text() }),
    () => ({ root: text() }),
    () => ({ installing: { package: input.option(text) } }),
    () => ({ pong: true }),
    () => ({ outdated: true }),
    () => ({ commands: { address: text() } }),
    () => ({ index: input.list(() => ({
      doc: text(),
      revision: nat(),
      labels: input.list(() => ({ name: text(), kind: text(), title: text(), line: nat() })),
      publications: input.list(() => ({ key: text(), author: text(), title: text(), year: text() })),
      commands: input.list(text),
      uses: Object.fromEntries(input.list(() => [text(), nat()])),
      meanings: input.list(() => ({ name: text(), parameters: nat(), default: input.option(text), body: text() })),
      words: { text: nat(), abstract: nat(), headings: nat(), captions: nat(), footnotes: nat(), tables: nat() },
      program: input.option(text),
      language: input.option(text),
      mainLanguage: input.option(text),
      reads: input.list(() => [text(), input.option(text)]),
    })) }),
    () => ({ progress: {
      pass: nat(), pages: nat(), whole: input.option(nat), making: input.option(() => products[input.byte()]) } }),
    () => ({ heard: true }),
    () => ({ changes: { doc: text(), since: nat(), op: input.op() } }),
    () => ({ pages: { pdf: text(), isDraft: input.byte() === 1 } }),
    () => ({ compiling: true }),
    () => ({ renamed: { name: text() } }),
    () => ({ misspelled: { language: text(), words: input.list(text), wrong: input.list(text) } }),
    () => ({ suggestions: { language: text(), word: text(), suggestions: input.list(text) } }),
    () => ({ learnedWords: { words: input.list(text) } }),
    () => ({ page: { pdf: text(), number: input.nat(), page: text(), source: text() } }),
    () => ({ comments: { areAll: input.byte() === 1, comments: input.list(() => [text(), input.option(() => ({
      doc: text(), words: text(),
      remarks: input.list(() => ({ id: text(), author: text(), time: nat(), text: text(), revised: input.option(nat) })),
      done: input.option(() => ({ user: text(), time: nat() })),
    }))]) } }),
    () => ({ marks: { doc: text(), revision: nat(),
      marks: input.list(() => ({ comment: text(), start: nat(), stop: nat(), isGone: input.byte() === 1 })) } }),
    () => ({ settled: { id: text(), refusal: input.option(text) } }),
    () => ({ role: input.role() }),
    () => ({ refused: { doc: text(), reason: text() } }),
    () => ({ postponed: { doc: input.option(text) } }),
    () => ({ people: input.list(() => [text(), input.option(text)]) }),
    () => ({ membersChanged: true }),
    () => ({ colours: input.list(() => [text(), nat()]) }),
  ];
  const later = { 48: () => ({ differs: { doc: text() } }) };
  const tag = input.byte();
  return input.end((read[tag] ?? later[tag])());
}

/** The files that a PDF was made from, which its list of places starts with, and for each page where its first letter was read, if
 * that is in the first of these files. */
export function readSources(bytes) {
  const input = new Reader(bytes);
  const entry = (read) => {
    const stop = input.nat() + input.position;
    const value = read(stop);
    input.position = stop;
    return value;
  };
  const files = input.list(() => entry((stop) => {
    const revision = input.nat();
    // Where the file has lists of references.
    input.list(() => input.nat());
    return { doc: bytes.subarray(input.position, stop).toString(), revision };
  }));
  const pages = input.list(() => entry((stop) => (input.position < stop && input.nat() % 4 === 0 ? input.nat() / 2 : null)));
  return input.end({ files, pages });
}

export const credentials = (name, password) => new Writer().string(name).string(password).bytes();
export const passwordChange = (current, next) => new Writer().string(current).string(next).bytes();
export const textBody = (text) => new Writer().string(text).bytes();
export const roleBody = (role) => new Writer().byte(roles.indexOf(role)).bytes();

const project = (input) => ({
  id: input.string(), name: input.string(), role: input.role(),
  changed: input.option(() => ({ user: input.string(), time: input.nat() })),
});

export function readAccount(bytes) {
  const input = new Reader(bytes);
  return input.end({ user: input.string(), projects: input.list(() => project(input)) });
}

export function readProject(bytes) {
  const input = new Reader(bytes);
  return input.end(project(input));
}

export function readMembers(bytes) {
  const input = new Reader(bytes);
  return input.end(input.list(() => ({ user: input.string(), role: input.role() })));
}

export function readTemplates(bytes) {
  const input = new Reader(bytes);
  const text = () => input.string();
  return input.end(input.list(() => ({ id: text(), name: text(), group: text(), about: text(), isHere: input.byte() === 1 })));
}

const gitPassword = (input) => ({
  id: input.string(), name: input.string(), made: input.nat(), used: input.option(() => input.nat()),
});

export function readGitPasswords(bytes) {
  const input = new Reader(bytes);
  return input.end(input.list(() => gitPassword(input)));
}

/** One that was just made. Nobody can read the password itself again later. */
export function readMadeGitPassword(bytes) {
  const input = new Reader(bytes);
  return input.end({ password: input.string(), ...gitPassword(input) });
}

const link = (input) => ({ role: input.role(), secret: input.string() });

export function readLink(bytes) {
  const input = new Reader(bytes);
  return input.end(link(input));
}

export function readLinks(bytes) {
  const input = new Reader(bytes);
  return input.end(input.list(() => link(input)));
}

/** The answer to an upload that replaces a file: which file has the content now, and what people should know about it. */
export function readReplacement(bytes) {
  const input = new Reader(bytes);
  return input.end({ doc: input.string(), notice: input.option(() => input.string()) });
}

export function readText(bytes) {
  const input = new Reader(bytes);
  return input.end(input.string());
}
