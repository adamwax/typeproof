// What a client does with its own and other people's edits, written a second time for the tests.
// Texts are arrays of Unicode scalar values, because that is what positions count.

export const scalars = (text) => Array.from(text);

export function apply(op, text) {
  const out = [];
  let at = 0;
  for (const step of op) {
    if (step.insert !== undefined) {
      out.push(...scalars(step.insert));
      continue;
    }
    const count = step.retain ?? step.delete;
    if (at + count > text.length) throw new Error("an edit reaches past the end of the text");
    if (step.retain !== undefined) for (let i = at; i < at + count; i++) out.push(text[i]);
    at += count;
  }
  for (; at < text.length; at++) out.push(text[at]);
  return out;
}

/**
 * Adds a step to an edit, joining it with the last one if they are of the same kind. Leaves out empty steps, as the
 * server does: of two inserts at one place, one with an empty step in front of it would come second.
 */
function push(op, kind, value) {
  if (value === 0 || value === "") return;
  const last = op.at(-1);
  if (last?.[kind] !== undefined) last[kind] += value;
  else op.push({ [kind]: value });
}

/** Rewrites two edits of one text so that each can follow the other. Inserts of `left` come first. */
export function transform(left, right) {
  const [lefts, rights] = [left.map((step) => ({ ...step })), right.map((step) => ({ ...step }))];
  const [left2, right2] = [[], []];
  const kindOf = (step) => Object.keys(step)[0];
  let [i, j] = [0, 0];
  while (i < lefts.length || j < rights.length) {
    const [l, r] = [lefts[i], rights[j]];
    if (l?.insert !== undefined) {
      push(left2, "insert", l.insert);
      push(right2, "retain", scalars(l.insert).length);
      i += 1;
    } else if (r?.insert !== undefined) {
      push(right2, "insert", r.insert);
      push(left2, "retain", scalars(r.insert).length);
      j += 1;
    } else if (!l) {
      push(right2, kindOf(r), r[kindOf(r)]);
      j += 1;
    } else if (!r) {
      push(left2, kindOf(l), l[kindOf(l)]);
      i += 1;
    } else {
      const [lk, rk] = [kindOf(l), kindOf(r)];
      const count = Math.min(l[lk], r[rk]);
      if (rk === "retain") push(left2, lk, count);
      if (lk === "retain") push(right2, rk, count);
      if ((l[lk] -= count) === 0) i += 1;
      if ((r[rk] -= count) === 0) j += 1;
    }
  }
  return [left2, right2];
}

/** One client's copy of a file: the first of its pending edits was sent, the others wait. */
export class Copy {
  constructor(revision, text) {
    this.revision = revision;
    this.server = scalars(text);
    this.text = this.server;
    this.pending = [];
  }

  /** Makes a local edit. Returns whether it can be sent now. */
  edit(op) {
    this.text = apply(op, this.text);
    this.pending.push(op);
    return this.pending.length === 1;
  }

  #step(revision, op) {
    if (revision !== this.revision + 1) {
      throw new Error(`revision ${revision} follows ${this.revision}`);
    }
    this.revision = revision;
    this.server = apply(op, this.server);
  }

  /** The server took in the edit that was sent. Returns whether there is another to send. */
  accepted(revision) {
    if (this.pending.length === 0) throw new Error("nothing was sent");
    this.#step(revision, this.pending.shift());
    return this.pending.length > 0;
  }

  /** Someone else's edit. Returns what it does here. */
  remote(revision, op) {
    this.#step(revision, op);
    this.pending = this.pending.map((mine) => {
      const [theirs, moved] = transform(op, mine);
      op = theirs;
      return moved;
    });
    this.text = apply(op, this.text);
    return op;
  }
}

/** Where a position goes with an edit. What is put in exactly there comes after it. */
export function shift(op, position) {
  let [old, now] = [0, 0];
  for (const { retain, insert, delete: gone } of op) {
    if (insert !== undefined) {
      if (position === old) return now;
      now += scalars(insert).length;
    } else {
      if (position < old + (retain ?? gone)) return retain === undefined ? now : now + position - old;
      old += retain ?? gone;
      now += retain ?? 0;
    }
  }
  return now + position - old;
}

/** Where an edit ends, behind the last thing that it changes, or null if that is nothing. */
export function endOf(op) {
  let [now, end] = [0, null];
  for (const { retain, insert } of op) {
    now += retain ?? scalars(insert ?? "").length;
    if (retain === undefined) end = now;
  }
  return end;
}
