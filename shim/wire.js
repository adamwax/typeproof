// Reads and writes the byte format described in Web/Wire.lean.

const encoder = new TextEncoder();
const decoder = new TextDecoder();

export class Writer {
  #bytes = new Uint8Array(256);
  #view = new DataView(this.#bytes.buffer);
  #size = 0;

  /** Makes room and returns where it starts. This can replace `#bytes` and `#view`. */
  #reserve(count) {
    const start = this.#size;
    this.#size += count;
    if (this.#size > this.#bytes.length) {
      const larger = new Uint8Array(2 * this.#size);
      larger.set(this.#bytes);
      this.#bytes = larger;
      this.#view = new DataView(larger.buffer);
    }
    return start;
  }

  finish() {
    return this.#bytes.subarray(0, this.#size);
  }

  byte(value) {
    const start = this.#reserve(1);
    this.#view.setUint8(start, value);
  }

  nat(value) {
    for (; value > 127; value = Math.floor(value / 128)) this.byte((value % 128) + 128);
    this.byte(value);
  }

  int(value) {
    this.nat(value < 0 ? -2 * value - 1 : 2 * value);
  }

  flag(value) {
    this.byte(value ? 1 : 0);
  }

  float(...values) {
    for (const value of values) {
      const start = this.#reserve(8);
      this.#view.setFloat64(start, value, true);
    }
  }

  bytes(value) {
    this.nat(value.length);
    const start = this.#reserve(value.length);
    this.#bytes.set(value, start);
  }

  text(...values) {
    for (const value of values) this.bytes(encoder.encode(value));
  }

  option(value, write) {
    this.flag(value != null);
    if (value != null) write(value);
  }

  list(values, write) {
    this.nat(values.length);
    for (const value of values) write(value);
  }
}

export class Reader {
  #bytes;
  #view;
  #position = 0;

  constructor(bytes) {
    this.#bytes = bytes;
    this.#view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  }

  get done() {
    return this.#position >= this.#bytes.length;
  }

  byte() {
    return this.#view.getUint8(this.#position++);
  }

  nat() {
    let value = 0;
    for (let scale = 1; ; scale *= 128) {
      const byte = this.byte();
      if (byte < 128) return value + byte * scale;
      value += (byte - 128) * scale;
    }
  }

  int() {
    const value = this.nat();
    return value % 2 === 0 ? value / 2 : -(value + 1) / 2;
  }

  flag() {
    return this.byte() === 1;
  }

  float() {
    this.#position += 8;
    return this.#view.getFloat64(this.#position - 8, true);
  }

  floats(count) {
    return Array.from({ length: count }, () => this.float());
  }

  bytes() {
    const size = this.nat();
    this.#position += size;
    return this.#bytes.subarray(this.#position - size, this.#position);
  }

  text() {
    return decoder.decode(this.bytes());
  }

  option(read) {
    return this.flag() ? read() : null;
  }

  list(read) {
    return Array.from({ length: this.nat() }, read);
  }
}
