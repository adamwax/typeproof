// Runs beside the page: a second Lean, which unpacks large images while the first one goes on.

import { ask, load, memorySize } from "./lean.js";
import { Reader } from "./wire.js";

let lean;

/** Makes an image of what `Web.unpack` answers. Its last pixels can stand for less of the picture than the others. */
async function make(input) {
  const isFile = input.flag();
  const [width, height] = [input.nat(), input.nat()];
  if (isFile) {
    const file = new Blob([input.bytes()], { type: "image/jpeg" });
    const size = { resizeWidth: width, resizeHeight: height, resizeQuality: "medium" };
    return { image: await createImageBitmap(file, size), width, height };
  }
  const extent = input.floats(2);
  const { buffer, byteOffset, length } = input.bytes();
  const pixels = new ImageData(new Uint8ClampedArray(buffer, byteOffset, length), width, height);
  return { image: await createImageBitmap(pixels), width: extent[0], height: extent[1] };
}

addEventListener("message", async ({ data: { program, number, job } }) => {
  try {
    await (lean ??= load(program));
    const made = await make(new Reader(ask("typeproof_unpack", job)));
    postMessage({ number, ...made, memory: memorySize() }, [made.image]);
  } catch (error) {
    console.error(error);
    postMessage({ number });
  }
});
