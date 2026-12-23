// Carries out `Web.Draw` on a canvas.

export const paths = new Map();
export const images = new Map();

const rules = ["nonzero", "evenodd"];
const color = (input) =>
  `rgb(${input.byte()} ${input.byte()} ${input.byte()} / ${input.byte() / 255})`;

// In the order of `Web.Segment`.
const segments = [
  (path, input) => path.moveTo(...input.floats(2)),
  (path, input) => path.lineTo(...input.floats(2)),
  (path, input) => path.bezierCurveTo(...input.floats(6)),
  (path) => path.closePath(),
];

// In the order of `Web.Gradient`.
const gradients = [
  (canvas, input) => canvas.createLinearGradient(...input.floats(4)),
  (canvas, input) => canvas.createRadialGradient(...input.floats(6)),
];

function gradient(canvas, input) {
  const gradient = gradients[input.byte()](canvas, input);
  input.list(() => gradient.addColorStop(input.float(), color(input)));
  return gradient;
}

export function trace(path, input) {
  input.list(() => segments[input.byte()](path, input));
  return path;
}

function paintPaths(canvas, input) {
  const { a, b, c, d, e, f } = canvas.getTransform();
  const rule = input.option(() => rules[input.byte()]);
  const isStroked = input.flag();
  input.list(() => {
    const path = paths.get(input.nat());
    const [x, y] = [input.float(), input.float()];
    canvas.setTransform(a, b, c, d, a * x + c * y + e, b * x + d * y + f);
    if (rule) canvas.fill(path, rule);
    if (isStroked) canvas.stroke(path);
  });
  canvas.setTransform(a, b, c, d, e, f);
}

function drawImage(canvas, input) {
  const image = images.get(input.nat());
  const boxes = input.floats(8);
  canvas.imageSmoothingEnabled = input.flag();
  canvas.drawImage(image, ...boxes);
}

function newLayer(input) {
  const layer = new OffscreenCanvas(input.nat(), input.nat());
  return layer.getContext("2d", { willReadFrequently: input.flag() });
}

function brightnessToAlpha(canvas) {
  const { width, height } = canvas.canvas;
  const picture = canvas.getImageData(0, 0, width, height);
  const { data } = picture;
  for (let index = 0; index < data.length; index += 4) {
    data[index + 3] = 0.3 * data[index] + 0.59 * data[index + 1] + 0.11 * data[index + 2];
  }
  canvas.putImageData(picture, 0, 0);
}

// In the order of `Web.Draw`.
const steps = [
  (canvas, input) => Object.assign(canvas.canvas, { width: input.nat(), height: input.nat() }),
  (canvas) => canvas.save(),
  (canvas) => canvas.restore(),
  (canvas, input) => canvas.setTransform(...input.floats(6)),
  (canvas, input) => canvas.transform(...input.floats(6)),
  (canvas, input) => (canvas.fillStyle = color(input)),
  (canvas, input) => (canvas.strokeStyle = color(input)),
  (canvas, input) => (canvas.lineWidth = input.float()),
  (canvas, input) => (canvas.lineCap = ["butt", "round", "square"][input.byte()]),
  (canvas, input) => (canvas.lineJoin = ["miter", "round", "bevel"][input.byte()]),
  (canvas, input) => (canvas.miterLimit = input.float()),
  (canvas, input) => {
    canvas.setLineDash(input.list(() => input.float()));
    canvas.lineDashOffset = input.float();
  },
  (canvas, input) => (canvas.globalAlpha = input.float()),
  (canvas, input) => (canvas.globalCompositeOperation = input.text()),
  (canvas, input) => canvas.clearRect(...input.floats(4)),
  (canvas, input) => canvas.fillRect(...input.floats(4)),
  (canvas, input) => canvas.strokeRect(...input.floats(4)),
  (canvas, input) => {
    canvas.beginPath();
    trace(canvas, input);
  },
  (canvas, input) => canvas.fill(rules[input.byte()]),
  (canvas) => canvas.stroke(),
  (canvas, input) => canvas.clip(rules[input.byte()]),
  paintPaths,
  drawImage,
  (canvas, input) => (canvas.font = input.text()),
  (canvas, input) => canvas.fillText(input.text(), input.float(), input.float()),
  (canvas, input) => (canvas.fillStyle = gradient(canvas, input)),
  (canvas, input) => (canvas.strokeStyle = gradient(canvas, input)),
  (_canvas, input, open) => open.push(newLayer(input)),
  brightnessToAlpha,
  (layer, input, open) => {
    open.pop();
    open.at(-1).drawImage(layer.canvas, ...input.floats(2));
  },
];

export function draw(canvas, input) {
  const open = [canvas];
  input.list(() => steps[input.byte()](open.at(-1), input, open));
}
