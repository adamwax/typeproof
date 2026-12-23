import { run } from "./commands.js";
import { watchPage } from "./events.js";
import { start } from "./lean.js";

try {
  await start(new URL("typeproof.wasm", import.meta.url), run);
} catch (error) {
  document.body.textContent = "Typeproof could not start. Reload the page or try a newer browser.";
  throw error;
}
watchPage();
performance.mark("typeproof-ready");
