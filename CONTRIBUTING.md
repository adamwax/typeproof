# Contributing

## Build and test

`lake exe start` builds what has changed and starts Typeproof, as the [README](README.md#start-it) says. `lake test` builds everything and runs all tests that your computer can run. At the end it names those that it left out, because they need Node.js, Google Chrome, the complete TeX Live or strace, which only Linux has. `lake test -- test-web zip.mjs` runs only these two.

GitHub runs the tests on Linux and on a Mac for every pull request. While you work, it is enough to run those for the folder that you change. The [README](README.md#what-is-written-in-lean) says what each folder is for.

| Folder | Tests | Tests that need the complete TeX Live |
| --- | --- | --- |
| `Collab` | `test-collab` | |
| `Tex` | `test-trip`, `test-etrip`, `test-errors`, `test-directions`, `test-memory`, `test-mismatches`, `test-rerun` | `test-commands`, `test-externalize`, `test-sources`, `test-specials`, `test-stay` |
| `Mf` | `test-trap`, `test-memory` | `test-bitmaps` |
| `Font` | `test-line-ends` | `test-type1`, `test-tfm`, `test-shaping`, `test-virtual` |
| `Pdf`, `Ps`, `Dvips` | `test-flate`, `test-glyph-names`, `test-pdf-images`, `test-ps` | `test-dvips`, `test-lost-letters`, `test-pdf-read`, `test-pdf-write` |
| `Bib`, `Biber`, `Index`, `Pygments`, `Svg` | | `test-bib`, `test-biber`, `test-index`, `test-pygments`, `test-svg` |
| `Latex` | `test-latex-index`, `test-latexmkrc` | `test-latexmk` |
| `Spell` | `test-spell` | |
| `Net`, `Store`, `Git`, `Packages`, `Setup` | `test-server`, `test-git`, and the scripts in `Tests/Server` | `test-templates` |
| `Web` | `test-web`, `test-end-to-end` | `test-painting` |
| `Wasm`, `shim` | `test-browser`, `test-web-wire`, `test-end-to-end` | |

`test-type1` and `test-tfm` read every font in TeX Live, so they only run if you name them.

## Make a release

1. Give it a number in `lakefile.toml`, `Setup/Version.lean`, `README.md` and `docs/server.md`. `lake exe release` says if one of them has another.
2. Push a tag with it, such as `v0.1.0`.

GitHub then runs all tests on Linux and on a Mac, and packs a file on each, as [`release.yml`](.github/workflows/release.yml) says. It unpacks that on systems where nothing is installed, starts Typeproof, and writes a paper. If that works everywhere, it publishes all of them together.

On your own computer, `lake exe release` packs such a file, and `lake exe try-release FILE debian:13` tries it in a container of Debian.

## Rules

- Write in Lean, and use no other libraries. [`shim`](shim) has only what a page cannot do without JavaScript, and [`Wasm/runtime`](Wasm/runtime) only what Lean's runtime lacks in a browser.
- Import only `Init` and `Std`, except in tests and in `Wasm/Build.lean`, which builds the page and isn't in it. `Lean` would make the page many times larger.
- No `sorry` and no new axioms. Prove theorems about the functions that run, not about a separate model of them.
- The engine reads and writes only through [`FileAccess`](Tex/Files.lean), and starts no other programs.
- TeX Live's packages and fonts are for documents to use. Its programs are only for tests to compare with.
- Every version opens the data folders of all earlier ones. Before you change how something is stored, add a folder that the current version has made: `node Tests/Server/kept.mjs --write COMMIT` puts it into `Tests/data/kept`.

## Where code may come from

Do not copy from programs under the GPL or AGPL, such as pdfTeX, Poppler, Ghostscript and Overleaf, and do not read their code to write the same thing here. Their manuals, the specifications, and what they make of a test document say what they do.

Code may be ported if its licence allows that in a project under the Apache License 2.0, such as Knuth's `tex.web`. It then needs an entry in [`NOTICE`](NOTICE), and its terms in a file beside the code, such as [`Mf/COPYING`](Mf/COPYING). `lake exe fetch-references` downloads `tex.web` and other sources that we have ported, with their tests.

What you contribute is under the Apache License 2.0 as well.

## How it fits together

**Text.** An edit is an [`Op`](Collab/Op.lean), whose steps keep, insert or delete characters. Positions count Unicode characters, not the UTF-16 units of JavaScript. The page shows your own edits at once and sends them ([`Client`](Collab/Client.lean)). The server puts the edits of everyone in one order ([`Document`](Collab/Document.lean)), and both sides rewrite those that others came before. [`converges`](Collab/Network/Converges.lean) proves that everyone ends with the same text.

**Comments.** What people say about the text is kept [beside it](Collab/Discussion.lean), so nothing else has to know about comments. A [`Mark`](Collab/Span.lean) says where the words of a comment are, and page and server both take it along with every edit. Once its words are deleted, [`Excerpt`](Collab/Excerpt.lean) looks for them in whatever later edits bring.

**Suggestions.** The text of a file always has everything that people suggest: what they want to add is in it, and what they want to delete is not. A PDF, a clone and a word count are made from that, and so they need not know about suggestions. A [`Review`](Collab/Review.lean) beside the text says which characters are only suggested, and has the words that are struck out. [`Suggestions.lean`](Collab/Document/Suggestions.lean) proves that suggesting changes nothing for good: whoever rejects everything has exactly the text from before. The log of a file has only the edits, so the rules in `Review.lean` also decide what older logs mean.

**Server.** Page and server exchange the messages in [`Message.lean`](Collab/Message.lean) over a WebSocket. Each project that someone has open is a thread of its own, its [`Room`](Net/Room.lean), which puts an edit on the disk before it tells anyone about it. All that a push changes gets there [in one step](Store/Batch.lean). To compile, [`Compiler.lean`](Net/Compiler.lean) runs the engine in a [sandbox](Net/Sandbox.lean) until another pass would change nothing. The [engine](Tex/Engine) makes [pages](Tex/Page.lean), and [`Write.lean`](Pdf/Write.lean) makes a PDF of them.

**Drawing.** On the page, Lean runs as WebAssembly. The JavaScript in `shim` hands it every [event](Web/Event.lean) and carries out the [commands](Web/Command.lean) that it answers with. In between, [`App.lean`](Web/App.lean) says what the page looks like now, and [`Dom.lean`](Web/Dom.lean) sends only what is different from before. A PDF is drawn by our own code, too: [`Interpret.lean`](Pdf/Interpret.lean) reads what is on a page of it, and [`Painter.lean`](Web/Painter.lean) puts that on a canvas. A large picture can take seconds to unpack, so a second Lean does that [beside the page](Web/Unpack.lean).

Much depends on `Collab/Op.lean`, `Collab/Message.lean`, `Tex/Page.lean`, `Tex/Files.lean` and `Web/Bridge.lean`. Before you change or remove something in them, please ask in an issue. Adding to them is fine.
