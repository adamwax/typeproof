import Web.Palette

/-! The stylesheet. Themes come from `Palette` as custom properties, and everything else reads those. -/

namespace Web

namespace Style

/-- The fonts for source text, the best one first. -/
def codeFamily : String :=
  "ui-monospace, 'SF Mono', SFMono-Regular, Menlo, 'Cascadia Code', 'DejaVu Sans Mono', Consolas, monospace"

/-- The editor's font as a canvas takes it, to measure with. -/
def codeFont : String := s!"14px {codeFamily}"

/-- The widest window, in pixels, that shows only one part of a project at a time. -/
def narrow : Nat := 859

/-- Text to measure, as wide as this many cells of the editor. -/
def sample : String := String.ofList (List.replicate 100 '0')

def themes : String :=
  s!":root \{ --code: {codeFamily}; --page-selection: #{Palette.hexDigits Palette.light.selection 6}; --page-match: #{Palette.hexDigits Palette.light.match_ 6}; --page-brass: #{Palette.hexDigits Palette.light.brass 6}; }\n" ++
  s!"body \{ color-scheme: light; {Palette.light.declarations}}\n" ++
  s!"@media (prefers-color-scheme: dark) \{ body:not([data-theme=light]) \{ color-scheme: dark; {Palette.dark.declarations}} }\n" ++
  s!"body[data-theme=dark] \{ color-scheme: dark; {Palette.dark.declarations}}\n"

def rules : String := "
:root {
  --ui: system-ui, -apple-system, 'Segoe UI', Roboto, 'Helvetica Neue', sans-serif;
  --book: 'Iowan Old Style', 'Palatino Linotype', Palatino, 'Book Antiqua', Georgia, serif;
  --wave: url('data:image/svg+xml,%3Csvg xmlns=%22http://www.w3.org/2000/svg%22 width=%226%22 height=%223%22%3E%3Cpath \
d=%22M-1 2C.5 2 .5 .8 1.5 .8S3 2.2 4.5 2.2 6 .8 7.5 .8%22 fill=%22none%22 stroke=%22%23000%22/%3E%3C/svg%3E') repeat-x 0 18px / 6px 3px;
}
*, *::before, *::after { box-sizing: border-box; }
html, body { height: 100%; margin: 0; overscroll-behavior: none; }
body {
  background: var(--desk); color: var(--ink); touch-action: manipulation; -webkit-tap-highlight-color: transparent;
  font: 13px/1.45 var(--ui); -webkit-font-smoothing: antialiased; -webkit-text-size-adjust: 100%; overflow: hidden;
}
button, input, textarea, select { font: inherit; color: inherit; }
button { background: none; border: 0; padding: 0; cursor: pointer; text-align: inherit; }
button:disabled { cursor: default; opacity: .45; }
a { color: var(--brass-text); }
h1, h2, h3, p, ul, ol { margin: 0; padding: 0; font: inherit; }
ul, ol { list-style: none; }
:focus { outline: none; }
:focus-visible { outline: 2px solid var(--brass); outline-offset: 1px; }
.icon { width: 16px; height: 16px; flex: none; fill: none; stroke: currentColor; stroke-width: 1.4;
  stroke-linecap: round; stroke-linejoin: round; display: block; }
/* Whatever has too little room is cut off, or a phone would zoom out to show all of it. */
.app { --control: 28px; position: relative; height: 100%; overflow: hidden; display: flex; flex-direction: column; }
.app.touch { --control: 40px; -webkit-user-select: none; user-select: none; -webkit-touch-callout: none; }
/* A phone would zoom in on smaller text to write in. */
.touch input, .touch textarea, .touch select { font-size: 16px !important; }
.cramped > :is(.bar, .tabs), .cramped .pane > :is(.heading, .log, .count-card, .status:not(:has(> .is-warning, > .grow > .action))) { display: none; }

.action { position: relative; display: inline-flex; flex: none; cursor: pointer; align-items: center; gap: 6px; height: var(--control);
  padding: 0 10px; border-radius: 6px; white-space: nowrap; }
.action.only { width: var(--control); padding: 0; justify-content: center; color: var(--muted); }
.action.on, .action:active:not(:disabled) { background: var(--touched); color: var(--ink); }
.action.main { background: var(--brass); color: var(--on-brass); font-weight: 600; padding: 0 14px; }
.action.main:active:not(:disabled) { background: color-mix(in srgb, var(--brass) 88%, var(--ink)); color: var(--on-brass); }
.action:has(:focus-visible) { outline: 2px solid var(--brass); outline-offset: 1px; }
.action.plain { border: 1px solid var(--line); background: var(--sheet); }
.action.danger { background: var(--error); color: var(--sheet); font-weight: 600; }
.action.compile { min-width: 142px; justify-content: center; }
.picker { position: absolute; inset: 0; width: 100%; height: 100%; opacity: 0; cursor: pointer; }
.picker::file-selector-button { cursor: pointer; }
.key { font-size: 11px; opacity: .8; font-weight: 500; letter-spacing: .02em; }
.muted { color: var(--muted); }
.grow { flex: 1; min-width: 0; }
.cut { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.unseen, .listed { position: absolute; width: 1px; height: 1px; overflow: hidden; clip-path: inset(50%); white-space: nowrap; }
.file-name { display: flex; min-width: 0; overflow: hidden; white-space: pre; }
.file-name > span { overflow: hidden; text-overflow: ellipsis; }
.file-name > span + span { flex: none; }

.bar { display: flex; align-items: center; gap: 8px; height: 48px; padding: 0 12px; flex: none;
  background: var(--chrome); border-bottom: 1px solid var(--line); }
.bar.bare { background: none; border-color: transparent; }
.brand { display: flex; align-items: center; gap: 8px; height: max(32px, var(--control)); padding: 0 8px; margin-left: -4px; border-radius: 6px; }
.brand svg { width: 16px; height: 16px; flex: none; fill: var(--brass); stroke: none; }
.wordmark { font: italic 19px/1 var(--book); letter-spacing: -.01em; }
.bar .name { font-weight: 600; max-width: 40vw; }
.others { display: flex; gap: inherit; }
.slash { color: var(--line); font-size: 18px; }
.people { display: flex; padding: 0 4px 0 5px; }
.face { width: 26px; height: 26px; margin-left: -5px; border-radius: 50%; border: 2px solid var(--chrome);
  background: var(--person); color: #fff; font-size: 11px; font-weight: 600; display: grid; place-items: center; }
.touch .face { width: 32px; height: 32px; }
.face.more { background: var(--touched); color: var(--ink); }
.progress { height: 2px; margin-top: -2px; position: relative; z-index: 4; overflow: hidden; }
.progress::after { content: ''; position: absolute; inset: 0; width: 30%; background: var(--brass);
  animation: slide 1.1s ease-in-out infinite; }
@keyframes slide { from { transform: translateX(-100%); } to { transform: translateX(340%); } }

.work { flex: 1; min-height: 0; display: flex; }
.pane { display: flex; flex-direction: column; min-width: 0; min-height: 0; }
.splitter { flex: none; width: 1px; background: var(--line); position: relative; z-index: 3; cursor: col-resize; touch-action: none; }
.splitter::before { position: absolute; inset: 0 -1px; background: var(--brass); }
.splitter::after { content: ''; position: absolute; inset: 0 -4px; }
.touch .splitter::after { inset: 0 -14px; }
.splitter.held::before { content: ''; }
.heading { display: flex; align-items: center; gap: 4px; height: max(36px, var(--control) + 4px); flex: none; padding: 0 8px 0 14px; }
.heading .title { min-width: 0; overflow: hidden; text-overflow: ellipsis; font-weight: 600; }
.path { display: flex; min-width: 0; }
.path > .muted { flex-shrink: 99; }
.pane > .heading { border-bottom: 1px solid var(--line); background: var(--chrome); }

.side { flex: none; background: var(--chrome); }
.side-files, .side-outline { flex: 3; min-height: 0; display: flex; flex-direction: column; }
.side-outline { flex: 2; border-top: 1px solid var(--line); }
.side-part { flex: 1; min-height: 0; overflow: auto; padding: 0 6px 10px; border-radius: 6px; }
.side-part.target { outline: 2px solid var(--brass); outline-offset: -3px; }
.hint { padding: 0 8px; }
.reel { position: relative; }
.reel > * { position: absolute; left: 0; height: var(--row); }
.leaf { display: flex; align-items: center; gap: 6px; width: 100%; border-radius: 6px;
  padding: 0 4px 0 calc(8px + var(--depth, 0) * 14px); }
.leaf .icon { color: var(--muted); }
.leaf:focus-within { background: var(--touched); }
.leaf.open { background: var(--touched); font-weight: 600; }
.leaf.open::before { content: ''; position: absolute; left: 0; top: 6px; bottom: 6px; width: 3px; border-radius: 2px; background: var(--brass); }
.leaf-name { display: flex; align-items: center; gap: 6px; flex: 1; min-width: 0; height: 100%; }
.leaf-name:focus-visible { outline: none; }
.leaf .more { opacity: 0; width: 22px; height: 22px; }
.touch .leaf .more { width: 40px; height: 40px; margin-right: -4px; }
.leaf:focus-within .more, .leaf .more.on, .touch .leaf .more { opacity: 1; }
.leaf .turn { transition: transform .12s ease-out; flex: none; }
.leaf .turn.down { transform: rotate(90deg); }
.root-mark, .now-mark { font-size: 11px; color: var(--brass-text); font-weight: 500; }
.leaf.target { outline: 2px solid var(--brass); outline-offset: -2px; }
.field { height: var(--control); scroll-margin: 14px; padding: 0 8px; border-radius: 6px; border: 1px solid var(--line); background: var(--sheet); width: 100%; }
.field:focus { border-color: var(--brass); outline: 1px solid var(--brass); outline-offset: 0; }
.leaf .field { height: calc(var(--row) - 4px); padding: 0 6px; }
.labelled { display: grid; gap: 5px; flex: 1; font-weight: 600; }
.labelled .field { font-weight: 400; }
.noted { display: grid; gap: 5px; }
.noted > p { font-size: 12px; }
.noted > p button, .swap button { position: relative; color: var(--brass-text); font-weight: 600; text-decoration: underline; text-underline-offset: 2px; }
.touch .noted > p button::after { content: ''; position: absolute; inset: -12px -8px; }

.toc { display: flex; align-items: center; gap: 7px; width: 100%; padding: 0 8px 0 calc(8px + var(--depth, 0) * 14px);
  border-radius: 6px; font: 14px/1.4 var(--book); }
.toc.here { color: var(--brass-text); }

.empty { margin: auto; max-width: 340px; padding: 24px; text-align: center; color: var(--muted); }
.empty .lead { font: 19px/1.35 var(--book); color: var(--ink); margin-bottom: 6px; }
.empty .action { margin-top: 16px; }
.empty:has(.ways) { max-width: 460px; }
.ways { display: flex; flex-wrap: wrap; justify-content: center; gap: 0 8px; }

.picture { flex: 1; min-height: 0; overflow: auto; display: grid; place-items: center; padding: 24px; background: var(--desk); }
.picture img { max-width: 100%; background: #fff; box-shadow: 0 1px 2px rgb(20 28 40 / .18); }

.source { flex: 1; background: var(--sheet); position: relative; }
.editor { flex: 1; min-height: 0; overflow-x: hidden; overflow-y: scroll; background: var(--sheet); overflow-anchor: none;
  overscroll-behavior: contain; position: relative; }
.paper { position: relative; font: 14px/22px var(--code); font-variant-ligatures: none; font-kerning: none;
  tab-size: 4; cursor: text; -webkit-user-select: none; user-select: none; padding-top: 0; }
/* What a finger comes down on has to stay there as long as the finger. */
.touch :is(.marks, .rows, .carets, .page) { pointer-events: none; }
.touch .link { pointer-events: auto; }
.marks, .rows, .carets { position: absolute; left: var(--gutter); right: 0; top: 0; }
.row { height: 22px; white-space: pre; position: relative; }
.first { counter-increment: line; }
.first::before { content: counter(line); position: absolute; right: 100%; width: calc(var(--gutter) - 2ch); margin-right: 2ch;
  text-align: right; color: var(--comment); opacity: .75; font-variant-numeric: tabular-nums; }
.first.current::before { color: var(--ink); opacity: 1; }
.first.has-error::before { color: var(--error); opacity: 1; font-weight: 700; }
.first.has-warning::before { color: var(--warning); opacity: 1; font-weight: 700; }
.first.has-error::after, .first.has-warning::after { content: ''; position: absolute; right: calc(100% + 1ch); top: 7px; width: 7px; height: 7px;
  margin-right: -4px; border-radius: 50%; background: var(--error); }
.first.has-warning::after { background: var(--warning); }
.box { display: inline-block; text-align: center; vertical-align: top; height: 22px; overflow: hidden; }
.marks > div { position: absolute; height: 22px; }
.marks .current-line { left: calc(-1 * var(--gutter)); right: 0; background: var(--current-line); }
.marks .tint { background: var(--tint); box-shadow: inset 0 -1px color-mix(in srgb, var(--tint-line) 45%, transparent); }
.marks .here { box-shadow: inset 0 -2px var(--tint-line); }
.marks .selected { background: var(--selection); }
.marks .match { background: var(--match); border-radius: 2px; }
.marks .chosen { background: var(--selection); box-shadow: 0 0 0 1px var(--brass); }
.marks .composed { border-bottom: 2px solid var(--brass); }
.marks .misspelled { background: var(--error); -webkit-mask: var(--wave); mask: var(--wave); }
.landing { position: absolute; left: 0; right: 0; height: 2px; margin-top: -1px; background: var(--brass); pointer-events: none; }
.caret { position: absolute; width: 2px; margin-left: -1px; height: 22px; background: var(--brass); visibility: hidden; }
.focused .caret { visibility: visible; }
.focused .caret.even { animation: blink-even 1.1s steps(1) infinite; }
.focused .caret.odd { animation: blink-odd 1.1s steps(1) infinite; }
@keyframes blink-even { 55% { opacity: 0; } }
@keyframes blink-odd { 55% { opacity: 0; } }
.peer { position: absolute; width: 2px; margin-left: -1px; height: 22px; background: var(--person); }
.peer::after { content: ''; position: absolute; inset: 0 -5px; }
.peer-name { position: absolute; left: 0; bottom: 100%; padding: 0 5px; border-radius: 4px 4px 4px 0; background: var(--person); color: #fff;
  font: 600 11px/17px var(--ui); white-space: nowrap; pointer-events: none; }
.peer.below .peer-name { bottom: auto; top: 100%; border-radius: 0 4px 4px 4px; }
.peer.even .peer-name { animation: fade-even .4s 2s forwards; }
.peer.odd .peer-name { animation: fade-odd .4s 2s forwards; }
@keyframes fade-even { to { opacity: 0; } }
@keyframes fade-odd { to { opacity: 0; } }
.input-place { position: absolute; width: 1ch; height: 22px; margin-left: var(--gutter); overflow: clip; pointer-events: none; }
.input-place.asked { left: 0; right: 0; width: auto; margin: 0; pointer-events: auto; }
.asked .input { padding-left: var(--gutter); }
.word-field { position: absolute; width: 4px; height: 4px; margin: -2px; padding: 0; border: 0; resize: none; opacity: 0; overflow: hidden; white-space: pre; }
.rest { position: absolute; width: 1px; height: 1px; padding: 0; border: 0; resize: none; opacity: 0; pointer-events: none; }
.input { position: absolute; width: 100%; height: 100%; padding: 0; border: 0; resize: none; opacity: 0; overflow: hidden; font: inherit; white-space: pre; }
.keys, .sliding { display: flex; align-items: center; gap: 2px; }
.keys { flex: none; padding: 3px 4px; background: var(--chrome); border-top: 1px solid var(--line); }
.sliding { flex: 1; min-width: 0; overflow-x: auto; overscroll-behavior: contain; scrollbar-width: none; }
.sliding::-webkit-scrollbar { display: none; }
.letter { min-width: 36px; padding: 0 6px; justify-content: center; font: 17px/1 var(--code); background: var(--sheet); border: 1px solid var(--line); }
.offers { position: absolute; z-index: 5; max-width: 100%; overflow: hidden auto; overscroll-behavior: contain;
  padding: 4px; border: 1px solid var(--line); border-radius: 8px; background: var(--sheet); box-shadow: 0 8px 26px rgb(0 0 0 / .18); font: 14px/22px var(--code); }
.offer { display: flex; align-items: center; gap: 12px; width: 100%; height: var(--row); padding: 0 8px; border-radius: 5px; font-size: 13px; white-space: nowrap; }
.offer.chosen { background: var(--touched); }
.offer .key { flex: none; font-family: var(--ui); color: var(--muted); }
.touch :is(.offer, .writing) .key { display: none; }
.offer .sign { text-align: right; font: 15px/1 var(--book); }
.offer .detail { font: 12px/1.4 var(--ui); }
.offer .aside { font: 13px/1.4 var(--ui); }
.offer:has(.apart):not(:first-child)::before { content: ''; position: absolute; left: 4px; right: 4px; height: 1px; margin-bottom: var(--row); background: var(--line); }
.offers.waiting { animation: appear 0s .25s backwards; }
@keyframes appear { from { visibility: hidden; } }
.t-command { color: var(--command); }
.t-keyword, .t-environment { color: var(--keyword); }
.t-reference { color: var(--reference); }
.t-math, .t-delimiter { color: var(--math); }
.t-brace { color: var(--comment); }
.t-symbol { color: var(--symbol); }
.t-comment { color: var(--comment); font-style: italic; }
.t-verbatim { color: var(--verbatim); }
.t-heading { font-weight: 700; }
.t-struck { color: var(--muted); }
/* What goes is struck through, and what is new has a line under it, both in the colour of whoever suggests that. What goes is paler,
so that the eye finds the new words where there are many of both. */
.rows ins { text-decoration: none; }
.rows del { text-decoration: line-through 1px var(--person); }
.marks .struck { background: var(--gone-line); }
.marks .struck:not(.here) { clip-path: inset(0 2px 0 0); }
.marks .added { background: var(--added); box-shadow: inset 0 -2px var(--person); }
.marks :is(.struck, .added).here { box-shadow: inset 0 -2px var(--person), 0 0 0 1px var(--person); }

.finder { flex: none; padding: 5px 8px; background: var(--chrome); border-bottom: 1px solid var(--line); display: grid; gap: 5px;
  container: finder / inline-size; }
.finder .line { display: flex; align-items: center; gap: 4px; }
.finder .field { flex: 0 1 320px; }
.finder .count { min-width: 64px; text-align: center; color: var(--muted); font-variant-numeric: tabular-nums; font-size: 12px; }

.modes { flex: none; display: flex; height: calc(var(--control) - 4px); margin-right: 4px; padding: 2px; border-radius: 7px; background: var(--touched); }
.mode { padding: 0 9px; border-radius: 5px; color: var(--muted); font-size: 12px; }
.mode.on { background: var(--sheet); color: var(--ink); font-weight: 600; box-shadow: 0 1px 2px rgb(0 0 0 / .14); }
.only-suggests { display: flex; flex: none; align-items: center; height: calc(var(--control) - 4px); margin-right: 4px; padding: 0 8px;
  border-radius: 7px; background: var(--touched); color: var(--muted); font-size: 12px; }
.action.turn-mode { display: none; height: calc(var(--control) - 4px); padding: 0 8px; font-size: 12px; }
:is(.turn-mode, .only-suggests) > svg { display: none; }
.pane > .heading { container: heading / inline-size; }
@container heading (max-width: 420px) {
  .modes { display: none; }
  .action.turn-mode { display: inline-flex; }
  .touch .new-comment { display: none; }
}
@container heading (max-width: 330px) {
  :is(.turn-mode, .only-suggests) > .words { display: none; }
  :is(.turn-mode, .only-suggests) > svg { display: block; }
  :is(.turn-mode.on, .only-suggests) { color: var(--brass-text); }
}
/* Where there is even less room, what the palette offers too gives way. */
@container heading (max-width: 250px) { .new-comment, .touch .earlier { display: none; } }
@container heading (max-width: 210px) { .earlier { display: none; } }
@container heading (max-width: 180px) { .to-pdf { display: none; } }
.action.counted { width: auto; min-width: var(--control); padding: 0 6px; gap: 4px; color: var(--brass-text); }
.action .number { font-size: 12px; font-weight: 600; font-variant-numeric: tabular-nums; }
.comments { flex: none; background: var(--chrome); border-left: 1px solid var(--line); }
.comments .side-part { padding: 8px 8px 16px; overscroll-behavior: contain; }
/* The buttons below a field stay in view as it grows. */
.comments .side-part:has(.writing) { scroll-padding-bottom: calc(var(--control) + 28px); }
.cards, .card, .remark, .writing { display: grid; grid-template-columns: minmax(0, 1fr); gap: 8px; }
.card { padding: 8px 10px 10px; border: 1px solid var(--line); border-radius: 8px; background: var(--sheet); cursor: default; }
.card.here { border-color: var(--tint-line); box-shadow: 0 0 0 1px var(--tint-line); }
.about { display: flex; align-items: start; gap: 6px; }
.touch .about .action { margin: -4px 0; }
.excerpt { margin: 4px 0; font: 12px/18px var(--code); overflow-wrap: anywhere; white-space: pre-wrap;
  overflow: hidden; display: -webkit-box; -webkit-box-orient: vertical; -webkit-line-clamp: 8; }
.excerpt :is(ins, del) { border-radius: 2px; text-decoration: none; background: var(--added); }
.excerpt del { background: var(--gone-line); color: var(--muted); text-decoration: line-through; }
.excerpt del + ins { margin-left: 3px; }
.card:has(> .about > .excerpt) { gap: 1px; }
.wholesale { display: flex; align-items: center; gap: 4px; padding-left: 10px; }
.wholesale .action:not(.only) { padding: 0 6px; }
.quote { margin: 5px 0; padding-left: 8px; border-left: 3px solid var(--tint-line); font: 12px/17px var(--code); color: var(--muted); overflow-wrap: anywhere;
  overflow: hidden; display: -webkit-box; -webkit-box-orient: vertical; -webkit-line-clamp: 2; }
.card.gone .quote { border-color: var(--line); text-decoration: line-through; }
.card .action { height: calc(var(--control) - 4px); }
.card .action.only { width: calc(var(--control) - 4px); }
.remark { gap: 1px; }
.said-by { display: flex; align-items: center; gap: 6px; min-height: 24px; }
.said-by .author { font-weight: 600; flex: 0 1 auto; }
.said-by .muted { flex: 1 9 auto; font-size: 12px; }
.said-by .action { margin: -6px 0 -6px -4px; opacity: 0; }
.card.here .said-by .action, .said-by .action:focus-visible { opacity: 1; }
/* A finger cannot see what it is about to press before it does. */
.touch .card:not(.here) .said-by .action { pointer-events: none; }
.said, .returned { white-space: pre-wrap; overflow-wrap: anywhere; -webkit-user-select: text; user-select: text; }
.writing .field { display: block; height: auto; min-height: calc(var(--control) + 2px); max-height: 40vh; padding: 5px 8px; resize: none; field-sizing: content;
  scroll-margin-bottom: calc(var(--control) + 20px); }
.touch .writing .field { padding: 9px 10px; }
@supports not (field-sizing: content) { .writing .field { min-height: 64px; } }
.writing .choices { display: flex; justify-content: flex-end; gap: 6px; }
.writing .action { height: calc(var(--control) - 2px); }
.writing:not(:focus-within) .field:placeholder-shown + .choices { display: none; }
.returned { max-height: 40vh; overflow: auto; padding: 8px 10px; border: 1px solid var(--line); border-radius: 6px; background: var(--chrome); }
.elsewhere { margin-top: 18px; }
.elsewhere h3 { padding: 0 8px 4px; font-weight: 600; }
.elsewhere button { display: flex; align-items: center; gap: 8px; width: 100%; height: var(--control); padding: 0 8px; border-radius: 6px; }

.status { --inner: max(22px, var(--control) - 8px); display: flex; align-items: center; height: max(28px, var(--control) - 4px); padding: 0 6px; flex: none;
  background: var(--chrome); border-top: 1px solid var(--line); font-size: 12px; color: var(--muted); font-variant-numeric: tabular-nums;
  container: status / inline-size; }
.status > * { flex: none; }
.status .action { height: var(--inner); padding: 0 8px; }
.status > .grow { flex: 1 1 auto; display: flex; }
.status .said-here { flex: 0 1 auto; min-width: 0; }
.status .action.only { width: var(--inner); padding: 0; }
.touch .status .action.only { width: 42px; height: calc(var(--control) - 4px); }
.status .place { padding: 0 8px; white-space: nowrap; }
/* What has no room in here goes to a second line, which nobody sees. The number of the line always has some. */
.status .minor { flex: 0 999 auto; height: var(--inner); line-height: var(--inner); padding-right: 0; white-space: normal; text-align: right;
  overflow: hidden; }
.status .minor::before { content: ''; display: inline-block; }
.status .minor > span { display: inline-block; white-space: pre; }
.status .minor > * { vertical-align: top; }
.status .minor:has(.line) { min-width: 68px; }
@container status (max-width: 440px) {
  .status .minor:has(.line) { min-width: 0; }
  .status:has(.said-here:not(.listed)) .is-good + .words { display: none; }
}
.dot { width: 8px; height: 8px; border-radius: 50%; background: currentColor; flex: none; }
.is-error { color: var(--error); }
.is-warning { color: var(--warning); }
.is-good { color: var(--success); }

.count-card { position: absolute; right: 20px; bottom: 10px; z-index: 6; max-width: calc(100% - 40px); padding: 4px 14px 12px;
  background: var(--sheet); border: 1px solid var(--line); border-radius: 10px; box-shadow: 0 12px 34px rgb(0 0 0 / .18); }
.count-card .heading { padding: 0; margin-right: -8px; }
.count-card table { width: 100%; border-collapse: collapse; font-variant-numeric: tabular-nums; }
.count-card th { padding: 0; font-weight: 400; text-align: left; line-height: 24px; white-space: nowrap; }
.count-card thead th { padding-left: 24px; text-align: right; color: var(--muted); font-size: 12px; }
.count-card td { padding: 0 0 0 24px; text-align: right; }
.count-card .total > * { border-top: 1px solid var(--line); font-weight: 600; }
.count-card p { width: min-content; min-width: 100%; margin-top: 6px; font-size: 12px; }

.log { flex: none; height: 38%; min-height: 120px; display: flex; flex-direction: column; background: var(--sheet); border-top: 1px solid var(--line); }
.log .heading { border-bottom: 1px solid var(--line); background: var(--chrome); }
.log-list { flex: 1; overflow: auto; padding: 4px; }
.more-rows { padding: 6px 10px 10px; }
.problem { display: grid; grid-template-columns: 14px minmax(0, 1fr) auto; gap: 2px 8px; width: 100%; padding: 7px 10px; border-radius: 6px; align-items: baseline; }
.touch .problem { padding: 11px 10px; }
.problem:focus-visible { background: var(--touched); }
.problem .dot { transform: translateY(-1px); }
.problem .where { color: var(--muted); font-size: 12px; font-variant-numeric: tabular-nums; }
.problem .excerpt { grid-column: 2 / -1; font: 12px/18px var(--code); color: var(--muted); }
.raw { container-type: size; flex: 1; margin: 0; overflow: auto; padding: 10px 14px; font: 12px/18px var(--code); white-space: pre-wrap; overflow-wrap: anywhere; -webkit-user-select: text; user-select: text; }
.raw mark { border-radius: 2px; background: var(--match); color: inherit; }
.raw .chosen { background: var(--selection); box-shadow: 0 0 0 1px var(--brass); scroll-margin-block: 40cqh; }

.since { color: var(--muted); padding-left: 10px; flex-shrink: 9; }
/* Most files are here before it is worth a word that they are on their way. */
.opening { flex-shrink: 0; animation: appear 0s .4s backwards; }
.leaving .editor { opacity: .4; transition: opacity .2s .2s; }
.changes { flex: 1; min-height: 0; overflow: hidden auto; padding-bottom: 48px; font: 14px/22px var(--code);
  font-variant-ligatures: none; tab-size: 4; -webkit-user-select: text; user-select: text; }
.changes:focus-visible { outline-offset: -2px; }
.change { position: relative; min-height: 22px; padding: 0 16px 0 var(--gutter); white-space: pre-wrap; overflow-wrap: anywhere; }
.change::before { content: attr(data-line); position: absolute; left: 0; width: calc(var(--gutter) - 3ch); text-align: right;
  color: var(--comment); font-variant-numeric: tabular-nums; }
.change:first-child { margin-top: 8px; }
.change.gone { background: var(--gone-line); }
.change.added { background: var(--added-line); }
.change.gone::after, .change.added::after { position: absolute; top: 0; left: calc(var(--gutter) - 2ch); color: var(--error); content: '−'; }
.change.added::after { color: var(--success); content: '+'; }
.change del, .change ins { text-decoration: none; }
.change:not(.gone) > del { background: var(--gone); border-radius: 2px; text-decoration: line-through; text-decoration-color: var(--error); }
.change:not(.added) > ins { background: var(--added); border-radius: 2px; }
.change ins, .skipped { -webkit-user-select: none; user-select: none; }
.skipped { margin: 8px 0; padding: 0 16px 0 var(--gutter); font: 12px/24px var(--ui); color: var(--muted); background: var(--chrome); }
.skipped:first-child { margin-top: 0; }
.more-changes { padding: 16px 16px 0 var(--gutter); font: 13px/1.45 var(--ui); }

.versions { flex: none; width: 288px; background: var(--chrome); border-left: 1px solid var(--line); }
.day, .version { width: 100%; padding: 0 10px; display: flex; gap: 12px; }
.day { align-items: end; padding-bottom: 5px; font-weight: 600; }
.version { align-items: center; border-radius: 6px; }
.version.here { background: var(--touched); }
.version.here::before { content: ''; position: absolute; left: 0; top: 7px; bottom: 7px; width: 3px; border-radius: 2px; background: var(--brass); }
.version .clock { flex: none; min-width: 58px; font-variant-numeric: tabular-nums; }
.author::before { content: ''; display: inline-block; width: 8px; height: 8px; margin-right: 5px; border-radius: 50%; background: var(--person); }

.viewer { flex: 1; min-height: 0; overflow-x: auto; overflow-y: scroll; overscroll-behavior: contain; touch-action: pan-x pan-y;
  background: var(--desk); position: relative; }
.viewer:focus-visible { outline-offset: -2px; }
.viewer.pressed { outline: none; }
.viewer:has(> .empty) { display: flex; }
.pages { position: relative; margin: 0 auto; min-height: 100%; }
.pages.over-text { cursor: text; }
.page { position: absolute; background: #fff; box-shadow: 0 1px 2px rgb(20 28 40 / .18), 0 6px 20px rgb(20 28 40 / .10); }
.page canvas { position: absolute; inset: 0; width: 100%; height: 100%; display: block; }
.page-marks { position: absolute; inset: 0; width: 100%; height: 100%; pointer-events: none; mix-blend-mode: multiply; }
.page-marks .selected, .page-marks .chosen { fill: var(--page-selection); }
.page-marks .found { fill: var(--page-match); }
.page-marks .chosen { stroke: var(--page-brass); stroke-width: 1px; vector-effect: non-scaling-stroke; }
.link { position: absolute; border-radius: 2px; }
.page-notice { position: sticky; top: 10px; width: fit-content; max-width: calc(100% - 20px); margin: 10px auto 0; padding: 8px 14px; border-radius: 8px;
  background: var(--ink); color: var(--sheet); pointer-events: none; }
.page-number { min-width: 58px; text-align: center; color: var(--muted); font-variant-numeric: tabular-nums; }
.zooming { display: flex; align-items: center; gap: inherit; }
.zoom { min-width: 46px; text-align: center; color: var(--muted); font-variant-numeric: tabular-nums; }
/* A narrow PDF does without some of its tools. Two fingers can zoom, too. */
.pdf > .heading { container: tools / inline-size; }
@container tools (max-width: 340px) { .zooming { display: none; } }
@container tools (max-width: 240px) { .page-number { display: none; } }
@container tools (max-width: 460px) { .touch .zooming { display: none; } }
@container tools (max-width: 310px) { .touch .page-number { display: none; } }

.behind { position: absolute; inset: 0; }
.menu-place { position: absolute; inset: 0; z-index: 15; }
.veil { position: absolute; inset: 0; z-index: 20; background: rgb(12 16 22 / .32); display: grid; grid-template: 14% minmax(0, 1fr) / minmax(0, 1fr);
  padding: 0 16px 16px; }
.dialog, .palette { position: relative; grid-row: 2; place-self: start center; max-width: 100%; background: var(--sheet); border-radius: 12px;
  border: 1px solid var(--line); box-shadow: 0 24px 70px rgb(0 0 0 / .28); }
.dialog { width: 420px; max-height: 100%; overflow: auto; padding: 20px; display: grid; gap: 14px; }
.dialog:has(form) { width: 480px; }
.dialog h2 { font: 20px/1.3 var(--book); }
.dialog .choices { display: flex; justify-content: flex-end; gap: 8px; }
.asides { position: absolute; z-index: 12; top: calc(48px + max(36px, var(--control) + 4px) + 12px); right: 16px; width: min(380px, 100% - 32px);
  max-height: calc(100% - 140px); display: flex; flex-direction: column; gap: 10px; }
section.aside { padding: 16px; overflow: auto; display: grid; gap: 10px; border-radius: 12px; background: var(--sheet); border: 1px solid var(--line);
  box-shadow: 0 12px 34px rgb(0 0 0 / .18); }
.aside h2 { font: 17px/1.3 var(--book); }
.aside .choices { display: flex; justify-content: flex-end; gap: 8px; }
.palette { width: 560px; max-height: min(100%, max(46vh + 48px, 360px)); overflow: hidden; display: flex; flex-direction: column; }
.palette input { flex: none; width: 100%; height: 48px; padding: 0 18px; border: 0; border-bottom: 1px solid var(--line); background: none; font-size: 15px; }
.palette input:focus-visible { outline: none; }
.palette .choices { overflow: auto; overscroll-behavior: contain; padding: 6px; }
.palette .none { padding: 14px 18px; }
.palette .group { padding: 12px 12px 4px; font-size: 12px; font-weight: 600; color: var(--muted); }
.invite { display: flex; align-items: end; gap: 8px; }
.dialog code, .command { font: 12.5px var(--code); }
.invite select, .member select { width: auto; flex: none; }
.members { display: grid; gap: 2px; max-height: 40vh; overflow: auto; margin: 0 -6px; padding: 0 6px; }
.member { display: flex; align-items: center; gap: 8px; min-height: calc(var(--control) + 8px); }
.member .face { margin: 0; border: 0; }
.member.removed > :is(.face, .face + span) { opacity: .45; }
.no-button { width: var(--control); }
.links { display: grid; gap: 2px; }
.links h3 { font-weight: 600; }
.links .icon { color: var(--muted); margin: 0 5px; }
.links .deed { flex: none; width: 66px; }
.choice { position: relative; display: flex; align-items: center; gap: 10px; width: 100%; height: max(34px, var(--control)); padding: 0 12px; border-radius: 6px; }
.choice.chosen { background: var(--touched); }
.choice .key { color: var(--muted); }
.menu { --row: max(30px, var(--control)); position: absolute; left: min(var(--x), 100% - 210px); top: min(var(--y), 100% - var(--rows) * var(--row) - 24px);
  width: 198px; padding: 5px; border-radius: 10px; background: var(--sheet); border: 1px solid var(--line); box-shadow: 0 12px 34px rgb(0 0 0 / .18); }
.menu .choice { height: var(--row); padding: 0 10px; }
.menu .choice:focus-visible, .menu .choice:has(:focus-visible) { background: var(--touched); }
.notice { position: absolute; z-index: 30; bottom: 42px; left: 50%; transform: translateX(-50%); width: max-content; max-width: calc(100% - 32px); display: flex; align-items: center; gap: 12px;
  padding: 9px 10px 9px 16px; border-radius: 10px; background: var(--ink); color: var(--sheet); box-shadow: 0 10px 30px rgb(0 0 0 / .25); }

.front { flex: 1; display: flex; flex-direction: column; overflow: auto; scrollbar-gutter: stable both-edges; padding: 0 20px; }
.front > * { flex: none; }
.front footer { margin-top: auto; padding: 0 0 10px; text-align: center; font-size: 12px; }
.front footer > * { display: inline-block; padding: 8px; color: var(--muted); }
.touch .front footer > * { padding: 12px; }
.front.target { outline: 2px solid var(--brass); outline-offset: -10px; border-radius: 16px; }
.title-page { width: 380px; max-width: 100%; margin: 15vh auto 40px; position: relative; }
.title-page .lean { position: absolute; inset: 0; background: var(--sheet); border: 1px solid var(--line); transform: rotate(-2.2deg); transform-origin: 0 100%; border-radius: 2px; }
.title-page form { position: relative; background: var(--sheet); border: 1px solid var(--line); border-radius: 2px; padding: 44px 40px 32px; display: grid; gap: 14px; }
.title-page h1 { font: italic 40px/1 var(--book); text-align: center; letter-spacing: -.015em; }
.title-page .subtitle { text-align: center; font: 16px/1.4 var(--book); color: var(--muted); margin-bottom: 14px; }
.title-page .field { height: max(36px, var(--control)); }
.title-page .action { height: max(36px, var(--control)); justify-content: center; }
.cramped .title-page { margin: 14px auto; }
.cramped .title-page form { padding: 18px 24px; }
.cramped .title-page h1 { font-size: 26px; }
.cramped .title-page .subtitle { display: none; }
.title-page .swap { display: grid; gap: 10px; text-align: center; color: var(--muted); }
.title-page .swap > .muted { font-size: 12px; }
.title-page .swap code, .links code { white-space: nowrap; }
.complaint { color: var(--error); }

.contents { width: 720px; max-width: 100%; margin: 9vh auto 60px; }
.contents h1 { flex: 1 0 auto; font: 34px/1.15 var(--book); letter-spacing: -.01em; }
.contents .above { display: flex; flex-wrap: wrap; align-items: end; gap: 12px; margin-bottom: 26px; }
.contents .above .action { height: max(34px, var(--control)); }
.contents .naming { display: grid; gap: 8px; margin-bottom: 26px; }
.contents .naming .line { display: flex; gap: 8px; }
.contents .naming .field { height: max(34px, var(--control)); font-size: 15px; }
.contents .naming .action { height: max(34px, var(--control)); }
.contents .naming .start { max-width: 45%; }
.contents .empty { margin-top: 12vh; }
.contents .entries .naming { margin: 0; padding: 14px 0; }
.contents > .field { height: max(34px, var(--control)); font-size: 15px; padding: 0 12px; margin-bottom: 14px; }
.entry { display: flex; align-items: center; gap: 2px; width: calc(100% + 24px); height: 62px; padding: 0 8px 0 12px; margin: 0 -12px; border-radius: 8px; }
.entry:focus-within { background: color-mix(in srgb, var(--sheet) 70%, transparent); }
.entry .open-it { flex: 1; min-width: 0; height: 100%; display: grid; grid-template-columns: minmax(0, max-content) minmax(24px, 1fr) max-content;
  align-content: center; align-items: baseline; column-gap: 10px; font: 19px/1.4 var(--book); }
.entry .leader { border-bottom: 2px dotted var(--line); transform: translateY(-4px); }
.entry .role { font: 13px/1 var(--ui); color: var(--muted); }
.entry .changed { grid-column: 1 / -1; height: 18px; font: 12.5px/18px var(--ui); color: var(--muted); }
.entry .tools { display: grid; grid-template-columns: repeat(3, var(--control)); gap: 2px; margin-left: 6px; }
.entry .tools > :only-child { grid-column: 2; }

.account section { display: grid; grid-template-columns: 220px minmax(0, 1fr); gap: 14px 48px; padding: 24px 0 30px; border-top: 1px solid var(--line); }
.account h1 { margin-bottom: 6px; }
.account h2 { font: 20px/1.3 var(--book); margin-bottom: 4px; }
.account .deeds, .account .deeds > form:not(.invite), .account .made, .account ul {
  display: grid; grid-template-columns: minmax(0, 1fr); gap: 14px; align-content: start; }
.account .deeds > .action, .account form > .action { justify-self: start; }

.tabs { display: none; }

@media (hover: hover) {
  .action:hover:not(:disabled), .brand:hover, .leaf:hover, .toc:hover, .problem:hover, .version:hover, .menu .choice:hover, .elsewhere button:hover { background: var(--touched); }
  .action.only:hover:not(:disabled) { color: var(--ink); }
  .action.main:hover:not(:disabled) { background: color-mix(in srgb, var(--brass) 88%, var(--ink)); }
  .splitter:hover::before { content: ''; }
  .leaf:hover .more, .remark:hover .action { opacity: 1; }
  .peer:hover .peer-name { opacity: 1 !important; }
  .offer:hover:not(.chosen) { background: var(--current-line); }
  .link:hover { background: color-mix(in srgb, var(--brass) 18%, transparent); }
  .notice .action:hover { background: color-mix(in srgb, var(--sheet) 18%, transparent); }
  .entry:hover { background: color-mix(in srgb, var(--sheet) 70%, transparent); }
}
" ++ s!"@media (max-width: {narrow}px) \{" ++ "
  .tabs { display: flex; flex: none; border-bottom: 1px solid var(--line); background: var(--chrome); padding: 4px 8px; gap: 4px; }
  .tabs .action { flex: 1; justify-content: center; height: max(32px, var(--control)); }
  .work > .splitter, .work > .pane { display: none; }
  .work > .pane.shown { display: flex; flex: 1 1 0 !important; width: auto !important; }
  .work { flex-direction: column; }
  .work > .versions.shown { order: -1; flex: 0 0 38% !important; border-left: 0; border-bottom: 1px solid var(--line); }
  .work > .comments.shown { flex: 0 0 50% !important; border-left: 0; border-top: 1px solid var(--line); }
  /* Above a keyboard there is only room for what someone is writing in. A field that has no height can still get the focus. */
  .cramped .work > .comments.shown:not(:focus-within) { flex-basis: 0 !important; overflow: hidden; border: 0; }
  .cramped .work > .comments.shown:focus-within { flex: 1 1 0 !important; border: 0; }
  .cramped .work:has(> .comments:focus-within) > .pane:not(.comments) { display: none; }
  .cramped .status .listed { position: static; width: auto; height: calc(var(--control) - 8px); clip-path: none; }
  .cramped .status:has(.listed) > .minor { display: none; }
  .bar .key, .wordmark, .slash, .people, .wide-only { display: none; }
  .bar { gap: 4px; }
  .bar .name { flex: 1 1 0; max-width: none; }
  .bar .name + .grow { display: none; }
  .action.compile { min-width: 96px; }
  .action.share { width: var(--control); padding: 0; justify-content: center; color: var(--muted); }
  .share > .words { display: none; }
}
@media (min-width: " ++ toString (narrow + 1) ++ "px) { .cramped .status:not(:has(> .is-warning, > .grow > .action:not(.listed))) { display: none; } }
/* A phone on its side has room beside the text, not below it. */
@media (min-width: 500px) and (max-width: " ++ toString narrow ++ "px) and (max-height: 500px) {
  .work:has(> .comments.shown) { flex-direction: row; }
  .work > .comments.shown { flex: 0 0 min(300px, 46%) !important; border-left: 1px solid var(--line); border-top: 0; }
}
/* The field for what to find gets a line of its own, along with the button that ends the search. */
@container finder (max-width: 560px) {
  .touch .finder .line:has(.count) { flex-wrap: wrap; }
  .touch .finder .count ~ *, .touch .finder .count { order: 2; }
  .touch .finder .line > .field { flex: 1 1 calc(100% - 2 * var(--control) - 8px); }
  .touch .finder .line > .count ~ :last-child { order: 1; }
}
@media (max-width: 560px) {
  .entry .open-it { grid-template-columns: minmax(0, 1fr); }
  .entry .leader, .entry .role { display: none; }
  .contents .naming .line:has(.start) { flex-wrap: wrap; }
  .contents .naming .start { flex: 1; min-width: 140px; max-width: none; justify-content: space-between; }
  form.invite { flex-wrap: wrap; }
  form.invite > input { flex: 1 1 100%; }
  form.invite > select { flex: 1; }
  /* A link gets a line of its own. There is room for one from the start, so that nothing below moves when it is made. */
  .links ul { min-height: calc(4 * (var(--control) + 8px)); }
  .links .member:has(.field) { flex-wrap: wrap; padding: 4px 0; }
  .links .member > .field { order: 1; }
  .links .member > .field + .action { margin-left: auto; }
  .account section { grid-template-columns: minmax(0, 1fr); }
}
@media (prefers-reduced-motion: reduce) {
  .leaf .turn { transition: none; }
  .progress::after { animation-duration: 4s; }
}
"

/-- The whole stylesheet. -/
def sheet : String := themes ++ rules

end Style

end Web
