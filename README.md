# Typeproof

Typeproof is an editor for writing LaTeX together in the browser, like Overleaf, but you run it yourself: on your own computer, or on a server for your group. Everyone types in the same files at the same time, and the PDF beside them follows what they write. Nearly all of it is written in [Lean 4](https://lean-lang.org): the server, the TeX engine, and the editor on the page.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/paper-dark.png">
  <img src=".github/paper-light.png" alt="A paper in Typeproof. In the source, someone called Grace has just added a sentence, and the PDF beside it already has it.">
</picture>

## Start it

On Linux with a processor from Intel or AMD:

```sh
curl -L https://github.com/adamwax/typeproof/releases/download/v0.1.0/typeproof-0.1.0-linux-x86_64.tar.gz | tar xz
typeproof-0.1.0-linux-x86_64/typeproof
```

On a Mac with a processor from Apple:

```sh
curl -L https://github.com/adamwax/typeproof/releases/download/v0.1.0/typeproof-0.1.0-mac-arm64.tar.gz | tar xz
typeproof-0.1.0-mac-arm64/typeproof
```

If you download the file with a browser instead, macOS refuses to start the programs, because they are not registered with Apple. This command allows them:

```sh
xattr -dr com.apple.quarantine typeproof-0.1.0-mac-arm64
```

For Linux on ARM, the file is `typeproof-0.1.0-linux-arm64.tar.gz`.

Typeproof prints the address to open, http://127.0.0.1:8080. Choose “Create an account” there. A name and a password are enough, and they stay on this computer. The first start takes about a minute, because it also downloads LaTeX, unless TeX Live is installed. Later ones take a second or two. Stop it with Ctrl+C at any time: accounts and projects are kept in `~/.local/share/typeproof`, or on a Mac in `~/Library/Application Support/Typeproof`. `--help` lists the options.

On Linux, it needs curl and xz for the downloads, and bubblewrap, which keeps a document from reaching anything else on the computer while it compiles. If something is missing, it says what to type, such as

```sh
sudo apt install bubblewrap curl xz-utils
```

It runs on Ubuntu 22.04, Debian 12, Fedora 45, Rocky Linux 8, macOS 15, and later versions of these. It does not run on Windows, or on a Mac with a processor from Intel.

### Build it yourself

```sh
git clone https://github.com/adamwax/typeproof
cd typeproof
lake exe start
```

This needs Git, [elan](https://github.com/leanprover/elan), which installs the right version of Lean, and on Linux also Python 3.10 or later. The first time takes about seven minutes on four cores, and 6 GB of disk. All that Typeproof keeps is then in this folder, with the accounts and projects in `typeproof-data`. Emscripten, which compiles the client for the browser, goes to `~/.cache/typeproof/emsdk`, or to the folder that `EMSDK` names.

## What it downloads

LaTeX and its fonts are those of [TeX Live](https://tug.org/texlive). If TeX Live is installed on this computer, Typeproof uses it and leaves it as it is. Otherwise the first start downloads what LaTeX needs of it from CTAN, 22 MB, into the folder `texlive` beside the accounts and projects. Another 65 MB of fonts follow while you can already write.

Either way, documents can use all of TeX Live. The packages that are missing here are downloaded while a document compiles, into the folder `texmf`.

A new project starts with a short article, or with one of 52 templates: for papers with IEEE, ACM, APS, Elsevier and many others, for articles in Chinese, Japanese and Korean, for theses, slides, posters, letters and résumés. Most of them are the examples that the authors of these classes have written. TeX Live has them in its documentation. If that is missing here, Typeproof downloads what it needs of it when someone first picks one, up to 5 MB, into the same folder.

What is misspelled is underlined, in about 70 languages. In English, American and British spellings both count as right, unless the document says which of them it uses. For English, there are also 8,000 words of our own that scientists use, such as `invariance`. The dictionary for a language is downloaded when someone first writes in it, into the folder `dictionaries`: mostly 1 to 5 MB from the [collection of LibreOffice](https://github.com/LibreOffice/dictionaries), where each has a licence of its own. You can also put dictionaries in Hunspell's format there yourself, such as `fi_FI.aff` and `fi_FI.dic`.

`--no-downloads` turns all downloads off.

## Use fonts of your own

A document that loads `fontspec`, or another package for OpenType fonts, is set by XeLaTeX. Any other one gets it with this line at the top of its main file:

```tex
% !TeX program = xelatex
```

“Set the compiler to XeLaTeX” writes it there, among the commands that Ctrl+K lists.

XeLaTeX finds the fonts of TeX Live and those that you put into the project, by the names of their files or by their own, such as `\setmainfont{TeX Gyre Pagella}`. In place of the best known fonts of Windows and the Mac, such as Arial, Times New Roman, SimSun and MS Mincho, and of those that people use for Arabic, Persian and Hebrew, such as XB Zar, B Nazanin and David, it takes free ones of the same style, and the list of problems says so. The Latin letters of most have the same widths. Those for Chinese and Korean are downloaded when a document first needs them, which are 57 MB. To get the fonts themselves, put their files into the project.

If a font does not have a letter, the PDF has a gap or an empty box in its place. The list of problems says which letters are missing and what has them, and a click leads to the first one. That goes for all engines.

## Draw with PSTricks

A document that loads `pstricks` or `psfrag` is set by LaTeX, whose pages go to a DVI file. In the PDF, they have all that is drawn in PostScript there. That is also how old papers come out if they have commands or figures that pdfLaTeX leaves out. Any other document gets LaTeX with this line at the top of its main file:

```tex
% !TeX program = latex
```

“Set the compiler to LaTeX” writes it there.

LaTeX takes figures in EPS, but no PDF, PNG or JPEG. If a document has those and draws nothing with PSTricks, pdfLaTeX sets it. A drawing can read the files of the project, but it cannot write any.

## Bring a project

A zip with your files, such as the one that you can download from Overleaf, becomes a project if you drop it on the list of projects. To bring a Git repository, make an empty project and push to it, as described below.

The file that is compiled has “main” beside its name. Typeproof looks for one that has `\documentclass` and `\begin{document}`, by itself or in what it reads. If you want another one, choose “Make this the main file” in the menu of that file.

Overleaf compiles with `latexmk`. Its settings are in a file `latexmkrc` or `.latexmkrc` in the main folder of a project, and Typeproof follows them, too:

- which engine sets the document, and which file the document starts in
- where to look for packages, databases and styles, as in `$ENV{'TEXINPUTS'} = './styles//:' . $ENV{'TEXINPUTS'};`
- the time zone, the options for makeindex, BibTeX and Biber, and what else makeindex sorts

Such a file is a program in Perl. Typeproof does not run it, but works out what its settings are in the end. If a line could change the PDF and is left out, the list of problems names it: mostly because it starts another program, such as Inkscape.

## Refer to another document

A paper and its supplement can refer to each other's sections, figures and equations:

```tex
\usepackage{xr}
\externaldocument{supplement}
```

Then `\ref` in the paper also finds the labels of `supplement.tex`. Typeproof compiles that document, too, whenever its text has changed, so nobody needs a `latexmkrc` for this. The packages `xr-hyper` and `zref-xr` work in the same way.

## Write with others

Everyone needs an account, which they make on the first page. In a project, “Share” adds someone by name, or makes a link that lets in whoever opens it, to edit, to comment, or only to read. A link works until you turn it off, and you find it there whenever you want to send it to someone else.

To say something about the text without changing it, select some of it and press Ctrl+Alt+M, or tap “Comment” on a phone or tablet. The comments are listed beside the source, where others answer them, or say that something is done. A comment stays with its words, even if someone moves them into another file.

To propose a change, choose “Suggest” above the source and write as usual. The PDF has it at once, but the source marks what you add, and what you delete stays there, struck out. Whoever can edit the project accepts or rejects each suggestion, there or in the list beside the source, and you can take back your own. People who can only comment always write like this.

The page “Account”, which the last button at the top opens, is where people change their password and sign out, also of every other browser at once. If someone forgets their password, run `typeproof reset-password NAME` on this computer. It makes up a new one for them, signs them out everywhere, and takes back their passwords for Git. Nobody can do that over the network.

Typeproof listens only to its own computer until you say otherwise. With the option `--address 0.0.0.0`, it prints an address such as http://192.168.1.5:8080, which others in the same network can open. At such an address, Chrome asks before it keeps a download: click “Keep” at the top right. [Run Typeproof for a group](docs/server.md) is about a server that people reach over the internet.

## Use Git

Every project is also a Git repository, for whoever prefers to write in an editor of their own. The button “Use Git” above the list of files shows the command, such as

```sh
git clone http://ada@127.0.0.1:8080/git/PROJECT/my-thesis
```

Git asks for the password that you sign in with. If you would rather not keep that one on the computer where you use Git, make another on the page “Account”. It works only for Git, and you can take it back at any time. After that:

- `git pull` brings what the others wrote. Each version that the history of a file lists is a commit by whoever wrote it.
- `git push` brings your commits into the project, and everyone sees them at once. The others can go on typing meanwhile: only if someone changed the same lines, you are asked to pull first.
- An empty project takes a repository that you have already, with all its commits.

A project has one branch. It takes no tags, symbolic links, submodules or files of Git LFS, no file above 64 MB, no push above 256 MB, and no more than 5,000 files and folders. `git push` says so if it finds any.

## What is written in Lean

Nearly everything, in about 160,000 lines:

- `Collab` merges edits made at the same time.
- `Tex`, `Font` and `Pdf` are the TeX engine, its font tools, and a writer and a reader for PDF. The engine is a port of Knuth's `tex.web` and passes his trip test, which he wrote to tell whether a program may be called TeX. It has the extensions of e-TeX, pdfTeX and XeTeX that LaTeX needs.
- `Mf` is a port of Knuth's Metafont, which draws the fonts that have no outlines. It passes his trap test.
- `Ps` runs PostScript, to turn figures in EPS into PDF. With it, `Dvips` draws what documents for LaTeX have in PostScript.
- `Bib` is a port of BibTeX, which makes the lists of references, and `Biber` writes the same ones as Biber, for the package `biblatex`.
- `Index` writes the same files as makeindex, which sorts indexes, glossaries and lists of symbols.
- `Spell` tells which words are right and suggests others, with the dictionaries that Hunspell reads.
- `Pygments` writes the same files as latexminted and pygmentize, which colour code for the package `minted`. It knows nearly 600 languages.
- `Svg` turns drawings in SVG into PDF, as Inkscape does for the package `svg`, and their texts into LaTeX. It also lays out labels in HTML, which draw.io and Mermaid write, and works out filters such as shadows.
- `Latex` reads sources without running them: for the labels, publications and commands to offer while someone types, and for the words that readers find in them. It does the same with a `latexmkrc`.
- `Net` and `Store` are the server: HTTP and WebSocket, accounts, open documents, files on disk, and compiling in a sandbox.
- `Git` makes commits of what people write, takes what they push, and speaks with `git`. The server runs no other Git for that.
- `Packages` finds out which package has a file that is missing, and installs it. It also has the templates, and fetches dictionaries.
- `Web` is the client: the editor, the list of files, and the PDF viewer.

What isn't:

- `shim`: 1,500 lines of JavaScript that hand the browser's events to Lean and carry out what it answers. WebAssembly cannot reach the page by itself.
- `Wasm/runtime`: 400 lines of C++ in place of the parts of Lean's runtime that need an operating system. The rest of that runtime is Lean's own, and also C++.
- `Tests/Server`: JavaScript that checks the server through a client written separately.
- TeX Live's packages and fonts. Typeproof starts none of its programs.

You can check the trip test yourself: `lake exe fetch-references` downloads it from CTAN, and `lake exe test-trip` compares what our TeX makes of it with Knuth's own results. `lake exe test-trap` does the same with his test for Metafont, and `lake exe test-etrip` with e-TeX's test, which comes from TeX Live's sources. [CONTRIBUTING.md](CONTRIBUTING.md) has more about the tests, and about how everything fits together.

## What is proven

Lean checks proofs, too. The worst that an editor can do is lose somebody's words, so Typeproof has theorems about that. They are about the functions that run, and every build checks them.

- **Everyone ends with the same text.** Any number of people edit a file, lose their connections and come back, and what they have sent arrives late, twice or never, or while the server's disk is full. Every edit that arrives still fits, and whoever has received everything and has nothing left to send has the text of the server: [`converges`](Collab/Network/Converges.lean). Once nobody types any more and the disk has room, that is where it ends: [`settles`](Collab/Network/Ends.lean).
- **What was saved comes back.** If the server is killed while it writes an edit to the disk, the next start brings back every edit before that one: [`replay_killed`](Store/DocumentFile.lean).
- **A push is never left half done.** If the server is killed after it has begun to write one into the project, the next start adds exactly what is missing: [`completes`](Store/Batch.lean).
- **Old versions stay.** Each one can be brought back, and that only adds another to the history: [`restore_spec` and `versions_restore`](Collab/Document/History.lean).
- **A push through Git keeps what others have written meanwhile:** [`apply_merge`](Git/Merge.lean).
- **A comment stays at its words** while others write around them: [`slice_follow`](Collab/Span.lean).
- **A suggestion changes nothing for good.** Whatever people suggest who can only comment, the text is exactly what it was once somebody rejects all of it: [`suggestions_change_nothing_for_good`](Collab/Document/Suggestions.lean).
- **A folder never ends up inside itself,** whoever moves which one where: [`not_inside_itself`](Collab/FileTree.lean).
- **What is packed comes out as it went in,** byte for byte: the streams of a PDF ([`inflateFrom_compress`](Pdf/Flate/ReadBack.lean)), the files of a zip ([`items_finish`](Store/Zip/ReadBack.lean)) and what Git gets ([`read_wholeEntry` and `read_deltaEntry`](Git/ReadBack.lean)).
- **A link that was turned off lets nobody in,** and a new password signs you out of every other browser: [`off_of_uninvite`, `join_eq_none` and `userOf?_of_changePassword`](Store/Accounts.lean).

The TeX engine is not proven, but compared. We took 300 papers from arXiv at random and compiled them with it and with the pdfLaTeX of TeX Live 2026. The same 297 make a PDF with both, with the same text on the same pages. The other three make none with either. At 150 dpi, nothing stands more than a pixel away from where TeX Live has it, apart from a few pixels in the figures of 7 papers. Those are in EPS, and Typeproof converts them itself.

It is about as fast as pdfLaTeX. We ran the last pass of 879 documents with both on the same computer, 376 of them papers and the others manuals and examples of packages. Altogether it took 806 s of processor time, and pdfLaTeX 1,015 s. With the [HoTT book](https://homotopytypetheory.org/book/), which has 492 pages, it takes about as long as pdfLaTeX. It needs about twice the memory, 108 MB for a typical document instead of 55, and 325 MB at most. As XeLaTeX, it took 45 s of processor time for the last pass of 33 manuals and examples of packages, and the XeLaTeX of TeX Live 60 s. It needs about as much memory as that for a typical document, but up to 471 MB instead of 261. The list of references of a typical document takes 0.02 s with BibTeX instead of 0.06 s, and 0.03 s with Biber instead of 0.85 s.

## What doesn't work yet

- A deleted file can't be brought back on the page. Git still has it, in the commits before.
- Forms to fill in, in documents for LaTeX. They work with pdfLaTeX.
- Documents for LuaLaTeX that run programs in Lua. XeLaTeX sets all others in its place, with a warning.
- Documents for pLaTeX and upLaTeX, such as those with the class `jsarticle`. XeLaTeX sets Japanese with the class `bxjsarticle`.
- The source shows Arabic, Persian and Hebrew from left to right, letter by letter. The PDF has them as they should be.
- What xindy does for the package `glossaries`, if it is set to use that. By default it uses makeindex.
- Most packages for which TeX Live needs the option `-shell-escape`, because they start other programs, such as `gnuplottex`. Some do work: `svg`, `\tikzexternalize`, old versions of `minted`, `texments`, and `verbments`.
- In drawings in SVG, text along a path stays in the font of the drawing while LaTeX sets the others. The log says so.
- If the TeX Live on this computer lacks the hyphenation patterns of a language, its words are not hyphenated, with a warning. Without a TeX Live, Typeproof downloads those of every language.
- The spelling of Finnish, Malay and Armenian is not checked, because there is no dictionary for them, and neither are languages without blanks between words, such as Chinese, Japanese and Thai.
- The server speaks HTTP only. To let people in over the internet, put a proxy with HTTPS [in front of it](docs/server.md#let-people-in-over-https).
- It does not run on Windows.
- It works in Chrome and Firefox. Safari itself has not been tried, only WebKit, which it is built on.

## Licence

Typeproof is under the Apache License 2.0, which is in `LICENSE`. Some parts are ported from other programs or made from data of others. `NOTICE` names them, and the files with their terms.
