import Collab.FileTree
import Latex.Argument
import Latex.MagicComments
import Web.TexLog

/-! Which of the programs that run LaTeX a document is for. -/

namespace Latex

open Argument
open Web.Highlight (isLetter)
open Web.Text (byteAt scan between)

/-- The programs that run LaTeX. -/
inductive Engine where
  | pdflatex
  /-- It writes DVI files, which become PDFs by way of PostScript. So documents can draw in that. -/
  | latex
  /-- It takes OpenType fonts. -/
  | xelatex
  /-- It takes them as well, and runs programs in Lua. -/
  | lualatex
deriving BEq, DecidableEq, Repr, Inhabited

namespace Engine

/-- What its program is called. -/
def name : Engine → String
  | .pdflatex => "pdflatex"
  | .latex => "latex"
  | .xelatex => "xelatex"
  | .lualatex => "lualatex"

/-- How people write it. -/
def title : Engine → String
  | .pdflatex => "pdfLaTeX"
  | .latex => "LaTeX"
  | .xelatex => "XeLaTeX"
  | .lualatex => "LuaLaTeX"

/-- Whether a text names the engine, such as `xelatex -shell-escape`, `txs:///xelatex` or `This class needs XeTeX`. -/
private def isNamedIn (engine : Engine) (text : String) : Bool :=
  let text := text.toLower
  let has (names : List String) : Bool := names.any (text.contains ·)
  match engine with
  | .pdflatex => has ["pdflatex", "pdftex"]
  | .latex => (text.split fun (c : Char) => !c.isAlpha).toList.any fun word => ["latex", "dvips"].contains word.copy
  | .xelatex => has ["xelatex", "xetex"]
  | .lualatex => has ["lualatex", "luatex", "luahb", "lua(hb)"]

/-- The engine that a text names. -/
def named? (text : String) : Option Engine :=
  [.xelatex, .lualatex, .pdflatex, .latex].find? (·.isNamedIn text)

/-- The engine that a comment at the top of a main file asks for. -/
def asked? (text : String) : Option Engine :=
  (magicComment? text ["program", "ts-program", "txs-program:compile", "recipe"]).bind named?

/-- Classes and packages that are for OpenType fonts. Others say so in the log when they are read. The last ones do without them, but
their manual recommends XeLaTeX. -/
private def forOpenType : List String := [
  "fontspec", "unicode-math", "mathspec", "mathfont", "polyglossia", "xltxtra", "xeCJK", "bidi", "xepersian",
  "ctex", "ctexart", "ctexrep", "ctexbook", "ctexbeamer"]

/-- Packages that are written in Lua. -/
private def forLua : List String := ["luacode", "luatextra", "luaotfload", "luatexja", "luatexja-fontspec", "luamplib", "luacolor", "lua-ul", "emoji"]

/-- Whether a document that loads some files draws in PostScript, with PSTricks or psfrag. Some packages make PDFs of such drawings for
pdfLaTeX. Of these, `auto-pst-pdf` and `pstool` do without that here, and the others would leave out the text or the drawings. -/
private def drawsInPostScript (loaded : Array String) : Bool :=
  let isLoaded (package : String) : Bool := loaded.contains s!"{package}.sty"
  let draws (file : String) : Bool := file.startsWith "pst-" || ["pstricks.sty", "pstricks-add.sty", "pstcol.sty", "psfrag.sty"].contains file
  ["auto-pst-pdf", "pstool"].any isLoaded || loaded.any draws && !["pst-pdf", "pdftricks", "pdftricks2"].any isLoaded

/-- Whether a command such as `\ifxetex` finds out which engine is at work. -/
private def asksForEngine (command : String) : Bool :=
  ["xetex", "luatex", "pdftex", "tutex"].any (command.toLower.contains ·)

/-- The files that a file reads before the text of the document starts: `article.cls` for a class, `fontspec.sty` for a package, and
others as it calls them. A file that asks which engine is at work can have something for each. So it says nothing from there on, unless
`forAny` engine counts. -/
private partial def readBy (text : String) (forAny : Bool := false) (index : Nat := 0) (files : Array String := #[]) : Array String :=
  let start := scan text (fun byte => byte == 0x5C || byte == 0x25) index
  if text.utf8ByteSize ≤ start then files
  else if byteAt text start == 0x25 then readBy text forAny (scan text (· == 0x0A) start) files
  else
    let stop := scan text (!isLetter ·) (start + 1)
    let name := between text (start + 1) stop
    let add (extension : String) : Array String :=
      let names := (braces? text (skipBrackets text stop)).elim "" (·.of text)
      (names.splitOn ",").foldl (init := files) fun files name => files.push (name.trimAscii.copy ++ extension)
    if !forAny && (asksForEngine name || name == "endinput") || name == "begin" && (braces? text stop).any (·.of text == "document") then files
    else readBy text forAny (max stop (start + 2)) <| match name with
      | "documentclass" | "LoadClass" | "LoadClassWithOptions" => add ".cls"
      | "usepackage" | "RequirePackage" | "RequirePackageWithOptions" => add ".sty"
      | "input" | "include" => add ""
      | _ => files

/-- The classes and packages that a document loads, as far as its own files say. `read` has the text of each file of the project, by its
path. Like TeX, this looks for a file next to the main one first and then at the top. -/
partial def loadedBy (read : String → Option String) (root : String) : Array String :=
  (go root (#[], {})).1
where
  go (path : String) : Array String × Std.HashSet String → Array String × Std.HashSet String
    | (loaded, seen) =>
      if seen.contains path then (loaded, seen)
      else (readBy ((read path).getD "")).foldl (init := (loaded, seen.insert path)) fun (loaded, seen) name =>
        let loaded := if [".cls", ".sty"].any (name.endsWith ·) then loaded.push name else loaded
        (find? name).elim (loaded, seen) (go · (loaded, seen))
  find? (name : String) : Option String :=
    ["/".intercalate (root.splitOn "/").dropLast, ""].findSome? fun folder => [s!"{name}.tex", name].findSome? fun name =>
      (Collab.pathFrom? folder name).filter fun path => (read path).isSome

/-- Which engine a document gets, and why. -/
structure Choice where
  engine : Engine
  /-- Whether the document or its project names the engine. Otherwise the log can still say that it takes another one. -/
  isAsked : Bool
  loaded : Array String
deriving BEq, Repr, Inhabited

/-- Chooses the engine for the document with the main file `root`. What a comment at its top says counts first, then what its project is
`configured` for, and then what it loads. `read` is as for `loadedBy`. Many projects have settings for pdfLaTeX that came with a
template, and then load what it cannot read. So the log can still say that. -/
def choose (read : String → Option String) (root : String) (configured : Option Engine := none) : Choice :=
  let loaded := loadedBy read root
  let loadsOne (names : List String) : Bool := loaded.any fun file => names.any fun name => file == s!"{name}.sty" || file == s!"{name}.cls"
  match (read root).bind asked?, configured with
  | some engine, _ => { engine, isAsked := true, loaded }
  | none, some engine => { engine, isAsked := engine != .pdflatex, loaded }
  | none, none =>
    let engine := if loadsOne forLua then .lualatex else if loadsOne forOpenType then .xelatex else if drawsInPostScript loaded then .latex
      else .pdflatex
    { engine, isAsked := false, loaded }

/-- What `iftex` writes for `\RequireXeTeX` before it gives up. It is not an error by itself. -/
private def requirement? (log : String) : Option String := do
  let before :: _ :: _ := log.splitOn " is required to compile this document." | none
  (before.splitOn "\n").getLast?

/-- Whether some source ends in a command of a package for OpenType fonts. -/
private def endsInFontCommand (source : String) : Bool :=
  ["setmainfont", "setsansfont", "setmonofont", "setmathfont", "newfontfamily", "fontspec", "defaultfontfeatures", "xeCJKsetup",
    "setCJKmainfont", "setCJKsansfont", "setCJKmonofont", "setCJKfamilyfont", "newCJKfontfamily"].any
    fun name => source.trimAsciiEnd.copy.endsWith s!"\\{name}"

/-- Whether a class or a package uses commands for OpenType fonts that aren't there. Many load what defines them only if the engine can take
such fonts, but use them with every engine. If the author has written such a command into the document, another engine may not know it
either. -/
private def lacksFontCommands (log : String) : Bool :=
  let unknown := "Undefined control sequence."
  let errors := (s!"\n{log}".splitOn s!"\n! {unknown}\n").drop 1
  -- TeX shows each macro that it's in, up to the command that it doesn't know, and then the line of the file.
  let isInMacro := errors.any fun shown => ((shown.splitOn "\n").takeWhile (!·.startsWith "l.")).any endsInFontCommand
  !errors.isEmpty && (isInMacro || (Web.TexLog.problems log).any fun { file, message, excerpt, .. } =>
    message == unknown && endsInFontCommand excerpt && file.any (!·.endsWith ".tex"))

/-- Whether a line of a log says that there is no picture with a name, although the `files` of the project have it with one of some extensions. -/
private def misses (line : String) (files : Array String) (extensions : List String) : Bool :=
  ((line.dropPrefix? "! LaTeX Error: File `").bind (·.dropSuffix? "' not found.")).any fun name =>
    files.any fun file => extensions.any fun extension => s!"/{file}".endsWith s!"/{name}{extension}"

/-- Whether pdfLaTeX has left out something in PostScript, and shows no picture that LaTeX could not. Then `epstopdf` has made all of them.
PSTricks also has errors in place of drawings, and these count in any case. -/
private def lacksPostScript (log : String) (files : Array String) : Bool :=
  let isLeftOut (line : String) : Bool :=
    [".ps.", ".epsi.", ".epsf."].any (line == s!"! LaTeX Error: Unknown graphics extension: {·}") || misses line files [".ps"] ||
      (line.dropPrefix? "<special> ").any fun special => ["psfile=", "ps:", "\""].any (special.trimAsciiStart.copy.toLower.startsWith ·)
  log.contains "_Not_Configured_For_This_Format" ||
    (log.splitOn "\n").any isLeftOut && (log.splitOn ", id=").dropLast.all (·.endsWith "-eps-converted-to.pdf")

/-- Whether LaTeX has left out a picture that pdfLaTeX can read. -/
private def lacksPictures (log : String) (files : Array String) : Bool :=
  let extensions := [".pdf", ".png", ".jpg", ".jpeg"]
  (log.splitOn "\n").any fun line => misses line files extensions || line.startsWith "! LaTeX Error: Cannot determine size of graphic in " &&
    extensions.any fun extension => line.toLower.contains s!"{extension} (no boundingbox)"

/-- The first of `others` that a log asks for with an error, or because something is missing in the PDF. In the log, no line is broken in
two. Commands such as `\XeTeX` ask for nothing, nor does what `hyperref` says about an option for DVI files. `files` are the paths of those
in the project. -/
def wantedIn? (log : String) (others : List Engine) (files : Array String := #[]) : Option Engine :=
  if others.contains .xelatex && lacksFontCommands log then some .xelatex else
  let errors : List String := ((s!"\n{log}".splitOn "\n! ").drop 1).filterMap fun error => do
    let lines := error.splitOn "\n"
    -- A package puts its name in front of each line that goes on with its message.
    let message := "\n".intercalate (lines.take 1 ++ (lines.drop 1).takeWhile (·.startsWith "("))
    guard (!message.contains " DVI mode driver option ")
    let pieces := message.splitOn "\\"
    return String.join (pieces.take 1 ++ (pieces.drop 1).map fun piece => (piece.dropWhile Char.isAlpha).copy)
  others.find? fun
    | .pdflatex => lacksPictures log files
    | .latex => lacksPostScript log files
    | engine => ((requirement? log).toList ++ errors).any engine.isNamedIn

/-! ## In the place of LuaLaTeX

Some documents insist on LuaLaTeX, though they have no program in Lua and XeLaTeX sets them just as well. -/

/-- The commands that ask for an engine, and those that answer in their place as if this were LuaTeX. -/
private def answers : List (String × String) := [
  ("ifluatex", "iftrue"), ("ifLuaTeX", "iftrue"), ("ifluahbtex", "iftrue"), ("ifLuaHBTeX", "iftrue"), ("ifxetex", "iffalse"),
  ("ifXeTeX", "iffalse"), ("RequireLuaTeX", "relax"), ("RequireLuaHBTeX", "relax")]

/-- A file of a project with the answers that LuaLaTeX would give there. Everything keeps its place. The files of TeX Live, which have
something else for each engine, do not get to see them. -/
partial def answered (text : String) : String :=
  go 0 "" ""
where
  go (index : Nat) (before done : String) : String :=
    let start := scan text (· == 0x5C) index
    if text.utf8ByteSize ≤ start then done ++ between text index start
    else
      -- A second backslash belongs to the first one.
      let stop := if byteAt text (start + 1) == 0x5C then start + 2 else scan text (!isLetter ·) (start + 1)
      let name := between text (start + 1) stop
      -- A file can also make such a command itself, or ask whether there is one.
      let answer? := if ["newif", "let", "def", "ifdefined"].contains before then none else answers.lookup name
      let command := answer?.elim (between text start stop) fun answer => s!"\\{answer}".pushn ' ' (name.length - answer.length)
      go stop name (done ++ between text index start ++ command)

/-- Whether a file of a project runs programs in Lua, or loads a package that is written in it. -/
def usesLua (text : String) : Bool :=
  (readBy text (forAny := true)).any (fun file => forLua.any (file == s!"{·}.sty")) || (text.splitOn "\n").any fun line =>
    ["\\directlua", "\\latelua", "\\luaexec", "\\luadirect", "\\lua_"].any ((withoutComment line).contains ·)

end Engine

end Latex
