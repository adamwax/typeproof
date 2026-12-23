import Latex.Languages

/-! What commands and environments do with their arguments, and which of them are text for readers. -/

namespace Latex

/-- What a piece of source is for. -/
inductive Role where
  | text
  | abstract
  | heading
  | caption
  | footnote
  /-- Text in a table. -/
  | cell
  /-- Text that readers do not find where it is written, such as what a kind of theorem is called, or a note to an author. -/
  | aside
  /-- Code that readers see, such as the name of a file in a sentence. -/
  | code
  /-- The name of something else, such as a label, a file or an address. -/
  | reference
  /-- Only for TeX, such as a length, a color or the definition of a command. -/
  | setting
  | math
deriving BEq, DecidableEq, Repr, Inhabited

/-- Whether something is written in a language that people speak. -/
def Role.isProse : Role → Bool
  | .text | .abstract | .heading | .caption | .footnote | .cell | .aside => true
  | .code | .reference | .setting | .math => false

/-- What the arguments of a command or an environment are for. In both, `none` stands for the same as around the command, or in
a formula for text. -/
structure Signature where
  /-- For what is in brackets. -/
  option : Option Role := some .setting
  /-- For those in braces. There can be more, which are for the same as what is around the command. -/
  arguments : List (Option Role) := []
  /-- The dictionary for the arguments in braces, if they are in a language of their own. -/
  language : Option String := none
  /-- Whether a length can come next without braces, as in `\vskip 2mm`. -/
  takesLength : Bool := false
deriving BEq, DecidableEq, Repr, Inhabited

/-- What is inside of an environment. -/
inductive Body where
  /-- The same as around it. -/
  | text
  | math
  /-- What TeX takes as it is. -/
  | verbatim
  /-- Something of its own, such as a table, or commands that draw a picture. -/
  | part (role : Role)
deriving BEq, DecidableEq, Repr, Inhabited

structure Environment where
  body : Body := .text
  signature : Signature := {}
deriving BEq, Repr, Inhabited

private def table {α : Type} (rows : List (α × String)) : Std.HashMap String α :=
  .ofList (rows.flatMap fun (entry, names) => (names.splitOn " ").map (·, entry))

private def all (count : Nat) (role : Role) : Signature := { arguments := .replicate count (some role) }

private def commands : Std.HashMap String Signature := table [
  (all 1 .reference, "ref eqref pageref autoref nameref cref Cref vref label url href nolinkurl input include includeonly \
    includegraphics includepdf includesvg includestandalone bibliography bibliographystyle addbibresource usepackage \
    RequirePackage documentclass LoadClass bibitem graphicspath subfile hypertarget hyperlink lstinputlisting verbatiminput \
    gls Gls glspl Glspl acrshort acrlong acrfull ac Ac acp acs acl acf"),
  (all 2 .reference, "import subimport crefrange Crefrange"),
  ({ option := none, arguments := [some .reference] }, "cite citet citep citeauthor citeyear citealt citealp parencite textcite \
    footcite autocite nocite"),
  ({ option := some .reference }, "hyperref"),
  ({ option := some .heading, arguments := [some .heading] }, "part chapter section subsection subsubsection paragraph subparagraph \
    title subtitle addpart addchap addsec minisec frametitle framesubtitle"),
  ({ option := some .caption, arguments := [some .caption] }, "caption subcaption captionabove captionbelow figcaption tablecaption"),
  ({ arguments := [some .setting, some .caption] }, "captionof"),
  ({ option := some .caption }, "subfloat subfigure subtable subcaptionbox"),
  ({ option := none }, "item"),
  ({ arguments := [some .text] }, "keywords intertext shortintertext"),
  ({ arguments := [some .abstract] }, "abstract"),
  ({ arguments := [some .footnote] }, "footnote footnotetext thanks tablefootnote sidenote marginnote marginpar"),
  ({ option := some .aside, arguments := [some .aside] }, "Description"),
  ({ arguments := [some .aside] }, "todo"),
  ({ arguments := [none] }, "text mbox hbox vbox vtop vcenter emph textrm textnormal textbf textit textsl textsc textsf textmd textup"),
  (all 1 .code, "texttt code"),
  ({ arguments := [some .setting, some .code] }, "mintinline"),
  (all 1 .math, "ensuremath"),
  (all 1 .setting, "author date email affiliation affil institute address orcid inst index glossary \
    vspace hspace addvspace enlargethispage needspace Needspace linespread phantom hphantom vphantom \
    color pagecolor cellcolor rowcolor columncolor arrayrulecolor textcolor colorbox scalebox rotatebox raisebox parbox \
    pagestyle thispagestyle pagenumbering markright titlerunning authorrunning geometry hypersetup captionsetup setlist \
    lstset tcbset tcbuselibrary sisetup tikz tikzset usetikzlibrary pgfplotsset usepgfplotslibrary pgfkeys fvset setminted \
    theoremstyle hyphenation fontfamily fontseries fontshape setmainfont setsansfont setmonofont setmathfont fontspec \
    usetheme usecolortheme usefonttheme useinnertheme useoutertheme setbeamercovered setcitestyle citestyle urlstyle \
    setmainlanguage setdefaultlanguage setotherlanguage setotherlanguages babelprovide \
    arabic roman Roman alph Alph fnsymbol symbol stepcounter refstepcounter newcounter newlength newsavebox usebox newif \
    cline cmidrule AtBeginDocument AtEndDocument AtBeginSection AtBeginSubsection \
    ccsdesc setcopyright copyrightyear acmYear acmDOI acmISBN acmJournal acmVolume acmNumber acmArticle acmMonth doi isbn"),
  (all 2 .setting, "setlength addtolength settowidth settoheight settodepth setcounter addtocounter numberwithin counterwithin \
    counterwithout resizebox fcolorbox colorlet multicolumn multirow fontsize rule sbox savebox pdfbookmark addtocontents markboth \
    newcommand renewcommand providecommand DeclareRobustCommand DeclareMathOperator def gdef edef xdef let newtcolorbox \
    lstdefinestyle lstdefinelanguage newglossaryentry pgfmathsetmacro DeclareSIUnit newfontfamily newcolumntype titlespacing \
    setbeamertemplate setbeamercolor setbeamerfont PassOptionsToPackage PassOptionsToClass SI qty si num unit ang"),
  (all 3 .setting, "definecolor newenvironment renewenvironment NewDocumentCommand RenewDocumentCommand ProvideDocumentCommand \
    DeclareDocumentCommand DeclarePairedDelimiter rowcolors acmConference"),
  (all 4 .setting, "NewDocumentEnvironment RenewDocumentEnvironment ProvideDocumentEnvironment DeclareDocumentEnvironment usefont"),
  (all 5 .setting, "titleformat"),
  ({ arguments := [some .setting, some .aside] }, "newtheorem"),
  ({ arguments := [some .setting, some .aside, some .aside] }, "newacronym crefname Crefname"),
  ({ arguments := [some .setting, some .setting, some .text] }, "addcontentsline"),
  ({ takesLength := true }, "vskip hskip kern mkern mskip vglue hglue lower raise moveleft moveright parindent parskip leftskip \
    rightskip hangindent baselineskip lineskip hfuzz vfuzz hsize vsize hoffset voffset spaceskip emergencystretch textwidth \
    textheight columnsep tabcolsep arraycolsep topmargin oddsidemargin evensidemargin headsep headheight footskip topsep itemsep \
    parsep partopsep leftmargin rightmargin abovedisplayskip belowdisplayskip abovecaptionskip belowcaptionskip floatsep \
    textfloatsep intextsep multlinegap")]

private def environments : Std.HashMap String Environment := table [
  ({ body := .math }, "equation equation* align align* gather gather* multline multline* flalign flalign* eqnarray eqnarray* math \
    displaymath dmath dmath* tikzcd"),
  ({ body := .math, signature := all 1 .setting }, "alignat alignat* IEEEeqnarray IEEEeqnarray* xalignat xalignat* empheq"),
  ({ body := .verbatim }, "verbatim verbatim* Verbatim Verbatim* BVerbatim lstlisting minted alltt comment filecontents \
    filecontents* luacode luacode* CCSXML"),
  ({ body := .part .setting }, "tikzpicture axis groupplot semilogxaxis semilogyaxis loglogaxis pgfpicture pspicture picture \
    forest circuitikz feynman Highlighting"),
  ({ body := .part .setting, signature := all 1 .setting }, "thebibliography"),
  ({ body := .part .abstract }, "abstract"),
  ({}, "document center flushleft flushright quote quotation verse itemize enumerate description figure figure* table \
    table* algorithm algorithmic landscape appendices titlepage threeparttable"),
  ({ body := .part .cell, signature := all 1 .setting }, "tabular longtable array supertabular xtabular deluxetable deluxetable* \
    tblr longtblr talltblr NiceTabular"),
  ({ body := .part .cell, signature := all 2 .setting }, "tabular* tabularx tabulary xltabular"),
  ({ signature := all 1 .setting }, "minipage multicols multicols* subfigure subtable adjustbox column columns spacing \
    adjustwidth addmargin turn IEEEbiography IEEEbiographynophoto"),
  ({ signature := all 2 .setting }, "wrapfigure wraptable list"),
  ({ signature := { arguments := [some .heading, some .heading] } }, "frame"),
  ({ signature := { arguments := [some .heading] } }, "block alertblock exampleblock"),
  ({ signature := { option := none } }, "theorem lemma proposition corollary definition remark example proof claim conjecture \
    assumption notation observation fact hypothesis question problem exercise solution property axiom thm lem prop cor defn dfn \
    rem rmk exa conj obs")]

/-- What the arguments of a common command are for. -/
def signature? (command : String) : Option Signature := commands[command]?

/-- What the arguments of a command are for. If it is not a common one, that goes by its name. -/
def signature (command : String) : Signature :=
  (signature? command).getD <|
    if command.endsWith "ref" then all 1 .reference
    else if command.contains "cite" || command.contains "Cite" then { option := none, arguments := [some .reference] }
    else match if command.startsWith "text" then dictionary? (command.drop "text".length).copy else none with
      | some language => { arguments := [none], language }
      | none => {}

def environment (name : String) : Environment :=
  environments.getD name <| environments.getD (name.dropSuffix "*").copy <|
    if name.contains "tab" then { body := .part .cell, signature := all 2 .setting } else {}

private def keywords : Std.HashSet String := .ofList (("documentclass usepackage RequirePackage LoadClass input include newcommand \
  renewcommand providecommand newenvironment renewenvironment newtheorem def let DeclareMathOperator NewDocumentCommand \
  part chapter section subsection subsubsection paragraph subparagraph").splitOn " ")

/-- Whether a command gives a document its structure, or defines something. -/
def isKeyword (command : String) : Bool := keywords.contains command

end Latex
