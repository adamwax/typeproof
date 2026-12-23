import Tests.TexLive

/-!
`leanbiber` against TeX Live's `biber`. Both get what biblatex writes for a document, and have to say the same, end with the
same code, and write the same reference list. Without TeX Live, only the search for files is tested.
-/

open Tests
open System (FilePath)

/-- Files by name. -/
abbrev Files := List (String × ByteArray)

/-- What a program leaves. -/
structure Result where
  exitCode : UInt32
  messages : Array String
  referenceList : Array String

/-- The first difference between two results. -/
def difference? (ours theirs : Result) : Option String := Id.run do
  if ours.exitCode != theirs.exitCode then return s!"exit code {ours.exitCode}, not {theirs.exitCode}"
  for (what, ours, theirs) in [("message", ours.messages, theirs.messages), ("line", ours.referenceList, theirs.referenceList)] do
    for number in [0:max ours.size theirs.size] do
      let (our, their) := (ours[number]?.getD "nothing", theirs[number]?.getD "nothing")
      unless our == their do return s!"{what} {number + 1}: {our} should be {their}"
  return none

/-- The messages of a log without the times and places before them. What the programs say about themselves does not count, nor
what Biber says about its library for sorting, in an order that changes. After a byte that is not text, Biber writes a place in
its own program, and `leanbiber` what can be done. -/
def messages (log : String) : Array String :=
  let texts := (log.splitOn "\n").toArray.filterMap fun line => (line.splitOn "> ").tail?.map ("> ".intercalate ·)
  let texts := texts.filter fun text => !["INFO - This is Biber", "INFO - ===", "INFO - Overriding locale"].any (text.startsWith ·)
  texts.map fun text => ((text.splitOn " does not map to Unicode").headD "")

def writeFiles (folder : FilePath) (files : Files) : IO Unit := do
  IO.FS.createDirAll folder
  for (name, content) in files do
    let path := folder / name
    IO.FS.createDirAll (path.parent.getD folder)
    IO.FS.writeBinFile path content

/-- Runs a program that leaves a log and a reference list in a folder. -/
def runIn (folder : FilePath) (command : String) (arguments : List String) : IO Result := do
  let read (extension : String) : IO String := do
    let path := folder / s!"job.{extension}"
    if ← path.pathExists then IO.FS.readFile path else return ""
  let { exitCode, .. } ← IO.Process.output { cmd := command, args := arguments.toArray, cwd := folder }
  return { exitCode, messages := messages (← read "blg"), referenceList := ((← read "bbl").splitOn "\n").toArray }

/-- The arguments of `leanbiber` in a folder that has the folders `input` and `output`. -/
def arguments (folder : FilePath) (trees : List FilePath) (job : String := "job") : List String :=
  ["--input", (folder / "input").toString, "--output", (folder / "output").toString]
    ++ (trees.flatMap fun tree => ["--texmf", tree.toString]) ++ [job]

def leanbiber : IO String := return ((← IO.appPath).withFileName "leanbiber").toString

/-! ## Documents -/

/-- A document and its references. -/
structure Document where
  name : String
  options : String := ""
  preamble : String := ""
  body : String := "\\nocite{*}\\printbibliography"
  /-- What is in the file `refs.bib`, and whether this file is in Latin-1. -/
  references : String := ""
  isLatin1 : Bool := false
  resources : List String := ["refs.bib"]

def Document.text (document : Document) : String :=
  let { options, preamble, body, resources, .. } := document
  let resources := String.join (resources.map (s!"\\addbibresource\{{·}}\n"))
  s!"\\documentclass\{article}\n\\usepackage[{options}]\{biblatex}\n{preamble}\n{resources}\\begin\{document}\n{body}\n\\end\{document}\n"

/-- What `leanbiber` does differently for a document. -/
def Document.difference? (texLive : FilePath) (document : Document) : IO (Option String) := IO.FS.withTempDir fun folder => do
  let { references, isLatin1, .. } := document
  let latin1 : ByteArray := ⟨(references.toList.map (·.toNat.toUInt8)).toArray⟩
  let given := [("job.tex", document.text.toUTF8), ("refs.bib", if isLatin1 then latin1 else references.toUTF8)]
  writeFiles (folder / "biber") given
  discard <| run "pdflatex" #["-interaction=batchmode", "job.tex"] (folder / "biber")
  writeFiles (folder / "input") given
  writeFiles (folder / "output") [("job.bcf", ← IO.FS.readBinFile (folder / "biber" / "job.bcf"))]
  let theirs ← runIn (folder / "biber") "biber" ["job"]
  let ours ← runIn (folder / "output") (← leanbiber) (arguments folder [texLive])
  return _root_.difference? ours theirs

/-- Checks that both programs do the same for some documents. -/
def checkDocuments (texLive : FilePath) (documents : List Document) : TestM Unit := do
  let tasks ← documents.mapM fun document => IO.asTask (document.difference? texLive)
  for (document, task) in documents.zip tasks do
    let difference? ← IO.ofExcept task.get
    check document.name difference?.isNone (difference?.getD "")

/-! ## Styles -/

/-- The styles of biblatex and some others, with all of biblatex's examples. -/
def testStyles (texLive : FilePath) : TestM Unit := do
  let styles ← filesWith (texLive / "texmf-dist/tex/latex/biblatex/bbx") ["bbx"]
  /- `standard` has the parts that all others share. -/
  let own := (styles.toList.map (·.fileStem.getD "")).filter (· != "standard")
  let others ← ["apa", "ieee", "chem-acs", "nature", "phys", "mla"].filterM fun style =>
    return (← IO.Process.output { cmd := "kpsewhich", args := #[s!"{style}.bbx"] }).exitCode == 0
  checkDocuments texLive <| (own ++ others).map fun style =>
    { name := s!"the style {style}", options := s!"style={style}", resources := ["biblatex-examples.bib"] }
  IO.println s!"{own.length + others.length} styles in TeX Live"

/-! ## References -/

def names : String := r#"
@book{a, author = {Ludwig van Beethoven and de la Vall{\'e}e Poussin, Charles and Smith, Jr., John}, title = {A}, year = 2001}
@book{b, author = {{NASA and ESA} and Smith, Jane}, title = {B}, year = 2001}
@book{c, author = {Smith, John and Doe, Ann and others}, title = {C}, year = 2002}
@book{d, author = {Smith, John and Doe, Alice}, title = {D}, year = 2002}
@book{e, author = {family=Berg, given=Jan-Piet, given-i=JP, prefix=van der, useprefix=true and family=Ng, given=A. B.}, title = {E}}
@book{f, author = {Smith, J. and Ibn S{\={\i}}n{\=a}, Ab{\=u} {`}Al{\={\i}}}, title = {F}, year = 2002}
@book{g, author = {Smith, John and Doe, Ann and Roe, Bob and Poe, Cy and Coe, Di}, editor = {Zed, Al}, title = {G}, year = 2002}
@book{h, author = {Smith, John and Doe, Ann and Roe, Bob and Loe, Cy and Coe, Di}, translator = {Zed, Al}, title = {H}, year = 2002}
@book{i, editor = {Müller, Émile and Straße, Øyvind}, title = {I}, options = {useeditor=false}}
@book{j, author = {Doe, J. and Doe, J.-P. and D'Arc, Jeanne}, authortype = {x}, title = {J}, year = 2001}
@book{k, author = {Pellequer, Jean{-}Luc and Sm{-}ith, {Jean-}Luc and Roe, Jean{-Luc} Anne-Marie}, title = {K}, year = 2003}
"#

def dates : String := r#"
@misc{a, title = {A}, date = {2001-02-03/2004-05-06}, urldate = {2001-12-31}}
@misc{b, title = {B}, date = {1999/}, origdate = {/2000-01}}
@misc{c, title = {C}, date = {2001-21}, eventdate = {2001-05-01/2001-05-03}}
@misc{d, title = {D}, date = {199X}, origdate = {1999-XX}}
@misc{e, title = {E}, date = {1723~}, origdate = {1723?}, eventdate = {1723%/1724~}}
@misc{f, title = {F}, date = {2004-04-05T14:34:00Z}, urldate = {2004-04-05T14:34:00+02:00}}
@misc{g, title = {G}, year = 1984, month = jan}
@misc{h, title = {H}, year = {in press}, month = {05}}
@misc{i, title = {I}, date = {2001-13-01}}
@misc{j, title = {J}, date = {yesterday}, year = 2003}
@misc{k, title = {K}, date = {2001}, year = 2002}
"#

def inheritance : String := r#"
@inproceedings{a, author = {A, B}, title = {A}, crossref = {p}}
@inproceedings{b, author = {C, D}, title = {B}, crossref = {p}, booktitle = {Own}}
@proceedings{p, editor = {E, F}, title = {Proceedings}, subtitle = {Sub}, date = {2001-02}, eventtitle = {Event}}
@inbook{c, author = {G, H}, title = {C}, crossref = {q}}
@book{q, author = {I, J}, title = {Book}, year = 1990, xdata = {pub}}
@xdata{pub, publisher = {Press}, location = {Here and There}, xdata = {more}}
@xdata{more, note = {More}, publisher = {Other}}
@article{d, author = {K, L}, title = {D}, xref = {q}, xdata = {missing}}
@article{e, author = {M, N}, title = {E}, crossref = {missing}}
@article{f, author = {O, P}, title = {F}, xref = {q}, journaltitle = {J}, pages = {1--10, 12, 15-}}
@misc{g, title = {G}, author = {xdata=people-author-1 and Q, R}, publisher = {xdata=pub-publisher}}
@xdata{people, author = {S, T and U, V}}
"#

def related : String := r#"
@book{a, author = {A, B}, title = {A}, date = 2001, related = {b,c}, relatedtype = {reprintof}, relatedstring = {See}}
@book{b, author = {A, B}, title = {B}, date = 1999, related = {d}}
@book{c, author = {C, D}, title = {C}, date = 1998, options = {dataonly=true}}
@book{d, author = {C, D}, title = {D}, date = 1997, ids = {d1, d2}}
@set{s, entryset = {e,f}}
@article{e, author = {E, F}, title = {E}, date = 1996}
@article{f, author = {G, H}, title = {F}, date = 1995, keywords = {one, two}}
@article{g, author = {G, H}, title = {G}, date = 1995, options = {skipbib}, author+an = {1=star; 1:family=hash}, title+an:note = {="Note"}}
@article{h, author = {G, H}, title = {H}, shorthand = {HH}, date = 1995, options = {skiplab}, note = {A {Note} with $x_1$ \& \emph{more}}}
"#

/-- Entries of all kinds with fields to sort by, among them some with accents. -/
def sorting : String := r#"
@book{a, author = {Zuse, K.}, title = {The {\TeX}book}, year = 1984, volume = 2}
@book{b, author = {Zuse, K.}, title = {A Title}, year = 1984, volume = 10}
@book{c, author = {Ångström, A.}, title = {côte}, year = 1861}
@book{d, author = {Angstrom, A.}, title = {coté}, year = 1861}
@book{e, author = {van Dam, B.}, title = {Cote}, year = 1899, options = {useprefix=true}}
@book{f, author = {van Dam, B.}, title = {cote}, year = 1899}
@book{g, title = {No name}, year = 1700, sorttitle = {Zebra}}
@book{h, author = {Name, A.}, title = {H}, year = 1700, sortname = {Aardvark, Z.}}
@book{i, author = {Name, A.}, title = {I}, year = 1700, sortkey = {bb}}
@book{j, author = {Name, A.}, title = {J}, year = 1700, presort = {aa}, sortyear = 1600}
@book{k, author = {Name, A.}, title = {K}, shorthand = {k}}
@book{l, editor = {Žižek, S. and Name, A.}, title = {1. l}, year = {forthcoming}}
@book{m, author = {de Vries, X. and others}, title = {-- m}, year = 2010}
"#

/-- White space where people leave it by accident, for which `␣` stands if it is a no-break space. Texts from web pages have those. -/
def spaces : String := (r#"
@book{a, author = {Краснов,␣Д. А. and van␣der␣Berg, Jan␣ and {A␣Group} and given=Dora,␣family=Lee and others␣}, title = {␣A␣B}, year = 2001}
@book{b, author = {others}, editor = {␣Lee, Dora␣Anna and␣Two}, publisher = {One and␣Two and Three}, title = {\'␣E \ss␣x}}
@book{c, title = {C}, pages = {1␣--␣2,␣3 a -- 4 b;␣{5 a} -- 6}, month = {␣March}, url = {␣https://example.org/a␣b␣}, keywords = {␣a␣,␣b, c␣}}
@book{d, title = {D}, options = {maxnames = 1, skiplab =true,␣useprefix=true}, title+an = {;=␣"Note"␣;}, author = {useprefix=yes and Lee, Dora}}
@book{e, title = {E}, author = {Lee, Dora and ␣}}
"#).replace "␣" "\u00A0"

/-- Mistakes as people make them. The last entry has no end. -/
def mistakes : String := r#"
Text between entries, and a comment @comment{x}.
@string{press = {A Press}}
@article{a, author = {A, B and C and D, E, F, G}, title = {A}, journal = {J}, year = 2001,}
@article{a, title = {Again}}
@article{A, title = {Other case}}
@book{b, author = {A. B}, title = {B}, publisher = press # { and } # unknown, yaer = 2001, year = 2001, isbn = {123}}
@boook{c, title = {C}, pages = {1 - 2}, url = {https://example.org/a_b%20c?d=é&e={f}}, doi = {10.1/a_b}}
@book{d, title = {D}, title = {D again}, editor = {and}, author = {A, B and }}
@book{e, title = {E \"o \'{\i} \ss\ {\OE} \v{s} \textit{x} --- \$ \% ``q''}, month = {Jan}, year = {2001a}}
@book{0, title = {Zero}}
@book{i, title = {I}, crossref = {0}}
@book{f title = {F}}
@book{g, title = {G}, crossref = {f}}
@book{h, title = {H
"#

def testReferences (texLive : FilePath) : TestM Unit := do
  let several (what references : String) (options : List String) : List Document :=
    options.map fun options => { name := s!"{what} with the options {options}", options, references }
  checkDocuments texLive <| several "names" names ["", "style=authoryear", "maxnames=2,minnames=1,uniquename=full,uniquelist=true",
      "style=authoryear,maxbibnames=99,maxcitenames=2,uniquelist=minyear", "giveninits=true,uniquename=init,useprefix=true",
      "singletitle,uniquetitle,uniquework,uniqueprimaryauthor,labeltitle,labeltitleyear,labeldateparts"]
    ++ several "dates" dates ["", "style=authoryear", "labeldateparts,date=year,urldate=iso,seconds=true"]
    ++ several "inheritance" inheritance ["", "style=authoryear,mincrossrefs=1", "minxrefs=3,mincrossrefs=3"]
    ++ several "related entries and sets" related ["", "style=authoryear", "style=verbose", "related=false"]
    ++ several "sorting" sorting (["nty", "nyt", "nyvt", "anyvt", "ynt", "ydnt", "none"].map ("sorting=" ++ ·)
      ++ ["sortcase=false", "sortupper=false", "sortcites,sorting=nyt,useprefix=true"])
    ++ several "white space" spaces ["", "style=authoryear"]
    ++ several "mistakes" mistakes ["", "style=authoryear"]
    ++ several "labels" names ["style=alphabetic", "style=alphabetic,maxalphanames=1,minalphanames=1", "style=alphabetic,labelalpha,useprefix=true"]
    ++ several "labels of works by the same authors" sorting ["style=alphabetic", "style=alphabetic,sorting=anyt"]

/-! ## Languages -/

/-- Words that show the order of a language, by its locale. -/
def words : List (String × String) := [
  ("cs", "cihla čas Čech dům hora chata Chile cíl řeka ruka šála sál žába zub úl ulice ď"),
  ("da", "abe Aabenraa ål æble zebra øre zoo yoga über aal"),
  ("de_DE_phonebook", "Ärger Adler Aal Afrika öde Ofen oder Zug über Uhr Ufer Straße Strasse"),
  ("es__traditional", "cama chico cuna llama luz lomo ñandú nube nada"),
  ("fr_CA", "cote côte coté côté"),
  ("hr", "čaj cesta ćup džep dan đak zima žena ljeto lik njiva noć Džep"),
  ("hu", "csend cukor dzsem dúl Ddzs gyár gúla lyuk lúd nyúl nő öt olló őz szél só tyúk tó zsír zár űr út"),
  ("sv_SE", "vas was ål äta öga zon ytlig über"),
  ("tr", "ılık iyi çay cam ğ gaga şal sal öç ot ünlü uzun Istanbul İzmir"),
  ("vi", "ma má mà mả mã mạ mă mâ đi da"),
  ("cu", "ѡтъ отъ ѻтецъ а҆́зъ а҆зъ ꙗзыкъ ѧзыкъ Є҆́сть е҆́сть"),
  ("uk", "ґанок гора єдність ехо їжа ідол йога"),
  ("ar", "باب أب إبل آب ة ت ث تاج"),
  ("fa", "پدر بابا چای جان ژاله زن گل کتاب یار وزن هوا"),
  ("hi", "क ख ग कं कः क़ अं अ क्या"),
  ("ta", "க் க கா ஔ அ ஂ ஹ க்ஷ"),
  ("th", "เก กา แก ไก ขา ก้า เกาะ"),
  ("zh", "北京 a ā á ǎ à 一"),
  ("zh__pinyin", "北京 上海 广州 重庆 啊 阿 ㈱ 株 〇 ā a 1"),
  ("zh_stroke", "北京 上海 广州 重庆 啊 阿 ㈱ 株 〇 𠃊 A"),
  ("zh_TW_zhuyin", "北京 上海 廣州 重慶 ㄅˊ ㄅˇ ㄅ ㄆ ˉ ˙"),
  ("zh__big5han", "北京 上海 廣州 重慶 ㈠ 一"),
  ("zh_gb2312", "北京 上海 广州 重庆 啊 阿"),
  ("ja_JP", "かー かあ カー か カ かか かゝ がく ガス ｶﾞｽ 亜 唖 々 ん １ 1"),
  ("ko", "가 伽 각 佳 나 儺 한 韓 漢 ㈎"),
  ("xx", "ab äb b")]

/-- Every word is the title of a work. -/
def testLanguages (texLive : FilePath) : TestM Unit :=
  checkDocuments texLive <| words.map fun (locale, words) =>
    { name := s!"the order of {locale}", options := s!"sortlocale={locale}"
      references := String.join ((words.splitOn " ").mapIdx fun k word => s!"@misc\{w{k}, title = \{{word}}}\n") }

/-! ## Encodings -/

def accents : String := r#"
@book{a, author = {Müller, Jörg and Åström, Ægir}, title = {Über {ß} und ×, naïve café}, year = 2001}
@book{b, author = {Ñandú, José}, title = {¿Qué? «Sí» §5}, year = 2002, publisher = {Søren & Ðþ}}
"#

def testEncodings (texLive : FilePath) : TestM Unit := do
  let documents : List Document := [
    { name := "Latin-1", options := "bibencoding=latin1", isLatin1 := true },
    { name := "Latin-1 that the document does not mention", isLatin1 := true },
    { name := "a list in ASCII", options := "texencoding=ascii" },
    { name := "a list with macros", options := "safeinputenc", preamble := "\\usepackage[utf8]{inputenc}" },
    { name := "an encoding that nobody has", options := "bibencoding=nonsense" }]
  checkDocuments texLive <| documents.map ({ · with references := accents })

/-! ## Citations -/

def testCitations (texLive : FilePath) : TestM Unit := do
  checkDocuments texLive [
    { name := "citations", references := related, body := "\\cite{b,d1}\\nocite{s}\\cite{missing}\\cite{B}\\printbibliography" },
    { name := "no citations", references := related, body := "Nothing." },
    { name := "no list", references := related, body := "\\cite{a}" },
    { name := "an empty file", body := "\\nocite{*}\\printbibliography" },
    { name := "files that fit a pattern", references := related, resources := [], preamble := "\\addbibresource[glob]{{x,r[a-f]}*.b?b}" },
    { name := "a file whose name has no ending", references := related, resources := ["refs"] },
    { name := "a document that is also the file", resources := ["\\jobname"]
      preamble := "\\begin{filecontents*}{x.bib}\n@misc{x, title = {X}}\n\\end{filecontents*}" },
    { name := "a missing file", resources := ["nowhere.bib"], body := "\\cite{a}\\printbibliography" },
    { name := "parents", references := inheritance, body := "\\cite{a,b,d,f}\\printbibliography" },
    { name := "a set that the document makes", references := related, body := "\\defbibentryset{own}{a,b}\\cite{own}\\printbibliography" },
    { name := "keys whose accents are characters of their own in the file", body := "\\cite{é,cé,ié}\\printbibliography"
      references := "@misc{e\u0301, title = {A}}\n@misc{ce\u0301, title = {C}, xref = {e\u0301}}\n@misc{d, ids = {ie\u0301}, title = {D}}\n" },
    { name := "sections", references := names, options := "style=authoryear"
      body := "\\begin{refsection}\\cite{a,c}\\printbibliography\\end{refsection}\\begin{refsection}\\cite{d}\\end{refsection}\
        \\cite{b}\\printbibliography" },
    { name := "contexts", references := sorting
      body := "\\cite{a,b,c}\\begin{refcontext}[sorting=ydnt]\\printbibliography\\end{refcontext}\\newrefcontext[labelprefix=A]\\nocite{*}\
        \\printbibliography\\printbiblist{shorthand}" },
    { name := "order of citation", references := sorting, options := "sorting=none", body := "\\cite{f,c}\\nocite{*}\\cite{a}\\printbibliography" },
    { name := "a source map", references := names
      preamble := "\\DeclareSourcemap{\\maps[datatype=bibtex]{\\map{\\step[fieldsource=title,match=\\regexp{\\A([A-E])\\Z},replace=\\regexp{T$1}]\
        \\step[fieldset=note,fieldvalue={x}]}\\map{\\pertype{book}\\step[typesource=book,typetarget=misc]\\step[fieldsource=year,fieldtarget=date]}}}" }]

/-- A file with characters that mean something in it at random places. -/
def damaged (sound : String) (seed : Nat) : String := Id.run do
  let special := "{}\"#(),=@'%\\ \n".toList.toArray
  let picks := noise seed 24
  let mut characters := sound.toList.toArray
  for i in [0:1 + seed % 8] do
    let place := (256 * picks[3 * i]!.toNat + picks[3 * i + 1]!.toNat) % characters.size
    characters := characters.set! place special[picks[3 * i + 2]!.toNat % special.size]!
  return .ofList characters.toList

def testDamage (texLive : FilePath) : TestM Unit :=
  checkDocuments texLive <| (List.range 24).map fun seed =>
    { name := s!"damage {seed}", references := damaged (names ++ dates ++ inheritance ++ related) seed }

/-! ## The search for files -/

/-- A control file as biblatex writes it, for a document that cites everything in a file. -/
def controlFile (database : String) : String := s!"<?xml version=\"1.0\" encoding=\"UTF-8\"?>
<bcf:controlfile version=\"3.11\" bltxversion=\"3.21\" xmlns:bcf=\"https://sourceforge.net/projects/biblatex\">
  <bcf:bibdata section=\"0\">
    <bcf:datasource type=\"file\" datatype=\"bibtex\" glob=\"false\">{database}</bcf:datasource>
  </bcf:bibdata>
  <bcf:section number=\"0\"><bcf:citekey order=\"1\" intorder=\"1\">*</bcf:citekey></bcf:section>
</bcf:controlfile>
"

/-- The keys of the entries in a list. -/
def Result.keys (result : Result) : List String :=
  result.referenceList.toList.filterMap fun line => do
    let rest ← line.trimAscii.dropPrefix? "\\entry{"
    return (rest.takeWhile (· != '}')).copy

/-- Each file has one entry, with the place of the file as its key. -/
def testSearch : TestM Unit := IO.FS.withTempDir fun folder => do
  let places := ["output/a.bib", "input/thesis/a.bib", "input/thesis/b.bib", "input/b.bib", "input/c.bib", "input/parts/d.bib",
    "tree/bibtex/bib/x/c.bib", "tree/bibtex/bib/x/e.bib", "outside.bib"]
  writeFiles folder (places.map fun place => (place, s!"@misc\{{place}, title = \{T}}".toUTF8))
  for (database, expected) in [("a.bib", "output/a.bib"), ("b.bib", "input/thesis/b.bib"), ("c.bib", "input/c.bib"),
      ("parts/d.bib", "input/parts/d.bib"), ("e.bib", "tree/bibtex/bib/x/e.bib"), ("../outside.bib", ""),
      ("../../outside.bib", ""), (s!"{folder}/outside.bib", ""), ("missing.bib", "")] do
    writeFiles folder [("output/job.bcf", (controlFile database).toUTF8)]
    let result ← runIn (folder / "output") (← leanbiber) (arguments folder [folder / "tree"] "thesis/job")
    check s!"the file {database.replace folder.toString "/…"}"
      (result.keys == [expected].filter (!·.isEmpty) && result.exitCode == if expected.isEmpty then 2 else 0) s!"{result.keys} {result.exitCode}"
  let { exitCode, .. } ← runIn (folder / "output") (← leanbiber) (arguments folder [] "missing")
  check "a job without a control file" (exitCode == 2) (toString exitCode)

/-- Installs the file that the program asks for, or doesn't. -/
def testAsking : TestM Unit := do
  for isThere in [true, false] do IO.FS.withTempDir fun folder => do
    writeFiles folder [("output/job.bcf", (controlFile "late.bib").toUTF8), ("input/job.tex", .empty),
      ("tree/bibtex/bib/x/early.bib", .empty)]
    let child ← IO.Process.spawn {
      cmd := ← leanbiber, args := ("--ask" :: arguments folder [folder / "tree"]).toArray, cwd := folder
      stdin := .piped, stdout := .null, stderr := .piped }
    let question ← child.stderr.getLine
    if isThere then writeFiles folder [("tree/bibtex/bib/x/late.bib", "@misc{late, title = {T}}".toUTF8)]
    child.stdin.putStrLn (if isThere then "installed" else "")
    child.stdin.flush
    let exitCode ← child.wait
    let list ← IO.FS.readFile (folder / "output" / "job.bbl")
    check s!"a file that is {if isThere then "installed" else "missing"} later"
      (question == "missing: late.bib\n" && exitCode == (if isThere then 0 else 2) && (list.contains "\\entry{late}") == isThere)
      s!"{question} {exitCode} {list}"

def main : IO UInt32 := runTests do
  testSearch
  testAsking
  let .ok tree ← (texLive : IO FilePath).toBaseIO
    | IO.println "TeX Live is not installed, so there is no program to compare with."
  let texLive := tree.parent.getD tree
  /- Biber unpacks itself when it runs for the first time. -/
  let .ok _ ← (run "biber" #["--version"]).toBaseIO
    | IO.println "TeX Live lacks Biber, so there is no program to compare with."
  testStyles texLive
  testReferences texLive
  testLanguages texLive
  testEncodings texLive
  testCitations texLive
  testDamage texLive
