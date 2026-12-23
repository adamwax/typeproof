import Collab.Account
import Packages.Example
import Packages.Installer
import Tex.Live
import Web.Starter

/-!
# Templates

What new projects can start with. Some templates are our own. The others are examples by the authors of a package, from its
documentation. We ship none of those: they come from the TeX Live on this computer or, when someone first picks one, from CTAN.
-/

namespace Packages

open Collab (Template)
open System (FilePath)

/-- Where the files of a template come from. -/
private inductive Source where
  /-- They are ours. `@title@` and `@author@` stand for the title and for who starts the project. The first one is the main file.
  If it is `eastAsian`, the title can be in Chinese, Japanese or Korean. -/
  | own (files : List (String × String)) (eastAsian : Bool := false)
  /-- They are in the documentation of a package. Its example has had these names there, of which the latest comes first. -/
  | package (name : String) (examples : List String)

private def references : String × String := ("references.bib", include_str "Templates/references.bib")

private def papers : List (Template × Source) := [
  ({ id := "aas", name := "AAS journal", about := "Astronomy, such as the Astrophysical Journal (ApJ), AASTeX" },
    .package "aastex" ["aastex701-sample.tex", "sample631.tex"]),
  ({ id := "acm-conference", name := "ACM conference", about := "Computer science, two columns, acmart, sigconf" },
    .package "acmart" ["samples/sigconf.tex", "samples/sample-sigconf.tex"]),
  ({ id := "acm-sigplan", name := "ACM SIGPLAN conference", about := "Programming languages, two columns, acmart, sigplan" },
    .package "acmart" ["samples/sigplan.tex", "samples/sample-sigplan.tex"]),
  ({ id := "acm-journal", name := "ACM journal", about := "Computer science, acmart, acmsmall" },
    .package "acmart" ["samples/acmsmall.tex", "samples/sample-acmsmall.tex"]),
  ({ id := "acs", name := "ACS journal", about := "Chemistry, such as JACS, achemso" },
    .package "achemso" ["achemso-demo.tex"]),
  ({ id := "aip", name := "AIP journal", about := "Physics, such as the Journal of Chemical Physics (JCP), REVTeX" },
    .package "revtex" ["sample/aip/aipsamp.tex"]),
  ({ id := "ams", name := "AMS article", about := "Mathematics, amsart" },
    .own [("main.tex", include_str "Templates/ams.tex"), references]),
  ({ id := "annals", name := "Annals of Mathematics", about := "aomart" },
    .package "aomart" ["aomsample.tex"]),
  ({ id := "apa-journal", name := "APA journal", about := "Psychology, as it is printed, two columns, apa7" },
    .package "apa7" ["samples/shortsample.tex"]),
  ({ id := "apa-manuscript", name := "APA manuscript", about := "Psychology, as it is handed in, apa7" },
    .package "apa7" ["samples/longsample.tex"]),
  ({ id := "aps", name := "APS journal", about := "Physics, such as Physical Review and PRL, two columns, REVTeX" },
    .package "revtex" ["sample/aps/apssamp.tex"]),
  ({ id := "chinese", name := "Article in Chinese", about := "中文, 论文, ctexart" },
    .own [("main.tex", include_str "Templates/chinese.tex")] (eastAsian := true)),
  ({ id := "japanese", name := "Article in Japanese", about := "日本語, 論文, bxjsarticle" },
    .own [("main.tex", include_str "Templates/japanese.tex")] (eastAsian := true)),
  ({ id := "korean", name := "Article in Korean", about := "한국어, 논문, kotex" },
    .own [("main.tex", include_str "Templates/korean.tex")] (eastAsian := true)),
  ({ id := "asce", name := "ASCE journal", about := "Civil engineering, ascelike" },
    .package "ascelike" ["ascexmpl.tex"]),
  ({ id := "asme-conference", name := "ASME conference", about := "Mechanical engineering, two columns, asmeconf" },
    .package "asmeconf" ["asmeconf-template.tex"]),
  ({ id := "asme-journal", name := "ASME journal", about := "Mechanical engineering, two columns, asmejour" },
    .package "asmejour" ["asmejour-template.tex"]),
  ({ id := "ejp", name := "Electronic Journal of Probability", about := "Mathematics, ejpecp" },
    .package "ejpecp" ["sample.tex"]),
  ({ id := "elsevier", name := "Elsevier journal", about := "With numbers for citations, elsarticle" },
    .package "elsarticle" ["elsarticle-template-num.tex"]),
  ({ id := "elsevier-years", name := "Elsevier journal, author and year", about := "elsarticle" },
    .package "elsarticle" ["elsarticle-template-harv.tex"]),
  ({ id := "elsevier-cas", name := "Elsevier journal, one column", about := "cas-sc" },
    .package "els-cas-templates" ["cas-sc-sample.tex", "cas-sc-template.tex"]),
  ({ id := "elsevier-cas-columns", name := "Elsevier journal, two columns", about := "cas-dc" },
    .package "els-cas-templates" ["cas-dc-sample.tex", "cas-dc-template.tex"]),
  ({ id := "iacr", name := "IACR journal", about := "Cryptology, iacrj" },
    .package "iacrj" ["iacrj-template.tex"]),
  ({ id := "ieee-conference", name := "IEEE conference", about := "Engineering and computer science, two columns, IEEEtran" },
    .package "ieeetran" ["bare_conf.tex"]),
  ({ id := "ieee-journal", name := "IEEE journal", about := "Engineering and computer science, two columns, IEEEtran" },
    .package "ieeetran" ["bare_jrnl.tex"]),
  ({ id := "jacow", name := "JACoW conference", about := "Particle accelerators, two columns, jacow" },
    .package "jacow" ["jacow_latex_template.tex", "JACoW_LaTeX_A4.tex"]),
  ({ id := "lni", name := "Lecture Notes in Informatics", about := "Computer science, in German, lni" },
    .package "lni" ["lni-paper-example-de.tex"]),
  ({ id := "mnras", name := "MNRAS", about := "Astronomy, Royal Astronomical Society, two columns, mnras" },
    .package "mnras" ["mnras_template.tex"]),
  ({ id := "pmlr", name := "PMLR proceedings", about := "Machine learning, jmlr" },
    .package "jmlr" ["pmlr-sample.tex"]),
  ({ id := "quantum", name := "Quantum", about := "Physics, two columns, quantumarticle" },
    .package "quantumarticle" ["quantum-template.tex"]),
  ({ id := "spie", name := "SPIE proceedings", about := "Optics, spie" },
    .package "spie" ["article.tex"]),
  ({ id := "lncs", name := "Springer LNCS", about := "Lecture Notes in Computer Science, llncs" },
    .own [("main.tex", include_str "Templates/lncs.tex"), references])]

private def longer : List (Template × Source) := [
  ({ id := "thesis", name := "Thesis", about := "Dissertation, for a PhD, master’s or bachelor’s, a file for each chapter" },
    .own ([("main.tex", include_str "Templates/thesis/main.tex"),
      ("chapters/introduction.tex", include_str "Templates/thesis/chapters/introduction.tex"),
      ("chapters/background.tex", include_str "Templates/thesis/chapters/background.tex"),
      ("chapters/conclusion.tex", include_str "Templates/thesis/chapters/conclusion.tex"),
      ("chapters/appendix.tex", include_str "Templates/thesis/chapters/appendix.tex"), references])),
  ({ id := "classicthesis", name := "Classic Thesis", about := "classicthesis" },
    .package "classicthesis" ["ClassicThesis.tex"]),
  ({ id := "cleanthesis", name := "Clean Thesis", about := "cleanthesis" },
    .package "cleanthesis" ["my-thesis.tex"]),
  ({ id := "report", name := "Report", about := "For a lab or a project, with a title page and chapters" },
    .own [("main.tex", include_str "Templates/report.tex")]),
  ({ id := "tufte-book", name := "Book in Tufte's style", about := "With notes in the margin, tufte-latex" },
    .package "tufte-latex" ["sample-book.tex"]),
  ({ id := "tufte-handout", name := "Handout in Tufte's style", about := "With notes in the margin, tufte-latex" },
    .package "tufte-latex" ["sample-handout.tex"])]

private def slides : List (Template × Source) := [
  ({ id := "slides", name := "Slides", about := "Presentation, Beamer" },
    .own [("main.tex", include_str "Templates/slides.tex")]),
  ({ id := "talk", name := "Talk at a conference", about := "Outline for 20 minutes, Beamer" },
    .package "beamer" ["solutions/conference-talks/conference-ornate-20min.en.tex"]),
  ({ id := "metropolis", name := "Metropolis", about := "A plain theme, Beamer" },
    .package "beamertheme-metropolis" ["demo.tex"])]

private def posters : List (Template × Source) := [
  ({ id := "modernposter", name := "Poster", about := "modernposter" },
    .package "modernposter" ["demo.tex"]),
  ({ id := "tikzposter", name := "Poster with colourful blocks", about := "tikzposter" },
    .package "tikzposter" ["tikzposter-template.tex"])]

private def letters : List (Template × Source) := [
  ({ id := "letter", name := "Letter", about := "Such as a cover letter for a job" },
    .own [("main.tex", include_str "Templates/letter.tex")]),
  ({ id := "german-letter", name := "German letter", about := "Deutscher Brief nach DIN 5008, KOMA-Script" },
    .own [("main.tex", include_str "Templates/german-letter.tex")])]

private def resumes : List (Template × Source) := [
  ({ id := "resume", name := "Résumé", about := "Curriculum vitae (CV) on one page" },
    .own [("main.tex", include_str "Templates/resume.tex")]),
  ({ id := "moderncv", name := "Modern CV", about := "moderncv" },
    .package "moderncv" ["template.tex"]),
  ({ id := "europass", name := "Europass CV", about := "europasscv" },
    .package "europasscv" ["example/europasscv_en.tex"])]

private def homework : List (Template × Source) := [
  ({ id := "homework", name := "Homework", about := "Assignment, problem set or exercises, with solutions" },
    .own [("main.tex", include_str "Templates/homework.tex")]),
  ({ id := "exam", name := "Exam", about := "Test or quiz with points, and solutions that can be hidden" },
    .own [("main.tex", include_str "Templates/exam.tex")]),
  ({ id := "mla", name := "Essay in MLA style", about := "Term paper, mlacls" },
    .package "mlacls" ["mla-example.tex"]),
  ({ id := "mcm", name := "Mathematical Contest in Modeling", about := "MCM and ICM, mcmthesis" },
    .package "mcmthesis" ["mcmthesis-demo.tex"])]

/-- All templates, in the order in which people see them. -/
private def all : List (Template × Source) :=
  let listed (group : String) (templates : List (Template × Source)) : List (Template × Source) :=
    templates.map fun (template, source) => ({ template with group }, source)
  (.article, .own [("main.tex", Web.Starter.document "@title@" "@author@")]) ::
    listed "Papers" papers ++ listed "Theses, reports and books" longer ++ listed "Slides" slides ++ listed "Posters" posters ++
      listed "Letters" letters ++ listed "Résumés" resumes ++ listed "Homework and exams" homework

/-- The templates of this computer. -/
structure Templates where
  /-- The TeX trees that it has. TeX Live can be installed with the documentation of all packages. -/
  trees : Array FilePath
  /-- Downloads the documentation that is missing. -/
  installer : Option Installer

namespace Templates

/-- Finds the example of a package on this computer. -/
private def find? (templates : Templates) (package : String) (examples : List String) : IO (Option FilePath) := do
  let trees := templates.trees.toList.flatMap fun tree => [tree, Installer.documentationIn tree package]
  let folders := trees.flatMap fun tree => [tree, tree / "texmf-dist"].map (· / "doc" / "latex" / package)
  (folders.flatMap fun folder => examples.map (folder / ·)).findM? (·.pathExists)

/-- What people can choose from. Without downloads, that is only what this computer has all files and packages for. -/
def offered (templates : Templates) : IO (List Template) := do
  let has : Source → IO Bool
    | .own .. => return true
    | .package name examples => return (← templates.find? name examples).isSome
  if templates.installer.isSome then
    return ← all.mapM fun (template, source) => return { template with isHere := ← has source }
  let trees ← Tex.Trees.load ((← templates.trees.filterM (·.isDir)).toList.map (·.toString)) true
  let compiles : Source → Bool
    | .own files _ => files.all fun (_, text) => (Example.loaded text).all fun name =>
        [".cls", ".sty"].any fun ending => !(Tex.Trees.find trees s!"{name}{ending}").isEmpty
    | .package .. => true
  return (← all.filterM fun (_, source) => return compiles source && (← has source)).map (·.1)

/-- Finds the example of a package, and downloads it first if it is missing. -/
private def get (templates : Templates) (package : String) (examples : List String) : ExceptT String IO FilePath := do
  if let some document ← templates.find? package examples then return document
  let some installer := templates.installer | throw s!"This server does not have the documentation of {package}."
  if let .error error ← (installer.provideDocumentation package).toBaseIO then
    let reason := toString error
    -- It could not find the mirror, or not connect to it.
    let isOffline := ["curl: (6)", "curl: (7)"].any (reason.startsWith ·)
    throw (s!"This template could not be downloaded: {reason}" ++ if isOffline then ". Is this server connected to the internet?" else "")
  let some document ← templates.find? package examples
    | throw s!"The documentation of {package} has no {examples.headD ""} any more."
  return document

/-- The files for a project that starts with a template, each with its path, and the path of the main file. -/
def files (templates : Templates) (id project author : String) : ExceptT String IO (List (String × ByteArray) × String) := do
  match all.find? (·.1.id == id) with
  | none => throw "There is no such template."
  | some (_, .own files eastAsian) =>
    let fill (text : String) : String :=
      (text.replace "@title@" (Web.Starter.titleFor project eastAsian)).replace "@author@" (Web.Starter.plain author)
    return (files.map fun (path, text) => (path, (fill text).toUTF8), "main.tex")
  | some (_, .package package examples) =>
    let document ← templates.get package examples
    let main := document.fileName.getD ""
    let files ← (← Installer.filesIn (document.parent.getD ".")).toList.mapM fun (file, path) =>
      return (path, ← IO.FS.readBinFile file)
    let some text := (files.lookup main).bind String.fromUTF8? | return (Example.needs files main, main)
    let (text, differences) := Example.mended text
    if differences.isEmpty then return (Example.needs files main, main)
    let others := (Example.needs ((main, text.toUTF8) :: files.filter (·.1 != main)) main).filter (·.1 != main)
    let release := (← (templates.trees.findSomeM? Tex.releaseOf : IO _)).elim "" (s!" in TeX Live {·}")
    -- Some authors allow changes only under another name.
    let changed := s!"% {main} of {package}{release}, {" and ".intercalate differences}.\n{text}"
    return (("main.tex", changed.toUTF8) :: others, "main.tex")

end Templates

end Packages
