import Tests.Typesetting

/-!
Listings of the package `minted`, and of others like it. `leantex` makes them itself, and `pdflatex` runs TeX Live's
`latexminted`, or `pygmentize` for older packages. For the same document, both have to leave the same files. Without TeX Live
there is nothing to compare with.
-/

open Tests
open System (FilePath)

/-- Checks that both programs leave the same for a document, and that a third pass changes nothing. -/
def compare (bench : Bench) (name document : String) (others : List (String × String) := []) (needsShell : Bool := false) :
    TestM Unit := do
  -- The older packages fail if the name has a space, in TeX Live as well.
  let files := (if needsShell then "job.tex" else "my job.tex", document) :: others
  let (ours, again, theirs) ← IO.FS.withTempDir fun folder => do
    return (← bench.ours folder files 2, ← bench.ours folder files 1, ← bench.theirs folder files 2 needsShell)
  checkResults name ours theirs
  checkResults s!"{name}, a third pass" again ours

/-! ## Documents -/

def document (body : String) (package : String := "{minted}") : String :=
  s!"\\documentclass\{article}\n\\usepackage[T1]\{fontenc}\n\\usepackage{package}\n\\begin\{document}\n{body}\\end\{document}\n"

def listing (language code : String) (options : String := "") : String :=
  s!"\\begin\{minted}[{options}]\{{language}}\n{code}\n\\end\{minted}\n"

/-- Pieces of many languages. Every lexer finds something in them, and much that it does not expect. -/
def mixture : String := r#"# A comment, "text" and 'more' /* inside */ // or -- here
<?php function f($x) { return "a $x\n" . 'b'; } ?>
def f(x: int) -> str:
    """Doc: TODO"""
    if x >= 0x1F and not x: return f"{x:>3}" % 3.5e-3
(define (f x) (+ x 1)) ; Lisp
<a href="b">text &amp; more</a> {{ name }} {% if x %}
[section]
key = value
  - item: 1

begin; var y: Integer := 10; end. {comment} (* comment *)
SELECT * FROM t WHERE a = 'b' AND c <> $1;
$ ls -la | grep x > "$HOME/$(date)" && echo done
\begin{x} \alpha_1 % comment
int main(void) { char *s = "%d\t\\"; return ++i << 2; }
let rec g = function | [] -> 'a' | h :: t -> `b"#

/-- Code for the lexers that are more than a table. -/
def samples : List (String × String) := [
  ("ruby", "a(<<-A, <<B.strip) # both\n  x #{y + \"z\"}\n  A\n z\nB\n%r{a#{b}}x =~ %w[c d]"),
  ("crystal", "a(<<-A)\n  x #{y}\n  A\nputs 1"), ("terraform", "a = <<-E\n  b ${c}\n  E\nd = 1"),
  ("yaml", "%YAML 1.2\n---\na:\n  - b: |2\n      text\n\n       more\n    c: >-\n     x: y\n  - {d: 1, e: [\"f\\n\", 'g']}\n h: i\n# end\n..."),
  ("sass", "a\n  // one\n    two\n  b: c + 1px\n  &:hover\n    @extend .d"), ("haml", "%a{:b => 1}\n  -# one\n    two\n  = c"),
  ("pug", "a(b='c')\n  // one\n    two\n  p= d"), ("slim", "a b='c'\n  / one\n    two\n  p = d"),
  ("http", "HTTP/1.1 200 OK\nX: y\n z\nContent-Type: application/problem+json; a=b\n\n{\"a\": 1}"),
  ("email", "From: a <b@c.d>\nContent-Type: multipart/mixed;\n boundary=\"x\"\n\none\n--x\nContent-Type: text/html\n\n<b>y</b>\n--x--\n"),
  ("md", "# a\n\n```python\nx = 1\n```\n\n```nonesuch\nx\n```\n- *b*"),
  ("rst", ".. code-block:: python\n\n   x = 1\n\n   y = '''\n\n   z'''\n\na"),
  ("wikitext", "<syntaxhighlight lang=\"python\">x = 1</syntaxhighlight>\n<score>c'4</score>\n'''a'''"),
  ("tid", "title: a\n\n```python\nx = 1\n```\n<style>\na { b: c }\n</style>"),
  ("postgresql", "CREATE FUNCTION f() RETURNS int AS $x$\n  return 1\n$x$ LANGUAGE plpython3u;\nDO $$ BEGIN END $$;"),
  ("raku", "say q:to/END/;\n  text\n  END\nmy $x = m/a <{ $b }> c/; #`(( d (( e )) ))\nsay «f g»;"),
  ("xquery", "for $x in <a b=\"{$c}\">{ //y[@z] }</a>\nreturn <!-- d --> if ($x) then element e { 1 } else ()"),
  ("robotframework", "*** Settings ***\nLibrary    A    b=${c}\nTest Setup    Given d\n\n*** Test Cases ***\nOne\n    [Tags]    e\n    "
    ++ "${x} =    When f    @{y}[0]\n    ...    g\n    :FOR    ${i}    IN    1    2\n    \\    Log    ${a${b}}    # h\n| Two | No Operation |"),
  ("shen", "(define f\n  {A --> number}\n  X -> (+ X 1))\n(datatype t\n  x : y;)"),
  ("modula2", "(*!m2iso*)\nMODULE A; // x\nIMPORT STextIO; BEGIN x := 0b1 + 7B END A."),
  ("tads3", "#if 0\na b;\n#if 1\n#endif\nc\n#else\nd(e);\n#endif"), ("inform6", "objectloop (a in b) print a;\nif (a in b && c) return;"),
  ("i6t", "@Purpose. a\n\n@c\n[ f x; return x; ];"), ("tnt", "1 Aa:~S(a+b)=0 axiom 1\n2 [ push\n3 <a=b&c=0> carry over line 1 (lines 1, 2)"),
  ("lua", "string.format(a.b.c, print)"), ("luau", "string.format(a.b.c, print)"), ("moonscript", "a = string.b.c"),
  ("snowball", "stringescapes {}\ndefine a as 'b{'}c{d}' or e"), ("haxe", "#if a\nb({\n#else\nc({\n#end\nd: 1});"),
  ("bibtex", "@article(a, b = {c \\& d}, e = 2000)\n@string{f = \"g\"}\n@book{h)"), ("sml", "val a.b = fn x => Int.+ (x, end)"),
  ("csound", "opcode f, a, k\nkx xin\nendop\naout oscil 1, gkfoo\nx f:k(1)"), ("maple", "a := 'b + 1':\n# c"),
  ("urbiscript", "\"a\\B(3)(xyz)b\\B(1)(cd)\";"), ("arturo", "a: {!python x = 1}\nb: \"c\""),
  ("aspectj", "privileged aspect A { declare error: b(): \"c\"; }"), ("slurm", "#SBATCH --mem=1G\nsrun a # b"),
  ("cheetah", "#if $a.b > 1\n$c ${d[0]}\n#end if"), ("scheme", "(define (f x) (+ 1.5 x 'y))"),
  ("lilypond", "{ c'4 #(car a) \\override X.y = #1 }"), ("rebol", "REBOL [a: 1]\nprint not-a? to-b 'c"),
  ("red", "Red []\nprint AND to-b 'c"), ("dasm16", ":a SET A, b\nADD x, 1"), ("fortranfixed", "C a\n      X = 1 ! b\n     + + 2"),
  ("css+lasso", "a { b: [c]; d: <?lasso e ?> }"), ("vim", "au BufRead * se nu\nfu! A()\nendf")]

/-- The first name of each language. -/
def languages : IO (List String) := do
  let index ← IO.FS.readFile ("Pygments" / "Tables" / "index.txt")
  return (index.splitOn "\n").filterMap fun line => (line.splitOn " ")[3]?.filter (· != ":")

def styles : IO (List String) := do
  let styles ← IO.FS.readFile ("Pygments" / "Tables" / "styles.txt")
  return (styles.splitOn "\n").filterMap fun line => (line.dropPrefix? "style ").map (·.copy)

/-- The same listing with several options, one after the other. -/
def variants (options : List String) : String :=
  let code := "    # TODO: $\\alpha$\n    def f(x):\n        '''XXX'''\n        return x**2  # |square|"
  String.join (options.map (listing "python" code ·))

/-- Listings with the options that change them in every version of `minted` from the second on. -/
def options : String :=
  variants ["", "autogobble", "gobble=2", "codetagify={TODO,def}", "mathescape", "texcomments", "texcl", "escapeinside=||",
    "keywordcase=upper", "keywordcase=capitalize", "stripall", "stripnl=false", "linenos,frame=lines", "style=vim",
    "style=vim,linenos", "firstline=2,lastline=3,autogobble"] ++ String.join [
    listing "php" "echo strlen('a');", listing "php" "echo strlen('a');" "startinline",
    listing "php" "echo strlen('a');" "startinline,funcnamehighlighting=false",
    listing "pycon" ">>> print 'a', unicode\na\n>>> 1/0\nTraceback (most recent call last):\n  File \"<stdin>\", line 1, in <module>\nZeroDivisionError: x",
    listing "pycon" ">>> print 'a', unicode\na" "python3=false", listing "text" "",
    "\\inputminted{python}{input.py}\n", "\\inputminted[firstline=2,encoding=latin1]{python}{input.py}\n",
    "Text \\mintinline{c}{int x = 1;} and \\mintinline{python}|\"a\\b\"|\n\\footnote{\\mintinline{ruby}{@a}}\n",
    "\\mint{html}|<b class=\"x\">bold</b>|\n"]

/-- Listings with the options of the third version, and one with odd characters. -/
def newOptions : String :=
  variants ["gobblefilter=2", "gobble=1,gobblefilter=1", "codetagify", "escapeinside=||,codetagify", "tokenmerge=false",
    "extrakeywords=f x", "extrakeywordstype={f,x},keywordcase=upper", "rangestartstring=def", "rangestartafterstring=def",
    "rangestartstringline=x", "rangestopstring=XXX", "rangestopbeforestringline=XXX", "rangeregex={d.*?x}",
    "rangeregex={^.*$},rangeregexmultiline,rangeregexmatchnumber=2", "rangeregex={d.*x},rangeregexdotall"]
    ++ listing "python" "#x = 1\n#y = 2" "literatecomment=\\#" ++ listing "text" "   \n\n  é ß 中 😀 “”\t\"\"\" \\ \\n '''\n\n  " "stripnl=false,autogobble"

/-- Listings that `tcolorbox` writes to a file, always to the same one. -/
def boxes : String :=
  let box (language code : String) : String :=
    s!"\\begin\{tcblisting}\{listing engine=minted,minted language={language}}\n{code}\n\\end\{tcblisting}\n"
  box "latex" "\\textbf{a} % b" ++ box "latex" "$x^2$"

/-- Listings with something wrong. In the mode `immediate`, each of them has a run of its own, and tells about its problem. -/
def mistakes : String :=
  "\\setminted{highlightmode=immediate}\n" ++ listing "python" "x = 1" ++ String.join (
    ["style=nonesuch", "gobble=x", "autogobble=x,gobble=x", "rangestartstring=y", "rangeregex=y",
      "rangestartstring=x,rangestartafterstring=x", "rangestartstring=x,rangeregex=x"].map (listing "python" "x = 1" ·))
    ++ listing "nonesuch" "x = 1" ++ listing "python" "x = 2"

/-- Listings with something wrong, for the second version of `minted`. -/
def olderMistakes : String :=
  variants ["style=nonesuch", "gobble=x", "keywordcase=x"] ++ listing "nonesuch" "x = 1" ++ listing "python" "x = 2"
    ++ "\\inputminted{python}{missing.py}\n\\inputminted[autogobble]{python}{missing.py}\n"

/-- Documents with packages that need a shell: what they are for, the package, and the body. -/
def olderPackages : List (String × String × String) := [
  ("version 2", "{minted2}", options), ("version 2 without a cache", "[cache=false]{minted2}", options),
  ("version 2 for others", "[kpsewhich,finalizecache]{minted2}", options), ("mistakes in version 2", "{minted2}", olderMistakes),
  ("version 1", "{minted1}", variants ["", "mathescape,linenos,firstnumber=3", "gobble=2,texcl"]
    ++ listing "php" "echo strlen('a');" "startinline,funcnamehighlighting=false"
    ++ "\\inputminted{python}{input.py}\n\\mint{html}|<b class=\"x\">bold</b>|\n"),
  ("texments", "{texments}", "\\usestyle{default}\n\\pygment{python}{x = 1}\n\\includecode[python]{input.py}\n"
    ++ "\\begin{pygmented}{c}\nint x = 1;\n\\end{pygmented}\n"),
  ("verbments", "[dvipsnames]{xcolor}\n\\usepackage{verbments}",
    "\\begin{pyglist}[language=python,caption={A},style=vim,gobble=2]\n  # é\n  x = 1\n\\end{pyglist}\n"
    ++ "\\begin{pyglist}[language=c,texcl,mathescape]\nint x; // $a_1$\n\\end{pyglist}\n")]

/-- Writes the program `pygmentize`. TeX Live has everything for it, but not the program itself. -/
def writePygmentize (folder tree : FilePath) : IO Unit := do
  let library := tree / "scripts" / "minted" / "pygments-2.19.2-py3-none-any.whl"
  let program := folder / "pygmentize"
  IO.FS.writeFile program s!"#!/usr/bin/env -S python3 -I\nimport sys\nsys.path.insert(0, '{library}')\n\
    from pygments.cmdline import main\nsys.exit(main(sys.argv))\n"
  IO.setAccessRights program { user := { read := true, write := true, execution := true } }

def main : IO UInt32 := runTests <| Bench.using fun bench => do
  let version := (← (run "latexminted" #["--version"]).toBaseIO).toOption.getD ""
  unless version.contains "pygments 2.19.2" do
    IO.println "TeX Live has another version of latexminted, so there is nothing to compare with."
    return
  writePygmentize bench.programs (← texLive)
  let input := ("input.py", "# first\nprint('é')\n")
  compare bench "options" (document (options ++ newOptions)) [input]
  compare bench "boxes" (document boxes "[minted]{tcolorbox}")
  compare bench "mistakes" (document mistakes)
  for (name, package, body) in olderPackages do compare bench name (document body package) [input] (needsShell := true)
  compare bench "styles" <| document <| String.join <| (← styles).map fun style => listing "python" "x = 1  # one" s!"style={style}"
  compare bench "samples" <| document <| String.join <| samples.map fun (language, code) => listing language code
  compare bench "languages" <| document <| String.join <| (← languages).map fun language => listing language s!"{language}\n{mixture}"
