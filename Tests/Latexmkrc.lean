import Latex.Latexmkrc
import Tests.Server.Check

/-! What is read from the file `latexmkrc` of a project. -/

open Latex (Latexmkrc)
open Tests.Server (Checks check checkEq)

namespace Tests.Latexmkrc

/-- The other files of the project. -/
def files : List String :=
  ["latexmkrc", "thesis.tex", "talk.tex", "notes/extra.tex", "own.ist", "plain.ist", "styles/deep/a.sty", "refs/main.bib"]

def read (text : String) (root : String := "thesis.tex") : Latexmkrc := Latex.Latexmkrc.read text root files

/-- What files say, and what that comes to for `thesis.tex`. -/
def cases : List (String × String × Latexmkrc) := [
  ("the lines of Overleaf's manual", r"$ENV{'TZ'}='Canada/Central';
$ENV{'TEXINPUTS'}='./tex//:' . $ENV{'TEXINPUTS'};
$ENV{'BSTINPUTS'}='./bst//:' . $ENV{'BSTINPUTS'};",
    { timeZone? := some ("Canada/Central", 1), inputs := ["tex//"], styles := ["bst//"] }),
  ("what makes no difference to a PDF", r#"# Settings for all of my papers
$clean_ext = 'bbl run.xml synctex.gz'; $clean_full_ext .= ' pdf';
$pdf_previewer = 'evince %O %S &' if $^O eq 'linux';
$preview_continuous_mode = 1;
push @generated_exts, 'glo', 'gls';
$out_dir = 'build'; $max_repeat = 7; $bibtex_use = 2;
system('mkdir -p build') unless -d 'build';
$success_cmd = 'notify-send done';
print "Ready\n";"#, {}),
  ("folders to search", r#"ensure_path('TEXINPUTS', './styles//', 'notes');
$ENV{BIBINPUTS} = ".:./refs/:$ENV{HOME}/texmf//:";
foreach my $path ('BSTINPUTS', 'BIBINPUTS') { ensure_path($path, 'more'); }"#,
    { inputs := ["notes", "styles//"], databases := ["more", "refs"], styles := ["more"] }),
  ("an engine with options, and something before the document", r"$pdf_mode = 5;
$pre_tex_code = '\def\final{}';
set_tex_cmds('-shell-escape %O %P');",
    { engine? := some { program := "xelatex", line := 3 }, opening := r"\def\final{}" }),
  ("the same in the command", r#"$pdflatex = 'pdflatex %O "\def\final{}\input{%S}"';"#, { opening := r"\def\final{}" }),
  ("programs for the index and the references", r#"@styles = glob('*.ist');
$makeindex = "makeindex -c -s $styles[0] -t %B.log %O -o %D %S";
$bibtex = 'bibtex -min-crossrefs=9999 %O %B';
$biber = 'biber --sortlocale sv %O %S';"#,
    { makeindex? := some { program := "makeindex", options? := some ["-c", "-s", "own.ist"], line := 2 }
      minCrossrefs? := some 9999, sortLocale? := some "sv" }),
  ("rules for other files", r#"add_cus_dep('glo', 'gls', 0, 'run_makeglossaries');
sub run_makeglossaries { return system('makeglossaries', $_[0]); }
add_cus_dep('nlo', 'nls', 0, 'nomenclature');
sub nomenclature {
  my ($base, $path) = fileparse($_[0]);
  pushd $path;
  my $code = system "makeindex $base.nlo -s nomencl.ist -o $base.nls";
  popd;
  return $code;
}
add_cus_dep('svg', 'pdf', 0, 'drawing'); add_cus_dep('fig', 'eps', 0, 'other');
remove_cus_dep('fig', 'eps');
sub drawing { system("inkscape --export-type=pdf '$_[0].svg'"); }"#,
    { conversions := [
        { source := "nlo", product := "nls"
          call := { program := "makeindex", options? := some ["-s", "nomencl.ist"], line := 3 } },
        { source := "svg", product := "pdf", call := { program := "inkscape", line := 11 } }] }),
  ("the files of documents", "@default_files = ('talk', 'missing.tex', 'notes/*.tex');",
    { mainFiles := ["talk.tex", "notes/extra.tex"] }),
  ("what cannot be done here", r"system('python plots.py');
$ENV{TEXINPUTS} = `pwd` . ':';
$pdflatex = 'make %B.pdf';
$pdf_mode = $year % 2 + 4;",
    { left := [
        (1, "This server runs no programs for a latexmkrc, so `python plots.py` is left out"),
        (2, "Nobody can tell what `$ENV{TEXINPUTS}` is here without running Perl, so this line is left out"),
        (3, "This server runs no programs for a latexmkrc, so `make %B.pdf` is left out"),
        (4, "Nobody can tell what `$pdf_mode` is here without running Perl, so this line is left out")] }),
  ("a file from Windows", "\uFEFF$pdf_mode = 4;\r\n\r\nensure_path('TEXINPUTS',\r\n  'styles');\r\n",
    { engine? := some { program := "lualatex", line := 1 }, inputs := ["styles"] }),
  ("what is not part of the program", r#"=pod
$pdf_mode = 4;
=cut
$note = <<"END";
$pdf_mode = 4;
END
# $pdf_mode = 4;
$pdf_mode = 5;
__END__
$pdf_mode = 4;"#, { engine? := some { program := "xelatex", line := 8 } }),
  ("a file that is too long", "# " ++ "".pushn 'x' 200000,
    { left := [(1, "This file is too long or too deep to read, so it is left out")] })]

/-- What files say about the engine, and which one that is. -/
def engines : List (String × Option (String × Nat)) := [
  ("$pdf_mode = 1;", some ("pdflatex", 1)), ("$pdf_mode = '4';", some ("lualatex", 1)), ("$pdf_mode = 3;", some ("latex", 1)),
  ("$pdflatex = 'xelatex -synctex=1 %O %S';", some ("xelatex", 1)), ("$pdflatex = 'pdflatex -shell-escape %O %S';", none),
  ("$xelatex = 'xelatex -8bit %O %S';", none), ("$latex = 'uplatex %O %S';\n$pdf_mode = 3;", some ("uplatex", 1)),
  ("$pdf_mode = 1;\n$pdflatex = q(/usr/bin/lualatex %O %S);", some ("lualatex", 2)),
  ("$pdflatex = 'internal build %O %S';\nsub build { return system('xelatex', @_); }", some ("xelatex", 1)),
  ("if ($^O eq 'MSWin32') { $pdf_mode = 4; } else { $pdf_mode = 5; }", some ("xelatex", 1)),
  ("$pdf_mode = $ENV{FAST} ? 1 : 5;", some ("xelatex", 1)), ("$pdf_mode = 4;\n$pdf_mode = 1 unless -e 'fonts';", some ("pdflatex", 2)),
  ("my $file = $ARGV[0];\n$pdf_mode = 5 if $file =~ /^thesis/;", some ("xelatex", 2)), ("$pdf_mode = 5 if -f 'other.tex';", none)]

/-- Programs that set `$x`, and what that is in the end. -/
def programs : List (String × String) := [
  (r#"$x = 'a\'$b' . "b\t$x" . q(c(d)) . qq{e} . 7;"#, "a'$bb\tc(d)e7"),
  (r#"my $n = 'name'; @n = ('one', 'two'); $x = "$n ${n}s $n[1] $n[-1] \$n me\@home";"#, "name names two two $n me@home"),
  (r#"@a = qw(a b c); $x = "@a $#a " . scalar(@a) . (@a > 2 ? 'many' : 'few');"#, "a b c 2 3many"),
  (r#"%h = (one => 1, 'two' => 'b'); $h{three} = 'c'; $x = "$h{two}$h{'one'}$h{three}";"#, "b1c"),
  ("$x = 'a'; $x .= 'b' . 'c'; $y = $x; $x = $y . $x;", "abcabc"), ("($a, $b) = ('one', 'two'); $x = $b . $a;", "twoone"),
  ("$x = $y || $z // 'c'; $x .= 0 || 'd'; $x .= '' // 'e';", "cd"), ("$x = 'a' if 0; $x = 'b' unless $x;", "b"),
  ("$x = defined $y ? 'yes' : 'no'; $x .= !$y && 'not';", "nonot"), ("$x = 2 <= 10 && '2' ne '10' ? 'less' : 'more';", "less"),
  ("$x = lc 'A' . 'B'; $x .= uc('c') . length 'four' . 'x';", "abC5"),
  ("if (0) { $x = 'a'; } elsif ('b') { $x = 'b'; } else { $x = 'c'; }", "b"),
  ("for my $i (1, 2, 3) { $x .= $i; } $x = $_ . $x foreach ('a', 'b');", "ba123"),
  ("push @l, 'a', 'b'; unshift @l, 'c'; $x = shift(@l) . pop @l; $x .= join('-', 'x', @l);", "cbx-a"),
  (r"$_ = 'thesis.tex'; s/\.tex$//; $x = $_; ($y = 'a/b.tex') =~ s{.*/}{}; $x .= $y; $x =~ s/E/3/gi;", "th3sisb.t3x"),
  (r#"$x = 'no'; if ('draft-1' =~ /^(\w+)-(\d)$/) { $x = "$2$1"; } $x .= 'x' !~ /y/;"#, "1draft1"),
  ("sub twice { my ($one, $other) = @_; return $other if $one eq 'b'; return $one . $one; } $x = twice('b', 'c') . twice('a');", "caa"),
  ("sub count { my $n = shift; $x .= $n; count(@_) if @_; } count('a', 'b', 'c'); $x .= 'd' if defined &count;", "abcd"),
  ("sub last_one { my $y = 'a'; $y . 'b' } $x = last_one();", "ab"),
  ("$y = 'out'; { local $y = 'in'; $x = $y; } $x .= $y; do { $x .= 'done' }; $x = undef unless $x;", "inoutdone"),
  (r"use File::Basename; $x = basename('a/b.tex', '.tex') . dirname('a/b.tex') . (fileparse('c/d.tex', qr/\.[^.]*/))[2];", "ba.tex"),
  ("$x = 'a'; # 'b';\n\n$x .= # 'c'\n  'd'; $x .= '#'; $x .= 'e' if (1 and not 0);", "ad#e"),
  ("$ENV{ONE} = 'a'; my $name = 'ONE'; $x = \"$ENV{ONE}$ENV{$name}\" . ($ENV{'TWO'} // 'b');", "aab")]

/-- What takes long to follow, or never ends. -/
def hard : List String := [
  "$x .= 'word' . $x;\n", "$x = 'a' if 1 && ", "(", "{", "\"$x\" . ", "sub f { f(); f(); } f(); ",
  "$x = glob('*{a,b}*{a,b}*{a,b}*{a,b}*');\n",
  "$x = 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa' =~ /^(a+)+\\1c$/;\n", "push @a, 'x', @a; ", "add_cus_dep('a', 'b', 0, 'f'); ",
  "my ", "for (1, 2, 3, 4, 5, 6, 7, 8, 9) { ", "if (-e 'a') { } els", "my ($a, $b) = @_; ", "$h{'a'}{", "s/a/bb/g; ", "q", "\\", "$",
  "<<A;\n", "\n"]

def all : Checks Unit := do
  for (name, text, expected) in cases do checkEq name (read text) expected
  for (text, expected) in engines do
    checkEq s!"engine: {text}" ((read text).engine?.map fun { program, line, .. } => (program, line)) expected
  checkEq "folders for a document in one of them" (read "ensure_path('TEXINPUTS', '..//', 'own');" "notes/extra.tex").inputs
    ["notes/own", "own", "//"]
  let hasPerl := (← (IO.Process.output { cmd := "perl", args := #["-v"] }).toBaseIO) matches .ok { exitCode := 0, .. }
  for (program, expected) in programs do
    checkEq s!"program: {program}" ((read s!"{program}\n$ENV\{TZ} = $x;").timeZone?.map (·.1)) (some expected)
    if hasPerl then
      let { stdout, .. } ← IO.Process.output { cmd := "perl", args := #["-e", s!"{program}\nprint $x;"] }
      checkEq "Perl has the same" stdout expected
  unless hasPerl do IO.println "     Without Perl here, nobody has checked what these programs do."
  for piece in hard do
    let text := String.join (List.replicate (90000 / piece.utf8ByteSize) piece)
    let started ← IO.monoMsNow
    discard <| IO.mkRef (read text)
    let took := (← IO.monoMsNow) - started
    check s!"90 KB of {piece.trimAscii}: {took} ms" (took < 2000)

end Tests.Latexmkrc

def main : IO UInt32 := do
  let (_, failed) ← Tests.Latexmkrc.all.run 0
  IO.println s!"{failed} failed"
  return if failed == 0 then 0 else 1
