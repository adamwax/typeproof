/-! Packages, classes and bibliography styles that many documents use, and what they are for. -/

namespace Latex

private def described (list : String) : Array (String × String) :=
  ((list.splitOn "\n").map fun line =>
    let name := (line.takeWhile (· != ' ')).copy
    (name, (line.drop (name.length + 1)).copy)).toArray

/-- The most common ones come first. -/
def packages : Array (String × String) := described "amsmath Formulas
graphicx Pictures
hyperref Links in the PDF
amssymb Mathematical symbols
geometry Size of the page and its margins
amsthm Theorems and proofs
xcolor Colours
booktabs Lines for tables
inputenc Encoding of the source
fontenc Encoding of the fonts
babel Languages and hyphenation
cleveref References that say what they refer to
caption Look of captions
subcaption Figures made of several parts
natbib Citations by author and year
biblatex Bibliographies, made with Biber
enumitem Look of lists
tikz Drawings
microtype Finer spacing of letters
siunitx Numbers and units
mathtools More for formulas
listings Program code
algorithm Algorithms that float like figures
algpseudocode Pseudocode
algorithm2e Algorithms, in another style
float Figures that stay where they are
multirow Table cells over several rows
array More kinds of table columns
tabularx Tables of a given width
longtable Tables over several pages
url Addresses that can break
fancyhdr Headers and footers
setspace Space between lines
parskip Space between paragraphs
csquotes Quotation marks for each language
bm Bold symbols in formulas
amsfonts Fonts for formulas
lipsum Sample text
todonotes Notes of what is left to do
pgfplots Plots of data and functions
wrapfig Figures with text around them
placeins Figures that stay in their section
titlesec Look of headings
tocloft Look of the table of contents
appendix Appendices
multicol Several columns
pdfpages Pages of other PDFs
rotating Turned figures and tables
pdflscape Wide pages
authblk Authors and where they work
abstract Look of the abstract
footmisc Look of footnotes
threeparttable Tables with notes
makecell Line breaks in table cells
colortbl Colours in tables
lineno Line numbers
xspace Space after commands
soul Highlighted and spaced out text
ulem Underlined and crossed out text
cancel Crossed out terms in formulas
mathrsfs Script letters in formulas
dsfont Double-struck letters
bbm Blackboard bold letters
stmaryrd Symbols for computer science
esint More integral signs
physics Notation for physics
braket Bra-ket notation
mhchem Chemical formulas
chemfig Drawings of molecules
nicefrac Slanted fractions
textcomp More symbols for text
eurosym The euro sign
pifont Check marks and other signs
fontawesome5 Icons
lmodern Latin Modern fonts
mathptmx Times, also in formulas
newtxtext Times
newtxmath Times in formulas
mathpazo Palatino, also in formulas
newpxtext Palatino
newpxmath Palatino in formulas
helvet Helvetica
courier Courier
libertine Linux Libertine fonts
stix2 STIX fonts
glossaries Glossaries and acronyms
acronym Acronyms
nomencl Lists of symbols
makeidx An index
imakeidx An index, without other programs
varioref References that say on which page
xr References to other documents
subfiles Parts that can be compiled on their own
standalone Drawings that can be compiled on their own
import Files that bring others from their folder
datetime2 Dates and times
xurl Addresses that can break anywhere
breqn Formulas that break into lines
empheq Boxes and braces around formulas
thmtools Theorems, with less writing
tikz-cd Commutative diagrams
circuitikz Circuits
forest Trees
pgfgantt Gantt charts
tcolorbox Coloured boxes
mdframed Frames that break across pages
framed Frames and shaded boxes
fancyvrb Text shown as it is typed
comment Parts that are left out
blindtext Sample text with headings
adjustbox Boxes that are scaled or trimmed
ragged2e Ragged text that is hyphenated
changepage Other margins for a part
epigraph Quotations at the start of chapters
lettrine Large first letters
paralist Lists inside paragraphs
tabularray Tables, in another way
arydshln Dashed lines in tables
diagbox Table cells split by a diagonal
dcolumn Table columns aligned at the point
cite Sorted numbers for citations
etoolbox Tools for writing commands
xparse Commands with all kinds of arguments
calc Sums of lengths
ifthen Conditions
bookmark Bookmarks in the PDF
subfig Figures made of several parts, older
changes Marks for what was changed"

def classes : Array (String × String) := described "article Papers
report Longer papers with chapters
book Books
beamer Slides
letter Letters
IEEEtran Papers for the IEEE
acmart Papers for the ACM
amsart Papers for the AMS
elsarticle Papers for Elsevier
llncs Papers for Springer's lecture notes
revtex4-2 Papers for the APS and AIP
scrartcl Papers, with the look of KOMA-Script
scrreprt Longer papers, with the look of KOMA-Script
scrbook Books, with the look of KOMA-Script
memoir Books, with many settings
standalone A single drawing or formula
exam Exams
moderncv A CV
tikzposter Posters
amsbook Books for the AMS
extarticle Papers in more sizes of type
apa7 Papers in the style of the APA
minimal Nothing but text"

def bibliographyStyles : Array (String × String) := described "plain Numbers, sorted by author
unsrt Numbers, in the order of the citations
alpha Short names such as Knu84, sorted
abbrv Numbers, with short first names
plainnat Like plain, for natbib
unsrtnat Like unsrt, for natbib
abbrvnat Like abbrv, for natbib
apalike Author and year, much like the APA
IEEEtran The style of the IEEE
IEEEtranN The style of the IEEE, for natbib
ieeetr Numbers, much like the IEEE
ACM-Reference-Format The style of the ACM
acm Numbers, much like the ACM
siam Numbers, much like SIAM
amsplain Numbers, for the AMS
amsalpha Short names, for the AMS
elsarticle-num Numbers, for Elsevier
elsarticle-harv Author and year, for Elsevier
splncs04 The style of Springer's lecture notes
apsrev4-2 The style of the APS
agsm Author and year, as in Harvard
chicago Author and year, as in Chicago"

end Latex
