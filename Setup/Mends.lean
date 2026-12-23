/-!
# What LaTeX mends in packages of others
-/

namespace Setup

/-- The file in which LaTeX mends packages of others. It reads this at the end of the format. -/
def firstAid : String := "latex2e-first-aid-for-external-files.ltx"

/--
What LaTeX reads in place of that file: what is mended in addition, and then the file itself, which TeX still finds by the name
of its folder.

RevTeX reads the columns of a table with a copy of old code from the package `array`. That copy does not keep TeX from expanding
`\@endpbox`, which ends a cell of several lines, before the table is set. Since LaTeX has a conditional in it that TeX must not expand in
vertical mode, a table with such cells only gives errors there or never ends. This keeps TeX from expanding it, but only from the first
such table on, so that all documents that TeX Live can set come out the same.

Since 2026, a theorem that shares the counter of another one gets a name of its own for it from LaTeX. The package `thmtools` has given it
that name by then, and tells LaTeX that the theorem shares the counter of its own name. An author can do the same after `\newcounter`.
LaTeX has an error for this, because the name is taken. But it already stands for the right counter, so nothing is left to do.
The package `aliascnt` replaces LaTeX's command, so this has to come again after it. For names that the package has given itself, its command
still has something to do.
-/
def mends : String := r"\ExplSyntaxOn
\AddToHook {begindocument} [leantex] {
  \cs_if_exist:NT \@mkpream@relax {
    \tl_if_in:NnT \color@endgroup {\@endpefalse} {
      \g@addto@macro \@mkpream@relax {
        \mode_if_vertical:T {
          \tl_if_in:NnT \@endpbox {\color@endgroup} {
            \def \@endpbox {\leantex@endpbox}
            \let \ar@align@mcell \relax } } } } } }
\protected \def \leantex@endpbox {\leantex@tell \@endpbox}
\def \leantex@tell {
  \global \let \leantex@tell \relax
  \g@addto@macro \@mkpream@relax {\let \@endpbox \relax \let \ar@align@mcell \relax}
  \GenericWarning {} {
    leantex~Warning:~TeX~Live~2025~and~later~fail~at~this~table.~This~line~below~\string\documentclass\space helps:~
    \string\makeatletter\string\appdef\string\@mkpream@relax{\string\let\string\@endpbox\string\relax
    \string\let\string\ar@align@mcell\string\relax}\string\makeatother } }
\def \leantex@newcounteralias #1#2 {
  \bool_lazy_all:nF { {\str_if_eq_p:ee {#1} {#2}} {\cs_if_exist_p:c {c@#1}} {! \cs_if_exist_p:c {AC@cnt@#1}} } {
    \leantex@counteralias {#1} {#2} } }
\def \leantex@mendaliases {
  \bool_lazy_and:nnT {\cs_if_exist_p:N \newcounteralias} {! \cs_if_eq_p:NN \newcounteralias \leantex@newcounteralias} {
    \let \leantex@counteralias \newcounteralias
    \let \newcounteralias \leantex@newcounteralias } }
\leantex@mendaliases
\AddToHook {package/aliascnt/after} [leantex] {\leantex@mendaliases}
\ExplSyntaxOff
\@input{firstaid/" ++ firstAid ++ "}
"

end Setup
