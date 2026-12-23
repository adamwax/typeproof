\ProvidesClass{journal}
\LoadClass{article}
\newcommand{\subtitle}[1]{\gdef\thesubtitle{#1}}
\ExplSyntaxOn
\tl_new:N \g_journal_summary_tl
\NewDocumentEnvironment { summary } { +b } { \tl_gset:Nn \g_journal_summary_tl {#1} } { }
\keys_define:nn { journal } { phone .code:n = { \gdef \thephone {Phone~#1} } }
\cs_new_protected:Npn \journalsetup #1 { \keys_set:nn { journal } {#1} }
\cs_gset_protected:Npn \maketitle
  {
    \use:c { @title } \par
    \thesubtitle \par
    Summary:~\g_journal_summary_tl \par
    \thephone \par
  }
\ExplSyntaxOff
\def\@oddhead{A journal of tests\hfil}
