import Std.Data.HashMap

/-! Commands that most people who write LaTeX know. -/

namespace Latex

/-- A command or an environment that can be typed. -/
structure Command where
  /-- Such as `\frac` or `\begin{align}`. -/
  name : String
  /-- What is typed after it, such as `{}{}`. A star or `[]` can be left out. -/
  arguments : String := ""
  /-- The character that it prints, if it stands for one. -/
  prints : String := ""
deriving Repr, BEq, Inhabited

namespace Command

def isEnvironment (command : Command) : Bool := command.name.endsWith "}"

/-- Reads a line such as `\sqrt[]{}` or `\begin{tabular}[]{}`, in which a character can follow that the command prints. -/
def ofLine (line : String) : Command :=
  let (typed, prints) := match line.splitOn " " with
    | [typed, prints] => (typed, prints)
    | _ => (line, "")
  let isEnvironment := typed.startsWith "\\begin{" && !typed.startsWith "\\begin{}"
  let name := if isEnvironment then (typed.takeWhile (· != '}')).copy ++ "}"
    else "\\" ++ ((typed.drop 1).takeWhile Char.isAlpha).copy
  { name, arguments := (typed.drop name.length).copy, prints }

/-- The arguments that cannot be left out. -/
def needed (command : Command) : Nat := (command.arguments.splitOn "{}").length - 1

end Command

/-- The most common ones come first. -/
private def list : String := r"\begin{}
\end{}
\section{}
\subsection{}
\cite{}
\ref{}
\label{}
\item
\textbf{}
\emph{}
\textit{}
\frac{}{}
\includegraphics{}
\caption{}
\begin{equation}
\begin{itemize}
\begin{figure}
\begin{enumerate}
\begin{align}
\begin{align*}
\begin{table}
\begin{tabular}{}
\begin{abstract}
\begin{document}
\begin{center}
\begin{equation*}
\begin{theorem}
\begin{proof}
\begin{lemma}
\begin{definition}
\begin{cases}
\begin{pmatrix}
\begin{bmatrix}
\begin{minipage}{}
\begin{description}
\begin{quote}
\begin{verbatim}
\begin{lstlisting}
\begin{gather}
\begin{multline}
\begin{split}
\begin{aligned}
\begin{array}{}
\begin{matrix}
\begin{subfigure}{}
\begin{figure*}
\begin{table*}
\begin{gather*}
\begin{subequations}
\begin{corollary}
\begin{proposition}
\begin{remark}
\begin{example}
\begin{algorithm}
\begin{algorithmic}
\begin{tikzpicture}
\begin{frame}
\begin{columns}
\begin{column}{}
\begin{block}{}
\begin{thebibliography}{}
\begin{appendices}
\begin{landscape}
\begin{longtable}{}
\begin{tabularx}{}{}
\begin{multicols}{}
\begin{vmatrix}
\begin{flushleft}
\begin{flushright}
\begin{quotation}
\begin{titlepage}
\alpha α
\beta β
\sum ∑
\int ∫
\left
\right
\mathbb{}
\mathbf{}
\mathcal{}
\mathrm{}
\text{}
\eqref{}
\cref{}
\Cref{}
\autoref{}
\pageref{}
\nameref{}
\citep{}
\citet{}
\parencite{}
\textcite{}
\autocite{}
\footcite{}
\nocite{}
\citeauthor{}
\citeyear{}
\footnote{}
\url{}
\href{}{}
\hyperref[]{}
\usepackage{}
\documentclass{}
\newcommand{}{}
\renewcommand{}{}
\newtheorem{}{}
\newenvironment{}{}{}
\DeclareMathOperator{}{}
\DeclarePairedDelimiter{}{}{}
\title{}
\author{}
\date{}
\maketitle
\tableofcontents
\input{}
\include{}
\includeonly{}
\bibliography{}
\bibliographystyle{}
\addbibresource{}
\printbibliography
\bibitem{}
\appendix
\chapter{}
\part{}
\subsubsection{}
\paragraph{}
\subparagraph{}
\centering
\hline
\toprule
\midrule
\bottomrule
\cmidrule{}
\cline{}
\multicolumn{}{}{}
\multirow{}{}{}
\addlinespace
\sqrt{} √
\infty ∞
\partial ∂
\nabla ∇
\leq ≤
\geq ≥
\neq ≠
\approx ≈
\equiv ≡
\sim ∼
\simeq ≃
\cong ≅
\propto ∝
\cdot ⋅
\times ×
\pm ±
\mp ∓
\div ÷
\in ∈
\notin ∉
\ni ∋
\subset ⊂
\subseteq ⊆
\supset ⊃
\supseteq ⊇
\subsetneq ⊊
\cup ∪
\cap ∩
\setminus ∖
\emptyset ∅
\varnothing ∅
\forall ∀
\exists ∃
\nexists ∄
\neg ¬
\land ∧
\lor ∨
\wedge ∧
\vee ∨
\to →
\rightarrow →
\leftarrow ←
\leftrightarrow ↔
\Rightarrow ⇒
\Leftarrow ⇐
\Leftrightarrow ⇔
\implies ⟹
\iff ⟺
\longrightarrow ⟶
\longleftarrow ⟵
\mapsto ↦
\longmapsto ⟼
\hookrightarrow ↪
\uparrow ↑
\downarrow ↓
\rightharpoonup ⇀
\xrightarrow{}
\gamma γ
\delta δ
\epsilon ϵ
\varepsilon ε
\zeta ζ
\eta η
\theta θ
\vartheta ϑ
\iota ι
\kappa κ
\lambda λ
\mu μ
\nu ν
\xi ξ
\pi π
\varpi ϖ
\rho ρ
\varrho ϱ
\sigma σ
\varsigma ς
\tau τ
\upsilon υ
\phi ϕ
\varphi φ
\chi χ
\psi ψ
\omega ω
\Gamma Γ
\Delta Δ
\Theta Θ
\Lambda Λ
\Xi Ξ
\Pi Π
\Sigma Σ
\Upsilon Υ
\Phi Φ
\Psi Ψ
\Omega Ω
\hat{}
\widehat{}
\bar{}
\overline{}
\underline{}
\tilde{}
\widetilde{}
\vec{}
\dot{}
\ddot{}
\overset{}{}
\underset{}{}
\overbrace{}
\underbrace{}
\stackrel{}{}
\binom{}{}
\dfrac{}{}
\tfrac{}{}
\prod ∏
\coprod ∐
\oint ∮
\iint ∬
\iiint ∭
\bigcup ⋃
\bigcap ⋂
\bigoplus ⨁
\bigotimes ⨂
\bigwedge ⋀
\bigvee ⋁
\oplus ⊕
\ominus ⊖
\otimes ⊗
\odot ⊙
\circ ∘
\bullet ∙
\star ⋆
\ast ∗
\dagger †
\ddagger ‡
\langle ⟨
\rangle ⟩
\lvert |
\rvert |
\lVert ‖
\rVert ‖
\lfloor ⌊
\rfloor ⌋
\lceil ⌈
\rceil ⌉
\mid ∣
\nmid ∤
\parallel ∥
\perp ⊥
\angle ∠
\triangle △
\top ⊤
\bot ⊥
\vdash ⊢
\models ⊨
\prec ≺
\succ ≻
\preceq ⪯
\succeq ⪰
\ll ≪
\gg ≫
\lesssim ≲
\gtrsim ≳
\leqslant ⩽
\geqslant ⩾
\ell ℓ
\hbar ℏ
\Re ℜ
\Im ℑ
\aleph ℵ
\wp ℘
\prime ′
\square □
\blacksquare ■
\checkmark ✓
\dots …
\ldots …
\cdots ⋯
\vdots ⋮
\ddots ⋱
\sin
\cos
\tan
\log
\ln
\exp
\lim
\min
\max
\sup
\inf
\det
\dim
\ker
\deg
\gcd
\arg
\Pr
\liminf
\limsup
\arcsin
\arccos
\arctan
\sinh
\cosh
\tanh
\operatorname{}
\mathfrak{}
\mathscr{}
\mathsf{}
\mathtt{}
\mathit{}
\boldsymbol{}
\bm{}
\big
\Big
\bigg
\Bigg
\bigl
\bigr
\Bigl
\Bigr
\quad
\qquad
\limits
\nolimits
\displaystyle
\textstyle
\nonumber
\notag
\tag{}
\intertext{}
\substack{}
\pmod{}
\bmod
\texttt{}
\textsc{}
\textsf{}
\textrm{}
\textsl{}
\textsuperscript{}
\textsubscript{}
\textcolor{}{}
\color{}
\definecolor{}{}{}
\tiny
\scriptsize
\footnotesize
\small
\normalsize
\large
\Large
\LARGE
\huge
\Huge
\bfseries
\itshape
\ttfamily
\sffamily
\noindent
\newline
\newpage
\clearpage
\pagebreak
\linebreak
\hspace{}
\vspace{}
\hfill
\vfill
\smallskip
\medskip
\bigskip
\today
\LaTeX
\TeX
\textwidth
\linewidth
\columnwidth
\textheight
\linespread{}
\setlength{}{}
\addtolength{}{}
\setcounter{}{}
\pagestyle{}
\thispagestyle{}
\pagenumbering{}
\geometry{}
\hypersetup{}
\graphicspath{}
\listoffigures
\listoftables
\subcaption{}
\captionof{}{}
\captionsetup{}
\resizebox{}{}{}
\scalebox{}{}
\rotatebox{}{}
\makebox{}
\mbox{}
\fbox{}
\parbox{}{}
\raisebox{}{}
\rule{}{}
\footnotemark
\footnotetext{}
\thanks{}
\and
\lstinputlisting{}
\lstinline
\lstset{}
\verb
\qty{}{}
\unit{}
\num{}
\SI{}{}
\si{}
\ang{}
\State
\If{}
\ElsIf{}
\Else
\EndIf
\For{}
\EndFor
\While{}
\EndWhile
\Return
\Require
\Ensure
\Comment{}
\Procedure{}{}
\EndProcedure
\Function{}{}
\EndFunction
\Call{}{}
\node
\draw
\path
\fill
\coordinate
\usetikzlibrary{}
\tikzset{}
\frametitle{}
\framesubtitle{}
\usetheme{}
\pause
\ce{}
\degree °
\textdegree °
\copyright ©
\S §
\P ¶
\ss ß
\textendash –
\textemdash —
\textbackslash
\textasciitilde
\glqq „
\grqq “
\enquote{}
\index{}
\printindex
\gls{}
\acrshort{}
\newacronym{}{}{}
\NewDocumentCommand{}{}{}
\providecommand{}{}
\ensuremath{}
\phantom{}
\hphantom{}
\vphantom{}
\mathring{}
\cancel{}
\boxed{}
\todo{}
\allowbreak
\nobreak
\sloppy
\raggedright
\raggedleft
\protect
\ignorespaces
\makeatletter
\makeatother"

/-- Commands that most people know, the most common ones first. -/
def common : Array Command := ((list.splitOn "\n").map .ofLine).toArray

end Latex
