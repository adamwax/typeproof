namespace Collab

/-- A place that `\ref` can lead to. -/
structure Label where
  name : String
  /-- What has the label, as the source calls it, such as `section`, `figure` or `theorem`. -/
  kind : String
  /-- Its heading or caption, the source of its formula, or how it begins. It is as readers see it, unless it has commands that
  only their definitions explain. Then it is source, with a backslash in it. -/
  title : String
  /-- The line of the label, counted from zero. -/
  line : Nat
deriving Repr, DecidableEq, Inhabited

/-- An entry of a bibliography, which `\cite` can name. -/
structure Publication where
  key : String
  /-- The last names of its authors. -/
  author : String
  title : String
  year : String
deriving Repr, DecidableEq, Inhabited

/-- What a command stands for that someone has defined. -/
structure Meaning where
  /-- With its backslash. -/
  name : String
  /-- How many arguments it takes, up to nine. In `body`, they are `#1` and so on. -/
  parameters : Nat
  /-- What the first argument is if it is left out. Then it is written in brackets. -/
  default : Option String
  body : String
deriving Repr, DecidableEq, Inhabited

/-- How many words readers find in something, by where they are. -/
structure WordCount where
  text : Nat := 0
  abstract : Nat := 0
  headings : Nat := 0
  captions : Nat := 0
  footnotes : Nat := 0
  tables : Nat := 0
deriving Repr, DecidableEq, Inhabited

/-- What there is to know about a file for those who write in others of the same project. -/
structure FileIndex where
  labels : List Label := []
  publications : List Publication := []
  /-- The commands and environments that it defines, with their arguments as they are typed, such as `\norm[]{}` and
  `\begin{remark}{}`. -/
  commands : List String := []
  /-- How often it uses each command, such as `\norm`, and each environment, such as `\begin{remark}`. -/
  uses : List (String × Nat) := []
  /-- What short commands stand for that it defines. -/
  meanings : List Meaning := []
  /-- How many words it has itself, without the files that it reads. -/
  words : WordCount := {}
  /-- The program that it asks to be compiled with, in a comment for editors. -/
  program : Option String := none
  /-- The dictionary for the language that it says it is in itself, in such a comment, too. -/
  language : Option String := none
  /-- The dictionary for the main language that it chooses for the document. -/
  mainLanguage : Option String := none
  /-- The files that it reads, as it calls them, and the dictionary for each if the language has changed before it. -/
  reads : List (String × Option String) := []
deriving Repr, DecidableEq, Inhabited

end Collab
