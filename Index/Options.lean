/-!
# Options
-/

namespace Index

/-- The options that decide about the finished index. -/
structure Options where
  /-- With `-c`, blanks around keys do not count, and several in a row are one. -/
  compressesBlanks : Bool := false
  /-- With `-l`, blanks in keys do not count for their order. -/
  ignoresBlanks : Bool := false
  /-- With `-r`, pages that follow each other are only joined where the author marked a range. -/
  joinsPages : Bool := true
  /-- With `-g`, words are in the order of German dictionaries, and numbers come after them. -/
  isGerman : Bool := false
  /-- With `-L`, words are in the order of the locale. Here this is always the one of C, which is that of the bytes. -/
  usesLocale : Bool := false
  /-- With `-T`, words are in the order of the locale, too, and headings are for Thai. -/
  isThai : Bool := false

end Index
