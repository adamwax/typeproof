/-! Which names of files Git takes. -/

namespace Git

/-- Characters that a Mac leaves out when it compares names. -/
private def isIgnored (c : Char) : Bool :=
  let c := c.toNat
  0x200c ≤ c && c ≤ 0x200f || 0x202a ≤ c && c ≤ 0x202e || 0x206a ≤ c && c ≤ 0x206f || c == 0xfeff

/--
Whether a name leads to the folder `.git` on some computer. Git keeps its own files there, so it refuses to take such a file
out of a commit, and the whole repository could not be cloned any more. Windows leaves out dots and spaces at the end, and
what follows a colon, and it has a short name for each file. A Mac leaves out some characters.
-/
def isOwnFolder (name : String) : Bool :=
  let name := (name.toList.filter (!isIgnored ·)).map Char.toLower
  let onWindows := (name.takeWhile fun c => c != ':' && c != '\\').reverse.dropWhile (fun c => c == ' ' || c == '.') |>.reverse
  [name, onWindows].any fun name => name == ".git".toList || name == "git~1".toList

/-- What is wrong with a name in a commit. It is in bytes there, and nothing says that these are UTF-8. -/
def problemWith? (name : ByteArray) : Option String :=
  match String.fromUTF8? name with
  | none => none
  | some name =>
    if name.isEmpty || name == "." || name == ".." || name.contains '/' then some "There is a file without a proper name."
    else if isOwnFolder name then some s!"There is a file called {name}, and with that nobody could clone the project."
    else none

end Git
