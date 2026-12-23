import Tex.Files

/-!
# The program `kpsewhich`

Packages run it to know whether there is a file, or how TeX Live is configured.
-/

namespace Tex

/-- The value of a variable. Packages have an answer of their own for those without one, such as the language of the
system. -/
private def setting (name : String) : String := if name == "max_print_line" then "79" else ""

/-- What to print for each argument: the value of a variable, or the name of a file if there is one. The other options say
where and how to look for files, which makes no difference here. -/
private def answers (files : FileAccess) : List String → IO (List String)
  | [] => return []
  | "--var-value" :: name :: rest | "-var-value" :: name :: rest => return setting name :: (← answers files rest)
  | argument :: rest => do
    let more ← answers files rest
    if argument.startsWith "-" then
      let value? := (argument.dropPrefix? "--var-value=").or (argument.dropPrefix? "-var-value=")
      return (value?.map (setting ·.copy)).toList ++ more
    let found? ← [argument, s!"{argument}.tex"].findM? fun name => return (← files.read name).isSome
    return found?.toList ++ more

/-- Prints the name of each file that the job can read, where TeX Live's program prints its path. -/
def kpsewhich : Program := fun files arguments => do
  let lines ← answers files arguments
  files.write standardOutput (String.join (lines.map (· ++ "\n"))).toUTF8
  return none

end Tex
