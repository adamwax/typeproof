import Tex.Files

/-!
# The program `repstopdf`

LaTeX's package `epstopdf` runs it for every figure in EPS, and then includes the PDF that it writes.
-/

namespace Tex

/-- Makes a PDF with `convert`, which can read fonts by the names of their files. It gets the contents of an EPS file and
answers with those of a PDF or a reason why there is none. The file goes where `--outfile=` says, or else has the name of the
figure with another extension. -/
def repstopdf (convert : (String → IO (Option ByteArray)) → ByteArray → IO (Except String ByteArray)) : Program :=
    fun files arguments => do
  let (options, names) := arguments.partition (·.startsWith "-")
  let [name] := names | return some "leantex Warning: repstopdf needs the name of one figure."
  let fails (reason : String) := return some s!"leantex Warning: {name} was not converted to PDF: {reason}."
  let some eps ← files.read name | fails "there is no such file"
  match ← convert files.read eps with
  | .error reason => fails reason
  | .ok pdf =>
    let output := (options.findSome? (·.dropPrefix? "--outfile=")).map (·.copy)
    files.write (output.getD ((System.FilePath.mk name).withExtension "pdf").toString) pdf
    return none

end Tex
