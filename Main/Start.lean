/-!
`lake exe start` makes the page for the browser, as far as it has changed, and then runs Typeproof. It takes the options of `typeproof`.
-/

/-- Runs one of this project's programs in this terminal until it ends. -/
def run (program : String) (arguments : Array String := #[]) : IO UInt32 := do
  let path : System.FilePath := ".lake" / "build" / "bin" / program
  (← IO.Process.spawn { cmd := path.toString, args := arguments }).wait

def main (arguments : List String) : IO UInt32 := do
  unless arguments.contains "--help" || arguments.contains "--version" do
    let code ← run "build-web"
    unless code == 0 do return code
  run "typeproof" arguments.toArray
