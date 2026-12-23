import Setup.Latex

/-!
`lake exe fetch-latex` downloads LaTeX for a computer that has no TeX Live, as the first start of the server does: the packages of TeX
Live's basic scheme and the hyphenation patterns of all languages. They go to `texlive`, a folder that Git ignores. The option
`--repository URL` names another place to get them from than CTAN.
-/

def main (arguments : List String) : IO UInt32 := do
  let repository ← match arguments with
    | [] => pure Packages.ctan
    | ["--repository", url] => pure url
    | _ => IO.eprintln "Usage: fetch-latex [--repository URL]"; return 2
  let progress ← Setup.Progress.new
  try
    Setup.downloadLatex (← Setup.Folders.usual) repository progress
    progress.finish
    return 0
  catch error =>
    progress.finish
    IO.eprintln s!"LaTeX could not be downloaded: {error}"
    return 1
