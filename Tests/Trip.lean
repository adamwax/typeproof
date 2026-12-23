import Tests.TripSupport

/-!
Knuth's trip test. `tripman.tex` says how to run it and which differences are allowed.

    lake exe fetch-references                  downloads the test to `references`
    lake exe test-trip [REFERENCES [OUTPUT]]   runs it, and writes what TeX produced to `OUTPUT`
-/

open Tests Trip

def main (arguments : List String) : IO UInt32 := do
  let knuth := (← referenceFolder arguments) / "knuth"
  let results ← runTwice config knuth "trip" ["", "\\input trip"] [" &trip  trip "]
  if let _ :: output :: _ := arguments then results.write output "trip"
  runTests (compareTrip knuth results)
