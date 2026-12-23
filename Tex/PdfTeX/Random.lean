/-!
# Random numbers

`\pdfuniformdeviate` and `\pdfnormaldeviate` use the generator of METAFONT, and section numbers are those of `mf.web`.
A fraction is an integer in units of 2⁻²⁸.
-/

namespace Tex.PdfTex

private def one : Int := 0x10000000

/-- §145. The last 55 fractions of the sequence in which `x n` is `x (n - 55) - x (n - 24)` modulo 1. -/
structure Randoms where
  values : Array Int := #[]
  /-- How many of `values` have not been used; the last ones are used first. -/
  unused : Nat := 0
deriving Inhabited

namespace Randoms

/-- §146 -/
private def refill (values : Array Int) : Randoms :=
  let values := (55).fold (init := values) fun k _ values =>
    values.set! k ((values[k]! - values[if k < 24 then k + 31 else k - 24]!) % one)
  { values, unused := 54 }

/-- §150. Starts the sequence that belongs to a seed. -/
partial def ofSeed (seed : Int) : Randoms :=
  let warmUp (randoms : Randoms) : Randoms := refill randoms.values
  warmUp (warmUp (warmUp { values := fill 0 (reduce seed.natAbs) 1 (Array.replicate 55 0) }))
where
  reduce (n : Int) : Int := if n < one then n else reduce (n / 2)
  fill (i : Nat) (j k : Int) (values : Array Int) : Array Int :=
    if i == 55 then values else fill (i + 1) k ((j - k) % one) (values.set! (i * 21 % 55) k)

/-- §149. Takes the next fraction. -/
private def next (randoms : Randoms) : Int × Randoms :=
  let randoms := if randoms.unused == 0 then { refill randoms.values with unused := 55 } else randoms
  let randoms := { randoms with unused := randoms.unused - 1 }
  (randoms.values[randoms.unused]!, randoms)

/-- The integer nearest to `n / d`. -/
private def rounded (n d : Int) : Int := if n < 0 then -((2 * -n + d) / (2 * d)) else (2 * n + d) / (2 * d)

/-- §151. A number between 0 and `x`, but not `x`. -/
def uniform (randoms : Randoms) (x : Int) : Int × Randoms :=
  let (r, randoms) := randoms.next
  let size := rounded (x.natAbs * r) one
  (if size == x.natAbs then 0 else if x > 0 then size else -size, randoms)

/-- §129. 2²⁷ · ln (1 / (1 - 2⁻ᵏ)) for `k` up to 13. From there on it is 2²⁷⁻ᵏ. -/
private def specialLogs : Array Int :=
  #[0, 93032640, 38612034, 17922280, 8662214, 4261238, 2113709, 1052693, 525315, 262400, 131136, 65552, 32772, 16385]

/-- §132. 2²⁴ · ln (x / 2¹⁶) for a positive `x`. -/
private partial def logarithm (x : Int) : Int := double x (1302456956 + 4 - 100) (27595 + 6553600)
where
  double (x y z : Int) : Int :=
    if x < 4 * one then double (2 * x) (y - 93032639) (z - 48782) else reduce x (y + z / 0x10000) 2
  reduce (x y : Int) (k : Nat) : Int :=
    if x <= 4 * one + 4 then y / 8 else subtract x y ((x - 1) / 2 ^ k + 1) k
  subtract (x y z : Int) (k : Nat) : Int :=
    if x < 4 * one + z then subtract x y ((z + 1) / 2) (k + 1)
    else reduce (x - z) (y + specialLogs.getD k (2 ^ (27 - k))) k

/-- §152. A number from the normal distribution with mean 0 and standard deviation 2¹⁶. -/
partial def normal (randoms : Randoms) : Int × Randoms :=
  let (r, randoms) := randoms.next
  let x := rounded (112429 * (r - one / 2)) one
  let (u, randoms) := randoms.next
  if x.natAbs >= u then normal randoms
  else
    let x := rounded (x * one) u
    if 1024 * (139548960 - logarithm u) < x * x then normal randoms else (x, randoms)

end Randoms

end Tex.PdfTex
