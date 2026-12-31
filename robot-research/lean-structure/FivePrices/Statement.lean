import HigherCounts.Prices

/-!
# Five prices of shared rays (math-model 066h, lines 41 and 52): the statement

Definitions only.  `HigherCounts.CentrePrice a b s sat ρ cap`: the cost of a shared ray before the transfers is at most `cap` for ALL positions of its
second base (`α`) and of its extra neighbours (`θ i`); units of 10⁻⁷.  `a`, `b`: the numbers of shared mates in its two bases (the code `ab`); `s i`: is the
extra neighbour `i` shared?; `sat`: the additional correction of 040d for private neighbours; `ρ i`: the factor of the strength of the neighbour `i`.
`HigherCounts.Row a b m q sat cap`: the same for `m` extra neighbours of which `q` are shared, with the usual factors.
-/

namespace FivePrices

/-- **The five prices** that `HigherCounts` assumes. -/
structure Five : Prop where
  /-- line 41: code 11, `m = 1`, `q = 0`; the text has `517900 = 474500 + 43400` after the transfers -/
  eleven : HigherCounts.Row 1 1 1 0 false 474500
  /-- line 52: code 20, `m = 1`, `q = 0`; the text has `461900 = 465000 - 3100` after the transfers -/
  twenty : HigherCounts.Row 2 0 1 0 true 465000
  /-- line 52: code 20, `m = q = 1` -/
  twenty_one : HigherCounts.Row 2 0 1 1 true 470000
  /-- line 52, the special edge: the end with code 00, `m = q = 2`; the factor 20/21 for the special neighbour -/
  special_zero : HigherCounts.CentrePrice 0 0 (fun _ : Fin 2 => true) true (![20 / 21, 1]) 401500
  /-- line 52, the special edge: the end with code 20, `m = q = 1`; the factor 21/20 -/
  special_twenty : HigherCounts.CentrePrice 2 0 (fun _ : Fin 1 => true) true (fun _ => 21 / 20) 515500

end FivePrices
