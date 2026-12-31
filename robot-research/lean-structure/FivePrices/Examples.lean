import FivePrices.Main

/-!
# Controls

How sharp the prices are on the grid: at one grid point the bound with the tables exceeds `cap - δ` for every branch and for every matching, so with these
tables no run could prove `cap - δ`.  And the checker refuses a bound that is 1000 smaller, with the same stream.
-/

namespace FivePrices

open AngleTables

set_option maxRecDepth 100000

/-- `768` times the value at the second base `d`, the moving blockers `e`, for the matching `o` and the branches `bt`, plus `cap - (value)`: larger than `768 (cap - δ)`. -/
def above (t : Task) (δ d : ℕ) (e : List ℤ) : Bool :=
  t.mats.all fun o => (List.range (4 ^ e.length)).all fun bt =>
    decide (t.cap + o.2 < 768 * δ + (t.sem.massL t.dat t.base.cs d (fun i => e.getD i 0) + 768 * Sem.Gsum t.dat t.sem t.base.cs bt (fun i => e.getD i 0) d + t.sem.cst t.dat d
      + 768 * t.sem.Xs (fpt t.a t.sd d) (fun i => e.getD i 0) o.1))

/-- Line 41: less than 185 of 474500 is left. -/
theorem sharp_eleven : above rB 185 164 [274] = true := by decide +kernel
/-- Code 20, `q = 0`: less than 310 of 465000 is left. -/
theorem sharp_twenty : above rN 310 192 [192] = true := by decide +kernel
/-- Code 20, `q = 1`: less than 1075 of 470000 is left. -/
theorem sharp_twenty_one : above rQ 1075 192 [192] = true := by decide +kernel
/-- The special edge, code 20: less than 115 of 515500 is left. -/
theorem sharp_special_twenty : above rS 115 192 [192] = true := by decide +kernel
/-- The special edge, code 00: less than 530 of 401500 is left. -/
theorem sharp_special_zero : above rZ 530 143 [649, 262] = true := by decide +kernel

/-- With a bound 1000 smaller the last piece of the run for code 20 is refused. -/
theorem refused : { rN with cap := rN.cap - 768000 }.prog [188, 189, 190, 191, 192] [(0, 0, 10)] 0x408ffffff000000000000000001000407000001ff000000000000000000040700000000000001ff00000000000000000405000c0800000408000000000001ffffffff000000000407000000000000000001ff00000004070000040800000000000000000001ffff00140500000000 = false := by decide +kernel
theorem accepted : rN.prog [188, 189, 190, 191, 192] [(0, 0, 10)] 0x408ffffff000000000000000001000407000001ff000000000000000000040700000000000001ff00000000000000000405000c0800000408000000000001ffffffff000000000407000000000000000001ff00000004070000040800000000000000000001ffff00140500000000 = true := by decide +kernel

/-- Without the deductions the bound for code 20, `q = 0`, exceeds 465000 on the grid: they are needed. -/
theorem need_deductions : above { rN with ded := false } 0 192 [192] = true := by decide +kernel
/-- The same for the special edge. -/
theorem need_deductions' : above { rS with ded := false } 0 192 [192] = true := by decide +kernel

/-- The positions of the fixed blockers. -/
theorem fixed : fpt 2 0 5 = [0, 384] ∧ fpt 1 1 5 = [0, 5] ∧ fpt 1 2 5 = [0, 389] ∧ fpt 0 0 5 = [] := by decide

end FivePrices
