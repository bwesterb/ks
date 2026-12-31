import TypeCosts.Quad

/-!
# Examples of the table of 057c: family K

Written by `dev/genex.py` from the vectors of `type_examples.py`; `mk a a' b b' c c'` is the vector `(a + a' √d, b + b' √d, c + c' √d)`.
-/

set_option maxRecDepth 20000

namespace TypeCosts

def vK29 : List (Vec 31) := [
  mk 0 0 0 0 1 0,
  mk 0 0 1 0 (-2) 0,
  mk 0 0 1 0 (-1) 0,
  mk 0 0 1 0 1 0,
  mk 0 0 1 0 2 0,
  mk 0 0 2 0 (-1) 0,
  mk 0 0 2 0 1 0,
  mk 1 0 (-2) 0 (-2) 0,
  mk 1 0 (-2) 0 0 0,
  mk 1 0 (-2) 0 2 0,
  mk 1 0 (-1) 0 0 0,
  mk 1 0 0 0 0 0,
  mk 1 0 1 0 0 0,
  mk 1 0 2 0 (-2) 0,
  mk 1 0 2 0 0 0,
  mk 1 0 2 0 2 0,
  mk 2 0 (-2) 0 (-1) 0,
  mk 2 0 (-2) 0 1 0,
  mk 2 0 (-1) 0 (-2) 0,
  mk 2 0 (-1) 0 0 0,
  mk 2 0 (-1) 0 2 0,
  mk 2 0 1 0 (-2) 0,
  mk 2 0 1 0 0 0,
  mk 2 0 1 0 2 0,
  mk 2 0 2 0 (-1) 0,
  mk 2 0 2 0 1 0,
  mk (-4) 1 (-8) 2 5 0,
  mk (-11) 4 18 (-2) 20 (-5),
  mk (-560) 90 180 (-20) (-470) 80]

def rK29 (i : Fin 29) : Vec 31 := vK29.getD i 0

def nK29 (i : ℕ) : ℕ := [4742400, 33622080, 34952, 10756, 16910368, 8652816, 3147778, 22020100, 14680065, 38010888, 50335745, 127, 197633, 8978440, 1835009, 2752516, 8400898, 2134032, 33571360, 67166209, 151011520, 268599616, 897, 74016, 1049744, 263682, 403177472, 336592896, 203423744].getD i 0

theorem okK29 : VecOK rK29 nK29 := by decide +kernel

def tK29 : List (ℕ × ℕ × ℕ) := [(0, 8, 22), (0, 10, 12), (0, 14, 19), (1, 6, 11), (2, 3, 11), (4, 5, 11), (7, 20, 24), (9, 18, 25), (13, 16, 23), (15, 17, 21), (26, 27, 28)]

def wK29 : Bool → Bool → Finset (Fin 29)
  | false, true => {7, 8, 9, 10, 11, 13, 14, 15, 26} | true, false => {0, 1, 2, 4, 9, 13, 20, 21, 26} | _, _ => ∅

/-- K29: rays 0 and 11, 11 bases on 29 rays, 28 other pairs, full. -/
theorem rowK29 : IsRow (fun i => real (d := 31) (by norm_num) (rK29 i)) (tri 29 tK29) 0 11 {(false, true), (true, false)} (true = true) (true = true) 11 29 28 :=
  row_of _ (not_square 5 (by norm_num) (by norm_num) (by norm_num)) okK29 (f := 40) (w := wK29)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end TypeCosts
