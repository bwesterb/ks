import TypeCosts.Quad

/-!
# Examples of the table of 057c: family P

Written by `dev/genex.py` from the vectors of `type_examples.py`; `mk a a' b b' c c'` is the vector `(a + a' √d, b + b' √d, c + c' √d)`.
-/

set_option maxRecDepth 20000

namespace TypeCosts

def vP16 : List (Vec 2) := [
  mk 0 0 0 0 1 0,
  mk 0 0 1 0 0 (-1),
  mk 0 0 1 0 (-1) 0,
  mk 0 0 1 0 0 0,
  mk 0 0 1 0 1 0,
  mk 0 0 1 0 0 1,
  mk 0 0 0 1 (-1) 0,
  mk 0 0 0 1 1 0,
  mk 1 0 0 (-1) (-1) 0,
  mk 1 0 0 (-1) 0 0,
  mk 1 0 0 (-1) 1 0,
  mk 1 0 (-1) 0 0 (-1),
  mk 1 0 (-1) 0 0 0,
  mk 1 0 (-1) 0 0 1,
  mk 1 0 0 0 0 (-1),
  mk 1 0 0 0 (-1) 0,
  mk 1 0 0 0 0 0,
  mk 1 0 0 0 1 0,
  mk 1 0 0 0 0 1,
  mk 1 0 1 0 0 (-1),
  mk 1 0 1 0 0 0,
  mk 1 0 1 0 0 1,
  mk 1 0 0 1 (-1) 0,
  mk 1 0 0 1 0 0,
  mk 1 0 0 1 1 0,
  mk 0 1 (-1) 0 (-1) 0,
  mk 0 1 (-1) 0 0 0,
  mk 0 1 (-1) 0 1 0,
  mk 0 1 0 0 (-1) 0,
  mk 0 1 0 0 1 0,
  mk 0 1 1 0 (-1) 0,
  mk 0 1 1 0 0 0,
  mk 0 1 1 0 1 0]

def rP16 (i : Fin 33) : Vec 2 := vP16.getD i 0

def nP16 (i : ℕ) : ℕ := [2224099848, 16843136, 4328587280, 805814273, 1208025092, 4260928, 2164768, 598018, 2151809026, 7516192769, 2164293664, 537927744, 3670017, 269486208, 4966055944, 16909320, 255, 4227336, 1375731720, 538972288, 14337, 268963904, 67240224, 234881025, 67142658, 4303618052, 29360129, 1082146832, 2367496, 542728, 134480400, 1793, 33571332].getD i 0

theorem okP16 : VecOK rP16 nP16 := by decide +kernel

def tP16 : List (ℕ × ℕ × ℕ) := [(0, 3, 16), (0, 9, 31), (0, 12, 20), (0, 23, 26), (1, 7, 16), (2, 4, 16), (2, 25, 32), (3, 14, 29), (3, 15, 17), (3, 18, 28), (4, 27, 30), (5, 6, 16), (8, 17, 22), (10, 15, 24), (11, 13, 20), (12, 19, 21)]

def wP16 : Bool → Bool → Finset (Fin 33)
   | _, _ => ∅

/-- P16: rays 0 and 1, 16 bases on 33 rays, 24 other pairs, full. -/
theorem rowP16 : IsRow (fun i => real (d := 2) (by norm_num) (rP16 i)) (tri 33 tP16) 0 1 ∅ (false = true) (true = true) 16 33 24 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okP16 (f := 40) (w := wP16)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tP13 : List (ℕ × ℕ × ℕ) := [(0, 3, 16), (0, 9, 31), (0, 23, 26), (1, 7, 16), (2, 25, 32), (3, 14, 29), (3, 18, 28), (4, 27, 30), (5, 6, 16), (8, 17, 22), (10, 15, 24), (11, 13, 20), (12, 19, 21)]

def wP13 : Bool → Bool → Finset (Fin 33)
   | _, _ => ∅

/-- P13: rays 0 and 1, 13 bases on 33 rays, 33 other pairs, more geometric bases. -/
theorem rowP13 : IsRow (fun i => real (d := 2) (by norm_num) (rP16 i)) (tri 33 tP13) 0 1 ∅ (false = true) (false = true) 13 33 33 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okP16 (f := 40) (w := wP13)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tP12 : List (ℕ × ℕ × ℕ) := [(0, 3, 16), (0, 23, 26), (1, 7, 16), (2, 25, 32), (3, 14, 29), (3, 18, 28), (4, 27, 30), (5, 6, 16), (8, 17, 22), (10, 15, 24), (11, 13, 20), (12, 19, 21)]

def wP12 : Bool → Bool → Finset (Fin 33)
  | false, false => {1, 2, 3, 6, 10, 12, 13, 22, 23, 30} | _, _ => ∅

/-- P12: rays 0 and 9, 12 bases on 32 rays, 32 other pairs, more geometric bases. -/
theorem rowP12 : IsRow (fun i => real (d := 2) (by norm_num) (rP16 i)) (tri 33 tP12) 0 9 {(false, false)} (true = true) (false = true) 12 32 32 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okP16 (f := 40) (w := wP12)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tP10 : List (ℕ × ℕ × ℕ) := [(1, 7, 16), (2, 25, 32), (3, 14, 29), (3, 18, 28), (4, 27, 30), (5, 6, 16), (8, 17, 22), (10, 15, 24), (11, 13, 20), (12, 19, 21)]

def wP10 : Bool → Bool → Finset (Fin 33)
  | false, false => {1, 2, 6, 10, 14, 17, 19, 20, 28, 30} | _, _ => ∅

/-- P10: rays 0, 10 bases on 29 rays, 28 other pairs, more geometric bases. -/
theorem rowP10 : IsRow (fun i => real (d := 2) (by norm_num) (rP16 i)) (tri 33 tP10) 0 0 {(false, false)} (false = true) (false = true) 10 29 28 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okP16 (f := 40) (w := wP10)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tP10_2 : List (ℕ × ℕ × ℕ) := [(1, 7, 16), (2, 25, 32), (3, 14, 29), (3, 18, 28), (4, 27, 30), (5, 6, 16), (8, 17, 22), (10, 15, 24), (11, 13, 20), (12, 19, 21)]

def wP10_2 : Bool → Bool → Finset (Fin 33)
  | false, false => {2, 5, 7, 8, 11, 12, 14, 15, 28, 30} | false, true => {1, 2, 6, 10, 14, 17, 19, 20, 28, 30} | _, _ => ∅

/-- P10: rays 0 and 1, 10 bases on 29 rays, 28 other pairs, more geometric bases. -/
theorem rowP10_2 : IsRow (fun i => real (d := 2) (by norm_num) (rP16 i)) (tri 33 tP10_2) 0 1 {(false, false), (false, true)} (false = true) (false = true) 10 29 28 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okP16 (f := 40) (w := wP10_2)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tP10_3 : List (ℕ × ℕ × ℕ) := [(1, 7, 16), (2, 25, 32), (3, 14, 29), (3, 18, 28), (4, 27, 30), (5, 6, 16), (8, 17, 22), (10, 15, 24), (11, 13, 20), (12, 19, 21)]

def wP10_3 : Bool → Bool → Finset (Fin 33)
  | false, false => {1, 2, 6, 10, 14, 17, 19, 20, 28, 30} | false, true => {1, 2, 3, 6, 10, 12, 13, 22, 27} | _, _ => ∅

/-- P10: rays 0 and 3, 10 bases on 29 rays, 28 other pairs, more geometric bases. -/
theorem rowP10_3 : IsRow (fun i => real (d := 2) (by norm_num) (rP16 i)) (tri 33 tP10_3) 0 3 {(false, false), (false, true)} (true = true) (false = true) 10 29 28 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okP16 (f := 40) (w := wP10_3)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end TypeCosts
