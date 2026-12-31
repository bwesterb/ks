import TypeCosts.Quad

/-!
# Examples of the table of 057c: family J

Written by `dev/genex.py` from the vectors of `type_examples.py`; `mk a a' b b' c c'` is the vector `(a + a' √d, b + b' √d, c + c' √d)`.
-/

set_option maxRecDepth 20000

namespace TypeCosts

def vJ20 : List (Vec 2) := [
  mk 1 0 1 0 0 0,
  mk (-1) 0 1 0 3 0,
  mk 1 0 (-1) 0 0 0,
  mk (-1) 0 (-1) 0 3 0,
  mk 0 0 0 0 1 0,
  mk 1 0 0 0 0 0,
  mk (-1) 0 1 0 1 0,
  mk 1 0 (-1) 0 2 0,
  mk (-1) 0 (-1) 0 1 0,
  mk 1 0 1 0 2 0,
  mk 0 0 (-1) 0 1 0,
  mk 0 0 1 0 1 0,
  mk (-2) 0 (-1) 0 (-1) 0,
  mk (-2) 0 1 0 (-1) 0,
  mk 2 0 0 0 (-1) 0,
  mk (-1) 0 (-5) 0 (-2) 0,
  mk 1 0 (-5) 0 2 0,
  mk 3 0 (-3) 0 2 0,
  mk 3 0 3 0 2 0,
  mk 0 0 1 0 0 0]

def rJ20 (i : Fin 20) : Vec 2 := vJ20.getD i 0

def nJ20 (i : ℕ) : ℕ := [131286, 204801, 262937, 299012, 524325, 527376, 5249, 49217, 10756, 82180, 6240, 9504, 1096, 2306, 623232, 16520, 16898, 3, 12, 16432].getD i 0

theorem okJ20 : VecOK rJ20 nJ20 := by decide +kernel

def tJ20 : List (ℕ × ℕ × ℕ) := [(0, 1, 17), (0, 2, 4), (0, 6, 7), (2, 3, 18), (2, 8, 9), (4, 5, 19), (5, 10, 11), (6, 10, 12), (7, 14, 15), (8, 11, 13), (9, 14, 16)]

def wJ20 : Bool → Bool → Finset (Fin 20)
  | false, true => {0, 5, 8, 12, 14, 18} | true, false => {2, 5, 6, 13, 14, 17} | true, true => {4, 6, 9, 11, 15, 17, 18} | _, _ => ∅

/-- J20: rays 17 and 18, 11 bases on 20 rays, 5 other pairs, full. -/
theorem rowJ20 : IsRow (fun i => real (d := 2) (by norm_num) (rJ20 i)) (tri 20 tJ20) 17 18 {(false, true), (true, false), (true, true)} (false = true) (true = true) 11 20 5 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okJ20 (f := 40) (w := wJ20)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def vJ23 : List (Vec 65) := [
  mk 1 0 1 0 0 0,
  mk (-1) 0 1 0 3 0,
  mk 1 0 (-1) 0 0 0,
  mk (-1) 0 (-1) 0 3 0,
  mk 0 0 0 0 1 0,
  mk 1 0 0 0 0 0,
  mk (-1) 0 1 0 1 0,
  mk 1 0 (-1) 0 2 0,
  mk (-1) 0 (-1) 0 1 0,
  mk 1 0 1 0 2 0,
  mk 0 0 (-1) 0 1 0,
  mk 0 0 1 0 1 0,
  mk (-2) 0 (-1) 0 (-1) 0,
  mk (-2) 0 1 0 (-1) 0,
  mk 2 0 0 0 (-1) 0,
  mk (-1) 0 (-5) 0 (-2) 0,
  mk 1 0 (-5) 0 2 0,
  mk 3 0 (-3) 0 2 0,
  mk 3 0 3 0 2 0,
  mk 0 0 1 0 0 0,
  mk 13 1 (-5) (-1) 0 0,
  mk (-10) (-2) (-26) (-2) (-24) 0,
  mk 120 24 312 24 (-648) (-72)]

def rJ23 (i : Fin 23) : Vec 65 := vJ23.getD i 0

def nJ23 (i : ℕ) : ℕ := [131286, 204801, 262937, 299012, 1572901, 527376, 5249, 49217, 10756, 82180, 6240, 9504, 1096, 2306, 623232, 16520, 16898, 2097155, 4194316, 16432, 6291472, 5373952, 3407872].getD i 0

theorem okJ23 : VecOK rJ23 nJ23 := by decide +kernel

def tJ23 : List (ℕ × ℕ × ℕ) := [(0, 1, 17), (0, 2, 4), (0, 6, 7), (2, 3, 18), (2, 8, 9), (4, 5, 19), (5, 10, 11), (6, 10, 12), (7, 14, 15), (8, 11, 13), (9, 14, 16), (20, 21, 22)]

def wJ23 : Bool → Bool → Finset (Fin 23)
  | false, true => {0, 5, 8, 12, 14, 18, 20} | true, false => {2, 5, 6, 13, 14, 17, 20} | _, _ => ∅

/-- J23: rays 17 and 18, 12 bases on 23 rays, 8 other pairs, full. -/
theorem rowJ23 : IsRow (fun i => real (d := 65) (by norm_num) (rJ23 i)) (tri 23 tJ23) 17 18 {(false, true), (true, false)} (false = true) (true = true) 12 23 8 :=
  row_of _ (not_square 8 (by norm_num) (by norm_num) (by norm_num)) okJ23 (f := 40) (w := wJ23)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def vJ21 : List (Vec 2) := [
  mk 1 0 1 0 0 0,
  mk (-1) 0 1 0 3 0,
  mk 1 0 (-1) 0 0 0,
  mk (-1) 0 (-1) 0 3 0,
  mk 0 0 0 0 1 0,
  mk 1 0 0 0 0 0,
  mk (-1) 0 1 0 1 0,
  mk 1 0 (-1) 0 2 0,
  mk (-1) 0 (-1) 0 1 0,
  mk 1 0 1 0 2 0,
  mk 0 0 (-1) 0 1 0,
  mk 0 0 1 0 1 0,
  mk (-2) 0 (-1) 0 (-1) 0,
  mk (-2) 0 1 0 (-1) 0,
  mk 2 0 0 0 (-1) 0,
  mk (-1) 0 (-5) 0 (-2) 0,
  mk 1 0 (-5) 0 2 0,
  mk 3 0 (-3) 0 2 0,
  mk 3 0 3 0 2 0,
  mk 0 0 1 0 0 0,
  mk (-2) 0 0 0 3 0]

def rJ21 (i : Fin 21) : Vec 2 := vJ21.getD i 0

def nJ21 (i : ℕ) : ℕ := [131286, 204801, 262937, 299012, 524325, 527376, 5249, 49217, 10756, 82180, 6240, 9504, 1096, 2306, 623232, 16520, 16898, 1048579, 1048588, 1065008, 917504].getD i 0

theorem okJ21 : VecOK rJ21 nJ21 := by decide +kernel

def tJ21 : List (ℕ × ℕ × ℕ) := [(0, 1, 17), (0, 2, 4), (0, 6, 7), (2, 3, 18), (2, 8, 9), (4, 5, 19), (5, 10, 11), (6, 10, 12), (7, 14, 15), (8, 11, 13), (9, 14, 16)]

def wJ21 : Bool → Bool → Finset (Fin 21)
  | false, false => {0, 5, 8, 12, 14, 18} | _, _ => ∅

/-- J21: rays 20, 11 bases on 21 rays, 8 other pairs, full. -/
theorem rowJ21 : IsRow (fun i => real (d := 2) (by norm_num) (rJ21 i)) (tri 21 tJ21) 20 20 {(false, false)} (false = true) (true = true) 11 21 8 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okJ21 (f := 40) (w := wJ21)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tJ21_2 : List (ℕ × ℕ × ℕ) := [(0, 1, 17), (0, 2, 4), (0, 6, 7), (2, 3, 18), (2, 8, 9), (4, 5, 19), (5, 10, 11), (6, 10, 12), (7, 14, 15), (8, 11, 13), (9, 14, 16)]

def wJ21_2 : Bool → Bool → Finset (Fin 21)
  | false, false => {1, 4, 6, 9, 11, 15, 18} | false, true => {0, 5, 8, 12, 14, 18} | _, _ => ∅

/-- J21: rays 20 and 0, 11 bases on 21 rays, 8 other pairs, full. -/
theorem rowJ21_2 : IsRow (fun i => real (d := 2) (by norm_num) (rJ21 i)) (tri 21 tJ21_2) 20 0 {(false, false), (false, true)} (false = true) (true = true) 11 21 8 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okJ21 (f := 40) (w := wJ21_2)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tJ21_3 : List (ℕ × ℕ × ℕ) := [(0, 1, 17), (0, 2, 4), (0, 6, 7), (2, 3, 18), (2, 8, 9), (4, 5, 19), (5, 10, 11), (6, 10, 12), (7, 14, 15), (8, 11, 13), (9, 14, 16)]

def wJ21_3 : Bool → Bool → Finset (Fin 21)
  | false, false => {0, 5, 8, 12, 14, 18} | false, true => {2, 5, 6, 13, 14, 17} | _, _ => ∅

/-- J21: rays 20 and 17, 11 bases on 21 rays, 8 other pairs, full. -/
theorem rowJ21_3 : IsRow (fun i => real (d := 2) (by norm_num) (rJ21 i)) (tri 21 tJ21_3) 20 17 {(false, false), (false, true)} (true = true) (true = true) 11 21 8 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okJ21 (f := 40) (w := wJ21_3)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def vJ25 : List (Vec 367) := [
  mk 1 0 1 0 0 0,
  mk (-1) 0 1 0 3 0,
  mk 1 0 (-1) 0 0 0,
  mk (-1) 0 (-1) 0 3 0,
  mk 0 0 0 0 1 0,
  mk 1 0 0 0 0 0,
  mk (-1) 0 1 0 1 0,
  mk 1 0 (-1) 0 2 0,
  mk (-1) 0 (-1) 0 1 0,
  mk 1 0 1 0 2 0,
  mk 0 0 (-1) 0 1 0,
  mk 0 0 1 0 1 0,
  mk (-2) 0 (-1) 0 (-1) 0,
  mk (-2) 0 1 0 (-1) 0,
  mk 2 0 0 0 (-1) 0,
  mk (-1) 0 (-5) 0 (-2) 0,
  mk 1 0 (-5) 0 2 0,
  mk 3 0 (-3) 0 2 0,
  mk 3 0 3 0 2 0,
  mk 0 0 1 0 0 0,
  mk (-2) 0 0 0 3 0,
  mk 5 0 (-1) 0 (-9) 0,
  mk 19 1 (-7) (-1) 8 2,
  mk (-38) (-8) (-14) 4 78 6,
  mk (-5572) (-124) (-9860) (-332) (-2000) (-32)]

def rJ25 (i : Fin 25) : Vec 367 := vJ25.getD i 0

def nJ25 (i : ℕ) : ℕ := [131286, 204801, 262937, 299012, 524325, 527376, 5249, 49217, 10756, 82180, 6240, 9504, 2098248, 2306, 623232, 4210824, 16898, 3145731, 9437196, 1065008, 917504, 16912384, 25198592, 21233664, 14680064].getD i 0

theorem okJ25 : VecOK rJ25 nJ25 := by decide +kernel

def tJ25 : List (ℕ × ℕ × ℕ) := [(0, 1, 17), (0, 2, 4), (0, 6, 7), (2, 3, 18), (2, 8, 9), (4, 5, 19), (5, 10, 11), (6, 10, 12), (7, 14, 15), (8, 11, 13), (9, 14, 16), (22, 23, 24)]

def wJ25 : Bool → Bool → Finset (Fin 25)
  | false, false => {0, 5, 8, 12, 14, 18, 22} | _, _ => ∅

/-- J25: rays 20 and 21, 12 bases on 25 rays, 13 other pairs, full. -/
theorem rowJ25 : IsRow (fun i => real (d := 367) (by norm_num) (rJ25 i)) (tri 25 tJ25) 20 21 {(false, false)} (false = true) (true = true) 12 25 13 :=
  row_of _ (not_square 19 (by norm_num) (by norm_num) (by norm_num)) okJ25 (f := 40) (w := wJ25)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end TypeCosts
