import TypeCosts.Quad

/-!
# Examples of the table of 057c: family I

Written by `dev/genex.py` from the vectors of `type_examples.py`; `mk a a' b b' c c'` is the vector `(a + a' √d, b + b' √d, c + c' √d)`.
-/

set_option maxRecDepth 20000

namespace TypeCosts

def vI25 : List (Vec 2) := [
  mk 0 0 0 0 1 0,
  mk 0 0 1 0 (-2) 0,
  mk 0 0 1 0 (-1) 0,
  mk 0 0 1 0 0 0,
  mk 0 0 1 0 1 0,
  mk 0 0 1 0 2 0,
  mk 0 0 2 0 (-1) 0,
  mk 0 0 2 0 1 0,
  mk 1 0 (-2) 0 (-1) 0,
  mk 1 0 (-2) 0 1 0,
  mk 1 0 (-1) 0 (-2) 0,
  mk 1 0 (-1) 0 (-1) 0,
  mk 1 0 (-1) 0 0 0,
  mk 1 0 (-1) 0 1 0,
  mk 1 0 (-1) 0 2 0,
  mk 1 0 0 0 (-1) 0,
  mk 1 0 0 0 0 0,
  mk 1 0 0 0 1 0,
  mk 1 0 1 0 (-2) 0,
  mk 1 0 1 0 (-1) 0,
  mk 1 0 1 0 0 0,
  mk 1 0 1 0 1 0,
  mk 1 0 1 0 2 0,
  mk 1 0 2 0 (-1) 0,
  mk 1 0 2 0 1 0]

def rI25 (i : Fin 25) : Vec 2 := vI25.getD i 0

def nI25 (i : ℕ) : ℕ := [1118216, 16843136, 2164752, 229377, 598020, 8454720, 4260896, 344066, 655362, 2129952, 1056832, 9584644, 8126465, 17859600, 1050752, 19014152, 255, 8947976, 2101376, 4329744, 31745, 299524, 528448, 133152, 40962].getD i 0

theorem okI25 : VecOK rI25 nI25 := by decide +kernel

def tI25 : List (ℕ × ℕ × ℕ) := [(0, 3, 16), (0, 12, 20), (1, 7, 16), (2, 4, 16), (3, 15, 17), (5, 6, 16), (8, 17, 19), (9, 15, 21), (10, 13, 20), (11, 14, 20), (11, 17, 23), (12, 18, 21), (12, 19, 22), (13, 15, 24)]

def wI25 : Bool → Bool → Finset (Fin 25)
  | true, true => {8, 10, 11, 12, 15, 16} | _, _ => ∅

/-- I25: rays 16, 14 bases on 25 rays, 12 other pairs, full. -/
theorem rowI25 : IsRow (fun i => real (d := 2) (by norm_num) (rI25 i)) (tri 25 tI25) 16 16 {(true, true)} (false = true) (true = true) 14 25 12 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okI25 (f := 40) (w := wI25)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tI25_2 : List (ℕ × ℕ × ℕ) := [(0, 3, 16), (0, 12, 20), (1, 7, 16), (2, 4, 16), (3, 15, 17), (5, 6, 16), (8, 17, 19), (9, 15, 21), (10, 13, 20), (11, 14, 20), (11, 17, 23), (12, 18, 21), (12, 19, 22), (13, 15, 24)]

def wI25_2 : Bool → Bool → Finset (Fin 25)
  | false, true => {8, 10, 11, 12, 15, 16} | _, _ => ∅

/-- I25: rays 0 and 16, 14 bases on 25 rays, 12 other pairs, full. -/
theorem rowI25_2 : IsRow (fun i => real (d := 2) (by norm_num) (rI25 i)) (tri 25 tI25_2) 0 16 {(false, true)} (true = true) (true = true) 14 25 12 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okI25 (f := 40) (w := wI25_2)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tI25_3 : List (ℕ × ℕ × ℕ) := [(0, 3, 16), (0, 12, 20), (1, 7, 16), (2, 4, 16), (3, 15, 17), (5, 6, 16), (8, 17, 19), (9, 15, 21), (10, 13, 20), (11, 14, 20), (11, 17, 23), (12, 18, 21), (12, 19, 22), (13, 15, 24)]

def wI25_3 : Bool → Bool → Finset (Fin 25)
  | false, false => {8, 10, 11, 12, 15, 16} | _, _ => ∅

/-- I25: rays 0 and 3, 14 bases on 25 rays, 12 other pairs, full. -/
theorem rowI25_3 : IsRow (fun i => real (d := 2) (by norm_num) (rI25 i)) (tri 25 tI25_3) 0 3 {(false, false)} (true = true) (true = true) 14 25 12 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okI25 (f := 40) (w := wI25_3)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tI25_4 : List (ℕ × ℕ × ℕ) := [(0, 3, 16), (0, 12, 20), (1, 7, 16), (2, 4, 16), (3, 15, 17), (5, 6, 16), (8, 17, 19), (9, 15, 21), (10, 13, 20), (11, 14, 20), (11, 17, 23), (12, 18, 21), (12, 19, 22), (13, 15, 24)]

def wI25_4 : Bool → Bool → Finset (Fin 25)
  | false, true => {9, 10, 12, 14, 16, 17, 24} | true, true => {8, 10, 11, 12, 15, 16} | _, _ => ∅

/-- I25: rays 8 and 16, 14 bases on 25 rays, 12 other pairs, full. -/
theorem rowI25_4 : IsRow (fun i => real (d := 2) (by norm_num) (rI25 i)) (tri 25 tI25_4) 8 16 {(false, true), (true, true)} (false = true) (true = true) 14 25 12 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okI25 (f := 40) (w := wI25_4)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def vI29 : List (Vec 2) := [
  mk 0 0 0 0 1 0,
  mk 0 0 1 0 (-2) 0,
  mk 0 0 1 0 (-1) 0,
  mk 0 0 1 0 0 0,
  mk 0 0 1 0 1 0,
  mk 0 0 1 0 2 0,
  mk 0 0 2 0 (-1) 0,
  mk 0 0 2 0 1 0,
  mk 1 0 (-2) 0 (-1) 0,
  mk 1 0 (-2) 0 1 0,
  mk 1 0 (-1) 0 (-2) 0,
  mk 1 0 (-1) 0 (-1) 0,
  mk 1 0 (-1) 0 0 0,
  mk 1 0 (-1) 0 1 0,
  mk 1 0 (-1) 0 2 0,
  mk 1 0 0 0 (-1) 0,
  mk 1 0 0 0 0 0,
  mk 1 0 0 0 1 0,
  mk 1 0 1 0 (-2) 0,
  mk 1 0 1 0 (-1) 0,
  mk 1 0 1 0 0 0,
  mk 1 0 1 0 1 0,
  mk 1 0 1 0 2 0,
  mk 1 0 2 0 (-1) 0,
  mk 1 0 2 0 1 0,
  mk 1 0 (-1) 0 3 0,
  mk 0 0 3 0 (-4) 0,
  mk (-5) 0 (-4) 0 (-3) 0,
  mk (-5) 0 4 0 3 0]

def rI29 (i : Fin 29) : Vec 2 := vI29.getD i 0

def nI29 (i : ℕ) : ℕ := [1118216, 16843136, 2164752, 229377, 598020, 8454720, 4260896, 344066, 34209794, 136347680, 1056832, 9584644, 8126465, 17859600, 1050752, 19014152, 67109119, 8947976, 2101376, 4329744, 33586177, 299524, 528448, 268568608, 40962, 269484288, 402718720, 335544832, 243269632].getD i 0

theorem okI29 : VecOK rI29 nI29 := by decide +kernel

def tI29 : List (ℕ × ℕ × ℕ) := [(0, 3, 16), (0, 12, 20), (1, 7, 16), (2, 4, 16), (3, 15, 17), (5, 6, 16), (8, 17, 19), (9, 15, 21), (10, 13, 20), (11, 14, 20), (11, 17, 23), (12, 18, 21), (12, 19, 22), (13, 15, 24), (26, 27, 28)]

def wI29 : Bool → Bool → Finset (Fin 29)
  | false, true => {8, 10, 11, 12, 15, 16, 27} | _, _ => ∅

/-- I29: rays 25 and 16, 15 bases on 29 rays, 18 other pairs, full. -/
theorem rowI29 : IsRow (fun i => real (d := 2) (by norm_num) (rI29 i)) (tri 29 tI29) 25 16 {(false, true)} (false = true) (true = true) 15 29 18 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okI29 (f := 40) (w := wI29)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def vI31 : List (Vec 2) := [
  mk 0 0 0 0 1 0,
  mk 0 0 1 0 (-2) 0,
  mk 0 0 1 0 (-1) 0,
  mk 0 0 1 0 0 0,
  mk 0 0 1 0 1 0,
  mk 0 0 1 0 2 0,
  mk 0 0 2 0 (-1) 0,
  mk 0 0 2 0 1 0,
  mk 1 0 (-2) 0 (-1) 0,
  mk 1 0 (-2) 0 1 0,
  mk 1 0 (-1) 0 (-2) 0,
  mk 1 0 (-1) 0 (-1) 0,
  mk 1 0 (-1) 0 0 0,
  mk 1 0 (-1) 0 1 0,
  mk 1 0 (-1) 0 2 0,
  mk 1 0 0 0 (-1) 0,
  mk 1 0 0 0 0 0,
  mk 1 0 0 0 1 0,
  mk 1 0 1 0 (-2) 0,
  mk 1 0 1 0 (-1) 0,
  mk 1 0 1 0 0 0,
  mk 1 0 1 0 1 0,
  mk 1 0 1 0 2 0,
  mk 1 0 2 0 (-1) 0,
  mk 1 0 2 0 1 0,
  mk 1 0 (-1) 0 3 0,
  mk 0 0 3 0 (-4) 0,
  mk (-5) 0 (-4) 0 (-3) 0,
  mk (-5) 0 4 0 3 0,
  mk 0 0 (-3) 0 (-1) 0,
  mk 10 0 1 0 (-3) 0]

def rI31 (i : Fin 31) : Vec 2 := vI31.getD i 0

def nI31 (i : ℕ) : ℕ := [1118216, 16843136, 2164752, 229377, 598020, 8454720, 4260896, 344066, 34209794, 136347680, 1056832, 9584644, 8126465, 17859600, 1050752, 19014152, 603980031, 8947976, 2101376, 4329744, 33586177, 299524, 528448, 268568608, 40962, 1880097024, 402718720, 335544832, 243269632, 1107361792, 570425344].getD i 0

theorem okI31 : VecOK rI31 nI31 := by decide +kernel

def tI31 : List (ℕ × ℕ × ℕ) := [(0, 3, 16), (0, 12, 20), (1, 7, 16), (2, 4, 16), (3, 15, 17), (5, 6, 16), (8, 17, 19), (9, 15, 21), (10, 13, 20), (11, 14, 20), (11, 17, 23), (12, 18, 21), (12, 19, 22), (13, 15, 24), (25, 29, 30), (26, 27, 28)]

def wI31 : Bool → Bool → Finset (Fin 31)
  | true, true => {8, 10, 11, 12, 15, 16, 27, 30} | _, _ => ∅

/-- I31: rays 16 and 30, 16 bases on 31 rays, 19 other pairs, full. -/
theorem rowI31 : IsRow (fun i => real (d := 2) (by norm_num) (rI31 i)) (tri 31 tI31) 16 30 {(true, true)} (false = true) (true = true) 16 31 19 :=
  row_of _ (not_square 1 (by norm_num) (by norm_num) (by norm_num)) okI31 (f := 40) (w := wI31)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end TypeCosts
