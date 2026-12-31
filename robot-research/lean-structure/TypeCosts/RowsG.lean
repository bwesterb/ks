import TypeCosts.Quad

/-!
# Examples of the table of 057c: family G

Written by `dev/genex.py` from the vectors of `type_examples.py`; `mk a a' b b' c c'` is the vector `(a + a' √d, b + b' √d, c + c' √d)`.
-/

set_option maxRecDepth 20000

namespace TypeCosts

def vG32 : List (Vec 5) := [
  mk 1 0 0 0 0 0,
  mk 0 0 0 1 0 0,
  mk 0 0 0 0 1 0,
  mk 1 0 0 1 1 0,
  mk 0 0 0 (-1) 5 0,
  mk 1 0 0 0 (-1) 0,
  mk (-5) 0 0 1 0 0,
  mk (-5) 0 0 2 (-5) 0,
  mk (-1) 0 0 0 (-1) 0,
  mk 0 0 0 1 2 0,
  mk 1 0 0 (-1) (-1) 0,
  mk (-1) 0 0 (-1) 1 0,
  mk (-2) 0 0 (-1) 0 0,
  mk 0 0 0 (-1) (-5) 0,
  mk 0 0 0 (-2) 5 0,
  mk 1 0 0 1 2 0,
  mk (-5) 0 0 2 5 0,
  mk 5 0 0 2 (-5) 0,
  mk 5 0 0 (-2) 0 0,
  mk 5 0 0 1 0 0,
  mk (-1) 0 0 2 (-2) 0,
  mk 1 0 0 (-1) (-3) 0,
  mk (-1) 0 0 1 (-2) 0,
  mk 1 0 0 0 (-3) 0,
  mk (-2) 0 0 (-1) 1 0,
  mk 3 0 0 (-1) 1 0,
  mk (-3) 0 0 (-1) (-1) 0,
  mk (-1) 0 0 (-2) 3 0,
  mk 1 0 0 1 (-3) 0,
  mk (-2) 0 0 (-1) (-4) 0,
  mk 1 0 0 0 2 0,
  mk 2 0 0 (-1) (-1) 0,
  mk 4 0 0 1 (-2) 0,
  mk 2 0 0 0 (-1) 0,
  mk (-3) 0 0 0 (-1) 0,
  mk 2 0 0 (-2) (-1) 0,
  mk 6 0 0 1 1 0]

def rG32 (i : Fin 37) : Vec 5 := vG32.getD i 0

def nG32 (i : ℕ) : ℕ := [25110, 26851934501, 790595, 240, 70934070281, 394, 268470284, 4297069096, 199714, 147585, 68720132368, 74048, 327812, 51382273, 33281, 8896135232, 201332992, 570427136, 553652228, 34366030852, 9126813696, 17335582848, 8659697664, 17280532482, 3257147392, 25337856, 2160132112, 17718902784, 19327385664, 8725594112, 49408901122, 1426063376, 35433480320, 1615888386, 413138946, 5369233408, 1040].getD i 0

theorem okG32 : VecOK rG32 nG32 := by decide +kernel

def tG32 : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (1, 23, 34), (1, 30, 33), (2, 12, 18), (3, 5, 7), (4, 26, 31), (6, 15, 28), (8, 10, 17), (8, 11, 16), (13, 24, 25), (19, 21, 22), (20, 29, 33), (21, 27, 34), (24, 30, 31)]

def wG32 : Bool → Bool → Finset (Fin 37)
  | false, true => {0, 6, 7, 8, 18, 19, 20, 25, 26, 30, 34} | _, _ => ∅

/-- G32: rays 4 and 19, 14 bases on 32 rays, 34 other pairs, more geometric bases. -/
theorem rowG32 : IsRow (fun i => real (d := 5) (by norm_num) (rG32 i)) (tri 37 tG32) 4 19 {(false, true)} (false = true) (false = true) 14 32 34 :=
  row_of _ (not_square 2 (by norm_num) (by norm_num) (by norm_num)) okG32 (f := 40) (w := wG32)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tG32_2 : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (1, 23, 34), (1, 30, 33), (2, 12, 18), (3, 5, 7), (4, 26, 31), (6, 15, 28), (8, 10, 17), (8, 11, 16), (13, 24, 25), (19, 21, 22), (20, 29, 33), (21, 27, 34), (24, 30, 31)]

def wG32_2 : Bool → Bool → Finset (Fin 37)
  | false, true => {0, 6, 7, 8, 18, 19, 20, 25, 26, 30, 34} | _, _ => ∅

/-- G32: rays 10 and 19, 14 bases on 32 rays, 34 other pairs, more geometric bases. -/
theorem rowG32_2 : IsRow (fun i => real (d := 5) (by norm_num) (rG32 i)) (tri 37 tG32_2) 10 19 {(false, true)} (true = true) (false = true) 14 32 34 :=
  row_of _ (not_square 2 (by norm_num) (by norm_num) (by norm_num)) okG32 (f := 40) (w := wG32_2)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def tG33 : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (1, 23, 34), (1, 30, 33), (2, 12, 18), (3, 5, 7), (4, 10, 36), (4, 26, 31), (6, 15, 28), (8, 10, 17), (8, 11, 16), (13, 24, 25), (19, 21, 22), (20, 29, 33), (21, 27, 34), (24, 30, 31)]

def wG33 : Bool → Bool → Finset (Fin 37)
  | true, true => {0, 6, 7, 8, 18, 19, 20, 25, 26, 30, 34, 36} | _, _ => ∅

/-- G33: rays 19 and 36, 15 bases on 33 rays, 33 other pairs, more geometric bases. -/
theorem rowG33 : IsRow (fun i => real (d := 5) (by norm_num) (rG32 i)) (tri 37 tG33) 19 36 {(true, true)} (false = true) (false = true) 15 33 33 :=
  row_of _ (not_square 2 (by norm_num) (by norm_num) (by norm_num)) okG32 (f := 40) (w := wG33)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end TypeCosts
