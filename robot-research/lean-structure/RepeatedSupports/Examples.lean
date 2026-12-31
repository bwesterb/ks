import RepeatedSupports.YuOh
import RepeatedSupports.Field
import RepeatedSupports.Seven
import NoMatchingPartition.Examples

/-! # Controls: the hypotheses can be met, and what happens without them -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles ForcedProjections TwoBaseMatrix

namespace RepeatedSupports.Examples

/-! ### The contact test -/

/-- Equality in the case of two repeated supports: two body diagonals of the cube, `|p·q| = 1/3`, are contacts of two bases. -/
theorem body_diagonals : Blocks (real3 (yuOh 12)) (real3 (yuOh 9)) (real3 (yuOh 12)) (real3 (yuOh 9)) := by
  have h := NoMatchingPartition.Examples.two_contacts
  have R := h.1; have P := h.2
  have e0 : NoMatchingPartition.Examples.vecs NoMatchingPartition.Examples.m8 0 = real3 (yuOh 12) := by
    ext i; fin_cases i <;> simp [NoMatchingPartition.Examples.vecs, NoMatchingPartition.Examples.m8, real3, yuOh]
  have e1 : NoMatchingPartition.Examples.vecs NoMatchingPartition.Examples.m8 1 = real3 (yuOh 9) := by
    ext i; fin_cases i <;> simp [NoMatchingPartition.Examples.vecs, NoMatchingPartition.Examples.m8, real3, yuOh]
  rw [← e0, ← e1]
  exact ⟨_, _, fun i => R.ne_zero _, fun i => R.ne_zero _, P.f_base, P.g_base, (P.one_edge 0 0).2 ⟨rfl, rfl⟩, (P.u.2 _ P.u.1).2 rfl,
    (P.v.2 _ P.v.1).2 rfl, (P.w.2 _ P.w.1).2 rfl, (P.z.2 _ P.z.1).2 rfl⟩

/-- So `cand_impossible` needs that the contacts lie in one colouring: the body diagonals 12 and 9 are Yu-Oh rays and all four contacts. -/
theorem one_colouring_needed : ∃ a b : Fin 13, a ≠ b ∧ Blocks (real3 (yuOh a)) (real3 (yuOh b)) (real3 (yuOh a)) (real3 (yuOh b)) :=
  ⟨12, 9, by decide, body_diagonals⟩

/-- The sign of `q·t` matters: `p = (1,0,0)`, `q = (1,2,0)` and `t = (1,-1,0)` with `q·t = -1`: possible.  (With `|q·t|` in place of `q·t` the
left side of (1) would be 1.) -/
theorem negative_case : Blocks (real3 ![1, 0, 0]) (real3 ![1, 2, 0]) (real3 ![1, 0, 0]) (real3 ![1, -1, 0]) := by
  refine obtuse ?_ ?_ ?_ (diff_real (by decide) (by decide)) (diff_real (by decide) (by decide)) <;> rw [dt_real] <;>
    simp [dt]

/-- `p = (1,0,0)`, `q = (1,2,0)` and `t = (1,1,0)` with `q·t = 3`, coplanar: impossible, the left side of (1) is 3. -/
theorem positive_case : ¬Blocks (real3 ![1, 0, 0]) (real3 ![1, 2, 0]) (real3 ![1, 0, 0]) (real3 ![1, 1, 0]) :=
  bad_three (by decide) (by decide)

/-- **The table of section 4**, for `a, b, c, d` = rays 0, 7, 5, 9, in integers: `η² ≤ 2` for every choice of the repeated support, with
equality for some, and `R² = D²/(4P)` with `(D², P)` = `(1,1)`, `(1,2)`, `(1,2)`, `(1,4)`, that is `|R| = 1/2`, `1/(2√2)`, `1/(2√2)`, `1/4`. -/
theorem table :
    (∀ p ∈ [0, 7, 5, 9], ∀ q ∈ [0, 7, 5, 9], ∀ t ∈ [0, 7, 5, 9], p ≠ q → p ≠ t → q ≠ t →
      dt (yuOh q) (yuOh t) * dt (yuOh p) (yuOh p) ≤ 2 * (dt (yuOh p) (yuOh q) * dt (yuOh p) (yuOh t))) ∧
    (∀ T ∈ [((0 : Fin 13), (7 : Fin 13), (5 : Fin 13), (1 : ℤ)), (0, 7, 9, 2), (0, 5, 9, 2), (7, 5, 9, 4)],
      dd (yuOh T.1) (yuOh T.2.1) (yuOh T.2.2.1) ^ 2 = 1 ∧
      dt (yuOh T.1) (yuOh T.2.1) * dt (yuOh T.1) (yuOh T.2.2.1) * dt (yuOh T.2.1) (yuOh T.2.2.1) = T.2.2.2) := by decide

/-! ### Seven outsiders: both cases have placements by rays, all eleven rays different -/

def supA : Fin 4 → Fin 3 → ℤ := ![![0, 1, 0], ![-1, 1, -2], ![-1, -2, 0], ![1, 0, -1]]
def posA : Fin 7 → Fin 3 → ℤ := ![![-1, 0, 0], ![1, -1, -1], ![2, -1, -1], ![-1, -1, -1], ![1, 1, 0], ![0, 0, 1], ![0, 1, -1]]

def supB : Fin 4 → Fin 3 → ℤ := ![![-1, 0, 1], ![-1, 1, 1], ![-1, 1, 2], ![0, -1, 2]]
def posB : Fin 7 → Fin 3 → ℤ := ![![0, -1, 0], ![0, -1, 1], ![1, 1, 0], ![-1, 1, -1], ![0, 1, 1], ![0, 0, 1], ![1, 0, 0]]

theorem par_free {n m : ℕ} {a : Fin n → Fin 3 → ℤ} {c : Fin m → Fin 3 → ℤ} (h0 : ∀ i, dt (a i) (a i) ≠ 0)
    (h : ∀ i j, dt (a i) (c j) ^ 2 ≠ dt (a i) (a i) * dt (c j) (c j)) (i : Fin n) (j : Fin m) : Different (real3 (a i)) (real3 (c j)) :=
  diff_real (h0 i) (h i j)

theorem caseA_exists : CaseA (real3 (supA 0)) (real3 (supA 1)) (real3 (supA 2)) (real3 (supA 3)) (fun i => real3 (posA i)) := by
  have D := par_free (a := supA) (c := posA) (by decide) (by decide)
  have N : ∀ i, dt (posA i) (posA i) ≠ 0 := by decide
  refine ⟨fun i => real3_ne (N i), fun i => ⟨D _ _, D _ _, D _ _, D _ _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [dt_real] <;> exact_mod_cast (by decide)

theorem caseB_exists : CaseB (real3 (supB 0)) (real3 (supB 1)) (real3 (supB 2)) (real3 (supB 3)) (fun i => real3 (posB i)) := by
  have D := par_free (a := supB) (c := posB) (by decide) (by decide)
  have N : ∀ i, dt (posB i) (posB i) ≠ 0 := by decide
  refine ⟨fun i => real3_ne (N i), fun i => ⟨D _ _, D _ _, D _ _, D _ _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [dt_real] <;> exact_mod_cast (by decide)

/-- The labels of the examples are different rays. -/
theorem labels_different : (∀ i j, i ≠ j → Different (real3 (supA i)) (real3 (supA j))) ∧ ∀ i j, i ≠ j → Different (real3 (supB i)) (real3 (supB j)) := by
  have h1 : ∀ i j, i ≠ j → dt (supA i) (supA j) ^ 2 ≠ dt (supA i) (supA i) * dt (supA j) (supA j) := by decide
  have h2 : ∀ i j, i ≠ j → dt (supB i) (supB j) ^ 2 ≠ dt (supB i) (supB i) * dt (supB j) (supB j) := by decide
  have n1 : ∀ i, dt (supA i) (supA i) ≠ 0 := by decide
  have n2 : ∀ i, dt (supB i) (supB i) ≠ 0 := by decide
  exact ⟨fun i j h => diff_real (n1 i) (h1 i j h), fun i j h => diff_real (n2 i) (h2 i j h)⟩

/-- In `five_points` nonsingularity is needed: the form `(a·x)(c·x)` (two lines) and `(a·x)(d·x)` vanish on a whole line. -/
theorem nonsingular_needed : ∃ A B : Form, (∀ x y, A x y = A y x) ∧ (∀ x y, B x y = B y x) ∧
    (∀ x : E, x 0 = 0 → A x x = 0 ∧ B x x = 0) ∧ ¬∃ l : ℝ, ∀ x y, B x y = l * A x y := by
  let F : Fin 3 → Form := fun i => LinearMap.mk₂ ℝ (fun x y => x 0 * y i + x i * y 0) (fun x x' y => by simp; ring) (fun c x y => by simp; ring)
    (fun x y y' => by simp; ring) (fun c x y => by simp; ring)
  have ap : ∀ i x y, F i x y = x 0 * y i + x i * y 0 := fun i x y => rfl
  refine ⟨F 1, F 2, fun x y => by rw [ap, ap]; ring, fun x y => by rw [ap, ap]; ring, fun x hx => by rw [ap, ap, hx]; simp, ?_⟩
  rintro ⟨l, h⟩
  have := h !₂[1, 0, 1] !₂[1, 0, 1]
  rw [ap, ap] at this
  norm_num at this

end RepeatedSupports.Examples
