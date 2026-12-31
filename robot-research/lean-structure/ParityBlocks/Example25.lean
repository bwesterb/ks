import ParityBlocks.Colour
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational

/-!
# The twenty-five rays (057zzay, section 5)

READ THIS.  `twentyFive`.  Coordinates `p + q √7` with whole numbers `p, q`, as in the text (`binary_example.py`), common factors divided out except at the seeds; the form is `6 x x' + 2 y y' + z z'`, that is the usual
dot after the scaling `(√6, √2, 1)`.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace ParityBlocks

/-- Whole numbers `p + q √7`. -/
abbrev Z7 := ℤ × ℤ
noncomputable def v7 (z : Z7) : ℝ := z.1 + z.2 * √7
def mul7 (z w : Z7) : Z7 := (z.1 * w.1 + 7 * (z.2 * w.2), z.1 * w.2 + z.2 * w.1)

theorem v7_mul (z w : Z7) : v7 (mul7 z w) = v7 z * v7 w := by
  have s : √7 * √7 = 7 := Real.mul_self_sqrt (by norm_num)
  simp only [v7, mul7]; push_cast; linear_combination -(z.2 * w.2 : ℝ) * s
theorem v7_add (z w : Z7) : v7 (z + w) = v7 z + v7 w := by simp only [v7, Prod.fst_add, Prod.snd_add]; push_cast; ring
theorem v7_scale (k : ℤ) (z : Z7) : v7 (k * z.1, k * z.2) = k * v7 z := by simp only [v7]; push_cast; ring

theorem v7_zero {z : Z7} : v7 z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have irr : Irrational √7 := by have := (show Nat.Prime 7 by norm_num).irrational_sqrt; exact_mod_cast this
    have q : z.2 = 0 := by
      by_contra q
      refine irr ⟨-z.1 / z.2, ?_⟩
      have q' : (z.2 : ℝ) ≠ 0 := by exact_mod_cast q
      push_cast; rw [div_eq_iff q']; simp only [v7] at h; linarith
    have p : z.1 = 0 := by simp only [v7, q] at h; push_cast at h; simpa using h
    exact Prod.ext p q
  · rintro rfl; simp [v7]

/-- The coordinates. -/
def coord25 : Fin 25 → Fin 3 → Z7 :=
  ![![(1, 0), (0, 0), (0, 0)],
    ![(1, 0), (-4, 0), (4, 0)],
    ![(0, 0), (1, 0), (0, 0)],
    ![(0, 0), (0, 0), (1, 0)],
    ![(1, 0), (0, 0), (-1, 1)],
    ![(1, 0), (0, 0), (-1, -1)],
    ![(-1, 0), (2, 1), (0, 0)],
    ![(1, 0), (-2, 1), (0, 0)],
    ![(1, 0), (0, -1), (-1, -1)],
    ![(-1, 0), (-1, -1), (1, 1)],
    ![(1, 0), (0, 1), (-1, 1)],
    ![(-1, 0), (-1, 1), (1, -1)],
    ![(3, 1), (1, 1), (4, 0)],
    ![(-1, 0), (2, -1), (7, 1)],
    ![(-2, 1), (-3, 0), (2, 2)],
    ![(1, 0), (-2, -1), (-7, 1)],
    ![(0, 0), (1, 0), (2, 0)],
    ![(-1, -1), (2, 0), (-2, 0)],
    ![(-3, 0), (-1, -1), (1, 1)],
    ![(-2, 1), (4, 0), (-7, 3)],
    ![(0, -4), (0, 1), (0, 8)],
    ![(-2, -1), (4, 0), (-7, -3)],
    ![(2, 0), (4, 0), (5, 0)],
    ![(3, -1), (-7, -1), (4, 4)],
    ![(8, 3), (-7, -2), (-8, -4)]]

/-- `6 x x' + 2 y y' + z z'`. -/
def dot7 (v w : Fin 25) : Z7 :=
  let a := mul7 (coord25 v 0) (coord25 w 0); let b := mul7 (coord25 v 1) (coord25 w 1); let c := mul7 (coord25 v 2) (coord25 w 2)
  (6 * a.1, 6 * a.2) + ((2 * b.1, 2 * b.2) + c)

/-- **The rays.** -/
noncomputable def rays25 (v : Fin 25) : E := !₂[√6 * v7 (coord25 v 0), √2 * v7 (coord25 v 1), v7 (coord25 v 2)]

theorem dot25 (v w : Fin 25) : ⟪rays25 v, rays25 w⟫_ℝ = v7 (dot7 v w) := by
  have s6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [inner3]; simp only [rays25, dot7, v7_add, v7_scale, v7_mul]
  simp
  linear_combination (v7 (coord25 v 0) * v7 (coord25 w 0)) * s6 + (v7 (coord25 v 1) * v7 (coord25 w 1)) * s2

/-- All right angles. -/
def near25 (v w : Fin 25) : Bool := near sixteen v w || (v == 16 && (w == 0 || w == 1)) || (w == 16 && (v == 0 || v == 1))

set_option maxRecDepth 100000

theorem dots25 : ∀ v w : Fin 25, v ≠ w → (dot7 v w = 0 ↔ near25 v w = true) := by decide +kernel
theorem iff25 (v w : Fin 25) (vw : v ≠ w) : ⟪rays25 v, rays25 w⟫_ℝ = 0 ↔ near25 v w = true := by rw [dot25, v7_zero]; exact dots25 v w vw
theorem real25 : RealRays rays25 := rays_of iff25 (by decide +kernel) (by decide +kernel)
theorem adj25 (v w : Fin 25) : (orthGraph rays25).Adj v w ↔ near25 v w = true := by
  constructor
  · exact fun k => (iff25 v w k.1).1 k.2
  · intro k
    have : ∀ v, near25 v v = false := by decide +kernel
    have vw : v ≠ w := fun e => by rw [e, this] at k; exact absurd k (by decide)
    exact ⟨vw, (iff25 v w vw).2 k⟩

theorem table25 : Table sixteen near25 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok25 : ∀ s ∈ branch near25 sixteen [], (∀ t ∈ sixteen, (s.toFinset ∩ t.toFinset).card = 1) ∧ ∀ v ∈ s, ∀ w ∈ s, near25 v w = false := by decide +kernel
theorem num25 : ((found sixteen near25).filter fun S => 0 ∉ S ∧ 1 ∉ S).card = 14 ∧ ((found sixteen near25).filter fun S => 0 ∈ S ∧ 1 ∈ S).card = 4 := by decide +kernel
theorem boundary_sixteen : boundary (fam sixteen) = {0, 1} := by
  ext v; rw [mem_boundary]; revert v; decide +kernel
theorem card_sixteen : (fam sixteen).card = 16 := by decide +kernel

/-- Two rays that are the boundary of an even number of bases agree in every colouring. -/
theorem agree {V : Type} [DecidableEq V] {T : Finset (Finset V)} {S : Finset V} (h : ∀ t ∈ T, (S ∩ t).card = 1) {v w : V} (vw : v ≠ w) (b : boundary T = {v, w}) (e : Even T.card) : v ∈ S ↔ w ∈ S := by
  have := (parity h).2 e
  rw [b] at this
  by_cases h1 : v ∈ S <;> by_cases h2 : w ∈ S <;> simp [h1, h2, inter_insert_of_mem, inter_insert_of_notMem, inter_singleton_of_mem, inter_singleton_of_notMem] at this ⊢

/-- **057zzay, section 5.** -/
theorem twentyFive : TwentyFive := by
  have e := colourings_eq table25 adj25 ok25
  refine ⟨rays25, real25, ?_, ?_, ?_, ?_, ?_, ?_, fun v w vw => ?_, clique_iff table25 adj25, boundary_sixteen, ?_, fun S hS => ?_, ?_, ?_⟩
  · exact ext3 (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7])
  · exact ext3 (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7])
  · exact ext3 (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7])
  · exact ext3 (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7]; ring)
  · exact ext3 (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7])
  · exact ext3 (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7]) (by simp [rays25, coord25, v7])
  · rw [iff25 v w vw]; simp [near25, or_assoc]
  · have n0 := norm_pos_iff.2 (real25.1 0); have n1 := norm_pos_iff.2 (real25.1 1)
    rw [div_eq_iff (mul_pos n0 n1).ne']
    have h : (3 * |⟪rays25 0, rays25 1⟫_ℝ|) ^ 2 = (‖rays25 0‖ * ‖rays25 1‖) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, dot25, dot25, dot25, ← v7_mul, pow_two (v7 _), ← v7_mul]
      have := v7_scale 9 (mul7 (dot7 0 1) (dot7 0 1)); push_cast at this
      norm_num
      rw [← this]; congr 1
    have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h
    linarith
  · exact agree (T := fam sixteen) (fun t ht => hS.1 t ((clique_iff table25 adj25 t).2 ht)) (by decide) boundary_sixteen (by rw [card_sixteen]; decide)
  · rw [count_part e]; exact num25.1
  · rw [count_part e]; exact num25.2

end ParityBlocks
