import ElevenRays.Main3
import ElevenRays.Dodecahedron

/-!
# Controls

* `exception_met`: twelve rays in the exception, with rational squared cosines and `K = ℚ(√2)`: the second class exists and the square root of section 4 can be needed.
* `different_needed`: with a repeated ray eleven labels are not enough.
* `lists`: the integer systems of 047f as typed here have the numbers of right angles given in the texts.
* `omit_met`: the hypotheses on `x` and `S` in section 6 can be met.
-/

open scoped InnerProductSpace
open TriangleRules
open CosineField hiding Congruent
open CosineField.Examples (Q mem_Q Q_le not_mem_Q)

namespace ElevenRays.Examples

/-- `(a, b)` for `a + b√2`: (0,1,r√2), (1,0,r), (1,r,0) for r = 1, -1, 2, -2. -/
def zz : Fin 12 → Fin 3 → ℤ × ℤ :=
  ![![(0, 0), (1, 0), (0, 1)], ![(0, 0), (1, 0), (0, -1)], ![(0, 0), (1, 0), (0, 2)], ![(0, 0), (1, 0), (0, -2)],
    ![(1, 0), (0, 0), (1, 0)], ![(1, 0), (0, 0), (-1, 0)], ![(1, 0), (0, 0), (2, 0)], ![(1, 0), (0, 0), (-2, 0)],
    ![(1, 0), (1, 0), (0, 0)], ![(1, 0), (-1, 0), (0, 0)], ![(1, 0), (2, 0), (0, 0)], ![(1, 0), (-2, 0), (0, 0)]]

noncomputable def co (z : ℤ × ℤ) : ℝ := z.1 + z.2 * √2

/-- Twelve rays, four in each coordinate plane. -/
noncomputable def twelve (v : Fin 12) : E := !₂[co (zz v 0), co (zz v 1), co (zz v 2)]

def dd (v w : Fin 12) : ℤ × ℤ := (∑ i, ((zz v i).1 * (zz w i).1 + 2 * ((zz v i).2 * (zz w i).2)), ∑ i, ((zz v i).1 * (zz w i).2 + (zz v i).2 * (zz w i).1))

theorem two_sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem inner_twelve (v w : Fin 12) : ⟪twelve v, twelve w⟫_ℝ = (dd v w).1 + (dd v w).2 * √2 := by
  simp only [twelve, co, dd, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linear_combination ((zz v 0).2 * (zz w 0).2 + (zz v 1).2 * (zz w 1).2 + (zz v 2).2 * (zz w 2).2 : ℝ) * two_sq

theorem table : (∀ v, (dd v v).2 = 0 ∧ 0 < (dd v v).1) ∧ (∀ v w, (dd v w).1 = 0 ∨ (dd v w).2 = 0) ∧
    ∀ v w, v ≠ w → (dd v w).1 ^ 2 + 2 * (dd v w).2 ^ 2 ≠ (dd v v).1 * (dd w w).1 := by decide +kernel

theorem norm_twelve (v : Fin 12) : ‖twelve v‖ ^ 2 = (dd v v).1 := by rw [← real_inner_self_eq_norm_sq, inner_twelve, (table.1 v).1]; simp

theorem twelve_ne (v : Fin 12) : twelve v ≠ 0 := fun h => by
  have a := norm_twelve v; have b := (table.1 v).2
  rw [h, norm_zero] at a
  have : (0 : ℝ) < (dd v v).1 := by exact_mod_cast b
  linarith

theorem cos_twelve (v w : Fin 12) : cosSq (twelve v) (twelve w) = (((dd v w).1 ^ 2 + 2 * (dd v w).2 ^ 2 : ℤ) : ℝ) / (((dd v v).1 * (dd w w).1 : ℤ) : ℝ) := by
  unfold cosSq
  rw [norm_twelve, norm_twelve, inner_twelve]
  push_cast
  congr 1
  rcases table.2.1 v w with e | e <;> rw [e] <;> push_cast
  · linear_combination ((dd v w).2 : ℝ) ^ 2 * two_sq
  · ring

theorem twelve_rays : BowTies.IsRays twelve := ⟨twelve_ne, fun v w vw r hr => by
  have := (cosSq_eq_one (twelve_ne v) (twelve_ne w)).2 ⟨r, hr⟩
  have a := (table.1 v).2; have b := (table.1 w).2
  rw [cos_twelve, div_eq_one_iff_eq (by exact_mod_cast (mul_pos a b).ne')] at this
  exact table.2.2 v w vw (by exact_mod_cast this)⟩

/-- The coordinate axes. -/
noncomputable def std : Fin 3 → E := fun i => EuclideanSpace.basisFun (Fin 3) ℝ i

theorem std_inner (i : Fin 3) (v : Fin 12) : ⟪std i, twelve v⟫_ℝ = co (zz v i) := by
  have : ⟪std i, twelve v⟫_ℝ = twelve v i := by simp [std, EuclideanSpace.inner_single_left]
  rw [this]; fin_cases i <;> rfl

theorem co_zero {z : ℤ × ℤ} (h : z = (0, 0)) : co z = 0 := by rw [h]; simp [co]

theorem co_ne {z : ℤ × ℤ} (h : z.1 = 0 ∧ z.2 ≠ 0 ∨ z.1 ≠ 0 ∧ z.2 = 0) : co z ≠ 0 := by
  have p : √(2 : ℝ) ≠ 0 := by positivity
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · simp only [co, a, Int.cast_zero, zero_add]; exact mul_ne_zero (Int.cast_ne_zero.2 b) p
  · simp only [co, b, Int.cast_zero, zero_mul, add_zero]; exact Int.cast_ne_zero.2 a

/-- One ray in each plane. -/
def pick : Fin 3 → Fin 12 := ![0, 4, 8]

theorem pick_plane (i : Fin 3) : InPlane std twelve i (pick i) := by
  have t : ∀ i, zz (pick i) i = (0, 0) ∧ ∀ j, j ≠ i → ((zz (pick i) j).1 = 0 ∧ (zz (pick i) j).2 ≠ 0 ∨ (zz (pick i) j).1 ≠ 0 ∧ (zz (pick i) j).2 = 0) := by decide +kernel
  exact ⟨by rw [std_inner]; exact co_zero (t i).1, fun j ji => by rw [std_inner]; exact co_ne ((t i).2 j ji)⟩

theorem twelve_planes : ThreePlanes std twelve := by
  have t : ∀ v, ∃ i, zz v i = (0, 0) := by decide +kernel
  exact ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal, fun v => (t v).imp fun i h => by rw [std_inner]; exact co_zero h, fun i => ⟨_, pick_plane i⟩⟩

theorem twelve_tri : SignField.tri (twelve (pick 0)) (twelve (pick 1)) (twelve (pick 2)) = √2 / 12 := by
  unfold SignField.tri
  rw [norm_twelve, norm_twelve, norm_twelve, inner_twelve, inner_twelve, inner_twelve, show dd (pick 0) (pick 1) = (0, 1) by decide +kernel, show dd (pick 1) (pick 2) = (1, 0) by decide +kernel,
    show dd (pick 2) (pick 0) = (1, 0) by decide +kernel, show dd (pick 0) (pick 0) = (3, 0) by decide +kernel, show dd (pick 1) (pick 1) = (2, 0) by decide +kernel, show dd (pick 2) (pick 2) = (2, 0) by decide +kernel]
  push_cast; ring

/-- **The exception occurs, and the square root can be needed**: twelve rays, `L = ℚ`, `[K : L] = 2`. -/
theorem exception_met : BowTies.IsRays twelve ∧ AtLeast 11 (Fin 12) ∧ ThreePlanes std twelve ∧ cosField twelve = Q ∧ (cosField twelve).relfinrank (Fields.coordField twelve) = 2 := by
  have h11 : AtLeast 11 (Fin 12) := ⟨Finset.univ, by simp⟩
  have q : cosField twelve = Q := by
    refine le_antisymm (Subfield.closure_le.2 ?_) (Q_le _)
    rintro r ⟨v, w, rfl⟩
    exact ⟨((dd v w).1 ^ 2 + 2 * (dd v w).2 ^ 2 : ℤ) / ((dd v v).1 * (dd w w).1 : ℤ), by rw [cos_twelve]; simp⟩
  obtain ⟨t2, e, -, -⟩ := field_exception twelve_rays h11 twelve_planes pick_plane
  refine ⟨twelve_rays, h11, twelve_planes, q, ?_⟩
  rw [e]
  refine degree_two t2 (fun m => ?_) (Subfield.one_mem _)
  rw [twelve_tri, q] at m
  refine not_mem_Q irrational_sqrt_two ?_
  have := Q.mul_mem m (⟨12, by simp⟩ : (12 : ℝ) ∈ Q)
  rwa [div_mul_cancel₀ _ (by norm_num)] at this

/-- **The rays must be different**: the ten rays of the dodecahedron with one of them listed twice are eleven labels, not exceptional, and not determined. -/
theorem different_needed : let f : Fin 11 → Fin 10 := fun v => if h : v.1 < 10 then ⟨v.1, h⟩ else 0
    SameCosines (dodec ∘ f) (dodec' ∘ f) ∧ ¬Congruent (dodec ∘ f) (dodec' ∘ f) ∧ ¬Exceptional (dodec ∘ f) := by
  intro f
  obtain ⟨-, -, s, n, x⟩ := ten_not_enough
  have g : ∀ v : Fin 10, ∃ w, f w = v := fun v => ⟨⟨v.1, by omega⟩, by simp [f]⟩
  refine ⟨fun v w => s _ _, fun ⟨L, h⟩ => n ⟨L, fun v => ?_⟩, fun ⟨e, h⟩ => x ⟨e, h.frame, fun v => ?_, fun i => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := g v; exact h w
  · obtain ⟨w, rfl⟩ := g v; exact h.cover w
  · obtain ⟨w, hw⟩ := h.each i; exact ⟨f w, hw⟩

/-- The number of right angles in a list. -/
def angles (L : List TwelveEquality.Ray) : ℕ := ((List.range L.length).map fun i => ((List.range i).filter fun j => TwelveEquality.orth L i j).length).sum

/-- 78, 78 and 81 right angles, as in 047c and 047f. -/
theorem lists : angles int34 = 78 ∧ angles int33 = 78 ∧ angles int35 = 81 := by decide +kernel

/-- Conway and Kochen's 31 rays, all of them: the conditions on `x` and `S` in `omit_fourteen`. -/
theorem omit_met : IsKS Exchange.Examples.ck ∧ Fintype.card (Fin 31) ≤ 31 ∧ 11 ≤ (Finset.univ : Finset (Fin 31)).card ∧ ((Finset.univ : Finset (Fin 31))ᶜ).card ≤ 14 :=
  ⟨Exchange.Examples.ck_isKS, by simp, by simp, by simp⟩

end ElevenRays.Examples
