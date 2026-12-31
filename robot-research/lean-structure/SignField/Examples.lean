import SignField.Main
import SignField.FrameSigns
import OneFailure.Examples

/-!
# Controls

* `exists_deletion`: in a ray-critical system a deletion colouring exists for every ray; `ck_hypotheses`: Conway and Kochen (31 rays) satisfy every hypothesis of `deletion_colouring`.
* `ck_one_root`: there all 66 selections with one missed base give at most one square root, without 064g.
* `start36_one_root`: 36 rays: `S` alone does not reach every ray, the second case of the exact test, without 064g.
* `colourable_no_zero`: for a colourable set of rays `zero_label` is false.
* `touching`, `apart_needed`: two frames that touch; without "not on the same line" the contact law is false.
* `six_degree` (in `SixRays.lean`): six selected rays with degree four, so 049l is sharp.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs
open Exchange.Examples (ck ck_isKS)

namespace SignField.Examples

/-- In a ray-critical system every ray has a deletion colouring. -/
theorem exists_deletion {V : Type} [Fintype V] {x : V → E} (hc : OneCut.RayCritical x) (v : V) : ∃ S, DeletionColouring (orthGraph x) S v := by
  classical
  obtain ⟨S, vS, hi, hm⟩ := hc.needed v
  refine ⟨S, vS, hi, fun a b c h av bv cv => ?_⟩
  obtain ⟨w, hw, wS⟩ := hm {a, b, c} (SimpleGraph.mem_cliqueFinset_iff.2 (clique_of_base h)) (by simp [Ne.symm av, Ne.symm bv, Ne.symm cv])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  exacts [Or.inl wS, Or.inr (Or.inl wS), Or.inr (Or.inr wS)]

/-- **The hypotheses of the theorem can be met**: Conway and Kochen, 31 rays, with a ray in as few bases as possible and a deletion colouring there. -/
theorem ck_hypotheses : OneCut.RayCritical ck ∧ Fintype.card (Fin 31) ≤ 31 ∧ ∃ v S, (∀ w, mult (orthGraph ck) v ≤ mult (orthGraph ck) w) ∧ DeletionColouring (orthGraph ck) S v := by
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (mult (orthGraph ck)) ⟨0, Finset.mem_univ _⟩
  obtain ⟨S, hS⟩ := exists_deletion TenDetermine.Controls.ck_critical v
  exact ⟨TenDetermine.Controls.ck_critical, by simp, v, S, fun w => hv w (Finset.mem_univ _), hS⟩

/-- **Conway and Kochen, no hypothesis**: for every selection that misses one base `F = E`, at most one square root. -/
theorem ck_one_root {S : Set (Fin 31)} {F : Fin 3 → Fin 31} (h : IsOneFailure (orthGraph ck) S F) :
    cosField ck = signField (partField ck S) ck S ∧ OneRoot (partField ck S) (cosField ck) := field_of_alone ck_isKS h (OneFailure.ConwayKochen.alone h)

/-- **36 rays, no hypothesis**: the second case of the exact test occurs: `S` alone does not reach every ray; `E = L`, and at most one square root suffices. -/
theorem start36_one_root : reached CriticalFields.start36 Obstacle36.S36 ≠ Set.univ ∧
    signField (partField CriticalFields.start36 Obstacle36.S36) CriticalFields.start36 Obstacle36.S36 = partField CriticalFields.start36 Obstacle36.S36 ∧
    OneRoot (partField CriticalFields.start36 Obstacle36.S36) (cosField CriticalFields.start36) := by
  obtain ⟨hc, h1, ax, ne, -⟩ := Obstacle36.obstacle_occurs
  exact ⟨ne, ((exact_test hc.ks h1 (ax 0)).resolve_left fun c => ne c.1).2.2, one_missed_base hc.ks h1 (ax 0)⟩

/-- **Without "no colouring" there need not be a zero label**: one base, `S = ∅`. -/
theorem colourable_no_zero : IsOneFailure (orthGraph OneFailure.Examples.frame) ∅ id ∧ ¬ZeroLabel (partField OneFailure.Examples.frame ∅) OneFailure.Examples.frame ∅ :=
  ⟨OneFailure.Examples.uncolourable_needed.1, by rintro ⟨a, ha, -⟩; exact ha.elim⟩

/-! ### Frames -/

/-- The standard frame. -/
noncomputable def f₀ : Fin 3 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]
/-- A frame that touches it in the slots 0, 0. -/
noncomputable def g₀ : Fin 3 → E := ![!₂[0, 3/5, 4/5], !₂[3/5, -16/25, 12/25], !₂[4/5, 12/25, -9/25]]
/-- The standard frame in another order. -/
noncomputable def g₁ : Fin 3 → E := ![!₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 0, 0]]

theorem orth_f : Orthonormal ℝ f₀ := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp [f₀, PiLp.inner_apply, Fin.sum_univ_three] <;> (left; simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])
theorem orth_g : Orthonormal ℝ g₀ := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp [g₀, PiLp.inner_apply, Fin.sum_univ_three] <;>
    first | (left; simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num) | norm_num
theorem orth_g₁ : Orthonormal ℝ g₁ := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> simp [g₁, PiLp.inner_apply, Fin.sum_univ_three] <;> (left; simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])

theorem apart_of {u v : E} (h : ⟪u, v⟫_ℝ ≠ 1) (h' : ⟪u, v⟫_ℝ ≠ -1) (hu : ⟪u, u⟫_ℝ = 1) : u ≠ v ∧ u ≠ -v :=
  ⟨fun e => h (by rw [← e, hu]), fun e => h' (by rw [show v = -u by rw [e, neg_neg], inner_neg_right, hu])⟩

/-- The hypotheses of the contact law can be met. -/
theorem touching : Touch f₀ g₀ 0 0 := by
  have uf : ⟪f₀ 0, f₀ 0⟫_ℝ = 1 := by rw [orthonormal_iff_ite.1 orth_f, ite_eq_left rfl]
  have ug : ⟪g₀ 0, g₀ 0⟫_ℝ = 1 := by rw [orthonormal_iff_ite.1 orth_g, ite_eq_left rfl]
  refine ⟨orth_f, orth_g, by simp [f₀, g₀, PiLp.inner_apply, Fin.sum_univ_three], fun m => apart_of ?_ ?_ uf, fun m => apart_of ?_ ?_ ug⟩ <;>
    fin_cases m <;> simp [f₀, g₀, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- **The frames must have no line in common at the contact**: for two orders of one frame the contact law fails. -/
theorem apart_needed : ⟪f₀ 0, g₁ 0⟫_ℝ = 0 ∧ ori f₀ * ori g₁ ≠ -factor f₀ g₁ 0 0 := by
  have z : ⟪f₀ 0, g₁ 1⟫_ℝ = 0 := by simp [f₀, g₁, PiLp.inner_apply, Fin.sum_univ_three]
  refine ⟨by simp [f₀, g₁, PiLp.inner_apply, Fin.sum_univ_three], fun e => ?_⟩
  have k : factor f₀ g₁ 0 0 = 0 := by unfold factor sg; rw [zero_add, z, sign_zero, zero_mul, zero_mul]
  rw [k, neg_zero] at e
  rcases mul_eq_zero.1 e with e | e
  · exact det_ne orth_f (sign_eq_zero_iff.1 e)
  · exact det_ne orth_g₁ (sign_eq_zero_iff.1 e)

end SignField.Examples
