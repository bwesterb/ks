import SeventyTwo.Main

/-!
# Controls

* the 13 rays with coordinates 0, 1, -1: every ray has at least three right angles, there are 24,
  and the weighted bound reads 8250 ≤ 8318 (so `WeightedBound` cannot allow one more right angle
  there);
* without "no two on the same line" the bound is false.
-/

open Finset TriangleRules
open scoped InnerProductSpace
namespace SeventyTwo

/-- Integer vectors. -/
def dz (a b : Fin 3 → ℤ) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
/-- As vectors of `E`. -/
noncomputable def toE (a : Fin 3 → ℤ) : E := WithLp.toLp 2 fun i => (a i : ℝ)

theorem inner_toE (a b : Fin 3 → ℤ) : ⟪toE a, toE b⟫_ℝ = (dz a b : ℤ) := by
  simp [toE, dz, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- The graph of integer vectors, computable. -/
def gz {V : Type} (t : V → Fin 3 → ℤ) : SimpleGraph V where
  Adj v w := v ≠ w ∧ dz (t v) (t w) = 0
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [← h.2]; simp only [dz]; ring⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance {V : Type} [DecidableEq V] (t : V → Fin 3 → ℤ) : DecidableRel (gz t).Adj := fun v w => by
  unfold gz; infer_instance

theorem gz_eq {V : Type} (t : V → Fin 3 → ℤ) : orthGraph (fun v => toE (t v)) = gz t := by
  ext v w; simp only [orthGraph, gz, inner_toE, Int.cast_eq_zero]

/-- The 13 rays of the cube. -/
def cube : Fin 13 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, -1],
  ![1, 0, 1], ![1, 0, -1], ![1, 1, 0], ![1, -1, 0], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1],
  ![-1, 1, 1]]

theorem cube_rays : Rays fun v => toE (cube v) := by
  have h1 : ∀ v, dz (cube v) (cube v) ≠ 0 := by decide
  have h2 : ∀ v w, v ≠ w →
      dz (cube v) (cube v) * dz (cube w) (cube w) ≠ dz (cube v) (cube w) ^ 2 := by decide
  refine ⟨fun v h0 => h1 v ?_, fun v w hne r hr => h2 v w hne ?_⟩
  · have := inner_toE (cube v) (cube v)
    rw [h0, inner_zero_left] at this; exact_mod_cast this.symm
  · have a := inner_toE (cube w) (cube w)
    have b := inner_toE (cube v) (cube w)
    have c := inner_toE (cube v) (cube v)
    have hr' : toE (cube w) = r • toE (cube v) := hr
    rw [hr'] at a b
    simp only [real_inner_smul_left, real_inner_smul_right] at a b
    rw [c] at a b
    have : ((dz (cube v) (cube v) * dz (cube w) (cube w) : ℤ) : ℝ) =
        ((dz (cube v) (cube w) ^ 2 : ℤ) : ℝ) := by push_cast; rw [← a, ← b]; ring
    exact_mod_cast this

theorem cube_angles : angles (fun v => toE (cube v)) = 24 := by
  have : (gz cube).edgeFinset.card = 24 := by decide +kernel
  rw [← this, angles]; congr!; exact gz_eq cube

theorem cube_deg : ∀ v, deg (fun v => toE (cube v)) v = ![4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3] v := by
  intro v
  have h : ∀ v, (gz cube).degree v = ![4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3] v := by decide +kernel
  rw [← h, deg]; congr!; exact gz_eq cube

/-- The hypotheses of `WeightedBound` can be met, with little room. -/
theorem cube_weighted : (∀ v, 3 ≤ deg (fun v => toE (cube v)) v) ∧
    (328 * angles (fun v => toE (cube v)) : ℤ) + 9 * ∑ v, ((deg (fun v => toE (cube v)) v : ℤ) - 5)
      * (deg (fun v => toE (cube v)) v - 6) = 8250 ∧
    (11 * (Fintype.card (Fin 13) : ℤ) ^ 2 + 513 * Fintype.card (Fin 13) - 210) = 8318 := by
  refine ⟨fun v => ?_, ?_, by norm_num⟩
  · rw [cube_deg]; revert v; decide
  · simp only [cube_deg, cube_angles]; decide

/-- Four vectors on each of three axes: 48 right angles between 12 vectors. -/
def axes : Fin 12 → Fin 3 → ℤ := fun v i => if v.val % 3 = i.val then 1 else 0

/-- Without "no two on the same line" the bound is false. -/
theorem parallel_needed : (∀ v, toE (axes v) ≠ 0) ∧
    ¬(328 * angles (fun v => toE (axes v)) : ℤ) ≤
      11 * (Fintype.card (Fin 12) : ℤ) ^ 2 + 513 * Fintype.card (Fin 12) - 210 := by
  constructor
  · have h1 : ∀ v, dz (axes v) (axes v) ≠ 0 := by decide
    intro v h0
    have := inner_toE (axes v) (axes v)
    rw [h0, inner_zero_left] at this; exact h1 v (by exact_mod_cast this.symm)
  · have : (gz axes).edgeFinset.card = 48 := by decide +kernel
    have h : angles (fun v => toE (axes v)) = 48 := by
      rw [← this, angles]; congr!; exact gz_eq axes
    rw [h]; norm_num

end SeventyTwo
