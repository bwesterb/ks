import FiveOnAPlane.Main

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane

namespace FiveOnAPlane.Examples

/-! ### "In one plane" cannot be left out: five marked rays among nine

Bases `0 1 2`, `3 4 5`, `6 7 8` with `2 ⟂ 3` and `4 ⟂ 6` (also `1 ⟂ 7`, not used); marked 0, 1, 5, 7, 8.  If all five are 0 then 2 = 1, 3 = 0, 4 = 1,
6 = 0, and the last base has no 1. -/

/-- Whole-number coordinates. -/
def coords9 : ℕ → Fin 3 → ℤ
  | 0 => ![1, 2, 0]
  | 1 => ![2, -1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 0, 0]
  | 4 => ![0, 1, 1]
  | 5 => ![0, 1, -1]
  | 6 => ![1, 1, -1]
  | 7 => ![1, 2, 3]
  | _ => ![5, -4, 1]

/-- The nine vectors. -/
noncomputable def ex9 (i : ℕ) : E := vec (coords9 i 0) (coords9 i 1) (coords9 i 2)

/-- Their right angles. -/
def rows9 : List ℕ := [6, 133, 11, 52, 104, 24, 400, 322, 192]

theorem isTable9 : IsTable rows9 9 ex9 := by
  intro i hi j hj
  rw [ex9, ex9, inner_vec]
  have h : (coords9 i 0 * coords9 j 0 + coords9 i 1 * coords9 j 1 + coords9 i 2 * coords9 j 2 = 0) ↔ bit rows9 i j = true :=
    (by decide +kernel : ∀ i ∈ Finset.range 9, ∀ j ∈ Finset.range 9, (coords9 i 0 * coords9 j 0 + coords9 i 1 * coords9 j 1 +
      coords9 i 2 * coords9 j 2 = 0) ↔ bit rows9 i j = true) i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj)
  rw [← h]; exact_mod_cast Iff.rfl

/-- **Five rays with an irredundant requirement among only nine rays**, not in a plane: `five_marked` (21 rays) is false without
the plane. -/
theorem not_in_a_plane : IsRays (fun i : Fin 9 => ex9 i) ∧ Irredundant (fun i : Fin 9 => ex9 i) (ofBits 9 419) ∧
    (ofBits 9 419).ncard = 5 ∧ ∀ n : E, n ≠ 0 → ¬ofBits 9 419 ⊆ plane (fun i : Fin 9 => ex9 i) n := by
  have r : IsRays fun i : Fin 9 => ex9 i := isTable9.rays (by decide +kernel) (by decide +kernel)
  have l : ListOk rows9 9 := by constructor <;> decide +kernel
  refine ⟨r, irredundant_of r isTable9 l (by decide +kernel) (by decide +kernel), by rw [ofBits_ncard]; decide +kernel, ?_⟩
  intro n hn h
  have p : ∀ i : Fin 9, Nat.testBit 419 i = true → ⟪n, ex9 i⟫_ℝ = 0 := fun i hi => h hi
  have h0 := p 0 (by decide)
  have h1 := p 1 (by decide)
  have h5 := p 5 (by decide)
  rw [eq_vec n, ex9, inner_vec] at h0 h1 h5
  apply hn
  norm_num [coords9] at h0 h1 h5
  have e0 : n 0 = 0 := by linarith
  have e1 : n 1 = 0 := by linarith
  have e2 : n 2 = 0 := by linarith
  ext i; fin_cases i
  exacts [e0, e1, e2]

/-! ### The hypotheses of the uniqueness results can be met -/

/-- The systems satisfy all hypotheses of `five_marked` (21 rays), `six_up` (23) and `seven_marked` (24, both placements). -/
theorem met : (IsRays raysFive ∧ ex13 21 ≠ 0 ∧ {16, 17, 18, 19, 20} ⊆ plane raysFive (ex13 21) ∧
      Irredundant raysFive {16, 17, 18, 19, 20}) ∧
    (∀ k, IsRays (raysSix k) ∧ ex6 k 23 ≠ 0 ∧ marks6 ⊆ plane (raysSix k) (ex6 k 23) ∧ Irredundant (raysSix k) marks6) ∧
    ∀ e, IsRays (raysSeven e) ∧ ex7 e 24 ≠ 0 ∧ marks7 ⊆ plane (raysSeven e) (ex7 e 24) ∧ Irredundant (raysSeven e) marks7 :=
  ⟨⟨raysFive_rays, ex13_ne (by norm_num), raysFive_pairs.2.2.ge, raysFive_irredundant⟩,
    fun k => ⟨raysSix_rays k, normal6_ne k, (raysSix_plane k).ge, raysSix_irredundant k⟩,
    fun e => ⟨raysSeven_rays e, ex7_ne e (by norm_num), (raysSeven_plane e).ge, raysSeven_irredundant e⟩⟩

/-! ### The right angles matter -/

/-- **Without the right angle 10-13 the marked rays of the seven-ray graph can all be 0.** -/
theorem seven_needs_last_pair : ∃ O ∈ enum (((rows7.set 10 (rows7.getD 10 0 - 2 ^ 13)).set 13 (rows7.getD 13 0 - 2 ^ 10))) 24,
    Nat.land O mark7 = 0 := by decide +kernel

/-- The box test rejects a wrong right angle: ray 0 at a right angle to ray 23. -/
theorem box_rejects : boxOk (rows7.set 0 (rows7.getD 0 0 + 2 ^ 23)) 25 z7_1 m7_1 = false := by decide +kernel

end FiveOnAPlane.Examples
