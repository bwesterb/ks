import EightyAngles.Identity

/-! # Section 1 of 077c after the bound (1): at most 80 right angles, and the degrees at 80 -/

open Matrix
open Classical

namespace EightyAngles

variable {V : Type} [Fintype V] {x : V → Fin 3 → ℝ}

/-- `tr(S²) = 300 + δ` for thirty unit vectors. -/
theorem frob_S_eq (hu : UnitRays x) (hn : Fintype.card V = 30) : frob (S x) (S x) = 300 + delta x := by
  have h1 : frob (S x) 1 = 30 := by
    unfold S
    rw [frob_sum_left, Finset.sum_congr rfl fun v _ => (frob_P_one (x v)).trans (hu v)]
    simp [hn]
  unfold delta Dm
  rw [frob_sub_left, frob_sub_right, frob_sub_right, frob_smul_right, frob_smul_left, frob_smul_left,
    frob_smul_right, frob_comm 1 (S x), h1, frob_one_one]
  ring

/-- `(d - 5)(d - 6) ≥ 0` for whole numbers, and `≥ 2` unless `d` is 5 or 6. -/
theorem gap_nonneg (d : ℕ) : (0 : ℝ) ≤ ((d : ℝ) - 5) * ((d : ℝ) - 6) := by
  rcases Nat.lt_or_ge d 6 with h | h
  · have : (d : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.1 h
    nlinarith
  · have : (6 : ℝ) ≤ d := by exact_mod_cast h
    nlinarith

theorem gap_two {d : ℕ} (h5 : d ≠ 5) (h6 : d ≠ 6) : (2 : ℝ) ≤ ((d : ℝ) - 5) * ((d : ℝ) - 6) := by
  rcases Nat.lt_or_ge d 5 with h | h
  · have : (d : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 h
    nlinarith
  · have : (7 : ℝ) ≤ d := by
      have : 7 ≤ d := by omega
      exact_mod_cast this
    nlinarith

theorem degrees : DegreesTheorem := by
  intro V _ x hu hd hn hδ
  have id2 := identity_two x hu hd
  rw [frob_S_eq hu hn, hn] at id2
  have hV : 0 ≤ ∑ v, frob (Vat x v) (Vat x v) := Finset.sum_nonneg fun v _ => frob_self_nonneg _
  have hR : 0 ≤ remoteSum x := by
    unfold remoteSum
    refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => ?_
    split_ifs
    · positivity
    · exact le_rfl
  have hs : (∑ v, (deg x v : ℝ)) = 2 * (numPerp x : ℝ) := by exact_mod_cast sum_deg x
  -- the sum of the squares of the degrees through the gaps
  have hsq : ∑ v, (deg x v : ℝ) ^ 2 =
      ∑ v, ((deg x v : ℝ) - 5) * ((deg x v : ℝ) - 6) + 22 * (numPerp x : ℝ) - 900 := by
    have : ∀ v, (deg x v : ℝ) ^ 2 = ((deg x v : ℝ) - 5) * ((deg x v : ℝ) - 6) + 11 * (deg x v : ℝ) - 30 := by
      intro v; ring
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hs]
    simp [hn]
    ring
  have hE : 0 ≤ ∑ v, ((deg x v : ℝ) - 5) * ((deg x v : ℝ) - 6) := Finset.sum_nonneg fun v _ => gap_nonneg _
  rw [hsq] at id2
  push_cast at id2
  constructor
  · by_contra h
    have : (81 : ℝ) ≤ numPerp x := by
      have : 81 ≤ numPerp x := by omega
      exact_mod_cast this
    linarith
  · intro hm
    have hm' : (numPerp x : ℝ) = 80 := by exact_mod_cast hm
    rw [hm'] at id2
    have hE2 : ∑ v, ((deg x v : ℝ) - 5) * ((deg x v : ℝ) - 6) < 2 := by linarith
    have hdeg : ∀ v, deg x v = 5 ∨ deg x v = 6 := by
      intro v
      by_contra h
      push Not at h
      have h1 := gap_two h.1 h.2
      have h2 : ((deg x v : ℝ) - 5) * ((deg x v : ℝ) - 6) ≤ ∑ w, ((deg x w : ℝ) - 5) * ((deg x w : ℝ) - 6) :=
        Finset.single_le_sum (f := fun w => ((deg x w : ℝ) - 5) * ((deg x w : ℝ) - 6))
          (fun w _ => gap_nonneg _) (Finset.mem_univ v)
      linarith
    refine ⟨hdeg, ?_, by linarith⟩
    have hsum : ∑ v, deg x v = 160 := by rw [sum_deg, hm]
    have : ∀ v, deg x v = 5 + if deg x v = 6 then 1 else 0 := by
      intro v
      rcases hdeg v with h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, Finset.sum_boole] at hsum
    simp [hn] at hsum
    omega

end EightyAngles
