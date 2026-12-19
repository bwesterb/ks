import TenBases.Core
import TenBases.PairGen
import TenBases.ConeGen

/-!
Lower bounds on `E' + S2` for a given number of bases, from the inequality at a threshold
`t` with the pair bound computed from a list of zones.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace TenBases

/-- The volume bound from a list of zones `[A, B₁], [B₁, B₂], …` given as `(Bᵢ, hᵢ)`. -/
noncomputable def zoneSum (τ c : ℝ) : ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | A, (B, h) :: l => 2 * zoneBound τ c A B h + zoneSum τ c B l

/-- Validity of a list of zones: increasing, cut heights large enough, ending at
`ζ² = (1-τ)/τ`. -/
def zonesOK (τ : ℝ) : ℝ → List (ℝ × ℝ) → Prop
  | A, [] => 1 - τ ≤ τ * A ^ 2
  | A, (B, h) :: l => A ≤ B ∧ 0 < h ∧ 1 ≤ h ^ 2 * (1 + A ^ 2) ∧ τ * B ^ 2 ≤ 1 - τ ∧ zonesOK τ B l

lemma volume_Wfull_zones {τ c : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    ∀ (l : List (ℝ × ℝ)) (A : ℝ), 0 ≤ A → zonesOK τ A l →
      volume (Wfull τ c A) ≤ ENNReal.ofReal (zoneSum τ c A l) ∧ 0 ≤ zoneSum τ c A l := by
  intro l
  induction l with
  | nil =>
    intro A hA h
    rw [Wfull_empty hc hA hτ h]
    simp [zoneSum]
  | cons p l ih =>
    obtain ⟨B, h⟩ := p
    rintro A hA ⟨hAB, hh, hhA, hB, hl⟩
    obtain ⟨h1, h2⟩ := ih B (hA.trans hAB) hl
    have := volume_Wfull_step hc hh hτ hA hAB hB hhA _ h2 h1
    simp only [zoneSum]
    rw [add_comm]
    exact this

/-- The measure hypotheses at threshold `t` from a list of zones. -/
theorem measureHyp_zones (t κ : ℝ) (l : List (ℝ × ℝ)) (ht0 : 0 < t) (ht1 : 2 * t < 1)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : (1 - 2 * t) - 2 * κ + (1 - 2 * t) * κ ^ 2 ≤ 0)
    (hl : zonesOK (2 * t) 0 l) :
    MeasureHyp ballMeasure t
      (ENNReal.ofReal (4 / 3 * Real.pi * (3 * Real.sqrt t - 2)
        + 3 * (8 * zoneSum (2 * t) (2 - (1 - 2 * t) * κ) 0 l)))
      (ENNReal.ofReal (8 * zoneSum (2 * t) (2 - (1 - 2 * t) * κ) 0 l)) := by
  have hc : 0 < 2 - (1 - 2 * t) * κ := by nlinarith
  obtain ⟨hv, hx⟩ := volume_Wfull_zones hc (by linarith : (0:ℝ) ≤ 2 * t) l 0 le_rfl hl
  have hp := pair_bounds_gen t κ _ ht0 ht1 hκ0 hκ1 hκ hx hv
  refine ⟨?_, fun a b ha hb hab => (hp a b ha hb hab).1, fun a b ha hb hab => (hp a b ha hb hab).2⟩
  intro a b c ha hb hc hab hac hbc
  exact measure_Z_gen t ht0 (by linarith) _ (by linarith)
    (fun a b ha hb hab => (hp a b ha hb hab).1) a b c ha hb hc hab hac hbc

/-- From measure hypotheses with real bounds `Z`, `Q` and `T max(Z,0) + K Q < 4π/3`:
a Kochen-Specker system with `T` bases has `E' + S2 ≥ K + 1`. -/
theorem lower_bound_of (t Z Q : ℝ) (hQ0 : 0 ≤ Q)
    (h : MeasureHyp ballMeasure t (ENNReal.ofReal Z) (ENNReal.ofReal Q)) (T K : ℕ)
    (hlt : T * max Z 0 + K * Q < 4 / 3 * Real.pi)
    (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = T) : K + 1 ≤ E' S + S2 S := by
  by_contra hcon
  have hK : E' S + S2 S ≤ K := by omega
  have hin := inequality' ballMeasure t _ _ h hKS
  rw [ballMeasure_univ, hT] at hin
  have hZ : ENNReal.ofReal Z = ENNReal.ofReal (max Z 0) := by
    rcases le_total 0 Z with h0 | h0
    · rw [max_eq_left h0]
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
  have hZ0 : 0 ≤ max Z 0 := le_max_right _ _
  have h2 : (T : ℝ≥0∞) * ENNReal.ofReal Z + ((E' S + S2 S : ℕ) : ℝ≥0∞) * ENNReal.ofReal Q
      ≤ ENNReal.ofReal (T * max Z 0 + K * Q) := by
    rw [hZ, ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hZ0)
      (mul_nonneg (Nat.cast_nonneg _) hQ0),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    gcongr
  have h3 := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hZ0)
      (mul_nonneg (Nat.cast_nonneg _) hQ0))).mp (hin.trans h2)
  linarith

/-- The lower bound from a list of zones, with rational side conditions: `chi ≥ √t`, and the
two numerical inequalities (using `π > 3.1415`). -/
theorem lower_bound_zones (t κ : ℝ) (l : List (ℝ × ℝ)) (T K : ℕ) (chi x : ℝ)
    (ht0 : 0 < t) (ht1 : 2 * t < 1)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : (1 - 2 * t) - 2 * κ + (1 - 2 * t) * κ ^ 2 ≤ 0)
    (hl : zonesOK (2 * t) 0 l) (hx : zoneSum (2 * t) (2 - (1 - 2 * t) * κ) 0 l = x)
    (hchi0 : 0 ≤ chi) (hchi : t ≤ chi ^ 2)
    (hnum1 : (24 * T + 8 * K) * x < 4 / 3 * 3.1415 * (1 - T * (3 * chi - 2)))
    (hnum2 : 8 * K * x < 4 / 3 * 3.1415)
    (S : Finset E) (hKS : IsKS S) (hT : (bases S).card = T) : K + 1 ≤ E' S + S2 S := by
  have hc : 0 < 2 - (1 - 2 * t) * κ := by nlinarith
  obtain ⟨-, hx0⟩ := volume_Wfull_zones (c := 2 - (1 - 2 * t) * κ) hc
    (by linarith : (0:ℝ) ≤ 2 * t) l 0 le_rfl hl
  have hm := measureHyp_zones t κ l ht0 ht1 hκ0 hκ1 hκ hl
  rw [hx] at hm hx0
  refine lower_bound_of t _ _ (by linarith) hm T K ?_ S hKS hT
  have hpi := Real.pi_gt_d4
  have hsq : Real.sqrt t ≤ chi := Real.sqrt_le_iff.mpr ⟨hchi0, hchi⟩
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hpos : 0 < 1 - T * (3 * chi - 2) := by
    by_contra hneg
    have : 4 / 3 * 3.1415 * (1 - T * (3 * chi - 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (not_lt.mp hneg)
    nlinarith [mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 24) hT0)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hK0)) hx0]
  have hpi2 : 3.1415 * (1 - T * (3 * chi - 2)) < Real.pi * (1 - T * (3 * chi - 2)) :=
    mul_lt_mul_of_pos_right hpi hpos
  have hTc : T * (3 * Real.sqrt t - 2) ≤ T * (3 * chi - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have hpi3 : Real.pi * (T * (3 * Real.sqrt t - 2)) ≤ Real.pi * (T * (3 * chi - 2)) :=
    mul_le_mul_of_nonneg_left hTc Real.pi_pos.le
  rcases le_total 0 (4 / 3 * Real.pi * (3 * Real.sqrt t - 2) + 3 * (8 * x)) with h0 | h0
  · rw [max_eq_left h0]
    nlinarith
  · rw [max_eq_right h0]
    nlinarith

end TenBases
