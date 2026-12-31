import FourTiesColour.Costs
import CentreDegrees.Rules
import CentreDegrees.Count

/-!
# The sum of all costs: inequality (3) with the tables
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace FourTiesColour

open TurnsHarmonic (jc js F2 Pairing Nb mem_Nb GoodM Blocks bases_ok untouched_eq contacts_at listing mq mq_eq con sh conG)
open MarkedComparisons (pen rew pD rw' reserve_scaled bound_042c pD_nonneg)
open PromotedCentres (Loss Charged)
open Turns hiding mates
open TakeOver (Position)
open WeightedWinners EndPrices Polygon Mates
open EndpointCaps (numWith Sh mem_Sh)

variable {V : Type} [Fintype V] {x : V → E}

theorem cnt_eq {v : V} {m : ℕ} (g : Fin m ≃ {u // u ∈ partners (orthGraph x) v}) :
    cnt (fun i => decide (IsShared (orthGraph x) (g i).1)) = qq (orthGraph x) v :=
  TurnsHarmonic.cnt_eq g

theorem loss_empty {ι : Type} (a b c : E) (ρ σ : ℝ) (Φ : ι → ℝ) (θ s : Fin 0 → ℝ) : Loss a b c ρ σ Φ θ s = ∅ := by
  ext p; simp [Loss]

theorem private_zero {ρ cap : ℝ} (s : Fin 0 → Bool) (h : 0 ≤ cap) : PrivateBound ρ s cap := by
  intro a b c _ θ
  refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
  rw [loss_empty]; simpa using h

theorem js_le (α : ℝ) : js (F2 α) ≤ 21 / 4 := by
  have : F2 α ≤ 1 := by unfold F2; exact Real.cos_sq_le_one _
  unfold js; linarith

theorem centre_zero (s : Fin 0 → Bool) : CentreBound s 10584 := by
  intro a b c _ α θ
  refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
  rw [loss_empty]
  have := js_le α
  simp only [measureReal_empty, Finset.univ_eq_empty, Finset.sum_empty]; linarith

section
variable (S : Sys (orthGraph x) x)
include S

theorem kk_centre {v : V} (hv : IsShared (orthGraph x) v) : mm (orthGraph x) v + qq (orthGraph x) v ≤ 4 := by
  have := WeightedWinners.Bows.kk_shared S hv
  unfold kk at this; omega

theorem kk_priv {v : V} (hv : ¬IsShared (orthGraph x) v) :
    zz (orthGraph x) v + mm (orthGraph x) v + qq (orthGraph x) v ≤ 5 := CentreDegrees.kk_private S hv

/-- The bound for the cost of a ray. -/
noncomputable def bnd (x : V → E) (v : V) : ℤ :=
  if IsShared (orthGraph x) v then capC (mm (orthGraph x) v) (qq (orthGraph x) v)
  else if zz (orthGraph x) v = 1 then capW (mm (orthGraph x) v) (qq (orthGraph x) v)
  else capL (mm (orthGraph x) v) (qq (orthGraph x) v)

theorem cost_le (H : LocalBounds) (v : V) : ∃ M, GoodM x v M ∧ cost x v M ≤ bnd x v := by
  obtain ⟨g⟩ := listing (x := x) v
  have hq := qq_le (G := orthGraph x) v
  unfold bnd
  split_ifs with hv hz
  · have k := kk_centre S hv
    by_cases h0 : mm (orthGraph x) v = 0
    · refine cost_centre S hv g ?_
      have q0 : qq (orthGraph x) v = 0 := by omega
      rw [q0]
      revert g
      rw [h0]; intro g
      exact_mod_cast centre_zero _
    · have h := H.centre _ (fun i => decide (IsShared (orthGraph x) (g i).1)) (by omega) (by rw [cnt_eq]; exact k)
      rw [cnt_eq] at h
      exact cost_centre S hv g h
  · have k := kk_priv S hv
    by_cases h0 : mm (orthGraph x) v = 0
    · refine cost_private S hv g (ρ := 1000 / 953) (by rw [ite_eq_left hz]) ?_
      have q0 : qq (orthGraph x) v = 0 := by omega
      rw [q0]
      revert g
      rw [h0]; intro g
      exact private_zero _ (by norm_num [capW])
    · have h := H.wing _ (fun i => decide (IsShared (orthGraph x) (g i).1)) (by omega) (by rw [cnt_eq]; omega)
      rw [cnt_eq] at h
      exact cost_private S hv g (by rw [ite_eq_left hz]) h
  · have k := kk_priv S hv
    by_cases h0 : mm (orthGraph x) v = 0
    · refine cost_private S hv g (ρ := 1) (by rw [ite_eq_right hz]) ?_
      have q0 : qq (orthGraph x) v = 0 := by omega
      rw [q0]
      revert g
      rw [h0]; intro g
      exact private_zero _ (by norm_num [capL])
    · have h := H.loose _ (fun i => decide (IsShared (orthGraph x) (g i).1)) (by omega) (by rw [cnt_eq]; omega)
      rw [cnt_eq] at h
      exact cost_private S hv g (by rw [ite_eq_right hz]) h

/-- **(3) with the tables.** -/
theorem total_raw (H : LocalBounds) :
    (10 : ℝ) ^ 7 ≤ ∑ v, (bnd x v : ℝ) + 10752 * (untouched x (bases (orthGraph x)) : ℝ) + 58212 := by
  have hx := emb_rays S
  choose M hM hle using cost_le S H
  have h1 := PromotedCentres.winnerSum (orthGraph x) (bases (orthGraph x)) x (prom x) (fun v _ => cw x v) prom_pos
    (fun v _ => cw_pos v) (WeightedWinners.Bows.pos S) S.unc
    fun t ht => ⟨Finset.card_pos.1 (by rw [(mem_bases.1 ht).card_eq]; norm_num), (mem_bases.1 ht).isClique⟩
  have h2 := reserve_scaled (K := 12096) (by norm_num) bound_042c (by norm_num) hx bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) (fun _ _ => 0) (fun _ _ => rfl) M (fun v => (hM v).1)
    (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.eleven] at h2
  have e : ∑ v, cost x v (M v) =
      10 ^ 7 * ∑ v, PatternRule.dir.real (Charged (orthGraph x) (bases (orthGraph x)) x (prom x) (fun v _ => cw x v) v)
      - ∑ v, (∑ p ∈ M v, max 0 (12096 * rw' x p.1 p.2 - 0 - 0)
        - ∑ y ∈ Nb x v, max 0 (12096 * pD x (bases (orthGraph x)) v y - 0)
        - 12096 * (1 / 6) * (con x (bases (orthGraph x)) v + sh x (bases (orthGraph x)) v)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have a1 : ∀ p : V × V, max 0 (12096 * rw' x p.1 p.2 - 0 - 0) = 12096 * rw' x p.1 p.2 := fun p => by
      rw [sub_zero, sub_zero]; exact max_eq_right (mul_nonneg (by norm_num) (le_max_left _ _))
    have a2 : ∀ y, max 0 (12096 * pD x (bases (orthGraph x)) v y - 0) = 12096 * pD x (bases (orthGraph x)) v y := fun y => by
      rw [sub_zero]; exact max_eq_right (mul_nonneg (by norm_num) (pD_nonneg _ _))
    simp only [a1, a2, ← Finset.mul_sum]
    unfold cost; ring
  rw [e] at h3
  have := Nat.cast_nonneg (α := ℝ) (untouched x (bases (orthGraph x)))
  push_cast at h2
  linarith

/-- The system in the terms of `TurnsHarmonic`. -/
theorem eleven (h : IsKS x) : TurnsHarmonic.Eleven x 0 := by
  refine ⟨h, S.flat, S.eleven, fun v hv => ?_, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht h2 => ?_)⟩
  · refine le_trans (le_of_eq (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hs => ?_))) zero_le_one
    exact WeightedWinners.Sys.mate_private S hv hu hs
  · have := S.one t ht
    have h2 : dd (orthGraph x) t = 2 := h2
    unfold dd at h2; omega

/-- The number of pairs of disjoint bases without a contact: `U = 51 - E - M - b`, with `2 b = ∑ q`. -/
theorem untouched_count (h : IsKS x) : 2 * (untouched x (bases (orthGraph x)) : ℤ) = 102 - 2 * ThreeLoose.numExtra (orthGraph x)
    - 2 * (∑ v ∈ Cn (orthGraph x), mm (orthGraph x) v : ℕ) - (∑ v ∈ Cn (orthGraph x), qq (orthGraph x) v : ℕ) := by
  have T := eleven S h
  have hU := untouched_eq T
  have z0 : ∀ v, IsShared (orthGraph x) v → zz (orthGraph x) v = 0 := fun v hv =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hs => WeightedWinners.Sys.mate_private S hv hu hs)
  have hs : Sh (orthGraph x) = Cn (orthGraph x) := by ext v; rw [mem_Sh, mem_Cn]
  have e1 : ∑ v, conG x (bases (orthGraph x)) (fun _ _ _ => 1) v = ∑ v, ((mm (orthGraph x) v : ℝ) + qq (orthGraph x) v)
      + ∑ v ∈ Cn (orthGraph x), ((mm (orthGraph x) v : ℝ) + qq (orthGraph x) v) := by
    rw [Cn, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [contacts_at T, mq_eq S.flat]
    split_ifs with hv
    · rw [z0 v hv]; push_cast; ring
    · ring
  have e2 : ∑ v, mm (orthGraph x) v = 2 * ThreeLoose.numExtra (orthGraph x) := sum_mm
  have e3 : ∑ v, qq (orthGraph x) v = ∑ v ∈ Cn (orthGraph x), mm (orthGraph x) v := by
    have := sum_ends (G := orthGraph x) (fun _ => True) (IsShared (orthGraph x))
    simpa [Cn, mm, qq] using this
  have e2' : ∑ v, (mm (orthGraph x) v : ℝ) = 2 * ThreeLoose.numExtra (orthGraph x) := by exact_mod_cast e2
  have e3' : ∑ v, (qq (orthGraph x) v : ℝ) = ∑ v ∈ Cn (orthGraph x), (mm (orthGraph x) v : ℝ) := by exact_mod_cast e3
  rw [e1, hs, WeightedWinners.Sys.card_C S, Finset.sum_add_distrib, Finset.sum_add_distrib, e2', e3'] at hU
  have : 2 * (untouched x (bases (orthGraph x)) : ℝ) = 102 - 2 * ThreeLoose.numExtra (orthGraph x)
    - 2 * (∑ v ∈ Cn (orthGraph x), mm (orthGraph x) v : ℕ) - (∑ v ∈ Cn (orthGraph x), qq (orthGraph x) v : ℕ) := by
    rw [hU]; push_cast; ring
  exact_mod_cast this

/-- **(3) in whole numbers.** -/
theorem total_int (h : IsKS x) (H : LocalBounds) :
    2 * (10 : ℤ) ^ 7 ≤ 2 * (∑ v ∈ Cn (orthGraph x), capC (mm (orthGraph x) v) (qq (orthGraph x) v)
        + ∑ v ∈ Wn (orthGraph x), capW (mm (orthGraph x) v) (qq (orthGraph x) v)
        + ∑ v ∈ Ln (orthGraph x), capL (mm (orthGraph x) v) (qq (orthGraph x) v))
      + 10752 * (102 - 2 * ThreeLoose.numExtra (orthGraph x) - 2 * (∑ v ∈ Cn (orthGraph x), mm (orthGraph x) v : ℕ)
          - (∑ v ∈ Cn (orthGraph x), qq (orthGraph x) v : ℕ)) + 2 * 58212 := by
  have h1 := total_raw S H
  have h2 : (10 : ℤ) ^ 7 ≤ ∑ v, bnd x v + 10752 * (untouched x (bases (orthGraph x)) : ℤ) + 58212 := by exact_mod_cast h1
  have h3 := untouched_count S h
  have h4 : ∑ v, bnd x v = ∑ v ∈ Cn (orthGraph x), capC (mm (orthGraph x) v) (qq (orthGraph x) v)
        + ∑ v ∈ Wn (orthGraph x), capW (mm (orthGraph x) v) (qq (orthGraph x) v)
        + ∑ v ∈ Ln (orthGraph x), capL (mm (orthGraph x) v) (qq (orthGraph x) v) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsShared (orthGraph x)), WeightedWinners.Sys.sum_private S, add_assoc]
    refine congr_arg₂ _ ?_ (congr_arg₂ _ ?_ ?_)
    · exact Finset.sum_congr rfl fun v hv => ite_eq_left (mem_Cn.1 hv)
    · exact Finset.sum_congr rfl fun v hv => by
        obtain ⟨a, b⟩ := mem_Wn.1 hv
        unfold bnd; rw [ite_eq_right a, ite_eq_left b]
    · exact Finset.sum_congr rfl fun v hv => by
        obtain ⟨a, b⟩ := mem_Ln.1 hv
        unfold bnd; rw [ite_eq_right a, ite_eq_right (by omega)]
  rw [h4] at h2
  linarith

end

end FourTiesColour
