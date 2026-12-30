import TangentTurns.Costs
import TurnsHarmonic.Count

/-!
# The sum of all costs: inequality (2) with the tables
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace TangentTurns

open Turns hiding mates
open TurnsHarmonic hiding om om_pos cost cost_private cost_centre CentreBound PrivateBound capC capP bound cost_le total_raw
  LocalEstimates
open SharedWinner (basesAt Shared)
open WeightedWinners EndPrices
open EndpointCaps (numWith Sh mem_Sh)
open ThreeLoose (numExtra)

variable {V : Type} [Fintype V] {x : V → E} {s : ℕ}

local notation "𝔾" => orthGraph x

theorem cntN_eq {v : V} {m : ℕ} (g : Fin m ≃ {u // u ∈ partners 𝔾 v}) : cntN (fun i => nbr x (g i).1) = qq 𝔾 v := by
  unfold cntN qq
  refine Finset.card_bij (fun i _ => (g i).1) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.2 ⟨(g i).2, ?_⟩
    by_contra hn
    simp [nbr, hn] at hi
  · intro i _ j _ h; exact g.injective (Subtype.ext h)
  · intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    refine ⟨g.symm ⟨u, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    dsimp only
    rw [Equiv.apply_symm_apply, nbr, ite_eq_left h2]
    split_ifs <;> simp

/-- What a centre pays for each of its private extra neighbours. -/
noncomputable def pay (x : V → E) (u : V) : ℝ := if kk (orthGraph x) u ≤ 3 then 43400 else 0

variable (x) in
/-- The bound for the cost of any ray. -/
noncomputable def bound (v : V) : ℝ :=
  if IsShared 𝔾 v then capC (zz 𝔾 v) (mm 𝔾 v) (qq 𝔾 v)
  else capP (mm 𝔾 v) + ∑ u ∈ partners 𝔾 v, (if IsShared 𝔾 u then pay x u else 0)

theorem cost_le (S : Eleven x s) (H : LocalEstimates) (v : V) : ∃ M, GoodM x v M ∧ cost x v M ≤ bound x v := by
  obtain ⟨g⟩ := listing (x := x) v
  unfold bound
  split_ifs with hv
  · have h := H.centre (zz 𝔾 v) (mm 𝔾 v) (fun i => decide (IsShared 𝔾 (g i).1)) (S.mate v hv)
      (by rw [cnt_eq]; exact S.kk_centre hv)
    rw [cnt_eq] at h
    exact cost_centre S.rays S.flat hv (S.mate v hv) g h
  · have hk := S.kk_private hv
    have h := H.priv (mm 𝔾 v) (fun i => nbr x (g i).1) (by rw [cntN_eq]; unfold kk at hk; omega) (fun i hi => by
      rw [cntN_eq]
      have h1 := S.pair (mem_par.1 (g i).2)
      have h2 : ¬kk 𝔾 (g i).1 ≤ 3 := by
        intro h3
        unfold nbr at hi
        split_ifs at hi
      unfold kk at h1 h2; omega)
    obtain ⟨M, h1, h2⟩ := cost_private S.rays S.flat hv g h
    refine ⟨M, h1, h2.trans (le_of_eq ?_)⟩
    congr 1
    rw [← Finset.sum_coe_sort (partners 𝔾 v) (fun u => if IsShared 𝔾 u then pay x u else 0), ← Equiv.sum_comp g]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold nbr pay
    split_ifs <;> rfl

/-- **Inequality (2) with the tables.** -/
theorem total_raw (B : MatrixBound) (S : Eleven x s) (H : LocalEstimates) :
    10 ^ 7 ≤ ∑ v, bound x v + 16000 * (untouched x (bases 𝔾) : ℝ) + 86625 := by
  choose M hM hle using cost_le S H
  have h1 := shares_ge_one_b (G := 𝔾) (T := bases 𝔾) (om_pos (x := x))
    ⟨S.ks.ne_zero, fun _ _ h => h.2⟩ S.ks.uncol fun t ht => mem_bases.1 ht
  have h2 := inequality_two_t B (by norm_num) S.rays bases_ok (Nb x) (fun v y => by
    rw [mem_Nb, mem_Nb]; exact ⟨Blocks.symm, Blocks.symm⟩) M (fun v => (hM v).1) (fun v => (hM v).2)
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
  rw [S.eleven] at h2
  have e : ∑ v, cost x v (M v) = 10 ^ 7 * ∑ v, PatternRule.dir.real (BeatB 𝔾 (bases 𝔾) x (om x) v)
      - 18000 * ∑ v, (∑ p ∈ M v, gq (cosSq x p.1 p.2) - ∑ y ∈ Nb x v, pq (D x (bases 𝔾) v y)
        - 1 / 6 * (con x (bases 𝔾) v + sh x (bases 𝔾) v)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold cost; ring
  rw [e] at h3
  push_cast at h2
  linarith

end TangentTurns
