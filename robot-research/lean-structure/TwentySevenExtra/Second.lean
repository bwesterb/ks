import TwentySevenExtra.Rebate
import TwentySevenExtra.Price

/-! # Inequality (2) at the tree (section 2) -/

open MeasureTheory
open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce BlockedCandidates
open OddCycles (oddRings)
open ReflectedRepairs (ex cm priv OfType surplus)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- **Inequality (2) with the saving of section 2**: if the middle ray `c` of the tree has no extra neighbour, `3 r` more is saved. -/
theorem second_hub (hS : SavingsTable) {B : ℝ} (hB : PairedMarks B) {r : ℕ} (hr : B + 2 * r ≤ 2 * 122963)
    (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) {a b : V → ℕ} (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v)
    (hm : ∀ v ∈ priv T, 1 ≤ ex G T v) (hm' : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v)
    {c u v d e : V} (hub : Hub T c u v d e) (h0 : ex G T c = 0) :
    25 * 10 ^ 7 + 63500 * surplus G T + 17 * ∑ t ∈ T, saving true G T t + 8 * r * (capped G T + 3) ≤
      25 * 145450 * ∑ v ∈ priv T, ex G T v + 17 * ∑ v with Shared T v, price10 (a v) (b v) (ex G T v) +
        8 * ∑ v with Shared T v, (446582 * ex G T v + 122963 * (a v + b v)) + 25 * 46429 * (oddRings T).card := by
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have h := all_costs10 hx hT hS hF a b hab hm hm' true
  have cs := SinksCandidates.cover_sink (pos_of hx) hT unc
  have c1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, ReflectedRepairs.mass (SinksCandidates.StarS G T x v) := by
    unfold ReflectedRepairs.mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at c1
  have d := second_spare hx hT hF (hub_saves hub) unc
  have m := centres_spare (G := G) hx hT hF hB (by rw [div_le_iff₀ (by norm_num)]; norm_num; linarith) hub h0
  have ep : (Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) = ReflectedRepairs.priv T := by ext v; simp [ReflectedRepairs.priv]
  rw [ep] at d
  have ec : ∑ v ∈ ReflectedRepairs.priv T, SinksCandidates.cc G T x v = 10 ^ 7 / 2 * ∑ v ∈ ReflectedRepairs.priv T, ∫ p, prF G T x v p ∂dir := by
    unfold SinksCandidates.cc; rw [Finset.mul_sum]
  have p4 : ∑ v with Shared T v, (ex G T v * TwoAverages.h0 + FlatBudget.Z T v * 0.0245926) ≤
      2 / 10 ^ 7 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [ReflectedRepairs.Z_eq (hab v (Finset.mem_filter.1 hv).2).1]
    have hh := mul_le_mul_of_nonneg_left (abs_le.1 TwoAverages.h0_num).2 (Nat.cast_nonneg (ex G T v) : (0:ℝ) ≤ _)
    push_cast
    norm_num at hh ⊢
    linarith
  have hc : (0:ℝ) ≤ (capped G T : ℝ) + 3 := by positivity
  have q : ((capped G T : ℝ) + 3) * (2 * r / 10 ^ 7) ≤ ((capped G T : ℝ) + 3) * (0.0245926 - B / 10 ^ 7) := by
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [div_le_iff₀ (by norm_num), sub_mul, div_mul_cancel₀ _ (by norm_num)]; norm_num; linarith
  have s1 : 17 * ∑ v ∈ ReflectedRepairs.priv T, pr true (ex G T v) =
      25 * 145450 * ∑ v ∈ ReflectedRepairs.priv T, (ex G T v : ℝ) - 63500 * ReflectedRepairs.surplus G T := by
    unfold ReflectedRepairs.surplus pr; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [if_true]; ring
  have s2 : 17 * ∑ v ∈ ReflectedRepairs.priv T, cost true G T x v = 17 * ∑ v ∈ ReflectedRepairs.priv T, ReflectedRepairs.mass (SinksCandidates.StarS G T x v) +
      8 * ∑ v ∈ ReflectedRepairs.priv T, SinksCandidates.cc G T x v := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [BlockedCandidates.cost, ite_true]; ring
  have o0 : (0:ℝ) ≤ (OddCycles.oddRings T).card := Nat.cast_nonneg _
  have : (25 * 10 ^ 7 + 63500 * ReflectedRepairs.surplus G T + 17 * ∑ t ∈ T, (saving true G T t : ℝ) + 8 * r * ((capped G T : ℝ) + 3)) ≤
      25 * 145450 * ∑ v ∈ ReflectedRepairs.priv T, (ex G T v : ℝ) + 17 * ∑ v with Shared T v, (price10 (a v) (b v) (ex G T v) : ℝ) +
        8 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) + 25 * 46429 * (OddCycles.oddRings T).card := by
    generalize ((capped G T : ℝ) + 3) * (0.0245926 - B / 10 ^ 7) = X at *
    have q' : (r : ℝ) * ((capped G T : ℝ) + 3) ≤ 10 ^ 7 / 2 * X := by
      have e : ((capped G T : ℝ) + 3) * (2 * r / 10 ^ 7) = 2 / 10 ^ 7 * (r * ((capped G T : ℝ) + 3)) := by ring
      rw [e] at q; norm_num at q ⊢; linarith
    norm_num at d m p4 q' ⊢
    nlinarith [h, c1, s1, s2, ec]
  exact_mod_cast this

end TwentySevenExtra
