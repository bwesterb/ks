import BlockedCandidates.Base

/-!
# The savings summed over the bases; inequality (1)
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules ReflectedRepairs SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma sum_flat (hF : Flat T) (h : V → Finset V → ℝ) :
    ∑ t ∈ T, ∑ v ∈ t, h v t = ∑ t ∈ T, ∑ v ∈ t with (through T v).card = 1, h v t + ∑ v with Shared T v, ∑ s ∈ through T v, h v s := by
  rw [sum_swap (T := T) (Shared T) h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.sum_filter_add_sum_filter_not t fun v => (through T v).card = 1]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun v hv => ?_) fun _ _ => rfl
  rw [shared_iff]
  have := hF v
  have : 1 ≤ (through T v).card := covered_iff.1 ⟨t, ht, hv⟩
  omega

section
variable (hS : SavingsTable) (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (a b : V → ℕ)
  (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) (hm : ∀ v ∈ priv T, 1 ≤ ex G T v)
  (hm' : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v)
include hS hx hT hF hab hm hm'

/-- **All costs and all savings**, for both inequalities. -/
theorem all_costs (c : Bool) : ∑ v ∈ priv T, cost c G T x v + ∑ v with Shared T v, mass (StarS G T x v) + ∑ t ∈ T, (saving c G T t : ℝ) ≤
    ∑ v ∈ priv T, pr c (ex G T v) + ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) := by
  have ch : ∀ t : Finset V, ∃ h : V → ℝ, t ∈ T → (∀ a ∈ t, Ok c G T x a t (h a)) ∧ (saving c G T t : ℝ) ≤ ∑ a ∈ t, h a := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨h, hh⟩ := base_save hS hT hF hx c ht hm; exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  choose h hh using ch
  have s1 := Finset.sum_le_sum fun t ht => (hh t ht).2
  rw [sum_flat hF fun v t => h t v] at s1
  have s2 : ∑ v ∈ priv T, cost c G T x v + ∑ t ∈ T, ∑ v ∈ t with (through T v).card = 1, h t v ≤ ∑ v ∈ priv T, pr c (ex G T v) := by
    rw [sum_priv, sum_priv, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv => ((hh t ht).1 v (Finset.mem_filter.1 hv).1).1 (Finset.mem_filter.1 hv).2
  have s3 : ∑ v with Shared T v, mass (StarS G T x v) + ∑ v with Shared T v, ∑ s ∈ through T v, h s v ≤
      ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have sh := (Finset.mem_filter.1 hv).2
    obtain ⟨⟨s, t, hst, e, e1, e2⟩, le⟩ := hab v sh
    have hs := mem_through.1 (show s ∈ through T v by rw [e]; simp)
    have ht := mem_through.1 (show t ∈ through T v by rw [e]; simp)
    have := centre_ok hx hT hst e (b := c) (by rw [e1, e2]; exact hm' v sh) (((hh s hs.1).1 v hs.2).2 sh) (((hh t ht.1).1 v ht.2).2 sh)
    rw [e1, e2, max_eq_left le, min_eq_right le] at this
    rw [e, Finset.sum_pair hst]
    linarith
  linarith
end

/-- **Inequality (1)** with the savings of 046f. -/
theorem first_of (hS : SavingsTable) : FirstInequality := by
  intro V _ x G T hx hT hF unc a b hab hm hm'
  have h := all_costs hS hx hT hF a b hab hm hm' false
  have c := cover_sink (pos_of hx) hT unc
  have c1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (StarS G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [sum_split] at c1
  have s1 : ∑ v ∈ priv T, (vv (ex G T v) : ℝ) = 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) - 129284 * surplus G T := by
    rw [Finset.sum_congr rfl fun v _ => vv_lin _, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold surplus; push_cast; rfl
  simp only [cost, pr, Bool.false_eq_true, if_false, add_zero] at h
  rw [s1] at h
  have : (10 ^ 7 + 129284 * surplus G T + ∑ t ∈ T, (saving false G T t : ℝ)) ≤
      155524 * ∑ v ∈ priv T, (ex G T v : ℝ) + ∑ v with Shared T v, (price (a v) (b v) (ex G T v) : ℝ) := by linarith
  exact_mod_cast this

end BlockedCandidates
