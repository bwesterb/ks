import ThirtyFiveContacts.Count

/-!
# Thirty-five contacts: main theorems (math-model 063b)

What is open: `ClashBound cMax` (inequality (1), the grid sum of `frame.cpp`) and `PriceBound (2935/100000) (12/1000)` (section 4, the
same run).  Both speak of three scalar parameters only.  Everything else is proved here.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtyFiveContacts
open Polygon (Frame)
open TwoWinners (numContacts contacts)

/-! ### 1. The average, for any graph and any random ranking -/

/-- **The average over a random ranking.** -/
theorem average_theorem : AverageTheorem := average

/-- **At least `1/c` contacts** if every contact clashes with chance at most `c`. -/
theorem average_count_theorem : AverageCount := average_count

/-! ### 2. The random frame and its score (see also `score_smul`, `score_map`, `measurable_score`, `ties_null`, `frames_invariant`) -/

/-- **A strict ranking**: almost surely all rays have different scores. -/
theorem strict_ranking {V : Type} [Finite V] (x : V → E) (hx : BowTies.IsRays x) :
    ∀ᵐ f ∂frames, Function.Injective fun v => score f.1 f.2 (x v) := by
  filter_upwards [no_ties hx] with f hf v u h
  by_contra q
  exact hf v u q h

/-! ### 3. Section 1: three scalar parameters -/

/-- **Section 1 of 063b**: the clash probability of two bases is `prob α β`. -/
theorem reduction_theorem : ReductionTheorem := reduction

lemma price_zero {c : ℝ} (h : ClashBound c) : PriceBound c 0 := fun i j h1 h2 α β h3 h4 => by
  rw [zero_mul, sub_zero]; exact h i j h1 h2 α β h3 h4

/-- **The borders of the bins are no exception.** -/
theorem all_angles_theorem (c : ℝ) : AllAngles c := by
  intro h x m n y m' n' h1 h2 xy
  obtain ⟨_, -, _, -, -, -, le⟩ := both_le (F := fun _ _ => c) continuous_const (fun _ _ => rfl) h h1 h2 xy
  exact le

/-! ### 4. The count -/

/-- **From any bound to the count.** -/
theorem count_theorem {c : ℝ} (h : ClashBound c) : CountTheorem c := by
  intro V _ x T hx hT hG
  have := price_count (price_zero h) x T hx hT hG
  linarith

/-- **At least 35 contacts** (063b), from inequality (1). -/
theorem thirty_five (h : ClashBound cMax) : ThirtyFive := by
  intro V _ x T hx hT hG
  have := count_theorem h x T hx hT hG
  by_contra hn
  have hn : (numContacts x T : ℝ) ≤ 34 := by exact_mod_cast (by omega : numContacts x T ≤ 34)
  unfold cMax at this
  linarith

/-- **The price of contacts at small angles** (063b, section 4), for any constants. -/
theorem price_theorem {A K : ℝ} (h : PriceBound A K) : PriceTheorem A K := price_count h

/-- **Section 4 alone gives both**: at least 35 contacts, and with exactly 35 the sum of `d²` over the 70 ends is at most `109/48`. -/
theorem thirty_five_price (h : PriceBound (2935 / 100000) (12 / 1000)) : ThirtyFivePrice := by
  intro V _ x T hx hT hG
  have := price_theorem h x T hx hT hG
  have D0 : 0 ≤ dSum x T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · by_contra hn
    have hn : (numContacts x T : ℝ) ≤ 34 := by exact_mod_cast (by omega : numContacts x T ≤ 34)
    linarith
  · intro hn
    rw [hn] at this; push_cast at this
    linarith

/-- The same for a Kochen-Specker system and all its bases. -/
theorem thirty_five_ks (h : ClashBound cMax) {V : Type} [Fintype V] (x : V → E) (hx : IsKS x) :
    35 ≤ numContacts x ((orthGraph x).cliqueFinset 3) := by
  refine thirty_five h x _ ⟨hx.ne_zero, hx.not_parallel⟩ (fun B hB => SimpleGraph.mem_cliqueFinset_iff.1 hB) ?_
  convert hx.uncol

end ThirtyFiveContacts
