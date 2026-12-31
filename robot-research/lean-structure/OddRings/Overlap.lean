import OddRings.Main

/-!
# Weighted sums over overlapping rings (math-model 060d, section 5)
-/

open scoped InnerProductSpace
open TriangleRules (E)
open Real Finset Classical

namespace OddRings
variable {V ι : Type*} {m : ℕ}

/-- All wedges of the rings of a family. -/
noncomputable def wedges (I : Finset ι) (len : ι → ℕ) (y : ∀ k, ZMod (len k) → V) : Set (V × Sym2 V) := {κ | ∃ k ∈ I, ∃ i, wedge (y k) i = κ}

lemma wedgeTurn_eq (x : V → E) (y : ZMod m → V) (i : ZMod m) : wedgeTurn x (wedge y i) = turn (fun i => x (y i)) i := rfl

lemma sum_wedge [NeZero m] (y : ZMod m → V) {K : Finset (V × Sym2 V)} (hK : ∀ i, wedge y i ∈ K) (g : V × Sym2 V → ℝ) :
    ∑ κ ∈ K, (Nat.card {i // wedge y i = κ} : ℝ) * g κ = ∑ i, g (wedge y i) := by
  rw [← sum_fiberwise_of_maps_to (g := wedge y) (t := K) fun i _ => hK i]
  refine sum_congr rfl fun κ _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **The regrouping**: a weighted sum over the rings, place by place, is the sum over the wedges with their total weights. -/
theorem regroup (I : Finset ι) (w : ι → ℝ) (len : ι → ℕ) (nz : ∀ k ∈ I, len k ≠ 0) (y : ∀ k, ZMod (len k) → V) {K : Finset (V × Sym2 V)}
    (hK : ∀ k ∈ I, ∀ i, wedge (y k) i ∈ K) (g : V × Sym2 V → ℝ) :
    ∑ κ ∈ K, load I w len y κ * g κ = ∑ k ∈ I.attach, w k * haveI : NeZero (len k) := ⟨nz k k.2⟩; ∑ i, g (wedge (y k) i) := by
  simp only [load, sum_mul]
  rw [sum_comm, ← sum_attach]
  refine sum_congr rfl fun k _ => ?_
  have : NeZero (len k) := ⟨nz k k.2⟩
  rw [← sum_wedge (y k) (hK k k.2) g, mul_sum]
  exact sum_congr rfl fun κ _ => by ring

/-- **Overlapping rings.**  Odd rings `y k` of rays of one system `x`, with weights `w k ≥ 0`; `K` contains all their wedges (a pivot with the pair of its
neighbours); `load κ` is the total weight of the wedge `κ`.  Then (1), (2) and the bound `180 √2` hold with the total weights. -/
theorem overlap (x : V → E) (I : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ I, 0 ≤ w k) (len : ι → ℕ) (y : ∀ k, ZMod (len k) → V)
    (hy : ∀ k ∈ I, IsRing (len k) fun i => x (y k i)) {K : Finset (V × Sym2 V)} (hK : ∀ k ∈ I, ∀ i, wedge (y k) i ∈ K) :
    π * ∑ k ∈ I, w k ≤ ∑ κ ∈ K, load I w len y κ * half (wedgeTurn x κ) ∧
    ∑ k ∈ I, w k * (len k * best (len k)) ≤ ∑ κ ∈ K, load I w len y κ * wedgeTurn x κ ∧
    π * √2 * ∑ k ∈ I, w k ≤ ∑ κ ∈ K, load I w len y κ * wedgeTurn x κ ∧
    ∑ κ ∈ K, load I w len y κ * cos (wedgeTurn x κ) ≤ ∑ k ∈ I, w k * (len k * (2 * cos (π / len k) - 1)) := by
  have nz : ∀ k ∈ I, len k ≠ 0 := fun k hk => (hy k hk).ne.out
  have two : ∑ k ∈ I, w k * (len k * best (len k)) ≤ ∑ κ ∈ K, load I w len y κ * wedgeTurn x κ := by
    rw [regroup I w len nz y hK, ← sum_attach]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bounds (hy k k.2)).2.1 (hw k k.2)
  refine ⟨?_, two, le_trans ?_ two, ?_⟩
  · rw [regroup I w len nz y hK (fun κ => half (wedgeTurn x κ)), mul_sum, ← sum_attach]
    exact sum_le_sum fun k _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (bounds (hy k k.2)).1 (hw k k.2)
  · rw [mul_sum]
    exact sum_le_sum fun k hk => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (best_gt (hy k hk).three_le).le (hw k hk)
  · rw [regroup I w len nz y hK (fun κ => cos (wedgeTurn x κ)), ← sum_attach I]
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw k k.2)
    have := (hy k k.2).ne
    have b := (bounds (hy k k.2)).2.2
    simp only [wedgeTurn_eq, cos_turn (hy k k.2)]
    exact b

/-- **A price for the wedges**: if no wedge has total weight more than `L`, the wedges alone cost at least `π ∑ w / L` in the sense of (1). -/
theorem overlap_price (x : V → E) (I : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ I, 0 ≤ w k) (len : ι → ℕ) (y : ∀ k, ZMod (len k) → V)
    (hy : ∀ k ∈ I, IsRing (len k) fun i => x (y k i)) {K : Finset (V × Sym2 V)} (hK : ∀ k ∈ I, ∀ i, wedge (y k) i ∈ K)
    {L : ℝ} (hL : ∀ κ ∈ K, load I w len y κ ≤ L) :
    π * ∑ k ∈ I, w k ≤ L * ∑ κ ∈ K, half (wedgeTurn x κ) ∧ π * √2 * ∑ k ∈ I, w k ≤ L * ∑ κ ∈ K, wedgeTurn x κ := by
  obtain ⟨a, -, b, -⟩ := overlap x I w hw len y hy hK
  have t0 : ∀ κ, 0 ≤ wedgeTurn x κ := fun κ => by
    obtain ⟨v, z⟩ := κ
    induction z using Sym2.ind with
    | _ u u' => exact om_nonneg _ _
  refine ⟨a.trans ?_, b.trans ?_⟩ <;> rw [mul_sum]
  · exact sum_le_sum fun κ h => mul_le_mul_of_nonneg_right (hL κ h) (arccos_nonneg _)
  · exact sum_le_sum fun κ h => mul_le_mul_of_nonneg_right (hL κ h) (t0 κ)

end OddRings
