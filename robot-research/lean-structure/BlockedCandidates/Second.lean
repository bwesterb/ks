import BlockedCandidates.Turn

/-!
# Inequality (2) with the turns of the centres (section 5), for any number of bases and rays

`turn_costs`: the savings of the bases, where a centre of code `11` with one extra neighbour whose bases have no private ray with `m = 1` may take its raw cost with the turn instead of its
price.  `second_turn`: inequality (2) with these costs and the better bound for the marks.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules ReflectedRepairs SinksCandidates
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget
open SharedOnce (Al prF)
open SixCycles (turn)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- The mean of the charge of a centre, with the masses of its marks (the first step of `SharedOnce.mean_shared`). -/
lemma shF_mean (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (hs : Shared T v) : ∫ p, SharedOnce.shF G T x v p ∂dir =
    ex G T v * TwoAverages.h0 + ∑ A ∈ through T v, ∑ w ∈ FlatBudget.mt T A v, dir.real (Al T x v w) := by
  have i1 := integrable_finsetSum (μ := dir) (FlatBudget.ext G T v) fun u _ => SharedOnce.ind (SharedOnce.mPr (x := x) v u)
  have i2 := fun A => integrable_finsetSum (μ := dir) (FlatBudget.mt T A v) fun w _ => SharedOnce.ind (SharedOnce.mAl (T := T) (x := x) v w)
  have i3 := integrable_finsetSum (μ := dir) (through T v) fun A _ => i2 A
  have hc : Covered T v := covered_iff.2 (by have := shared_iff.1 hs; omega)
  unfold SharedOnce.shF
  rw [integral_add i1 i3, integral_finsetSum _ fun u _ => SharedOnce.ind (SharedOnce.mPr v u), integral_finsetSum _ fun A _ => i2 A]
  congr 1
  · rw [Finset.sum_congr rfl fun u _ => integral_indicator_one (SharedOnce.mPr v u), Finset.sum_congr rfl fun u hu => SharedOnce.pr_mean hx hT hc hu,
      Finset.sum_const, nsmul_eq_mul]; rfl
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_finsetSum _ fun w _ => SharedOnce.ind (SharedOnce.mAl v w)]
    exact Finset.sum_congr rfl fun w _ => integral_indicator_one (SharedOnce.mAl v w)

/-- The costs that a centre may take: its price, or at code `11` with one extra neighbour, when no request comes, the raw cost with the turn. -/
def Costs (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a b : V → ℕ) (U : V → ℝ) : Prop :=
  ∀ v, Shared T v → U v = price (a v) (b v) (ex G T v) ∨
    (a v = 1 ∧ b v = 1 ∧ ex G T v = 1 ∧ (∀ t ∈ through T v, ones G T t = 0) ∧ U v = 234938 + 2 * (155524 - 60000 * gF (turn T x v)))

section
variable (hS : SavingsTable) (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {a b : V → ℕ}
  (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) (hm : ∀ v ∈ priv T, 1 ≤ ex G T v)
  (hm' : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v) {U : V → ℝ} (hU : Costs G T x a b U)
include hS hx hT hF hab hm hm' hU

/-- **All costs and all savings** (as `all_costs`). -/
theorem turn_costs (c : Bool) : ∑ v ∈ priv T, cost c G T x v + ∑ v with Shared T v, mass (StarS G T x v) + ∑ t ∈ T, (saving c G T t : ℝ) ≤
    ∑ v ∈ priv T, pr c (ex G T v) + ∑ v with Shared T v, U v := by
  have ch : ∀ t : Finset V, ∃ h : V → ℝ, t ∈ T → (∀ a ∈ t, Ok c G T x a t (h a)) ∧ (saving c G T t : ℝ) ≤ ∑ a ∈ t, h a ∧ (ones G T t = 0 → ∀ v, h v = 0) := fun t => by
    by_cases ht : t ∈ T
    · by_cases o : ones G T t = 0
      · refine ⟨fun _ => 0, fun _ => ⟨fun a ha => ok_zero hx hT c ht ha, ?_, fun _ _ => rfl⟩⟩
        unfold saving; rw [o]; simp [tab]
      · obtain ⟨h, h1, h2⟩ := base_save hS hT hF hx c ht hm; exact ⟨h, fun _ => ⟨h1, h2, fun e => absurd e o⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  choose h hh using ch
  have s1 := Finset.sum_le_sum fun t ht => (hh t ht).2.1
  rw [sum_flat hF fun v t => h t v] at s1
  have s2 : ∑ v ∈ priv T, cost c G T x v + ∑ t ∈ T, ∑ v ∈ t with (through T v).card = 1, h t v ≤ ∑ v ∈ priv T, pr c (ex G T v) := by
    rw [sum_priv, sum_priv, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv => ((hh t ht).1 v (Finset.mem_filter.1 hv).1).1 (Finset.mem_filter.1 hv).2
  have s3 : ∑ v with Shared T v, mass (StarS G T x v) + ∑ v with Shared T v, ∑ s ∈ through T v, h s v ≤ ∑ v with Shared T v, U v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have sh := (Finset.mem_filter.1 hv).2
    obtain ⟨⟨s, t, hst, e, e1, e2⟩, le⟩ := hab v sh
    have hs := mem_through.1 (show s ∈ through T v by rw [e]; simp)
    have ht := mem_through.1 (show t ∈ through T v by rw [e]; simp)
    rcases hU v sh with u | ⟨a1, b1, m1, z, u⟩
    · have := centre_ok hx hT hst e (b := c) (by rw [e1, e2]; exact hm' v sh) (((hh s hs.1).1 v hs.2).2 sh) (((hh t ht.1).1 v ht.2).2 sh)
      rw [e1, e2, max_eq_left le, min_eq_right le] at this
      rw [e, Finset.sum_pair hst, u]
      linarith
    · have hL := linear_of_embedding hx hT
      have r := raw_one' (pos_of hx) hT hL hst e (e1.trans a1) (e2.trans b1) m1
      have k := SixCycles.star_savS hT hL (G := G) (x := x) hst (show s ∈ through T v by rw [e]; simp)
      have k1 := SixCycles.savS_nonneg (G := G) (T := T) (x := x) v s
      have k2 := SixCycles.savS_nonneg (G := G) (T := T) (x := x) v t
      rw [Finset.sum_eq_zero fun q hq => (hh q (mem_through.1 hq).1).2.2 (z q hq) v, u]
      linarith
  linarith

/-- **Inequality (2) with the turns.** -/
theorem second_turn (hM : MarkTurn) (unc : GraphUncolourable G T) :
    25 * 10 ^ 7 + 63500 * (surplus G T : ℝ) + 17 * ∑ t ∈ T, (saving true G T t : ℝ) + 8 * 40000 * ∑ v with Shared T v, ((a v : ℝ) + b v) * gF (turn T x v) ≤
      25 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) + 17 * ∑ v with Shared T v, U v +
        8 * ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) + 25 * 46429 * (OddCycles.oddRings T).card := by
  have h := turn_costs hS hx hT hF hab hm hm' hU true
  have hL := linear_of_embedding hx hT
  have c := cover_sink (pos_of hx) hT unc
  have c1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (StarS G T x v) := by
    unfold mass; rw [← Finset.mul_sum]; linarith
  rw [sum_split] at c1
  have d := SharedOnce.second hx hT hF unc
  have ep : (Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v) = priv T := by ext v; simp [priv]
  rw [ep] at d
  have ec : ∑ v ∈ priv T, cc G T x v = 10 ^ 7 / 2 * ∑ v ∈ priv T, ∫ p, prF G T x v p ∂dir := by
    unfold cc; rw [Finset.mul_sum]
  have p4 : 10 ^ 7 / 2 * ∑ v with Shared T v, ∫ p, SharedOnce.shF G T x v p ∂dir + 40000 * ∑ v with Shared T v, ((a v : ℝ) + b v) * gF (turn T x v) ≤
      ∑ v with Shared T v, (446582 * (ex G T v : ℝ) + 122963 * (a v + b v)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have hs := (Finset.mem_filter.1 hv).2
    have m := (shF_mean hx hT hs (G := G)).le
    have z : (FlatBudget.Z T v : ℝ) = a v + b v := by rw [Z_eq (hab v hs).1]; push_cast; rfl
    have k : 10 ^ 7 / 2 * ∑ A ∈ through T v, ∑ w ∈ FlatBudget.mt T A v, dir.real (Al T x v w) ≤ (a v + b v) * (122963 - 40000 * gF (turn T x v)) := by
      rw [← z]; unfold FlatBudget.Z; push_cast; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      rw [Finset.mul_sum, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
      obtain ⟨h1, h2, h3⟩ := FlatBudget.mem_mt.1 hw
      exact mark_turn hM hx hT hF (mem_through.1 hA).1 (mem_through.1 hA).2 h2 h1 hs
    have hh := mul_le_mul_of_nonneg_left (abs_le.1 TwoAverages.h0_num).2 (Nat.cast_nonneg (ex G T v) : (0:ℝ) ≤ _)
    norm_num at hh k m ⊢
    linarith
  have s1 : 17 * ∑ v ∈ priv T, pr true (ex G T v) = 25 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) - 63500 * surplus G T := by
    unfold surplus pr; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [if_true]; ring
  have s2 : 17 * ∑ v ∈ priv T, cost true G T x v = 17 * ∑ v ∈ priv T, mass (StarS G T x v) + 8 * ∑ v ∈ priv T, cc G T x v := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [cost, if_true]; ring
  have o0 : (0:ℝ) ≤ (OddCycles.oddRings T).card := Nat.cast_nonneg _
  norm_num at d ⊢
  linarith
end

end BlockedCandidates
