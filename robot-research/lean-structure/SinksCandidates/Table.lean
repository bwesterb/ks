import SinksCandidates.Sums
import SinksCandidates.Odd

/-!
# The table (046b, section 3)

`N k` = number of bases with `k` centres.  `W = N₂ + 3 N₃`, `2w = N₁ + 2 N₂ + 3 N₃`, `L ≤ N₁ + N₂` and
`2L + 6 N₃ ≤ 2w + 2e₃ + N₁`, where `e₃` is the number of centres with two bases of degree three; the bases of degree 2 and 3 have at least
`w - N₁` centres inside.  All bounds are integers; `arith` is a finite check.
-/

open scoped InnerProductSpace

namespace SinksCandidates

open Classical TriangleRules SharedOnce
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (OfType priv ex cen RayCritical)

variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- The bases with `k` centres. -/
noncomputable def lv (T : Finset (Finset V)) (k : ℕ) : Finset (Finset V) := T.filter fun A => (sharedIn T A).card = k

section
variable (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hT

omit [Fintype V] in
/-- Sums over the bases by the number of centres. -/
lemma sum_lv (f : ℕ → ℕ) : ∑ A ∈ T, f (sharedIn T A).card = (lv T 0).card * f 0 + (lv T 1).card * f 1 + (lv T 2).card * f 2 + (lv T 3).card * f 3 := by
  have h := Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.range 4) (g := fun A => (sharedIn T A).card)
    (fun A hA => Finset.mem_range.2 (by have := card_sharedIn_le hT hA; omega)) fun A => f (sharedIn T A).card
  rw [← h]
  have e : ∀ k, ∑ A ∈ T with (sharedIn T A).card = k, f (sharedIn T A).card = (lv T k).card * f k := fun k => by
    rw [Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.1 hA).2], Finset.sum_const, smul_eq_mul]; rfl
  simp only [e, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-- Sums over the centres of a sum over their bases. -/
lemma sum_ends (f : ℕ → ℕ) : ∑ v with Shared T v, ∑ A ∈ through T v, f (sharedIn T A).card =
    (lv T 1).card * f 1 + 2 * (lv T 2).card * f 2 + 3 * (lv T 3).card * f 3 := by
  rw [sum_swap (T := T) (Shared T) fun _ A => f (sharedIn T A).card]
  have : ∀ A ∈ T, ∑ _v ∈ A with Shared T _v, f (sharedIn T A).card = (fun k => k * f k) (sharedIn T A).card := fun A _ => by
    rw [Finset.sum_const, smul_eq_mul]; rfl
  exact (Finset.sum_congr rfl this).trans ((sum_lv hT fun k => k * f k).trans (by ring))

lemma counts (hF : Flat T) : (lv T 0).card + (lv T 1).card + (lv T 2).card + (lv T 3).card = T.card ∧
    numPairs T = (lv T 2).card + 3 * (lv T 3).card ∧ 2 * numShared T = (lv T 1).card + 2 * (lv T 2).card + 3 * (lv T 3).card ∧
    room T ≤ (lv T 1).card + (lv T 2).card ∧
    2 * room T + 6 * (lv T 3).card ≤ 2 * numShared T + 2 * (inner T (lv T 3)).card + (lv T 1).card ∧
    numShared T ≤ (inner T (lv T 2 ∪ lv T 3)).card + (lv T 1).card := by
  have c1 := sum_lv hT fun _ => 1
  have c2 := sum_lv hT fun k => k.choose 2
  have c3 : _ = (lv T 1).card + 2 * (lv T 2).card + 3 * (lv T 3).card := (sum_ends hT fun _ => 1).trans (by norm_num)
  have c4 : _ = 2 * (lv T 1).card + 2 * (lv T 2).card := (sum_ends hT fun k => 3 - k).trans (by norm_num; ring)
  have c5 : _ = 6 * (lv T 3).card := (sum_ends hT fun k => if k = 3 then 2 else 0).trans (by norm_num; ring)
  have c6 : _ = (lv T 1).card := (sum_ends hT fun k => if k = 1 then 1 else 0).trans (by norm_num)
  obtain ⟨a, b, hab⟩ := types hF
  -- the two bases of a centre
  have key : ∀ v ∈ Finset.univ.filter (Shared T), ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i ≤ 3 ∧ j ≤ i ∧ most T v = i - 1 ∧
      (∀ f : ℕ → ℕ, ∑ A ∈ through T v, f (sharedIn T A).card = f i + f j) ∧ (i = 3 → j = 3 → v ∈ inner T (lv T 3)) ∧
      (2 ≤ i → 2 ≤ j → v ∈ inner T (lv T 2 ∪ lv T 3)) := by
    intro v hv
    have sh := (Finset.mem_filter.1 hv).2
    obtain ⟨h, h'⟩ := hab v sh
    have m := most_eq h h'
    obtain ⟨s, t, hst, e, es, et⟩ := h
    have hs : s ∈ through T v := by rw [e]; simp
    have ht : t ∈ through T v := by rw [e]; simp
    have sT := (mem_through.1 hs).1
    have tT := (mem_through.1 ht).1
    have p1 : 0 < (sharedIn T s).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 hs).2, sh⟩⟩
    have p2 : 0 < (sharedIn T t).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 ht).2, sh⟩⟩
    have q1 := card_sharedIn_le hT sT
    have q2 := card_sharedIn_le hT tT
    have es' : (sharedIn T s).card - 1 = a v := (card_mt hs sh).symm.trans es
    have et' : (sharedIn T t).card - 1 = b v := (card_mt ht sh).symm.trans et
    refine ⟨_, _, p1, p2, q1, by omega, by omega, fun f => by rw [e, Finset.sum_pair hst], fun g1 g2 => ?_, fun g1 g2 => ?_⟩
    · refine mem_inner.2 ⟨sh, fun A hA => ?_⟩
      rw [e] at hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact Finset.mem_filter.2 ⟨sT, g1⟩
      · exact Finset.mem_filter.2 ⟨tT, g2⟩
    · have r : ∀ A ∈ T, 2 ≤ (sharedIn T A).card → A ∈ lv T 2 ∪ lv T 3 := fun A hA h => by
        have := card_sharedIn_le hT hA
        have : (sharedIn T A).card = 2 ∨ (sharedIn T A).card = 3 := by omega
        exact Finset.mem_union.2 (this.imp (fun h => Finset.mem_filter.2 ⟨hA, h⟩) fun h => Finset.mem_filter.2 ⟨hA, h⟩)
      refine mem_inner.2 ⟨sh, fun A hA => ?_⟩
      rw [e] at hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact r _ sT g1
      · exact r _ tT g2
  have cin : ∀ S : Finset (Finset V), (inner T S).card = ∑ v with Shared T v, if v ∈ inner T S then 1 else 0 := fun S => by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨(mem_inner.1 h).1, h⟩, fun h => h.2⟩
  have d3 : ∑ v with Shared T v, ∑ _A ∈ through T v, 1 = 2 * numShared T := by
    rw [Finset.sum_congr rfl fun v hv => by
      obtain ⟨i, j, -, -, -, -, -, f, -⟩ := key v hv
      exact f fun _ => 1, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  have d4 : ∑ v with Shared T v, 2 * (2 - most T v) ≤ ∑ v with Shared T v, ∑ A ∈ through T v, (3 - (sharedIn T A).card) :=
    Finset.sum_le_sum fun v hv => by
      obtain ⟨i, j, h1, h2, h3, h4, h5, f, -⟩ := key v hv
      rw [f fun k => 3 - k, h5]; omega
  have d5 : ∑ v with Shared T v, (2 * (2 - most T v) + ∑ A ∈ through T v, if (sharedIn T A).card = 3 then 2 else 0) ≤
      ∑ v with Shared T v, (2 + 2 * (if v ∈ inner T (lv T 3) then 1 else 0) + ∑ A ∈ through T v, if (sharedIn T A).card = 1 then 1 else 0) :=
    Finset.sum_le_sum fun v hv => by
      obtain ⟨i, j, h1, h2, h3, h4, h5, f, g, -⟩ := key v hv
      rw [f fun k => if k = 3 then 2 else 0, f fun k => if k = 1 then 1 else 0, h5]
      by_cases c : v ∈ inner T (lv T 3)
      · rw [ite_eq_left c]; split_ifs <;> omega
      · have : ¬(i = 3 ∧ j = 3) := fun h => c (g h.1 h.2)
        rw [ite_eq_right c]; split_ifs <;> omega
  have d6 : ∑ v with Shared T v, 1 ≤ ∑ v with Shared T v, ((if v ∈ inner T (lv T 2 ∪ lv T 3) then 1 else 0) +
      ∑ A ∈ through T v, if (sharedIn T A).card = 1 then 1 else 0) := Finset.sum_le_sum fun v hv => by
    obtain ⟨i, j, h1, h2, h3, h4, h5, f, -, g⟩ := key v hv
    rw [f fun k => if k = 1 then 1 else 0]
    by_cases c : v ∈ inner T (lv T 2 ∪ lv T 3)
    · rw [ite_eq_left c]; omega
    · have : ¬(2 ≤ i ∧ 2 ≤ j) := fun h => c (g h.1 h.2)
      rw [ite_eq_right c]; split_ifs <;> omega
  have er : ∑ v with Shared T v, 2 * (2 - most T v) = 2 * room T := by unfold room; rw [Finset.mul_sum]
  have ew : ∑ v with Shared T v, 1 = numShared T := by rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
  have ew2 : ∑ v with Shared T v, 2 = 2 * numShared T := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, er, ew2, ← Finset.mul_sum, ← cin] at d5
  rw [Finset.sum_add_distrib, ew, ← cin] at d6
  rw [er] at d4
  have ep : numPairs T = ∑ A ∈ T, (sharedIn T A).card.choose 2 := rfl
  have e2 : Nat.choose 2 2 = 1 := rfl
  have e3 : Nat.choose 3 2 = 3 := rfl
  have e1 : Nat.choose 1 2 = 0 := rfl
  have e0 : Nat.choose 0 2 = 0 := rfl
  simp only [Finset.sum_const, smul_eq_mul, mul_one, e0, e1, e2, e3] at c1 c2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end

/-- The largest number of edges with `n ≤ 9` vertices, by (6) and the two exclusions. -/
def cap : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 5 | 6 => 6 | 7 => 8 | 8 => 9 | 9 => 11 | n => n + 5

lemma cap_of {n e : ℕ} (hn : n ≤ 9) (h : 4 * e ^ 2 ≤ n ^ 2 * (n - 1)) (h8 : ¬(n = 8 ∧ e = 10)) (h9 : ¬(n = 9 ∧ e = 12)) : e ≤ cap n := by
  have : e ≤ 12 := by
    by_contra hc
    have a := Nat.pow_le_pow_left (show 13 ≤ e by omega) 2
    have b : n ^ 2 * (n - 1) ≤ 9 ^ 2 * 8 := Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) (by omega)
    omega
  interval_cases n <;> interval_cases e <;> first | (simp [cap]; done) | omega

set_option maxHeartbeats 4000000 in
/-- **The arithmetic of the table.**  `a`, `b`, `c` bases with 1, 2, 3 centres, `e₃`, `i` centres inside the last and the last two kinds,
`L` room, `o` odd rings, `B` the number of extra pairs. -/
lemma arith {a b c e₃ i L o B w p B₀ : ℕ} (h : 10 ^ 7 + 116381 * p ≤ 416070 * B + 299300 * (b + 3 * c) + 65092 * L + 26177 * o)
    (h2 : 2 * w = a + 2 * b + 3 * c) (l1 : L ≤ a + b) (l2 : 2 * L + 6 * c ≤ 2 * w + 2 * e₃ + a) (l3 : w ≤ i + a) (c3 : c ≤ 9 → e₃ ≤ cap c)
    (c23 : b + c ≤ 9 → i ≤ cap (b + c)) (o1 : w ≤ 10 → o ≤ 2) (o2 : o ≤ 8)
    (row : (w = 7 ∧ p = 22 ∧ B₀ = 24) ∨ (w = 10 ∧ p = 19 ∧ B₀ = 19) ∨ (w = 13 ∧ p = 16 ∧ B₀ = 13) ∨ (w = 6 ∧ p = 24 ∧ B₀ = 26) ∨
      (w = 9 ∧ p = 21 ∧ B₀ = 21) ∨ (w = 12 ∧ p = 18 ∧ B₀ = 15)) : B₀ ≤ B := by
  by_contra hc
  have c9 : c ≤ 8 := by omega
  have b9 : b ≤ 13 := by omega
  rcases row with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    interval_cases c <;> interval_cases b <;> simp only [cap, Nat.reduceAdd, Nat.reduceLeDiff, forall_const, false_implies, zero_add, add_zero] at c3 c23 o1 <;> omega

/-- `n + w = 3|T|`. -/
lemma cover_count (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) : (T.biUnion id).card + numShared T = 3 * T.card ∧
    (priv T).card + numShared T = (T.biUnion id).card := by
  have ec : T.biUnion id = Finset.univ.filter (Covered T) := by
    ext v; simp only [Finset.mem_biUnion, id, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have h1 : ∑ v with Covered T v, (through T v).card = 3 * T.card := by
    have s := sum_swap (T := T) (Covered T) fun _ _ => (1:ℕ)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at s
    rw [s, Finset.sum_congr rfl fun t ht => by
      have : t.filter (Covered T) = t := Finset.filter_true_of_mem fun v hv => ⟨t, ht, hv⟩
      rw [this, (hT t ht).card_eq], Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ v with Covered T v, (through T v).card = ∑ v with Covered T v, (1 + if Shared T v then 1 else 0) :=
    Finset.sum_congr rfl fun v hv => by
      have := covered_iff.1 (Finset.mem_filter.1 hv).2
      have := hF v
      split_ifs with h
      · have := shared_iff.1 h; omega
      · have : ¬2 ≤ (through T v).card := fun h' => h (shared_iff.2 h'); omega
  have cs : ∀ v, Shared T v → Covered T v := fun v h => covered_iff.2 (by have := shared_iff.1 h; omega)
  have h3 : (Finset.univ.filter (Covered T)).filter (Shared T) = Finset.univ.filter (Shared T) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨cs v h, h⟩⟩
  replace h2 := h1.symm.trans h2
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, h3] at h2
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
  have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (Covered T)) (Shared T)
  have h5 : (Finset.univ.filter (Covered T)).filter (fun v => ¬Shared T v) = priv T := by ext v; simp [priv]
  rw [h3, h5] at h4
  rw [ec]
  have : numShared T = (Finset.univ.filter (Shared T)).card := rfl
  replace h2 : 3 * T.card = (Finset.univ.filter (Covered T)).card + (Finset.univ.filter (Shared T)).card := h2
  constructor <;> omega

/-- All that is used about a system with at most 13 centres, as numbers: `a`, `b`, `c` bases with 1, 2, 3 centres. -/
theorem facts (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T)
    (hm : ∀ v ∈ priv T, 1 ≤ ex G T v) (h13 : numShared T ≤ 13) : ∃ a b c e₃ i L o : ℕ,
    10 ^ 7 + 116381 * (priv T).card ≤ 416070 * numExtra G T + 299300 * (b + 3 * c) + 65092 * L + 26177 * o ∧
    2 * numShared T = a + 2 * b + 3 * c ∧ L ≤ a + b ∧ 2 * L + 6 * c ≤ 2 * numShared T + 2 * e₃ + a ∧ numShared T ≤ i + a ∧
    (c ≤ 9 → e₃ ≤ cap c) ∧ (b + c ≤ 9 → i ≤ cap (b + c)) ∧ (numShared T ≤ 10 → o ≤ 2) ∧ o ≤ 8 := by
  have hr := FlatBudget.rays_of hx
  have hT' : ∀ t ∈ T, (orthGraph x).IsNClique 3 t := SharedOnce.basesOf hx hT
  have main := main_sharper x G T hx hT hF unc
  obtain ⟨-, k2, k3, k4, k5, k6⟩ := counts hT hF
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have pa : pActive G T = (priv T).card := by unfold pActive; rw [Finset.filter_true_of_mem hm]
  rw [pa, k2] at main
  have nb : ∀ v, (OddCycles.linked T v).card ≤ 2 := fun v => (Finset.card_le_card fun A hA => mem_through.2
    ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩).trans (hF v)
  have capS : ∀ S ⊆ T, S.card ≤ 9 → (inner T S).card ≤ cap S.card := fun S hS h => by
    obtain ⟨h1, h2, h3⟩ := few_centres x T S hr hT' hF hS
    exact cap_of h h1 h2 h3
  have s3 : lv T 3 ⊆ T := Finset.filter_subset _ _
  have s2 : lv T 2 ⊆ T := Finset.filter_subset _ _
  have cu : (lv T 2 ∪ lv T 3).card = (lv T 2).card + (lv T 3).card := Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun A h1 h2 => by
    have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega)
  have c23 := capS _ (Finset.union_subset s2 s3)
  rw [cu] at c23
  exact ⟨_, _, _, _, _, _, _, by omega, k3, k4, k5, k6, capS _ s3, c23,
    fun h => OddCycles.rings_le_two hr hT' nb (by omega), eight_rings x T hr hT' hF h13⟩

/-- **The theorem of 046b.** -/
theorem the_table : TheTable := by
  intro V _ x G T hx hT hF unc hm n
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have fin : numShared T ≤ 13 → ∀ B₀, _ → B₀ ≤ numExtra G T := fun h13 B₀ row => by
    obtain ⟨a, b, c, e₃, i, L, o, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := facts hx hT hF unc hm h13
    exact arith (B₀ := B₀) (w := numShared T) (p := (priv T).card) h1 h2 h3 h4 h5 h6 h7 h8 h9 row
  have nd : n = (T.biUnion id).card := rfl
  refine ⟨fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_⟩ <;>
    exact fin (by omega) _ (by omega)

/-- **Ray-critical systems.** -/
theorem the_table_critical : TheTableCritical := fun x G T hx hT hF unc hc =>
  the_table x G T hx hT hF unc fun _ hv => ReflectedRepairs.private_pos unc hc (ReflectedRepairs.mem_priv.1 hv)

end SinksCandidates
