import IntegralRank.Components

/-!
# The finite profiles (057zzax, section 1)

READ THIS.  `profile`: the terms of a dependence modulo a prime `p ≥ 5` have all the properties `Profile`, if the rows are independent over ℝ, on at most 31 real rays.  From `ModularRank`: `primeBound` (needs `EqualAbs`),
`densityTwo`, `fiveLess`, `star_two`, `eq_card`.  Proved here: the lower bounds of the sum over the pairs of mates, the strict projection inequality, `H ≥ 4`, `E ≥ 9`, `H ≤ E ≤ 16`, `c ≤ H - 3`.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used mem_used mult_pos mates outer ends)
open ModularRank

namespace IntegralRank

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-! ### The sum over the pairs of mates -/

theorem sum_offDiag (t : Finset V) (e : V → ℝ) : ∑ p ∈ t.offDiag, e p.1 * e p.2 = (∑ v ∈ t, e v) ^ 2 - ∑ v ∈ t, e v ^ 2 := by
  have h : ∑ p ∈ t ×ˢ t, e p.1 * e p.2 = (∑ v ∈ t, e v) ^ 2 := by rw [sum_product, sq, sum_mul_sum]
  rw [← h, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag t), sum_diag]; simp only [sq]; ring

/-- The number of high rays in the bases. -/
theorem weight_eq (T : Finset (Finset V)) : weight T = ∑ t ∈ T, ∑ v ∈ t, if 3 ≤ mult T v then 1 else 0 := by
  have : ∀ t ∈ T, (∑ v ∈ t, if 3 ≤ mult T v then 1 else 0) = ∑ v ∈ high T, if v ∈ t then 1 else 0 := fun t ht => by
    rw [← sum_filter, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext v; rw [mem_filter, mem_filter, mem_high]; exact and_comm
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mult, card_filter]

theorem three_terms {a b c i j k : ℝ} (ha : a = 0 ∧ i = 0 ∨ 1 ≤ a ∧ i = 1) (hb : b = 0 ∧ j = 0 ∨ 1 ≤ b ∧ j = 1) (hc : c = 0 ∧ k = 0 ∨ 1 ≤ c ∧ k = 1) :
    0 ≤ ((a + (b + c)) ^ 2 - (a ^ 2 + (b ^ 2 + c ^ 2))) / 2 ∧ i + (j + k) - 1 ≤ ((a + (b + c)) ^ 2 - (a ^ 2 + (b ^ 2 + c ^ 2))) / 2 ∧
      2 * (i + (j + k)) - 3 ≤ ((a + (b + c)) ^ 2 - (a ^ 2 + (b ^ 2 + c ^ 2))) / 2 := by
  have e : ((a + (b + c)) ^ 2 - (a ^ 2 + (b ^ 2 + c ^ 2))) / 2 = a * b + a * c + b * c := by ring
  rw [e]
  rcases ha with ⟨rfl, rfl⟩ | ⟨a1, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨b1, rfl⟩ <;> rcases hc with ⟨rfl, rfl⟩ | ⟨c1, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    first | (norm_num; done) | nlinarith

theorem lower (tri : ∀ t ∈ T, t.card = 3) (lo : ∀ v ∈ used T, 2 ≤ mult T v) :
    0 ≤ pairSum 2 T ∧ (weight T : ℝ) - T.card ≤ pairSum 2 T ∧ 2 * (weight T : ℝ) - 3 * T.card ≤ pairSum 2 T := by
  have w : (weight T : ℝ) = ∑ t ∈ T, ∑ v ∈ t, if 3 ≤ mult T v then (1 : ℝ) else 0 := by rw [weight_eq]; push_cast; rfl
  have p : pairSum 2 T = ∑ t ∈ T, (∑ p ∈ t.offDiag, (exc 2 T p.1 * exc 2 T p.2 : ℝ)) / 2 := by rw [pairSum, sum_div]
  have key : ∀ t ∈ T, 0 ≤ (∑ p ∈ t.offDiag, (exc 2 T p.1 * exc 2 T p.2 : ℝ)) / 2 ∧ (∑ v ∈ t, if 3 ≤ mult T v then (1 : ℝ) else 0) - 1 ≤ (∑ p ∈ t.offDiag, (exc 2 T p.1 * exc 2 T p.2 : ℝ)) / 2 ∧
      2 * (∑ v ∈ t, if 3 ≤ mult T v then (1 : ℝ) else 0) - 3 ≤ (∑ p ∈ t.offDiag, (exc 2 T p.1 * exc 2 T p.2 : ℝ)) / 2 := fun t ht => by
    have one : ∀ v ∈ t, (exc 2 T v : ℝ) = 0 ∧ (if 3 ≤ mult T v then (1 : ℝ) else 0) = 0 ∨ 1 ≤ (exc 2 T v : ℝ) ∧ (if 3 ≤ mult T v then (1 : ℝ) else 0) = 1 := fun v hv => by
      have := lo v (mem_used.2 ⟨t, ht, hv⟩)
      by_cases k : 3 ≤ mult T v
      · right; rw [ite_eq_left k]; exact ⟨by exact_mod_cast (by unfold exc; omega : 1 ≤ exc 2 T v), rfl⟩
      · left; rw [ite_eq_right k]; exact ⟨by exact_mod_cast (by unfold exc; omega : exc 2 T v = 0), rfl⟩
    rw [sum_offDiag t fun v => (exc 2 T v : ℝ)]
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.1 (tri t ht)
    have na : a ∉ ({b, c} : Finset V) := by simp [ab, ac]
    have nb : b ∉ ({c} : Finset V) := by simp [bc]
    simp only [sum_insert na, sum_insert nb, sum_singleton]
    exact three_terms (one a (by simp)) (one b (by simp)) (one c (by simp))
  have c1 : (T.card : ℝ) = ∑ t ∈ T, (1 : ℝ) := by simp
  have c3 : 3 * (T.card : ℝ) = ∑ t ∈ T, (3 : ℝ) := by simp [mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [p]; exact sum_nonneg fun t ht => (key t ht).1
  · rw [p, w, c1, ← sum_sub_distrib]; exact sum_le_sum fun t ht => (key t ht).2.1
  · rw [p, w, c3, mul_sum, ← sum_sub_distrib]; exact sum_le_sum fun t ht => (key t ht).2.2

/-! ### Numbers of high rays -/

theorem num_sum (m : ℕ) (T : Finset (Finset V)) : numOf m T = ∑ v ∈ used T, if mult T v = m then 1 else 0 := by rw [numOf, card_filter]

theorem total_num (b : ∀ v ∈ used T, 2 ≤ mult T v ∧ mult T v ≤ 5) : total 2 T = numOf 3 T + 2 * numOf 4 T + 3 * numOf 5 T := by
  rw [num_sum, num_sum, num_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, total]
  refine sum_congr rfl fun v hv => ?_
  have := b v hv; unfold exc
  obtain k | k | k | k : mult T v = 2 ∨ mult T v = 3 ∨ mult T v = 4 ∨ mult T v = 5 := by omega
  all_goals rw [k]; norm_num

theorem high_num (b : ∀ v ∈ used T, 2 ≤ mult T v ∧ mult T v ≤ 5) : (high T).card = numOf 3 T + numOf 4 T + numOf 5 T := by
  rw [num_sum, num_sum, num_sum, ← sum_add_distrib, ← sum_add_distrib, high, card_filter]
  refine sum_congr rfl fun v hv => ?_
  have := b v hv
  obtain k | k | k | k : mult T v = 2 ∨ mult T v = 3 ∨ mult T v = 4 ∨ mult T v = 5 := by omega
  all_goals rw [k]; norm_num

/-! ### The strict projection inequality -/

/-- Equality in `t ≥ 5 r + 2 d`: all other high rays are mates. -/
theorem all_mates (h : EvenBases.Unit x T) (lo : ∀ v ∈ used T, 2 ≤ mult T v) {v : V} (hv : v ∈ used T) (e : T.card = 5 * mult T v + 2 * dsum 2 T v) : total 2 T = exc 2 T v + dsum 2 T v := by
  have oc := outer_mu h lo (by norm_num) v
  obtain ⟨n, two⟩ := eq_card h lo hv (by omega)
  have d1 : v ∉ mates T v := fun k => by obtain ⟨_, _, _, _, ne⟩ := EvenBases.mem_mates.1 k; exact ne rfl
  have d2 : Disjoint (insert v (mates T v)) (ends T v) := disjoint_left.2 fun z hz hz' => by
    rcases mem_insert.1 hz with e | e
    · exact (h.ends_adj hz').1 e
    · exact (h.ends_adj hz').2.1 e
  have sub : insert v (mates T v) ∪ ends T v ⊆ used T := by
    intro z hz
    rcases mem_union.1 hz with k | k
    · rcases mem_insert.1 k with rfl | k
      · exact hv
      · obtain ⟨t, ht, -, k, -⟩ := EvenBases.mem_mates.1 k; exact mem_used.2 ⟨t, ht, k⟩
    · obtain ⟨t, ht, k⟩ := mem_biUnion.1 k; exact mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint d2, card_insert_of_notMem d1, h.card_mates, h.card_ends, n]; omega)
  rw [total, ← eq, sum_union d2, sum_insert d1, sum_eq_zero (s := ends T v) fun z hz => by rw [exc, two z hz, Nat.sub_self], add_zero, dsum, mate_eq]

/-- **Section 1 and the bound of section 3**: the terms of a dependence have the properties `Profile`. -/
theorem profile (eq : EqualAbs) {p : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) (hx : RealRays x) (hT : Bases x T) (n31 : (used T).card ≤ 31) (ne : T.Nonempty) (ind : Indep ℝ T) {c : Finset V → ZMod p}
    (c0 : ∀ t ∈ T, c t ≠ 0) (hc : ∀ v, rel T c v = 0) : Profile T := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, f1, f2⟩ := primeBound eq V x T p hp p5 hx hT n31 ind c ne c0 hc
  have lo := fun v hv => (b v hv).1
  obtain ⟨y, h1, h2, h3, -⟩ := exists_unit_pr hx
  have h := unit_of' h1 h2 h3 hT
  obtain ⟨d1, d2, d3⟩ := densityTwo V x T hx hT lo
  have five := fiveLess V x T hx hT ne lo ind
  have ex : 2 * (used T).card + total 2 T = 3 * T.card := by
    have : (2 * (used T).card + total 2 T : ℝ) = 3 * T.card := by rw [d1]; ring
    exact_mod_cast this
  have tn := total_num b; have hn := high_num b
  have four : 4 ≤ (high T).card := by omega
  refine ⟨b, fun v hv => star_two h lo hv, fun v hv => ?_, five, ex, d2, lower (fun t ht => (hT t ht).card_eq) lo, ⟨f1, fun k3 k4 => ?_⟩, ⟨four, by omega, by omega, by omega⟩, ?_⟩
  · have hv' := (mem_filter.1 hv).1; have r3 := mem_high.1 hv
    refine lt_of_le_of_ne (d3 v hv').1 fun e => ?_
    have := all_mates h lo hv' e.symm
    unfold exc at this; omega
  · refine lt_of_le_of_ne f1 fun e => ?_
    rcases f2 e.symm with k | k <;> omega
  · refine componentBound V x T (ZMod p) c (fun z => ?_) hx hT ind c0 hc four
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast z
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 this); omega

end IntegralRank
