import RestoredHoles.Gaps

/-!
# Counting slots across the cut (062h §3)
-/

open Finset
open Classical
namespace RestoredHoles

theorem earn_pair {m n : ℕ} (hm : m ≤ 2) (hn : n ≤ 2) :
    (if m = 1 then 205 else 0) + (if m = 1 ∧ n = 2 then 140 else 0) + (if m = 0 ∧ n = 2 then 552 else 0) +
      ((if n = 1 then 205 else 0) + (if n = 1 ∧ m = 2 then 140 else 0) + (if n = 0 ∧ m = 2 then 552 else 0)) ≤ earn m n + earn n m := by
  interval_cases m <;> interval_cases n <;> simp [earn, ell1]

theorem earn_exc {m : ℕ} (hm : m ≤ 2) : (if m = 1 then 205 else 0) - (if m = 1 then 276 else 0) ≤ earn m 0 := by
  interval_cases m <;> simp [earn, ell1]

/-- **The final arithmetic**, without an exception and with one of degree `e`; `p`, `h` are the numbers of other rays of degree five and six. -/
theorem arith {p h e k N12 N02 X : ℕ} (he : e = 0 ∧ k = p + h ∧ p + 2 * h = 18 ∨ (e = 6 ∨ e = 7) ∧ k = p + h + 1 ∧ p + 2 * h + e = 22)
    (h1 : 4 * p + 6 * h ≤ N12 + N02 + 2 * DenseStarts.Uhand k) (h2 : N12 ≤ 2 * p) (h3 : X ≤ p) (h4 : X ≤ e) :
    (5240 : ℤ) ≤ 205 * (2 * p) + 140 * N12 + 552 * N02 - 276 * X + 3776 * (if e = 0 then 0 else 1) := by
  rcases he with ⟨rfl, rfl, hp⟩ | ⟨rfl | rfl, rfl, hp⟩
  · have hh : h ≤ 9 := by omega
    interval_cases h <;> (obtain rfl : p = _ := by exact Nat.eq_sub_of_add_eq hp) <;> norm_num [DenseStarts.Uhand, DenseStarts.small] at h1 ⊢ <;> omega
  · have hh : h ≤ 8 := by omega
    interval_cases h <;> (obtain rfl : p = _ := by exact Nat.eq_sub_of_add_eq (show p + (_ + 6) = 22 by omega)) <;>
      norm_num [DenseStarts.Uhand, DenseStarts.small] at h1 ⊢ <;> omega
  · have hh : h ≤ 7 := by omega
    interval_cases h <;> (obtain rfl : p = _ := by exact Nat.eq_sub_of_add_eq (show p + (_ + 7) = 22 by omega)) <;>
      norm_num [DenseStarts.Uhand, DenseStarts.small] at h1 ⊢ <;> omega

variable {V : Type} [Fintype V]

/-- **The count of 062h §3** for a graph on thirty vertices with 69 edges: `s v w` is the number at `v` of the slot of `w`, `Ex` the set of the
exceptional rays. -/
theorem count {G : SimpleGraph V} {s : V → V → ℕ} {Ex : Finset V} (h30 : Fintype.card V = 30) (hd : ∑ v, G.degree v = 138) (hE : Ex.card ≤ 1)
    (s2 : ∀ v w, s v w ≤ 2) (d456 : ∀ v, v ∉ Ex → G.degree v = 4 ∨ G.degree v = 5 ∨ G.degree v = 6)
    (d4 : ∀ v, v ∉ Ex → G.degree v = 4 → ∀ w, G.Adj v w → s v w = 2)
    (d5 : ∀ v, v ∉ Ex → G.degree v = 5 → ((G.neighborFinset v).filter fun w => s v w = 1).card = 2 ∧
      ((G.neighborFinset v).filter fun w => s v w = 2).card = 1)
    (d6 : ∀ v, v ∉ Ex → G.degree v = 6 → ∀ w, G.Adj v w → s v w = 0)
    (ex : ∀ v ∈ Ex, (∀ w, s v w = 0) ∧ (G.degree v = 6 ∨ G.degree v = 7))
    (loc : ∀ A : Finset V, SevenStarts.pairs G A A ≤ 2 * DenseStarts.Uhand A.card) :
    (5240 : ℤ) ≤ ∑ v ∈ univ.filter (fun v => v ∉ Ex), ∑ w ∈ G.neighborFinset v, earn (s v w) (s w v) + 3776 * Ex.card := by
  set N := fun v => G.neighborFinset v
  have mN : ∀ v w, w ∈ N v ↔ G.Adj v w := fun v w => SimpleGraph.mem_neighborFinset _ _ _
  have cN : ∀ v, (N v).card = G.degree v := fun v => SimpleGraph.card_neighborFinset_eq_degree _ _
  let P := univ.filter fun v => v ∉ Ex ∧ G.degree v = 5
  let H := univ.filter fun v => v ∉ Ex ∧ G.degree v = 6
  let K := P ∪ H ∪ Ex
  have mP : ∀ v, v ∈ P ↔ v ∉ Ex ∧ G.degree v = 5 := fun v => by simp [P]
  have mH : ∀ v, v ∈ H ↔ v ∉ Ex ∧ G.degree v = 6 := fun v => by simp [H]
  have PH : Disjoint P H := disjoint_left.2 fun v a b => by have := ((mP v).1 a).2; have := ((mH v).1 b).2; omega
  have PE : Disjoint (P ∪ H) Ex := disjoint_left.2 fun v a b => by
    rcases mem_union.1 a with k | k
    exacts [((mP v).1 k).1 b, ((mH v).1 k).1 b]
  have cK : K.card = P.card + H.card + Ex.card := by rw [card_union_of_disjoint PE, card_union_of_disjoint PH]
  -- what each side of an edge earns
  let r : V → V → ℤ := fun v w => if v ∉ Ex ∧ G.Adj v w then ((if s v w = 1 then 205 else 0) + (if s v w = 1 ∧ s w v = 2 then 140 else 0) +
    (if s v w = 0 ∧ s w v = 2 then 552 else 0)) - (if w ∈ Ex ∧ s v w = 1 then 276 else 0) else 0
  let f : V → V → ℤ := fun v w => if v ∉ Ex ∧ G.Adj v w then earn (s v w) (s w v) else 0
  have rf : ∀ v w, r v w + r w v ≤ f v w + f w v := by
    intro v w
    by_cases a : G.Adj v w
    swap
    · have b : ¬G.Adj w v := fun h => a h.symm
      simp [r, f, a, b]
    have b := a.symm
    by_cases hv : v ∈ Ex <;> by_cases hw : w ∈ Ex
    · simp [r, f, hv, hw]
    · have := earn_exc (s2 w v)
      simp only [r, f, hv, hw, a, b, (ex v hv).1 w, not_true, not_false_eq_true, false_and, true_and, and_self, if_false, if_true]
      simpa using this
    · have := earn_exc (s2 v w)
      simp only [r, f, hv, hw, a, b, (ex w hw).1 v, not_true, not_false_eq_true, false_and, true_and, and_self, if_false, if_true]
      simpa using this
    · have := earn_pair (s2 v w) (s2 w v)
      simp only [r, f, hv, hw, a, b, not_false_eq_true, false_and, true_and, and_self, if_false, if_true]
      linarith
  have sf : ∑ v, ∑ w, r v w ≤ ∑ v, ∑ w, f v w := by
    have h1 : ∑ v, ∑ w, (r v w + r w v) ≤ ∑ v, ∑ w, (f v w + f w v) := sum_le_sum fun v _ => sum_le_sum fun w _ => rf v w
    simp only [sum_add_distrib] at h1
    rw [sum_comm (f := fun v w => r w v), sum_comm (f := fun v w => f w v)] at h1
    linarith
  have nb : ∀ (v : V) (φ : V → ℤ), v ∉ Ex → ∑ w, (if v ∉ Ex ∧ G.Adj v w then φ w else 0) = ∑ w ∈ N v, φ w := fun v φ hv => by
    rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
    ext w; simp [hv, mN]
  have ef : ∑ v, ∑ w, f v w = ∑ v ∈ univ.filter (fun v => v ∉ Ex), ∑ w ∈ N v, earn (s v w) (s w v) := by
    rw [sum_filter]; refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ Ex
    · simp [f, hv]
    · rw [if_pos hv]; exact nb v _ hv
  -- the counts at one ray
  let c12 := fun v => ((N v).filter fun w => s v w = 1 ∧ s w v = 2).card
  let c02 := fun v => ((N v).filter fun w => s v w = 0 ∧ s w v = 2).card
  let cx := fun v => ((N v).filter fun w => w ∈ Ex ∧ s v w = 1).card
  have er : ∀ v, v ∉ Ex → ∑ w, r v w = 205 * ((N v).filter fun w => s v w = 1).card + 140 * c12 v + 552 * c02 v - 276 * cx v := by
    intro v hv
    have := nb v (fun w => ((if s v w = 1 then 205 else 0) + (if s v w = 1 ∧ s w v = 2 then 140 else 0) +
      (if s v w = 0 ∧ s w v = 2 then 552 else 0)) - (if w ∈ Ex ∧ s v w = 1 then 276 else 0)) hv
    refine this.trans ?_
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib]
    simp only [← sum_filter, sum_const, nsmul_eq_mul, c12, c02, cx]
    ring
  have e0 : ∀ v ∈ Ex, ∑ w, r v w = 0 := fun v hv => sum_eq_zero fun w _ => by simp [r, hv]
  have e4 : ∀ v, v ∉ P ∪ H → v ∉ Ex → ∑ w, r v w = 0 := fun v h1 h2 => by
    have h4 : G.degree v = 4 := by
      rcases d456 v h2 with k | k | k
      · exact k
      · exact absurd (mem_union_left _ ((mP v).2 ⟨h2, k⟩)) h1
      · exact absurd (mem_union_right _ ((mH v).2 ⟨h2, k⟩)) h1
    refine sum_eq_zero fun w _ => ?_
    by_cases a : G.Adj v w
    · have := d4 v h2 h4 w a; simp [r, this]
    · simp [r, a]
  have sr : ∑ v, ∑ w, r v w = ∑ v ∈ P, (205 * 2 + 140 * (c12 v : ℤ) + 552 * c02 v - 276 * cx v) + ∑ v ∈ H, (552 * (c02 v : ℤ)) := by
    rw [← sum_subset (subset_univ (P ∪ H)) fun v _ hv => by
      by_cases h : v ∈ Ex
      exacts [e0 v h, e4 v hv h], sum_union PH]
    congr 1
    · refine sum_congr rfl fun v hv => ?_
      obtain ⟨h1, h2⟩ := (mP v).1 hv
      rw [er v h1, (d5 v h1 h2).1]; push_cast; ring
    · refine sum_congr rfl fun v hv => ?_
      obtain ⟨h1, h2⟩ := (mH v).1 hv
      have z := d6 v h1 h2
      have z1 : ((N v).filter fun w => s v w = 1) = ∅ := filter_eq_empty_iff.2 fun w hw => by rw [z w ((mN v w).1 hw)]; norm_num
      have z2 : c12 v = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw => by rw [z w ((mN v w).1 hw)]; norm_num)
      have z3 : cx v = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw => by rw [z w ((mN v w).1 hw)]; norm_num)
      rw [er v h1, z1, z2, z3, card_empty]; push_cast; ring
  let N12 := ∑ v ∈ P, c12 v
  let N02 := ∑ v ∈ P, c02 v + ∑ v ∈ H, c02 v
  let X := ∑ v ∈ P, cx v
  have tot : ∑ v, ∑ w, r v w = 205 * (2 * (P.card : ℤ)) + 140 * (N12 : ℕ) + 552 * (N02 : ℕ) - 276 * (X : ℕ) := by
    rw [sr, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    simp only [N12, N02, X]; push_cast; ring
  -- the edges out of `K`
  have out : ∀ v, v ∉ Ex → ((N v).filter fun w => w ∉ K).card ≤ c12 v + c02 v + ((N v).filter fun w => s v w = 2).card := by
    intro v _
    rw [← card_union_of_disjoint (disjoint_left.2 fun w a b => by
      have := (mem_filter.1 a).2.1; have := (mem_filter.1 b).2.1; omega)]
    refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    have wE : w ∉ Ex := fun h => h2 (mem_union_right _ h)
    have h4 : G.degree w = 4 := by
      rcases d456 w wE with k | k | k
      · exact k
      · exact absurd (mem_union_left _ (mem_union_left _ ((mP w).2 ⟨wE, k⟩))) h2
      · exact absurd (mem_union_left _ (mem_union_right _ ((mH w).2 ⟨wE, k⟩))) h2
    have h5 := d4 w wE h4 v ((mN v w).1 h1).symm
    have := s2 v w
    rcases (by omega : s v w = 0 ∨ s v w = 1 ∨ s v w = 2) with k | k | k
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h1, k, h5⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h1, k, h5⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨h1, k⟩)
  have inn : ∀ v, G.degree v = ((N v).filter fun w => w ∈ K).card + ((N v).filter fun w => w ∉ K).card := fun v => by
    rw [card_filter_add_card_filter_not, cN]
  have pr : ∑ v ∈ P ∪ H, ((N v).filter fun w => w ∈ K).card ≤ 2 * DenseStarts.Uhand K.card := by
    refine le_trans ?_ (loc K)
    unfold SevenStarts.pairs
    refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (sum_le_sum_of_subset (subset_union_left : P ∪ H ⊆ K))
    rw [← card_filter]; congr 1; ext w; simp [mN, and_comm]
  have b1 : 4 * P.card + 6 * H.card ≤ N12 + N02 + 2 * DenseStarts.Uhand K.card := by
    have a1 : ∑ v ∈ P, (4 : ℕ) ≤ ∑ v ∈ P, (((N v).filter fun w => w ∈ K).card + c12 v + c02 v) := sum_le_sum fun v hv => by
      obtain ⟨h1, h2⟩ := (mP v).1 hv
      have := out v h1; have := inn v; have := (d5 v h1 h2).2
      change ((N v).filter fun w => s v w = 2).card = 1 at this
      omega
    have a2 : ∑ v ∈ H, (6 : ℕ) ≤ ∑ v ∈ H, (((N v).filter fun w => w ∈ K).card + c02 v) := sum_le_sum fun v hv => by
      obtain ⟨h1, h2⟩ := (mH v).1 hv
      have := out v h1; have := inn v; have z := d6 v h1 h2
      have z2 : c12 v = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw => by rw [z w ((mN v w).1 hw)]; norm_num)
      have z3 : ((N v).filter fun w => s v w = 2).card = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw => by rw [z w ((mN v w).1 hw)]; norm_num)
      omega
    rw [sum_union PH] at pr
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at a1 a2
    simp only [N12, N02]; omega
  have b2 : N12 ≤ 2 * P.card := by
    have : ∑ v ∈ P, c12 v ≤ ∑ v ∈ P, 2 := sum_le_sum fun v hv => by
      obtain ⟨h1, h2⟩ := (mP v).1 hv
      rw [← (d5 v h1 h2).1]
      exact card_le_card fun w hw => mem_filter.2 ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2.1⟩
    rw [sum_const, smul_eq_mul] at this; simp only [N12]; omega
  have b3 : X ≤ P.card := by
    have : ∑ v ∈ P, cx v ≤ ∑ v ∈ P, 1 := sum_le_sum fun v _ =>
      (card_le_card fun w hw => (mem_filter.1 hw).2.1 : cx v ≤ Ex.card).trans hE
    rw [sum_const, smul_eq_mul, mul_one] at this; exact this
  have b4 : X ≤ ∑ w ∈ Ex, G.degree w := by
    have a : ∀ v, cx v ≤ ∑ w ∈ Ex, if G.Adj w v then 1 else 0 := fun v => by
      rw [← card_filter]
      exact card_le_card fun w hw => mem_filter.2 ⟨(mem_filter.1 hw).2.1, ((mN v w).1 (mem_filter.1 hw).1).symm⟩
    refine (sum_le_sum fun v _ => a v).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    rw [← card_filter, ← cN]
    exact card_le_card fun v hv => (mN w v).2 (mem_filter.1 hv).2
  -- the sum of the degrees
  have sd : 5 * P.card + 6 * H.card + ∑ w ∈ Ex, G.degree w + 4 * (30 - K.card) = 138 := by
    rw [← hd, ← sum_add_sum_compl K, sum_union PE, sum_union PH]
    have a1 : ∑ v ∈ P, G.degree v = 5 * P.card := by
      rw [sum_congr rfl fun v hv => ((mP v).1 hv).2, sum_const, smul_eq_mul, mul_comm]
    have a2 : ∑ v ∈ H, G.degree v = 6 * H.card := by
      rw [sum_congr rfl fun v hv => ((mH v).1 hv).2, sum_const, smul_eq_mul, mul_comm]
    have q4 : ∀ v ∈ Kᶜ, G.degree v = 4 := fun v hv => by
      have h2 := mem_compl.1 hv
      have wE : v ∉ Ex := fun h => h2 (mem_union_right _ h)
      rcases d456 v wE with k | k | k
      · exact k
      · exact absurd (mem_union_left _ (mem_union_left _ ((mP v).2 ⟨wE, k⟩))) h2
      · exact absurd (mem_union_left _ (mem_union_right _ ((mH v).2 ⟨wE, k⟩))) h2
    have a3 : ∑ v ∈ Kᶜ, G.degree v = 4 * (30 - K.card) := by
      rw [sum_congr rfl q4, sum_const, smul_eq_mul, mul_comm, card_compl, h30]
    omega
  have k30 : K.card ≤ 30 := h30 ▸ card_le_univ K
  change _ ≤ ∑ v ∈ univ.filter (fun v => v ∉ Ex), ∑ w ∈ N v, earn (s v w) (s w v) + _
  rw [← ef]
  refine le_trans ?_ (add_le_add sf le_rfl)
  rw [tot]
  rcases (by omega : Ex.card = 0 ∨ Ex.card = 1) with h0 | h1
  · rw [card_eq_zero.1 h0] at sd b4 ⊢
    rw [sum_empty] at sd b4
    have := arith (e := 0) (Or.inl ⟨rfl, by rw [cK, h0, add_zero], by omega⟩) b1 b2 b3 b4
    simpa using this
  · obtain ⟨z, hz⟩ := card_eq_one.1 h1
    have ez := (ex z (by rw [hz]; exact mem_singleton_self z)).2
    have e1 : ∑ w ∈ Ex, G.degree w = G.degree z := by rw [hz, sum_singleton]
    rw [e1] at sd b4
    have := arith (e := G.degree z) (Or.inr ⟨ez, by rw [cK, h1], by omega⟩) b1 b2 b3 b4
    rw [if_neg (by omega)] at this
    rw [h1]; simpa using this

end RestoredHoles
