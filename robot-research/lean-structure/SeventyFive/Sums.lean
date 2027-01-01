import SeventyFive.Ordinary

/-!
# The inequality for arrangements (104d (1))

All numbers are counted on the sphere, so twice those of the text.
-/

open Finset SeventyTwo
open scoped Classical
namespace SeventyFive

variable {L : Type*} [Fintype L] [DecidableEq L] {A : Arr L}

/-- The heavy and the ordinary vertices. -/
noncomputable def Hv (A : Arr L) : Finset (Sg L) := A.V.filter fun v => ¬Arr.Od v
noncomputable def Ov (A : Arr L) : Finset (Sg L) := A.V.filter fun v => Arr.Od v

/-- Edges from a heavy to an ordinary vertex, counted at either end. -/
theorem exchange (Φ : Sg L × L → Prop) : ∑ v ∈ Hv A, ((darts A v).filter fun d => Oe A v d ∧ Φ d).card =
    ∑ o ∈ Ov A, ((darts A o).filter fun d => ¬Oe A o d ∧ Φ d).card := by
  have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Hv A) (t := A.F ×ˢ (univ : Finset L))
    (fun v d => d ∈ darts A v ∧ Oe A v d ∧ Φ d)
  have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Ov A) (t := A.F ×ˢ (univ : Finset L))
    (fun v d => d ∈ darts A v ∧ ¬Oe A v d ∧ Φ d)
  refine ((sum_congr rfl fun v _ => ?_).trans (h1.trans ?_)).trans (h2.symm.trans (sum_congr rfl fun v _ => ?_))
  · congr 1; ext d; simp only [bipartiteAbove, mem_filter, mem_product, mem_univ, and_true]
    exact ⟨fun h => ⟨(mem_darts.1 h.1).1.1, h⟩, fun h => h.2⟩
  swap
  · congr 1; ext d; simp only [bipartiteAbove, mem_filter, mem_product, mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨(mem_darts.1 h.1).1.1, h⟩⟩
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨T, a⟩ := d
  have hT := (mem_product.1 hd).1
  by_cases ok : a ∈ A.sd T ∧ Φ (T, a)
  swap
  · rw [card_eq_zero.2, card_eq_zero.2]
    · refine filter_eq_empty_iff.2 fun v _ h => ok ⟨(mem_darts.1 h.1).2.1, h.2.2⟩
    · refine filter_eq_empty_iff.2 fun v _ h => ok ⟨(mem_darts.1 h.1).2.1, h.2.2⟩
  obtain ⟨ha, hΦ⟩ := ok
  obtain ⟨v, w, hvw, e⟩ := card_eq_two.1 (Arr.card_ends_of hT ha)
  have ends : ∀ u, (u ∈ A.cn T ∧ u a = 0) ↔ u = v ∨ u = w := fun u => by
    have := Finset.ext_iff.1 e u; simpa only [mem_filter, mem_insert, mem_singleton] using this
  have ov : Oe A v (T, a) ↔ Arr.Od w := by
    constructor
    · rintro ⟨u, u1, u2, u3, u4⟩; rcases (ends u).1 ⟨u1, u3⟩ with h | h
      · exact absurd h u2
      · exact h ▸ u4
    · intro h; have := (ends w).2 (Or.inr rfl); exact ⟨w, this.1, hvw.symm, this.2, h⟩
  have ow : Oe A w (T, a) ↔ Arr.Od v := by
    constructor
    · rintro ⟨u, u1, u2, u3, u4⟩; rcases (ends u).1 ⟨u1, u3⟩ with h | h
      · exact h ▸ u4
      · exact absurd h u2
    · intro h; have := (ends v).2 (Or.inl rfl); exact ⟨v, this.1, hvw, this.2, h⟩
  have md : ∀ u, (u ∈ A.V ∧ (T, a) ∈ darts A u) ↔ u = v ∨ u = w := fun u => by
    rw [← ends, mem_darts, Arr.mem_cn]; exact ⟨fun h => ⟨⟨h.1, h.2.1.2⟩, h.2.2.2⟩, fun h => ⟨h.1.1, ⟨hT, h.1.2⟩, ha, h.2⟩⟩
  have e1 : bipartiteBelow (fun v d => d ∈ darts A v ∧ Oe A v d ∧ Φ d) (Hv A) (T, a) =
      ({v, w} : Finset (Sg L)).filter fun u => ¬Arr.Od u ∧ Oe A u (T, a) := by
    ext u; simp only [bipartiteBelow, Hv, mem_filter, mem_insert, mem_singleton, ← md]; tauto
  have e2 : bipartiteBelow (fun v d => d ∈ darts A v ∧ ¬Oe A v d ∧ Φ d) (Ov A) (T, a) =
      ({v, w} : Finset (Sg L)).filter fun u => Arr.Od u ∧ ¬Oe A u (T, a) := by
    ext u; simp only [bipartiteBelow, Ov, mem_filter, mem_insert, mem_singleton, ← md]; tauto
  rw [e1, e2]
  by_cases p : Arr.Od v <;> by_cases q : Arr.Od w <;> simp [filter_insert, filter_singleton, ov, ow, p, q]

/-- Sums over the sectors at the vertices of a kind. -/
theorem sum_swap (P : Sg L → Prop) [DecidablePred P] (f : Sg L → Sg L → ℕ) : ∑ v ∈ A.V.filter P, ∑ T ∈ A.sec v, f T v =
    ∑ T ∈ A.F, ∑ v ∈ (A.cn T).filter P, f T v := by
  refine sum_comm' fun v T => ?_
  rw [mem_filter, mem_filter, Arr.mem_sec, Arr.mem_cn]; tauto

set_option maxHeartbeats 1000000 in
/-- **(5)–(7) and the payments, summed.** -/
theorem payments (S : Sep A) (H : A.Heavy2) :
    ∑ T ∈ A.F, (20 * (if Tri A T then A.oc T else 0) + 6 * (if RQ A T then 1 else 0) + 20 * (if A.Quad T then 1 else 0)) ≤
      10 * ∑ v ∈ Hv A, cc (zer v).card + 40 * A.nt := by
  have ex : ∀ T, ∃ g, T ∈ A.F → A.Quad T → Pays A T g := fun T => by
    by_cases h : T ∈ A.F ∧ A.Quad T
    · obtain ⟨g, hg⟩ := exists_pays H h.1 h.2; exact ⟨g, fun _ _ => hg⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose g hg using ex
  have a := sum_le_sum fun v (hv : v ∈ Hv A) => heavy_vertex S (mem_filter.1 hv).1 (mem_filter.1 hv).2
  have b := sum_le_sum fun o (ho : o ∈ Ov A) => ordinary_vertex H hg (mem_filter.1 ho).1 (mem_filter.1 ho).2
  simp only [sum_add_distrib, ← mul_sum] at a b ⊢
  have k : ∑ v ∈ Hv A, K2 A v = ∑ o ∈ Ov A, K2' A o := by
    have := exchange (A := A) fun d => YY A d.1 ∧ YY A (sig d).1
    unfold K2 K2'; convert this
  have l : ∑ v ∈ Hv A, L1 A v = ∑ o ∈ Ov A, L1' A o := by
    have := exchange (A := A) fun d => YY A d.1 ∧ RQ A (sig d).1
    unfold L1 L1'; convert this
  have n : ∑ o ∈ Ov A, 8 = 8 * A.nt := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  have y : ∑ v ∈ Hv A, yv A v = 2 * ∑ T ∈ A.F, if YY A T then 1 else 0 := by
    refine (Arr.sum_sec (A := A) (YY A)).trans ?_
    rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have := Arr.oc_add_hv hT
    split_ifs with h
    · have h1 := h.1; have h2 := h.2; omega
    · rfl
  have r : ∑ v ∈ Hv A, rv A v = ∑ T ∈ A.F, if RQ A T then 1 else 0 := by
    refine (Arr.sum_sec (A := A) (RQ A)).trans (sum_congr rfl fun T _ => ?_)
    split_ifs with h
    · exact h.2
    · rfl
  have q : 2 * ∑ T ∈ A.F, (if A.Quad T then 1 else 0) ≤ ∑ o ∈ Ov A, al A g o := by
    rw [show ∑ o ∈ Ov A, al A g o = _ from sum_swap (fun v => Arr.Od v) (fun T o => if A.Quad T then g T o else 0), mul_sum]
    refine sum_le_sum fun T hT => ?_
    split_ifs with h
    · have := (hg T hT h).total
      rw [filter_true_of_mem fun v hv => h.2 v hv]; exact this
    · exact Nat.zero_le _
  have t : ∑ o ∈ Ov A, bt A o + ∑ T ∈ A.F, (if YY A T then 1 else 0) = ∑ T ∈ A.F, if Tri A T then A.oc T else 0 := by
    have : ∀ o ∈ Ov A, bt A o = ∑ T ∈ A.sec o, if Tri A T ∧ ¬YY A T then 1 else 0 := fun o _ => card_filter _ _
    rw [sum_congr rfl this, show ∑ o ∈ Ov A, (∑ T ∈ A.sec o, if Tri A T ∧ ¬YY A T then 1 else 0) = _ from sum_swap (fun v => Arr.Od v) (fun T _ => if Tri A T ∧ ¬YY A T then 1 else 0),
      ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_const, smul_eq_mul]
    change A.oc T * _ + _ = _
    by_cases h : YY A T
    · have h1 : Tri A T := h.1
      simp [h, h1, h.2]
    · simp [h]
  omega

/-- **(2)**, face by face. -/
theorem strips_bound (H : A.Heavy2) :
    (3 * (∑ T ∈ A.F, if A.Quad T then 1 else 0 : ℕ) + (∑ T ∈ A.F, if (A.sd T).card = 4 ∧ ¬A.Quad T then 1 else 0 : ℕ) : ℤ) ≤
      9 * (∑ T ∈ A.F, (A.sd T).card : ℕ) - 25 * A.F.card - 2 * (∑ T ∈ A.F, A.oc T : ℕ) := by
  have loc : ∀ T ∈ A.F, (0 : ℤ) ≤ (9 * (A.sd T).card - 25 - 2 * A.oc T)
      + 2 * (if (A.sd T).card = 3 then A.oe T else 0 : ℕ)
      - 2 * (if (A.sd T).card ≠ 3 then A.tt T else 0 : ℕ)
      + 2 * (if A.Quad T then A.tt T else 0 : ℕ)
      - 2 * (if (A.sd T).card ≠ 3 ∧ ¬A.Quad T then A.ss T else 0 : ℕ)
      - 3 * (if A.Quad T then 1 else 0 : ℕ)
      - (if (A.sd T).card = 4 ∧ ¬A.Quad T then 1 else 0 : ℕ) := by
    intro T hT
    have h3 := Arr.three_le hT
    have e1 := Arr.oc_add_hv hT
    have e2 := Arr.tt_add_ss (A := A) T
    have e3 := Arr.oe_le_oc hT
    by_cases c3 : (A.sd T).card = 3
    · have e := Arr.tri_count hT c3
      have hQ : ¬A.Quad T := fun h => by have := h.1; omega
      simp only [c3, hQ, ite_true, ite_false, ne_eq, not_true, false_and]
      split_ifs at e ⊢ <;> push_cast <;> omega
    by_cases hQ : A.Quad T
    · have h0 := Arr.hv_zero.2 hQ.2
      have h4 := hQ.1
      simp only [h4, hQ, ite_true, ne_eq, not_true, and_false, ite_false]
      norm_num; omega
    have h0 : (A.sd T).card = 4 → 0 < A.hv T := fun h => Nat.pos_of_ne_zero fun k => hQ ⟨h, Arr.hv_zero.1 k⟩
    have h1 := fun h => Arr.oe_le_sub hT (h0 h)
    simp only [c3, hQ, ite_false, ne_eq, not_false_eq_true, ite_true, and_true]
    split_ifs with h
    · have := h0 h; have := h1 h; push_cast; omega
    · push_cast; omega
  have h := sum_nonneg loc
  have a := Arr.sum_oe_le H
  have b := Arr.sum_strips H
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← Nat.cast_sum] at h
  have a' : (_ : ℤ) ≤ _ := Int.ofNat_le.2 a
  have b' : (_ : ℤ) ≤ _ := Int.ofNat_le.2 b
  push_cast at h a' b' ⊢
  linarith

/-- The faces that are not triangles. -/
theorem others : 10 * ∑ T ∈ A.F, A.oc T + 75 * A.F.card ≤ ∑ T ∈ A.F, (10 * (if Tri A T then A.oc T else 0) + 3 * (if RQ A T then 1 else 0) +
    15 * (if A.Quad T then 1 else 0) + 2 * (if (A.sd T).card = 4 ∧ ¬A.Quad T then 1 else 0) + 25 * (A.sd T).card) := by
  rw [card_eq_sum_ones, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T hT => ?_
  have h3 := Arr.three_le hT
  have e1 := Arr.oc_add_hv hT
  by_cases c3 : Tri A T
  · have : (A.sd T).card = 3 := c3
    simp only [c3, ite_true]; omega
  have c3' : (A.sd T).card ≠ 3 := c3
  by_cases c4 : (A.sd T).card = 4
  · by_cases hQ : A.Quad T
    · simp only [hQ, c3, ite_true, ite_false]; omega
    · have h0 : 0 < A.hv T := Nat.pos_of_ne_zero fun k => hQ ⟨c4, Arr.hv_zero.1 k⟩
      by_cases h1 : A.hv T = 1
      · simp only [hQ, c3, c4, RQ, h1, ite_true, ite_false, and_self, not_false_eq_true]; omega
      · simp only [hQ, c3, c4, RQ, h1, ite_true, ite_false, and_false, and_self, not_false_eq_true]; omega
  · simp only [c3, ite_false]; omega

/-- **104d (1)** (doubled): if each line contains two vertices on at least three lines. -/
theorem arrangement (S : Sep A) (H : A.Heavy2) : (250 : ℤ) + ∑ v ∈ Hv A, (29 * ((zer v).card : ℤ) - 105 -
    5 * (if (zer v).card = 4 then 1 else 0) - 10 * (if (zer v).card = 3 then 1 else 0)) ≤ 11 * A.nt := by
  have h1 := payments S H
  have h2 := strips_bound H
  have h3 := others (A := A)
  have h4 := Arr.sum_oc (A := A)
  have h5 := Arr.sum_sd (A := A)
  have h6 := A.euler
  have od : ∀ v ∈ Hv A, 3 ≤ (zer v).card := fun v hv => by
    have h2 := A.V_two v (mem_filter.1 hv).1
    have := (mem_filter.1 hv).2
    unfold Arr.Od at this; omega
  have h7 : ∑ v ∈ A.V, ((zer v).card - 1) = A.nt + ∑ v ∈ Hv A, ((zer v).card - 1) := by
    rw [← sum_filter_add_sum_filter_not A.V (fun v => Arr.Od v), Arr.nt, card_eq_sum_ones]
    congr 1
    · refine sum_congr rfl fun v hv => ?_
      have := (mem_filter.1 hv).2
      unfold Arr.Od at this; omega
  rw [h7] at h6
  have h8 : ((∑ v ∈ Hv A, ((zer v).card - 1) : ℕ) : ℤ) = ∑ v ∈ Hv A, ((zer v).card : ℤ) - (Hv A).card := by
    rw [card_eq_sum_ones]; push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have := od v hv
    push_cast [Nat.cast_sub (by omega : 1 ≤ (zer v).card)]; ring
  have h9 : ((∑ v ∈ Hv A, cc (zer v).card : ℕ) : ℤ) = 2 * ∑ v ∈ Hv A, ((zer v).card : ℤ) - 4 * (Hv A).card +
      ∑ v ∈ Hv A, (if (zer v).card = 4 then 1 else 0) + 2 * ∑ v ∈ Hv A, (if (zer v).card = 3 then 1 else 0) := by
    rw [card_eq_sum_ones]; push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    have := od v hv
    unfold cc; split_ifs <;> push_cast <;> omega
  have h10 : ∑ v ∈ Hv A, (105 : ℤ) = 105 * (Hv A).card := by simp [mul_comm]
  have h5' : ∑ T ∈ A.F, (A.sd T).card = 4 * A.nt + 2 * ∑ v ∈ Hv A, (zer v).card := by rw [h5, mul_sum]; rfl
  have h6' : (2 : ℤ) + (A.nt + (∑ v ∈ Hv A, ((zer v).card - 1) : ℕ)) ≤ A.F.card := by exact_mod_cast h6
  clear h6 h7 h5
  rw [h8] at h6'
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h1 h3 ⊢
  rw [h10]
  have pos : 0 ≤ ∑ T ∈ A.F, if A.Quad T then 1 else 0 := Nat.zero_le _
  generalize (∑ T ∈ A.F, if (A.sd T).card = 4 ∧ ¬A.Quad T then 1 else 0) = R at h2 h3
  zify at h1 h3 h4 h5' pos
  push_cast at *
  linarith

end SeventyFive
