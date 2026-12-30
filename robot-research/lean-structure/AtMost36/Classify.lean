import AtMost36.Search

/-!
# The seven lines, part 3: every flat system is one of them
-/

namespace AtMost36

open Classical TriangleRules
open EndPrices

set_option linter.unusedSectionVars false
set_option linter.deprecated false

theorem line_ok {i k : ℕ} (hi : i < 7) (hk : k < 24) :
    Named (FlatFits.triples 29 (EndpointCaps.lines.getD i [])) (centres i ∘ order k) := by
  obtain ⟨h1, h2, h3, h4⟩ := line_named i hi
  obtain ⟨p1, p2⟩ := order_facts k hk
  refine ⟨fun a b e => p1 _ _ (h1 _ _ e), fun t ht => ?_, h3, fun v hv s hs t ht vs vt => ?_⟩
  · by_contra h
    exact Finset.notMem_empty t (Finset.card_eq_zero.1 h2 ▸ Finset.mem_filter.2 ⟨ht, h⟩)
  have := h4 v fun a => by obtain ⟨b, rfl⟩ := p2 a; exact hv b
  exact Finset.card_le_one.1 this s (Finset.mem_filter.2 ⟨hs, vs⟩) t (Finset.mem_filter.2 ⟨ht, vt⟩)

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem value_eq (n : ℕ → ℕ) (h15 : n 15 = 0)
    (w0 : n 1 + (n 3 + (n 5 + (n 7 + (n 9 + (n 11 + (n 13 + n 15)))))) = 2)
    (w1 : n 2 + (n 3 + (n 6 + (n 7 + (n 10 + (n 11 + (n 14 + n 15)))))) = 2)
    (w2 : n 4 + (n 5 + (n 6 + (n 7 + (n 12 + (n 13 + (n 14 + n 15)))))) = 2)
    (w3 : n 8 + (n 9 + (n 10 + (n 11 + (n 12 + (n 13 + (n 14 + n 15)))))) = 2)
    (tot : n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6 + n 7 + n 8 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 = 11) :
    ∀ m < 16, n m = value (n 3) (n 5) (n 6) (n 7) (n 9) (n 10) (n 11) (n 12) (n 13) (n 14) m := by
  intro m hm
  have e0 : 2 - (n 3 + n 5 + n 7 + n 9 + n 11 + n 13) = n 1 := by omega
  have e1 : 2 - (n 3 + n 6 + n 7 + n 10 + n 11 + n 14) = n 2 := by omega
  have e2 : 2 - (n 5 + n 6 + n 7 + n 12 + n 13 + n 14) = n 4 := by omega
  have e3 : 2 - (n 9 + n 10 + n 11 + n 12 + n 13 + n 14) = n 8 := by omega
  have e : 11 - (n 3 + n 5 + n 6 + n 7 + n 9 + n 10 + n 11 + n 12 + n 13 + n 14 + n 1 + n 2 + n 4 + n 8) = n 0 := by omega
  unfold value
  simp only [e0, e1, e2, e3, e]
  clear e0 e1 e2 e3 e w0 w1 w2 w3 tot
  interval_cases m <;> first | rfl | exact h15

set_option hygiene false in
/-- `omega` without the hypotheses about right angles. -/
macro "om" : tactic => `(tactic| (clear t7 t11 t13 t14 q1 q2 q3 v01 v02 v03 v12 v13 v23; omega))

theorem classificationTheorem : ClassificationTheorem := by
  intro V _ G hN hf h29 h11
  have h4 : (EndpointCaps.Sh G).card = 4 := by
    obtain ⟨c1, c2⟩ := counts hf
    rw [EndpointCaps.numShared_eq]; omega
  let c : Fin 4 → V := fun i => ((EndpointCaps.Sh G).equivFinOfCardEq h4).symm i
  have cs : ∀ i, IsShared G (c i) := fun i => EndpointCaps.mem_Sh.1 (((EndpointCaps.Sh G).equivFinOfCardEq h4).symm i).2
  have ci : ∀ i j, c i = c j → i = j := fun i j e =>
    ((EndpointCaps.Sh G).equivFinOfCardEq h4).symm.injective (Subtype.ext e)
  have cp : ∀ v, (∀ i, c i ≠ v) → ¬IsShared G v := fun v h hv =>
    h ((EndpointCaps.Sh G).equivFinOfCardEq h4 ⟨v, EndpointCaps.mem_Sh.2 hv⟩) (by simp [c])
  have hT : Named (bases G) c := by
    refine ⟨ci, fun t ht => (mem_bases.1 ht).card_eq, fun v => ?_, fun v hv s hs t ht vs vt => ?_⟩
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rcases hf v with h | h <;> omega : 0 < numBases G v)
      exact ⟨t, mem_basesAt.1 ht⟩
    · have := numBases_eq hf v
      rw [if_neg (cp v hv)] at this
      exact Finset.card_le_one.1 this.le s (mem_basesAt.2 ⟨hs, vs⟩) t (mem_basesAt.2 ⟨ht, vt⟩)
  let n := num (bases G) c
  have H1 : ∀ i : Fin 4, ∑ m ∈ (Finset.range 16).filter (fun m => m.testBit i), n m = 2 := fun i => by
    have := numBases_eq hf (c i)
    rw [if_pos (cs i)] at this
    rw [← this]
    simp only [n]
    rw [sum_num (bases G) c fun m => m.testBit i]
    simp only [testBit_mask, decide_eq_true_eq]; rfl
  have e2 : ∀ i j : Fin 4, ∑ m ∈ (Finset.range 16).filter (fun m => m.testBit i ∧ m.testBit j), n m =
      ({t ∈ bases G | c i ∈ t ∧ c j ∈ t} : Finset (Finset V)).card := fun i j => by
    simp only [n]
    rw [sum_num (bases G) c fun m => m.testBit i ∧ m.testBit j]
    simp only [testBit_mask, decide_eq_true_eq]
  have H2 : ∀ i j : Fin 4, i ≠ j → ∑ m ∈ (Finset.range 16).filter (fun m => m.testBit i ∧ m.testBit j), n m ≤ 1 :=
    fun i j hij => by
      rw [e2, Finset.card_le_one]
      intro s hs t ht
      rw [Finset.mem_filter] at hs ht
      exact base_unique hN hs.1 ht.1 (fun e => hij (ci _ _ e)) hs.2.1 hs.2.2 ht.2.1 ht.2.2
  have adj : ∀ i j : Fin 4, i ≠ j → 0 < ∑ m ∈ (Finset.range 16).filter (fun m => m.testBit i ∧ m.testBit j), n m →
      G.Adj (c i) (c j) := fun i j hij h => by
    rw [e2, Finset.card_pos] at h
    obtain ⟨t, ht⟩ := h
    rw [Finset.mem_filter] at ht
    exact adj_of ht.1 ht.2.1 ht.2.2 fun e => hij (ci _ _ e)
  have H4 : ∑ m ∈ Finset.range 16, n m = 11 := by
    have := sum_num (bases G) c fun _ => True
    rw [Finset.filter_true, Finset.filter_true] at this
    rw [← h11, ← this]
  have H3 : n 15 = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht e => ?_)
    have : (Finset.univ.image c).card ≤ t.card := Finset.card_le_card fun v hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      have := testBit_mask c t i
      rw [e] at this
      have h15 : ∀ i : Fin 4, (15 : ℕ).testBit i = true := by decide
      rw [h15] at this
      exact of_decide_eq_true this.symm
    rw [Finset.card_image_of_injective _ fun i j e => ci i j e, (mem_bases.1 ht).card_eq] at this
    simp at this
  have H5 : ∀ (i j k : Fin 4) (M : ℕ), i ≠ j → i ≠ k → j ≠ k → (∀ l : Fin 4, M.testBit l = true ↔ l = i ∨ l = j ∨ l = k) →
      (∀ m < 16, (∀ l : Fin 4, m.testBit l = M.testBit l) → m = M) →
      G.Adj (c i) (c j) → G.Adj (c i) (c k) → G.Adj (c j) (c k) → 0 < n M := by
    intro i j k M ij ik jk hM hM' h1 h2 h3
    refine Finset.card_pos.2 ⟨{c i, c j, c k}, Finset.mem_filter.2 ⟨base_of h1 h2 h3, hM' _ (mask_lt _ _) fun l => ?_⟩⟩
    rw [testBit_mask, Bool.eq_iff_iff, hM, decide_eq_true_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.imp (ci _ _) fun h => h.imp (ci _ _) (ci _ _), fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
  have t7 := H5 0 1 2 7 (by decide) (by decide) (by decide) bits7.1 bits7.2
  have t11 := H5 0 1 3 11 (by decide) (by decide) (by decide) bits11.1 bits11.2
  have t13 := H5 0 2 3 13 (by decide) (by decide) (by decide) bits13.1 bits13.2
  have t14 := H5 1 2 3 14 (by decide) (by decide) (by decide) bits14.1 bits14.2
  have ne : ∀ i j : Fin 4, i ≠ j → c i ≠ c j := fun i j h e => h (ci _ _ e)
  have q1 := fun h1 h2 h3 h4 => hN (c 0) (c 2) (c 1) (c 3) (ne _ _ (by decide)) (ne _ _ (by decide)) h1 h2 h3 h4
  have q2 := fun h1 h2 h3 h4 => hN (c 0) (c 3) (c 1) (c 2) (ne _ _ (by decide)) (ne _ _ (by decide)) h1 h2 h3 h4
  have q3 := fun h1 h2 h3 h4 => hN (c 0) (c 1) (c 2) (c 3) (ne _ _ (by decide)) (ne _ _ (by decide)) h1 h2 h3 h4
  have u01 := H2 0 1 (by decide); have u02 := H2 0 2 (by decide); have u03 := H2 0 3 (by decide)
  have u12 := H2 1 2 (by decide); have u13 := H2 1 3 (by decide); have u23 := H2 2 3 (by decide)
  have v01 := adj 0 1 (by decide); have v02 := adj 0 2 (by decide); have v03 := adj 0 3 (by decide)
  have v12 := adj 1 2 (by decide); have v13 := adj 1 3 (by decide); have v23 := adj 2 3 (by decide)
  have w0 := H1 0; have w1 := H1 1; have w2 := H1 2; have w3 := H1 3
  rw [f0] at w0; rw [f1] at w1; rw [f2] at w2; rw [f3] at w3
  rw [g01] at u01 v01; rw [g02] at u02 v02; rw [g03] at u03 v03
  rw [g12] at u12 v12; rw [g13] at u13 v13; rw [g23] at u23 v23
  rw [sum8 n (by decide)] at w0 w1 w2 w3
  rw [sum4 n (by decide)] at u01 v01 u02 v02 u03 v03 u12 v12 u13 v13 u23 v23
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, H3] at H4
  obtain ⟨i, hi, k, hk, h⟩ := search (a3 := n 3) (a5 := n 5) (a6 := n 6) (a7 := n 7) (a9 := n 9) (a10 := n 10)
    (a11 := n 11) (a12 := n 12) (a13 := n 13) (a14 := n 14)
    ⟨by om, by om, by om, by om, by om, by om, by om, by om, by om, by om⟩
    ⟨⟨by om, by om, by om, by om⟩, ⟨by om, by om, by om, by om, by om, by om⟩, ⟨fun ⟨h1, h2, h3⟩ => by have := t7 (v01 (by om)) (v02 (by om)) (v12 (by om)); om,
    fun ⟨h1, h2, h3⟩ => by have := t11 (v01 (by om)) (v03 (by om)) (v13 (by om)); om,
    fun ⟨h1, h2, h3⟩ => by have := t13 (v02 (by om)) (v03 (by om)) (v23 (by om)); om,
    fun ⟨h1, h2, h3⟩ => by have := t14 (v12 (by om)) (v13 (by om)) (v23 (by om)); om⟩,
    fun ⟨h1, h2, h3, h4⟩ => q1 (v01 (by om)) (v03 (by om)) (v12 (by om)).symm (v23 (by om)),
    fun ⟨h1, h2, h3, h4⟩ => q2 (v01 (by om)) (v02 (by om)) (v13 (by om)).symm (v23 (by om)).symm,
    fun ⟨h1, h2, h3, h4⟩ => q3 (v02 (by om)) (v03 (by om)) (v12 (by om)) (v13 (by om))⟩
  refine ⟨i, hi, ⟨by norm_num⟩, ?_⟩
  obtain ⟨e, he⟩ := copy_of_counts hT (line_ok hi hk) fun m hm => by
    rw [num_turn hi, ← h m hm]
    exact value_eq n H3 w0 w1 w2 w3 (by om) m hm
  exact ⟨e.toEmbedding, he⟩

end AtMost36
