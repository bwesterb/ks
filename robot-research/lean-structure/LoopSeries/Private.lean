import LoopSeries.Open

/-!
# A private ray with a small sum of probabilities at its extra neighbours (combinatorial part of 083b, section 3)
-/

open Finset

namespace LoopSeries

variable {V ι : Type} [Fintype V] [Fintype ι] {M : Family V ι} {p : V → ℝ}

omit [Fintype V] [Fintype ι] in
/-- If no extra neighbour of the private ray `a` is selected, `a` can be restored with the value 1. -/
theorem some_extra (hM : ¬∃ c, M.IsColouring c) {a : V} {F : ι} (hF : M.Private a F)
    (pairs : ∀ G, a ∈ M.rays G → G = F ∨ ∃ y, M.ExtraPair a y G) {ω : ι → Option V} (g : Good M p {a} ω) :
    ∃ y G, M.ExtraPair a y G ∧ ∃ H, ω H = some y := by
  have hFa : ω F = some a := by
    by_contra hne
    refine hM ⟨chosen {a} ω, g.one, fun G hG => g.hit hG fun b hb e => ?_⟩
    rw [Set.mem_singleton_iff.1 hb] at e
    rw [hF.2.2 G hG (g.mem G a e)] at e
    exact hne e
  by_contra hno
  have clash : ∀ G, a ∈ M.rays G → ∀ v ∈ M.rays G, v ∈ chosen {a} ω → False := by
    rintro G haG v hv ⟨hva, H, hH⟩
    rcases pairs G haG with rfl | ⟨y, hy⟩
    · have := g.same v hva H G hH hv
      rw [hFa] at this
      exact hva (Option.some.inj this).symm
    · rcases (hy.2.2 v).1 hv with e | e
      · exact hva e
      · exact hno ⟨y, G, hy, H, e ▸ hH⟩
  refine hM ⟨insert a (chosen {a} ω), ?_, fun G hG => ?_⟩
  · rintro G v hv w hw (rfl | hv') (rfl | hw')
    · rfl
    · exact (clash G hv w hw hw').elim
    · exact (clash G hw v hv hv').elim
    · exact g.one G v hv w hw hv' hw'
  · by_cases haG : a ∈ M.rays G
    · exact ⟨a, haG, Or.inl rfl⟩
    · obtain ⟨v, hv, hv'⟩ := g.hit hG fun b hb e => haG (by rw [← Set.mem_singleton_iff.1 hb]; exact g.mem G b e)
      exact ⟨v, hv, Or.inr hv'⟩

open Classical in
/-- **083b, section 3, combinatorial form.**  `a` is private, all its other sites are pairs, `Y` is the set of its extra neighbours, all
probabilities are at most `1/2`, and those of `Y` add up to less than one.  Rays of probability zero (outside `U`) are not used. -/
theorem private_loop (h : M.Admissible p) (half : ∀ v, p v ≤ 1 / 2) {U : Finset V} (hU : ∀ v, v ∈ U ↔ 0 < p v)
    (h3 : ∀ F, (M.rays F).card ≤ 3) (hM : ¬∃ c, M.IsColouring c) {a : V} (ha : a ∈ U) {F : ι} (hF : M.Private a F)
    (pairs : ∀ G, a ∈ M.rays G → G = F ∨ ∃ y, M.ExtraPair a y G) {c : Set V} (hc : M.IsColouringWithout a c) (pc : ∀ v ∈ c, 0 < p v)
    (Y : Finset V) (hY : ∀ y, y ∈ Y ↔ ∃ G, M.ExtraPair a y G) (hs : ∑ y ∈ Y, p y < 1) :
    ∃ y G, M.ExtraPair a y G ∧ (∃ c', M.IsColouringWithout a c' ∧ y ∈ c') ∧ ∃ L ∈ subgraphs M univ U,
      (∀ K, K ∈ L a ↔ K = F ∨ K = G) ∧ ConnectedThrough L a ∧ NoLeaf L ∧ Odd ({F | siteDegree L F = 2} : Finset ι).card ∧
        (∀ v, p v = 1 / 2 → Even (L v).card) ∧ weight p L < 0 := by
  have h0 : ∀ x ∈ U, p x ≠ 0 := fun x hx => ((hU x).1 hx).ne'
  have h1 : ∀ x ∈ U, p x ≠ 1 := fun x _ => (h.lt_one x).ne
  have hZ : 0 < Z M p univ (U.erase a) := by
    refine Z_pos (A := {a}) (c := c) h univ hc.2.1 (fun G hG => ?_) pc (fun v hv => ?_) fun x hx => ⟨(hU x).1 (mem_of_mem_erase hx), ne_of_mem_erase hx⟩
    · by_cases haG : a ∈ M.rays G
      · exact Or.inr ⟨a, haG, rfl⟩
      · exact Or.inl (hc.2.2 G hG haG)
    · rw [Set.mem_singleton_iff.1 hv]; exact (hU a).1 ha
  set H : (ι → Option V) → ℝ := fun ω => ∏ x ∈ U.erase a, glue M p univ x ω with hH
  have good : ∀ ω, (∏ F, law M p F (ω F)) ≠ 0 → H ω ≠ 0 → Good M p {a} ω := fun ω h1 h2 =>
    good_of_ne_zero h (erase_support h hU a) h1 h2
  -- the probabilities of the extra neighbours add up to at least one
  have s1 : 1 ≤ ∑ y ∈ Y, openProb M p U a y := by
    unfold openProb openMean
    rw [← sum_div, le_div_iff₀ hZ, one_mul, ← mean_sum]
    unfold Z mean
    refine sum_le_sum fun ω _ => ?_
    by_cases hl : (∏ F, law M p F (ω F)) = 0
    · rw [hl, zero_mul, zero_mul]
    by_cases hHω : H ω = 0
    · simp only [hH] at hHω
      simp [hHω]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun F _ => law_nonneg h F _)
    obtain ⟨y, G, hy, K, hK⟩ := some_extra hM hF pairs (good ω hl hHω)
    have nn : ∀ z ∈ Y, 0 ≤ H ω * if ∃ F, ω F = some z then (1 : ℝ) else 0 := fun z _ =>
      mul_nonneg (prod_nonneg fun x _ => glue_nonneg h _ x ω) (by split_ifs <;> norm_num)
    refine le_trans ?_ (single_le_sum nn ((hY y).2 ⟨G, hy⟩))
    rw [if_pos ⟨K, hK⟩, mul_one]
  obtain ⟨y, hyY, hy⟩ := exists_lt_of_sum_lt (lt_of_lt_of_le hs s1)
  obtain ⟨G, hG⟩ := (hY y).1 hyY
  have hR : sumAt M p U a {F, G} < 0 := by
    have e := local_identity h hU hM ha hF hG hZ.ne'
    have : sumAt M p U a {F, G} / Z M p univ (U.erase a) < 0 := by
      rw [e]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.2 (h.lt_one y))
    by_contra hn
    exact absurd this (not_lt.2 (div_nonneg (not_lt.1 hn) hZ.le))
  refine ⟨y, G, hG, ?_, ?_⟩
  · -- `y` is selected in some outcome of positive probability
    by_contra hno
    have : openProb M p U a y = 0 := by
      unfold openProb openMean
      rw [div_eq_zero_iff]; left
      unfold mean
      refine sum_eq_zero fun ω _ => ?_
      by_contra hne
      have g := good ω (left_ne_zero_of_mul hne) (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
      have hsel : ∃ F, ω F = some y := by
        by_contra hs'
        exact right_ne_zero_of_mul (right_ne_zero_of_mul hne) (if_neg hs')
      exact hno ⟨chosen {a} ω, ⟨fun h' => h'.1 rfl, g.one, fun K hK haK => g.hit hK fun b hb e =>
        haK (by rw [← Set.mem_singleton_iff.1 hb]; exact g.mem K b e)⟩, fun e => hG.1 (Set.mem_singleton_iff.1 e).symm, hsel⟩
    rw [this] at hy
    exact absurd hy (not_lt.2 (h.nonneg y))
  · obtain ⟨L, hL, hconn, hLa, hw⟩ := exists_negative h U h0 h1 a (fun J => J = {F, G}) (insert_ne_empty F {G}).symm _
      (fun L => by rw [mem_filter]) hR
    exact ⟨L, hL, fun K => by rw [hLa, mem_insert, mem_singleton], hconn, noLeaf_of_weight (fun v => (h.lt_one v).ne) hw.ne, odd_sites_two h3 h.nonneg half hL hw,
      fun v hv => even_of_weight hw.ne hv, hw⟩

end LoopSeries
