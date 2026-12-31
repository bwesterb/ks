import SelectionCode.Colour

/-!
# Which tests can be left out (082c, section 1)
-/

namespace SelectionCode

open Classical Module TriangleRules

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

omit [Fintype V] in
lemma mem_thr {t : Finset V} {v : V} : t ∈ thr T v ↔ t ∈ T ∧ v ∈ t := by simp [thr]

omit [Fintype V] in
lemma Private.only {v : V} (h : Private T v) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (vs : v ∈ s) (vt : v ∈ t) : s = t := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h
  have h1 := hu ▸ mem_thr.2 ⟨hs, vs⟩
  have h2 := hu ▸ mem_thr.2 ⟨ht, vt⟩
  rw [Finset.mem_singleton.1 h1, Finset.mem_singleton.1 h2]

omit [Fintype V] in
/-- One selected ray in a base: parity zero and no hole. -/
lemma one_selected (hT : Tri G T) {t : Finset V} (ht : t ∈ T) {b : V → F2} {a : V} (ha : a ∈ t) (h0 : b a = 0) (h1 : ∀ c ∈ t, c ≠ a → b c = 1) : ∑ v ∈ t, b v = 0 ∧ ¬Hole b t := by
  have c3 := (hT t ht).card_eq
  constructor
  · rw [← Finset.add_sum_erase t b ha, h0, zero_add, Finset.sum_congr rfl fun v hv => h1 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv),
      Finset.sum_const, Finset.card_erase_of_mem ha, c3]
    decide
  · intro h
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (show 0 < (t.erase a).card by rw [Finset.card_erase_of_mem ha, c3]; norm_num)
    have := h c (Finset.mem_of_mem_erase hc)
    rw [h1 c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)] at this
    exact absurd this (by decide)

/-- **The tests at all bases with at least two private rays can be left out together.** -/
theorem omit_two_private (hT : Tri G T) (hU : GraphUncolourable G T) :
    Sufficient T {F ∈ sites G T | ¬(F ∈ T ∧ 2 ≤ {v ∈ F | Private T v}.card)} := by
  rw [uncolourable_iff hT] at hU
  intro b hb
  by_contra n0
  have n : ∀ F ∈ {F ∈ sites G T | ¬(F ∈ T ∧ 2 ≤ {v ∈ F | Private T v}.card)}, ¬Hole b F := fun F hF h => n0 ⟨F, hF, h⟩
  obtain ⟨v₀⟩ : Nonempty V := by
    obtain ⟨F, hF, -⟩ := hU b hb
    obtain ⟨a, -⟩ := pair_of hT hF
    exact ⟨a⟩
  -- the bases that fail
  let Bad : Finset V → Prop := fun t => t ∈ T ∧ Hole b t
  have two : ∀ t, Bad t → 2 ≤ {v ∈ t | Private T v}.card := fun t ht => by
    by_contra c
    exact n t (Finset.mem_filter.2 ⟨mem_sites.2 (Or.inl ht.1), fun h => c h.2⟩) ht.2
  have keep : ∀ t, ∃ k, Bad t → k ∈ t ∧ ∀ v ∈ t, v ≠ k → Private T v := by
    intro t
    by_cases ht : Bad t
    · have c3 := (hT t ht.1).card_eq
      have h2 := two t ht
      have h1 : {v ∈ t | Private T v}.card + {v ∈ t | ¬Private T v}.card = t.card := by convert Finset.card_filter_add_card_filter_not (s := t) (Private T)
      by_cases e : {v ∈ t | ¬Private T v} = ∅
      · obtain ⟨k, hk⟩ := Finset.card_pos.1 (show 0 < t.card by omega)
        refine ⟨k, fun _ => ⟨hk, fun v hv _ => ?_⟩⟩
        by_contra c
        exact Finset.notMem_empty v (e ▸ Finset.mem_filter.2 ⟨hv, c⟩)
      · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 e
        refine ⟨k, fun _ => ⟨(Finset.mem_filter.1 hk).1, fun v hv vk => ?_⟩⟩
        by_contra c
        have : 1 < {v ∈ t | ¬Private T v}.card := Finset.one_lt_card.2 ⟨v, Finset.mem_filter.2 ⟨hv, c⟩, k, hk, vk⟩
        omega
    · exact ⟨v₀, fun h => (ht h).elim⟩
  choose k hk using keep
  let b' : V → F2 := fun v => if ∃ t, Bad t ∧ v ∈ t ∧ v ≠ k t then 1 else b v
  have base : ∀ s ∈ T, ∑ v ∈ s, b' v = 0 ∧ ¬Hole b' s := by
    intro s hs
    by_cases hb' : Bad s
    · refine one_selected hT hs (hk s hb').1 ?_ fun c hc ck => if_pos ⟨s, hb', hc, ck⟩
      have : ¬∃ t, Bad t ∧ k s ∈ t ∧ k s ≠ k t := by
        rintro ⟨t, ht, m, e⟩
        have := ((hk t ht).2 _ m e).only hs ht.1 (hk s hb').1 m
        exact e (this ▸ rfl)
      rw [show b' (k s) = b (k s) from if_neg this]
      exact hb'.2 _ (hk s hb').1
    · have same : ∀ v ∈ s, b' v = b v := fun v hv => if_neg (by
        rintro ⟨t, ht, m, e⟩
        exact hb' (((hk t ht).2 _ m e).only hs ht.1 hv m ▸ ht))
      refine ⟨by rw [Finset.sum_congr rfl same]; exact hb s hs, fun h => hb' ⟨hs, fun v hv => by rw [← same v hv]; exact h v hv⟩⟩
  obtain ⟨F, hF, h⟩ := hU b' fun t ht => (base t ht).1
  rcases mem_sites.1 hF with hF' | hF'
  · exact (base F hF').2 h
  · refine n F (Finset.mem_filter.2 ⟨hF, fun h' => ?_⟩) fun v hv => ?_
    · obtain ⟨a, c, -, rfl, no⟩ := mem_extra.1 hF'
      exact no _ h'.1 ⟨by simp, by simp⟩
    · have := h v hv
      by_cases c : ∃ t, Bad t ∧ v ∈ t ∧ v ≠ k t
      · rw [show b' v = 1 from if_pos c] at this; exact absurd this (by decide)
      · rwa [show b' v = b v from if_neg c] at this

/-- **At a ray-critical system every sufficient list has an extra pair at every private ray.** -/
theorem extra_at_private (hT : Tri G T) (hU : GraphUncolourable G T) (hC : Crit G T) {I : Finset (Finset V)} (hI : I ⊆ sites G T) (hS : Sufficient T I) {x : V} (hx : Private T x) :
    ∃ F ∈ I, F ∈ extraPairs G T ∧ x ∈ F := by
  obtain ⟨c, xc, c1, c2⟩ := hC x
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hx
  obtain ⟨tT, xt⟩ := mem_thr.1 (ht ▸ Finset.mem_singleton_self t)
  -- the base of `x` is missed
  have miss : ∀ a ∈ t, a ∉ c := by
    intro a ha hac
    obtain ⟨s, hs, n⟩ := hU c c1
    by_cases xs : x ∈ s
    · rw [hx.only hs tT xs xt] at n; exact n a ha hac
    · obtain ⟨a', h1, h2⟩ := c2 s hs xs; exact n a' h1 h2
  let b : V → F2 := fun v => if v ∈ c ∨ v = x then 0 else 1
  have base : ∀ s ∈ T, ∑ v ∈ s, b v = 0 ∧ ¬Hole b s := by
    intro s hs
    by_cases xs : x ∈ s
    · obtain rfl := hx.only hs tT xs xt
      exact one_selected hT hs xs (if_pos (Or.inr rfl)) fun a ha n => if_neg (by rintro (h | h); exacts [miss a ha h, n h])
    · obtain ⟨a, ha, hac⟩ := c2 s hs xs
      refine one_selected hT hs ha (if_pos (Or.inl hac)) fun d hd n => if_neg ?_
      rintro (h | rfl)
      · exact c1 d h a hac ((hT s hs).isClique hd ha n)
      · exact xs hd
  obtain ⟨F, hF, h⟩ := hS b fun s hs => (base s hs).1
  rcases mem_sites.1 (hI hF) with hF' | hF'
  · exact ((base F hF').2 h).elim
  · refine ⟨F, hF, hF', ?_⟩
    by_contra n
    obtain ⟨a, d, ad, rfl, -⟩ := mem_extra.1 hF'
    have z : ∀ v ∈ ({a, d} : Finset V), v ∈ c := fun v hv => by
      by_contra m
      have := h v hv
      rw [show b v = 1 from if_neg (by rintro (h' | rfl); exacts [m h', n hv])] at this
      exact absurd this (by decide)
    exact c1 a (z a (by simp)) d (z d (by simp)) ad

/-- **A private ray with one extra pair**: that pair is in every sufficient list. -/
theorem indispensable (hT : Tri G T) (hU : GraphUncolourable G T) (hC : Crit G T) {I : Finset (Finset V)} (hI : I ⊆ sites G T) (hS : Sufficient T I) {x : V} (hx : Private T x) {F : Finset V}
    (h : ∀ F' ∈ extraPairs G T, x ∈ F' → F' = F) : F ∈ I := by
  obtain ⟨F', h1, h2, h3⟩ := extra_at_private hT hU hC hI hS hx
  exact h F' h2 h3 ▸ h1

end SelectionCode
