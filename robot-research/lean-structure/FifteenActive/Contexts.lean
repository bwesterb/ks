import FifteenActive.Rigidity

/-! # The contexts of the example: no choice, each of the eleven is needed, and there are no others -/

open scoped InnerProductSpace
open TriangleRules

namespace FifteenActive

/-- The eleven contexts. -/
def contexts : Finset (Finset ℕ) := triples ∪ pairs

/-- The right angles between active labels, in the example the same as `oZ`. -/
def ctxList : List (List ℕ) :=
  [[3, 7], [3, 0, 4], [7, 9, 11], [5, 9], [1, 5, 6], [0, 1, 2], [2, 11, 12], [6, 13], [4, 13, 14],
    [14, 16], [12, 16, 17]]

/-- Search: every choice of one label per context, one after the other, meets a right angle. -/
def fails : List (List ℕ) → List ℕ → Bool
  | [], _ => false
  | t :: ts, ch => t.all fun a => ch.any (fun b => oZ a b && decide (a ≠ b)) || fails ts (a :: ch)

theorem fails_sound {c : Set ℕ} (hc : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → oZ a b = false) :
    ∀ (ts : List (List ℕ)) (ch : List ℕ), fails ts ch = true → (∀ a ∈ ch, a ∈ c) →
      ∃ t ∈ ts, ∀ a ∈ t, a ∉ c := by
  intro ts
  induction ts with
  | nil => intro ch h; simp [fails] at h
  | cons t ts ih =>
    intro ch h hch
    by_cases hm : ∃ a ∈ t, a ∈ c
    · obtain ⟨a, hat, hac⟩ := hm
      rw [fails, List.all_eq_true] at h
      have h1 := h a hat
      rw [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · obtain ⟨b, hb, h2⟩ := List.any_eq_true.1 h1
        rw [Bool.and_eq_true, decide_eq_true_iff] at h2
        rw [hc a hac b (hch b hb) h2.2] at h2
        exact absurd h2.1 (by decide)
      · obtain ⟨t', ht', h3⟩ := ih (a :: ch) h1 (by
          intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hac
          · exact hch b hb)
        exact ⟨t', List.mem_cons_of_mem _ ht', h3⟩
    · push Not at hm
      exact ⟨t, List.mem_cons_self, hm⟩

theorem fails_ctx : fails ctxList [] = true := by decide +kernel

theorem ctx_mem : ∀ t ∈ ctxList, t.toFinset ∈ contexts := by decide +kernel

/-- No set of labels without a right angle meets all eleven contexts. -/
theorem no_choice_ex {c : Set ℕ} (hc : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → oZ a b = false) :
    ∃ t ∈ contexts, ∀ a ∈ t, a ∉ c := by
  obtain ⟨t, ht, h⟩ := fails_sound hc ctxList [] fails_ctx (by simp)
  exact ⟨_, ctx_mem t ht, fun a ha => h a (List.mem_toFinset.1 ha)⟩

/-- One choice per context, found outside Lean, which meets all the other contexts. -/
def wits : List (Finset ℕ) :=
  [{3, 6, 9, 12, 14},
    {2, 5, 7, 13, 16},
    {2, 3, 9, 13, 16},
    {0, 5, 7, 13, 16},
    {2, 3, 6, 9, 16},
    {2, 3, 5, 13, 16},
    {2, 3, 6, 9, 14},
    {0, 6, 9, 12, 14},
    {0, 6, 7, 12, 14},
    {0, 5, 7, 12, 14},
    {0, 5, 7, 12, 13}]

/-- **Each context is needed**: without it there is a choice. -/
theorem context_needed : ∀ s ∈ contexts, ∃ c ∈ wits, c ⊆ actives ∧
    (∀ a ∈ c, ∀ b ∈ c, a ≠ b → oZ a b = false) ∧ ∀ t ∈ contexts, t ≠ s → ∃ a ∈ t, a ∈ c := by
  decide +kernel

theorem contexts_sub : ∀ t ∈ contexts, t ⊆ actives := by decide +kernel
theorem contexts_orth : ∀ t ∈ contexts, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → oZ i j = true := by decide +kernel
theorem pairs_two : ∀ t ∈ pairs, ∃ i ∈ actives, ∃ j ∈ actives, i ≠ j ∧ t = {i, j} := by
  decide +kernel
theorem actives_diag : ∀ i ∈ actives, oZ i i = false := by decide +kernel

/-- What a placement knows about right angles and about the planes that contain the state. -/
theorem Placement.facts {z : ℕ → E} {p : E} (h : Placement z p) :
    (∀ i ∈ actives, ∀ j ∈ actives, (⟪z i, z j⟫_ℝ = 0 ↔ oZ i j = true)) ∧
    (∀ i ∈ actives, Active z p i) ∧
    (∀ i ∈ actives, ∀ j ∈ actives, ⟪z i, z j⟫_ℝ = 0 → p ∈ Submodule.span ℝ {z i, z j} →
      ({i, j} : Finset ℕ) ∈ pairs) := by
  obtain ⟨L, hL, hp⟩ := h.isExample
  have ho : ∀ i ∈ actives, ∀ j ∈ actives, (⟪z i, z j⟫_ℝ = 0 ↔ oZ i j = true) := by
    intro i hi j hj
    have h1 : Dir (z i) (L (ex i)) := hL i hi
    have h2 : Dir (z j) (L (ex j)) := hL j hj
    rw [h1.inner h2, L.inner_map_map, inner_ex_zero]
  refine ⟨ho, ?_, ?_⟩
  · intro i hi
    have h1 : Dir (z i) (L (ex i)) := hL i hi
    have h2 : Dir p (L (ex 19)) := hp
    constructor
    · rw [Ne, h1.inner h2, L.inner_map_map, inner_ex_zero, actives_state i hi]; decide
    · intro r e
      obtain ⟨s, hs, e1⟩ := h1
      obtain ⟨q, hq, e2⟩ := h2
      refine ex_not_parallel (i := 19) (j := i) (by norm_num) (actives_lt hi)
        (by rintro rfl; revert hi; decide) (s⁻¹ * (r * q)) ?_
      apply L.injective
      rw [map_smul, mul_smul, eq_inv_smul_iff₀ hs, ← e1, e, e2, smul_smul]
  · intro i hi j hj hij hs
    obtain ⟨α, β, hpab⟩ := Submodule.mem_span_pair.1 hs
    obtain ⟨r, hr, e⟩ := hL i hi
    obtain ⟨s, hs, e'⟩ := hL j hj
    obtain ⟨rp, hrp, hp⟩ := hp
    have hdet : ∀ k, ex 19 k = rp⁻¹ * (α * r * ex i k + β * s * ex j k) := by
      have : ex 19 = rp⁻¹ • ((α * r) • ex i + (β * s) • ex j) := by
        apply L.injective
        rw [map_smul, map_add, map_smul, map_smul, eq_inv_smul_iff₀ hrp, ← hp, ← hpab, e, e',
          smul_smul, smul_smul]
      intro k; rw [this]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    refine pairs_fact i hi j hj ((ho i hi j hj).1 hij) ?_
    rw [← val_eq_zero]
    simp only [dotZ, val_add, val_mul, ← crs_ex, ← ex_apply, hdet]
    simp only [crs, Matrix.cons_val]; ring

/-- **The contexts are determined** (math-model 028b).  A GHZ proof whose rays are a placement of the
graph has exactly the eleven contexts of the graph. -/
theorem contexts_unique {W : Type} {y : W → E} {p : E} {C : Set (Finset W)} (h : IsGHZ y p C)
    {l : ℕ → W} (hl : Set.BijOn l actives Set.univ) (hP : Placement (fun i => y (l i)) p) :
    C = {t | ∃ s ∈ contexts, ∀ i ∈ actives, l i ∈ t ↔ i ∈ s} := by
  classical
  obtain ⟨ho, ha, hs⟩ := hP.facts
  have hinj := hl.injOn
  have lab : ∀ w, ∃ i ∈ actives, l i = w := fun w => hl.surjOn (Set.mem_univ w)
  have sub : ∀ t ∈ C, ∃ s ∈ contexts, ∀ i ∈ actives, l i ∈ t ↔ i ∈ s := by
    intro t ht
    have hsp := h.spans t ht
    have hot := h.orth t ht
    have ne0 : t ≠ ∅ := by
      rintro rfl; simp at hsp; exact h.state hsp
    obtain ⟨a, hat⟩ := Finset.nonempty_iff_ne_empty.2 ne0
    obtain ⟨i, hi, rfl⟩ := lab a
    have ne1 : ∃ b ∈ t, b ≠ l i := by
      by_contra hn
      push Not at hn
      have : t = {l i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hat, hn⟩
      rw [this, Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hsp
      obtain ⟨r, hr⟩ := hsp
      have hr0 : r ≠ 0 := by rintro rfl; exact h.state (by rw [← hr, zero_smul])
      exact (ha i hi).2 r⁻¹ (by simp only; rw [← hr, inv_smul_smul₀ hr0])
    obtain ⟨b, hbt, hb⟩ := ne1
    obtain ⟨j, hj, rfl⟩ := lab b
    have hij : i ≠ j := by rintro rfl; exact hb rfl
    have oij := hot _ hat _ hbt (fun e => hb e.symm)
    by_cases h2 : ∃ d ∈ t, d ≠ l i ∧ d ≠ l j
    · obtain ⟨d, hdt, hd1, hd2⟩ := h2
      obtain ⟨k, hk, rfl⟩ := lab d
      have oik := hot _ hat _ hdt hd1.symm
      have ojk := hot _ hbt _ hdt hd2.symm
      refine ⟨{i, j, k}, Finset.mem_union_left _ (triples_fact i hi j hj ((ho i hi j hj).1 oij) k hk
        ((ho i hi k hk).1 oik) ((ho j hj k hk).1 ojk)), fun m hm => ⟨fun hmt => ?_, ?_⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hn
        push Not at hn
        obtain ⟨m1, m2, m3⟩ := hn
        have n1 : l m ≠ l i := fun e => m1 (hinj hm hi e)
        have n2 : l m ≠ l j := fun e => m2 (hinj hm hj e)
        have n3 : l k ≠ l m := fun e => m3 (hinj hm hk e.symm)
        obtain ⟨r, hr⟩ := perp_unique (h.ne_zero _) (h.ne_zero _) oij (h.ne_zero (l k))
          (hot _ hmt _ hat n1) (hot _ hmt _ hbt n2) (hot _ hdt _ hat hd1) (hot _ hdt _ hbt hd2)
        exact h.not_parallel _ _ n3 r hr
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl) <;> assumption
    · push Not at h2
      have ht2 : t = {l i, l j} := by
        ext d
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hd
          by_cases e : d = l i
          · exact Or.inl e
          · exact Or.inr (h2 d hd e)
        · rintro (rfl | rfl) <;> assumption
      rw [ht2, Finset.coe_pair, Set.image_pair] at hsp
      refine ⟨{i, j}, Finset.mem_union_right _ (hs i hi j hj oij hsp), fun m hm => ?_⟩
      rw [ht2]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (e | e)
        · exact Or.inl (hinj hm hi e)
        · exact Or.inr (hinj hm hj e)
      · rintro (rfl | rfl) <;> simp
  ext t
  refine ⟨sub t, ?_⟩
  rintro ⟨s, hs', hst⟩
  by_contra hn
  obtain ⟨c, -, hca, hci, hcm⟩ := context_needed s hs'
  obtain ⟨t', ht', hmiss⟩ := h.no_choice {w | ∃ i ∈ c, w = l i} (by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij h0
    have := (ho i (hca hi) j (hca hj)).1 h0
    rw [hci i hi j hj fun e => hij (by rw [e])] at this
    exact absurd this (by decide))
  obtain ⟨s', hs'', hst'⟩ := sub t' ht'
  have hne : s' ≠ s := by
    rintro rfl
    apply hn
    have : t = t' := by
      ext w
      obtain ⟨i, hi, rfl⟩ := lab w
      rw [hst i hi, hst' i hi]
    rwa [this]
  obtain ⟨i, his, hic⟩ := hcm s' hs'' hne
  exact hmiss (l i) ((hst' i (hca hic)).2 his) ⟨i, hic, rfl⟩

/-- The converse: a placement of the graph, with the eleven contexts, is a GHZ proof. -/
theorem Placement.isGHZ {z : ℕ → E} {p : E} (h : Placement z p) :
    IsGHZ (fun i : {i // i ∈ actives} => z i.1) p {t | ∃ s ∈ contexts, ∀ i, i ∈ t ↔ i.1 ∈ s} where
  state := h.state
  ne_zero i := h.ne_zero _ i.2
  not_parallel i j hij r := h.not_parallel _ i.2 _ j.2 (fun e => hij (Subtype.ext e)) r
  orth := by
    rintro t ⟨s, hs, hst⟩ a ha b hb hab
    exact (h.facts.1 a a.2 b b.2).2 (contexts_orth s hs a ((hst a).1 ha) b ((hst b).1 hb)
      fun e => hab (Subtype.ext e))
  spans := by
    classical
    rintro t ⟨s, hs, hst⟩
    have him : (fun i : {i // i ∈ actives} => z i.1) '' (t : Set _) = z '' (s : Set ℕ) := by
      ext w; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, (hst i).1 hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, contexts_sub s hs hi⟩, (hst ⟨i, contexts_sub s hs hi⟩).2 hi, rfl⟩
    rw [him]
    rcases Finset.mem_union.1 hs with h3 | h2
    · have hb : t ∈ bases (fun i : {i // i ∈ actives} => z i.1) := by
        refine ⟨?_, fun a ha b hb hab => (h.facts.1 a a.2 b b.2).2 (contexts_orth s hs a
          ((hst a).1 ha) b ((hst b).1 hb) fun e => hab (Subtype.ext e))⟩
        rw [← Finset.card_map (Function.Embedding.subtype _)]
        have : t.map (Function.Embedding.subtype _) = s := by
          ext i
          simp only [Finset.mem_map, Function.Embedding.subtype_apply]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact (hst j).1 hj
          · intro hi; exact ⟨⟨i, contexts_sub s hs hi⟩, (hst _).2 hi, rfl⟩
        rw [this]
        exact (by decide : ∀ s ∈ triples, s.card = 3) s h3
      rw [← him]
      exact mem_span_base (fun i => h.ne_zero _ i.2) hb p
    · exact h.spans s h2
  no_choice := by
    classical
    intro c hc
    obtain ⟨s, hs, hm⟩ := no_choice_ex (c := {i | ∃ hi : i ∈ actives, (⟨i, hi⟩ : {i // i ∈ actives}) ∈ c})
      (by
        rintro a ⟨ha, hac⟩ b ⟨hb, hbc⟩ hab
        have := hc _ hac _ hbc fun e => hab (congrArg Subtype.val e)
        rwa [Ne, h.facts.1 a ha b hb, Bool.not_eq_true] at this)
    exact ⟨s.subtype _, ⟨s, hs, fun i => Finset.mem_subtype⟩,
      fun a ha hac => hm a.1 (Finset.mem_subtype.1 ha) ⟨a.2, hac⟩⟩

end FifteenActive
