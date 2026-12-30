import SharedDegree.Statement

/-!
# The matching decomposition (math-model 041, section 1)

Own proof with finite sets of vertices of one fixed graph `H`, no connected components and no use of Mathlib's Tutte
theorem: a part is any set of odd size with no edge to the rest outside `S`.  Maximality and the tie rule are those of the text.
-/

namespace SharedDegree

section Swap

/-- **Two matchings into one** (assertion 3 of the text): `f` matches all of `A` into `B`, `g` matches the members of `C` into
`A`; then some matching covers all of `A` and all of `C`.  By the Schroeder-Bernstein theorem. -/
theorem swap {A B : Type*} (R : A → B → Prop) (C : Set B) (f : A → B) (hf : Function.Injective f) (hfR : ∀ a, R a (f a))
    (g : C → A) (hg : Function.Injective g) (hgR : ∀ b : C, R (g b) b) :
    ∃ h : A → B, Function.Injective h ∧ (∀ a, R a (h a)) ∧ ∀ b ∈ C, ∃ a, h a = b := by
  classical
  let f' : A ⊕ B × ℕ → B ⊕ B × ℕ := Sum.map f id
  let g' : B ⊕ B × ℕ → A ⊕ B × ℕ := fun y => match y with
    | Sum.inl b => if h : b ∈ C then Sum.inl (g ⟨b, h⟩) else Sum.inr (b, 0)
    | Sum.inr (b, n) => Sum.inr (b, n + 1)
  let R' : A ⊕ B × ℕ → B ⊕ B × ℕ → Prop := fun x y => match x, y with
    | Sum.inl a, Sum.inl b => R a b
    | Sum.inl _, Sum.inr _ => False
    | Sum.inr _, Sum.inl b => b ∉ C
    | Sum.inr _, Sum.inr _ => True
  have hf' : Function.Injective f' := hf.sumMap Function.injective_id
  have hg' : Function.Injective g' := by
    rintro (b | ⟨b, n⟩) (b' | ⟨b', n'⟩) h
    · by_cases h1 : b ∈ C <;> by_cases h2 : b' ∈ C <;> simp only [g', h1, h2, dite_true, dite_false] at h
      · exact congrArg Sum.inl (congrArg Subtype.val (hg (Sum.inl.inj h)))
      · simp at h
      · simp at h
      · simpa using h
    · by_cases h1 : b ∈ C <;> simp [g', h1] at h
    · by_cases h1 : b' ∈ C <;> simp [g', h1] at h
    · simpa [g'] using h
  obtain ⟨h, hb, hR⟩ := Function.Embedding.schroeder_bernstein_of_rel hf' hg' R'
    (by rintro (a | ⟨b, n⟩) <;> simp [f', R', hfR])
    (by
      rintro (b | ⟨b, n⟩)
      · by_cases h1 : b ∈ C
        · simpa [g', R', h1] using hgR ⟨b, h1⟩
        · simp [g', R', h1]
      · simp [g', R'])
  have h1 : ∀ a, ∃ b, h (Sum.inl a) = Sum.inl b ∧ R a b := fun a => by
    have := hR (Sum.inl a)
    rcases e : h (Sum.inl a) with b | y
    · rw [e] at this; exact ⟨b, rfl, this⟩
    · rw [e] at this; exact this.elim
  choose k hk hkR using h1
  refine ⟨k, fun a a' e => ?_, hkR, fun b hbC => ?_⟩
  · have : h (Sum.inl a) = h (Sum.inl a') := by rw [hk, hk, e]
    exact Sum.inl.inj (hb.1 this)
  · obtain ⟨x, hx⟩ := hb.2 (Sum.inl b)
    rcases x with a | y
    · exact ⟨a, by rw [hk] at hx; exact Sum.inl.inj hx⟩
    · have := hR (Sum.inr y)
      rw [hx] at this
      exact absurd hbC this

end Swap

variable {W : Type*} [DecidableEq W] {H : SimpleGraph W}

/-! ### Gluing perfect matchings -/

theorem matchable_biUnion {ι : Type*} [DecidableEq ι] {I : Finset ι} {f : ι → Finset W}
    (hd : ∀ i ∈ I, ∀ j ∈ I, ∀ a ∈ f i, a ∈ f j → i = j) (hm : ∀ i ∈ I, Matchable H (f i)) :
    Matchable H (I.biUnion f) := by
  classical
  have : Nonempty (W → W) := ⟨id⟩
  choose! m hm using hm
  let i : W → Option ι := fun a => if h : ∃ i ∈ I, a ∈ f i then some h.choose else none
  have key : ∀ a, ∀ j ∈ I, a ∈ f j → i a = some j := fun a j hj ha => by
    have h : ∃ i ∈ I, a ∈ f i := ⟨j, hj, ha⟩
    simp only [i, dite_eq_left h]
    rw [hd _ h.choose_spec.1 j hj a h.choose_spec.2 ha]
  refine ⟨fun a => match i a with | some j => m j a | none => a, fun a ha => ?_⟩
  obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨h1, h2, h3⟩ := hm j hj a haj
  simp only [key a j hj haj, key _ j hj h1]
  exact ⟨Finset.mem_biUnion.2 ⟨j, hj, h1⟩, h2, h3⟩

theorem matchable_insert {D : Finset W} {s a : W} (hs : s ∉ D) (ha : a ∈ D) (hsa : H.Adj s a)
    (hm : Matchable H (D.erase a)) : Matchable H (insert s D) := by
  obtain ⟨m, hm⟩ := hm
  have hne : a ≠ s := fun e => hs (e ▸ ha)
  refine ⟨fun x => if x = s then a else if x = a then s else m x, fun x hx => ?_⟩
  by_cases h1 : x = s
  · subst h1
    simp [ha, hsa, hne]
  by_cases h2 : x = a
  · subst h2
    simp [h1, hsa.symm]
  have hxD : x ∈ D := (Finset.mem_insert.1 hx).resolve_left h1
  obtain ⟨h3, h4, h5⟩ := hm x (Finset.mem_erase.2 ⟨h2, hxD⟩)
  have h6 := Finset.mem_erase.1 h3
  have h7 : m x ≠ s := fun e => hs (e ▸ h6.2)
  simp only [h1, h2, h6.1, h7, ite_false]
  exact ⟨Finset.mem_insert_of_mem h6.2, h4, h5⟩

/-- **Assembly.**  All vertices of `S` matched to different parts, every other part with a hole `hole D`: then all vertices
except these holes have a perfect matching. -/
theorem glue {U S : Finset W} {P : Finset (Finset W)} (hP : Parts H U S P) (hc : ∀ a ∈ U, a ∉ S → ∃ D ∈ P, a ∈ D)
    (hf : ∀ D ∈ P, ∀ d ∈ D, Matchable H (D.erase d)) {h : W → Finset W} (hi : Set.InjOn h S)
    (hh : ∀ s ∈ S, h s ∈ P ∧ ∃ a ∈ h s, H.Adj s a) {hole : Finset W → W} (hhole : ∀ D ∈ P, hole D ∈ D) :
    Matchable H (U.filter fun a => ∀ D ∈ P, (∀ s ∈ S, h s ≠ D) → a ≠ hole D) := by
  classical
  let f : Finset W → Finset W := fun D =>
    if e : ∃ s ∈ S, h s = D then insert e.choose D else D.erase (hole D)
  have fpos : ∀ s ∈ S, f (h s) = insert s (h s) := fun s hs => by
    have e : ∃ s' ∈ S, h s' = h s := ⟨s, hs, rfl⟩
    simp only [f, dite_eq_left e]
    rw [hi e.choose_spec.1 hs e.choose_spec.2]
  have fneg : ∀ D, (∀ s ∈ S, h s ≠ D) → f D = D.erase (hole D) := fun D hD => by
    have e : ¬∃ s ∈ S, h s = D := fun ⟨s, hs, e⟩ => hD s hs e
    simp only [f, dite_eq_right e]
  have notS : ∀ D ∈ P, ∀ a ∈ D, a ∉ S := fun D hD a ha => (Finset.mem_sdiff.1 ((hP.part D hD).1 ha)).2
  have inU : ∀ D ∈ P, ∀ a ∈ D, a ∈ U := fun D hD a ha => (Finset.mem_sdiff.1 ((hP.part D hD).1 ha)).1
  -- a member of `f D` lies in `D` or is the vertex of `S` matched to `D`
  have fmem : ∀ D ∈ P, ∀ a ∈ f D, a ∈ D ∨ a ∈ S ∧ h a = D := fun D hD a ha => by
    by_cases e : ∃ s ∈ S, h s = D
    · obtain ⟨s, hs, rfl⟩ := e
      rw [fpos s hs] at ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Or.inr ⟨hs, rfl⟩
      · exact Or.inl ha
    · push Not at e
      rw [fneg D e] at ha
      exact Or.inl (Finset.mem_of_mem_erase ha)
  have hU : U.filter (fun a => ∀ D ∈ P, (∀ s ∈ S, h s ≠ D) → a ≠ hole D) = P.biUnion f := by
    ext a
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨ha, hno⟩
      by_cases haS : a ∈ S
      · exact ⟨h a, (hh a haS).1, by rw [fpos a haS]; exact Finset.mem_insert_self _ _⟩
      · obtain ⟨D, hD, haD⟩ := hc a ha haS
        refine ⟨D, hD, ?_⟩
        by_cases e : ∃ s ∈ S, h s = D
        · obtain ⟨s, hs, rfl⟩ := e
          rw [fpos s hs]; exact Finset.mem_insert_of_mem haD
        · push Not at e
          rw [fneg D e]; exact Finset.mem_erase.2 ⟨hno D hD e, haD⟩
    · rintro ⟨D, hD, ha⟩
      rcases fmem D hD a ha with haD | ⟨haS, -⟩
      · refine ⟨inU D hD a haD, fun D' hD' e eq => ?_⟩
        have : D = D' := hP.disj D hD D' hD' a haD (eq ▸ hhole D' hD')
        subst this
        rw [fneg D e] at ha
        exact (Finset.mem_erase.1 ha).1 eq
      · exact ⟨hP.sub haS, fun D' hD' _ eq => notS D' hD' _ (hhole D' hD') (eq ▸ haS)⟩
  rw [hU]
  refine matchable_biUnion (fun D hD D' hD' a ha ha' => ?_) fun D hD => ?_
  · rcases fmem D hD a ha with h1 | ⟨h1, h2⟩ <;> rcases fmem D' hD' a ha' with h3 | ⟨h3, h4⟩
    · exact hP.disj D hD D' hD' a h1 h3
    · exact absurd h3 (notS D hD a h1)
    · exact absurd h1 (notS D' hD' a h3)
    · exact h2.symm.trans h4
  · by_cases e : ∃ s ∈ S, h s = D
    · obtain ⟨s, hs, rfl⟩ := e
      obtain ⟨-, a, ha, hsa⟩ := hh s hs
      rw [fpos s hs]
      exact matchable_insert (fun hc => notS _ hD s hc hs) ha hsa (hf _ hD a ha)
    · push Not at e
      rw [fneg D e]
      exact hf D hD _ (hhole D hD)

/-! ### Existence of the decomposition -/

theorem card_parts {U S : Finset W} {P : Finset (Finset W)} (hP : Parts H U S P)
    (hc : ∀ a ∈ U, a ∉ S → ∃ D ∈ P, a ∈ D) : U.card % 2 = (S.card + P.card) % 2 := by
  have e : U \ S = P.biUnion id := by
    ext a
    rw [Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨fun h => hc a h.1 h.2, fun ⟨D, hD, ha⟩ => Finset.mem_sdiff.1 ((hP.part D hD).1 ha)⟩
  have h1 : (U \ S).card = ∑ D ∈ P, D.card := by
    rw [e, Finset.card_biUnion]
    · rfl
    · intro D hD D' hD' hne
      exact Finset.disjoint_left.2 fun a ha ha' => hne (hP.disj D hD D' hD' a ha ha')
  have h2 : (∑ D ∈ P, D.card) % 2 = P.card % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun D hD => Nat.odd_iff.1 (hP.part D hD).2]
    simp
  have h3 := Finset.card_sdiff_add_card_eq_card hP.sub
  omega

/-- The choice of `S` in the text: `|P| - |S|` as large as possible, then `|S|` as large as possible. -/
theorem exists_max (H : SimpleGraph W) (U : Finset W) : ∃ S P, Parts H U S P ∧ ∀ S' P', Parts H U S' P' →
    P'.card + S.card ≤ P.card + S'.card ∧ (P'.card + S.card = P.card + S'.card → S'.card ≤ S.card) := by
  classical
  let X := (U.powerset ×ˢ U.powerset.powerset).filter fun p => Parts H U p.1 p.2
  have mem : ∀ S P, Parts H U S P → (S, P) ∈ X := fun S P h => by
    simp only [X, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨h.sub, fun D hD => Finset.mem_powerset.2 ((h.part D hD).1.trans Finset.sdiff_subset)⟩, h⟩
  have hne : X.Nonempty := ⟨(∅, ∅), mem _ _ ⟨by simp, by simp, by simp, by simp⟩⟩
  obtain ⟨⟨S, P⟩, h1, h2⟩ := X.exists_max_image
    (fun p => ((p.2.card : ℤ) - p.1.card) * (U.card + 1) + p.1.card) hne
  refine ⟨S, P, (Finset.mem_filter.1 h1).2, fun S' P' h' => ?_⟩
  have h3 := h2 _ (mem _ _ h')
  have h4 := Finset.card_le_card h'.sub
  have h5 := Finset.card_le_card (Finset.mem_filter.1 h1).2.sub
  simp only at h3 h5
  constructor
  · by_contra hcon
    have : ((P.card : ℤ) - S.card) + 1 ≤ (P'.card : ℤ) - S'.card := by omega
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℤ) ≤ (U.card : ℤ) + 1)]
  · intro e
    have : ((P.card : ℤ) - S.card) = (P'.card : ℤ) - S'.card := by omega
    rw [this] at h3
    omega

/-- Hall's condition gives the matching of `S` (assertion 2 of the text). -/
theorem Decomposition.exists_matching {U S : Finset W} {P : Finset (Finset W)} (h : Decomposition H U S P) :
    ∃ f : S → P, Function.Injective f ∧ ∀ s, ∃ a ∈ (f s : Finset W), H.Adj s a := by
  classical
  let t : S → Finset P := fun s => Finset.univ.filter fun D => ∃ a ∈ (D : Finset W), H.Adj s a
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun X => by
    have := h.hall (X.image Subtype.val) (by
      intro s hs
      obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hs
      exact s'.2)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at this
    refine this.trans ?_
    rw [← Finset.card_image_of_injective _ (Subtype.val_injective (p := fun D => D ∈ P))]
    refine Finset.card_le_card fun D hD => ?_
    obtain ⟨hD, s, hs, a, ha, hsa⟩ := Finset.mem_filter.1 hD
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    have : (⟨D, hD⟩ : P) ∈ t s' := Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, hsa⟩
    exact Finset.mem_image.2 ⟨⟨D, hD⟩, Finset.mem_biUnion.2 ⟨s', hs', this⟩, rfl⟩
  exact ⟨f, hf, fun s => (Finset.mem_filter.1 (hft s)).2⟩

/-- If there are no more parts than vertices in `S`, there is a perfect matching. -/
theorem Decomposition.matchable {U S : Finset W} {P : Finset (Finset W)} (h : Decomposition H U S P)
    (hle : P.card ≤ S.card) : Matchable H U := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, -⟩
  · exact ⟨id, by simp⟩
  have : Nonempty W := ⟨u⟩
  obtain ⟨f, hf, hfa⟩ := h.exists_matching
  have hs : Function.Surjective f := by
    have h1 : Fintype.card S = Fintype.card P := by
      have := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_coe] at *
      omega
    exact ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, h1⟩).2
  have hne : ∀ D ∈ P, ∃ a, a ∈ D := fun D hD => Finset.card_pos.1 (h.part D hD).2.pos
  choose! hole hhole using hne
  let k : W → Finset W := fun s => if hs : s ∈ S then f ⟨s, hs⟩ else ∅
  have hk : ∀ s (hs : s ∈ S), k s = f ⟨s, hs⟩ := fun s hs => dite_eq_left hs
  have := glue h.toParts h.cover h.critical (h := k) (hole := hole)
    (fun s hs s' hs' e => by
      rw [hk s hs, hk s' hs'] at e
      exact congrArg Subtype.val (hf (Subtype.ext e)))
    (fun s hs => by rw [hk s hs]; exact ⟨(f ⟨s, hs⟩).2, hfa ⟨s, hs⟩⟩) hhole
  rw [Finset.filter_true_of_mem] at this
  · exact this
  intro a _ D hD hno
  obtain ⟨s, hs⟩ := hs ⟨D, hD⟩
  exact absurd (by rw [hk s s.2, Subtype.coe_eta, hs]) (hno s s.2)

theorem exists_decomposition_aux (H : SimpleGraph W) : ∀ n (U : Finset W), U.card = n → ∃ S P, Decomposition H U S P := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hn
  obtain ⟨S, P, hP, hmax⟩ := exists_max H U
  have notS : ∀ D ∈ P, ∀ a ∈ D, a ∉ S := fun D hD a ha => (Finset.mem_sdiff.1 ((hP.part D hD).1 ha)).2
  have inU : ∀ D ∈ P, ∀ a ∈ D, a ∈ U := fun D hD a ha => (Finset.mem_sdiff.1 ((hP.part D hD).1 ha)).1
  -- the parts cover everything outside `S`
  have cover : ∀ a ∈ U, a ∉ S → ∃ D ∈ P, a ∈ D := by
    by_contra! hcon
    obtain ⟨r, hrU, hrS, hr⟩ := hcon
    set R := (U \ S) \ P.biUnion id with hR
    have memR : ∀ a, a ∈ R ↔ (a ∈ U ∧ a ∉ S) ∧ ∀ D ∈ P, a ∉ D := fun a => by simp [hR]
    have rR : r ∈ R := (memR r).2 ⟨⟨hrU, hrS⟩, hr⟩
    have closedR : ∀ a ∈ R, ∀ b ∈ U \ S, H.Adj a b → b ∈ R := fun a ha b hb hab => by
      refine (memR b).2 ⟨Finset.mem_sdiff.1 hb, fun D hD hbD => ?_⟩
      have ha' := (memR a).1 ha
      exact ha'.2 D hD (hP.closed D hD b hbD a (Finset.mem_sdiff.2 ha'.1) hab.symm)
    -- adding an odd closed part of the rest gains
    have add : ∀ S' R' : Finset W, S ⊆ S' → S' ⊆ U → (∀ D ∈ P, ∀ a ∈ D, a ∉ S') → R' ⊆ R → (∀ a ∈ R', a ∉ S') → Odd R'.card →
        (∀ a ∈ R', ∀ b ∈ U \ S', H.Adj a b → b ∈ R') → P.card + 1 + S.card ≤ P.card + S'.card ∧
          (P.card + 1 + S.card = P.card + S'.card → S'.card ≤ S.card) := by
      intro S' R' h1 h2 h3 h4 h5 h6 h7
      have hnot : R' ∉ P := fun hc => by
        obtain ⟨a, ha⟩ := Finset.card_pos.1 h6.pos
        exact ((memR a).1 (h4 ha)).2 R' hc ha
      have := hmax S' (insert R' P) ⟨h2, ?_, ?_, ?_⟩
      · rwa [Finset.card_insert_of_notMem hnot] at this
      · intro D hD
        rcases Finset.mem_insert.1 hD with rfl | hD
        · exact ⟨fun a ha => Finset.mem_sdiff.2 ⟨((memR a).1 (h4 ha)).1.1, h5 a ha⟩, h6⟩
        · exact ⟨fun a ha => Finset.mem_sdiff.2 ⟨inU D hD a ha, h3 D hD a ha⟩, (hP.part D hD).2⟩
      · intro D hD D' hD' a ha ha'
        rcases Finset.mem_insert.1 hD with e | hD <;> rcases Finset.mem_insert.1 hD' with e' | hD'
        · rw [e, e']
        · exact absurd ha' (((memR a).1 (h4 (e ▸ ha))).2 D' hD')
        · exact absurd ha (((memR a).1 (h4 (e' ▸ ha'))).2 D hD)
        · exact hP.disj D hD D' hD' a ha ha'
      · intro D hD a ha b hb hab
        rcases Finset.mem_insert.1 hD with rfl | hD
        · exact h7 a ha b hb hab
        · have hb' := Finset.mem_sdiff.1 hb
          exact hP.closed D hD a ha b (Finset.mem_sdiff.2 ⟨hb'.1, fun h => hb'.2 (h1 h)⟩) hab
    rcases Nat.even_or_odd R.card with he | ho
    · have h1 := add (insert r S) (R.erase r) (Finset.subset_insert _ _)
        (Finset.insert_subset hrU hP.sub)
        (fun D hD a ha hc => by
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact hr D hD ha
          · exact notS D hD a ha hc)
        (Finset.erase_subset _ _)
        (fun a ha hc => by
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact (Finset.mem_erase.1 ha).1 rfl
          · exact ((memR a).1 (Finset.mem_of_mem_erase ha)).1.2 hc)
        (by
          rw [Finset.card_erase_of_mem rR]
          exact Nat.Even.sub_odd (Finset.card_pos.2 ⟨r, rR⟩) he odd_one)
        (fun a ha b hb hab => by
          have hb' := Finset.mem_sdiff.1 hb
          have hb2 : b ≠ r ∧ b ∉ S := by simpa using hb'.2
          exact Finset.mem_erase.2 ⟨hb2.1, closedR a (Finset.mem_of_mem_erase ha) b (Finset.mem_sdiff.2 ⟨hb'.1, hb2.2⟩) hab⟩)
      rw [Finset.card_insert_of_notMem hrS] at h1
      have := h1.2 (by omega)
      omega
    · have h1 := add S R subset_rfl hP.sub notS subset_rfl (fun a ha => ((memR a).1 ha).1.2) ho closedR
      omega
  refine ⟨S, P, hP, cover, fun D hD d hd => ?_, fun X hX => ?_⟩
  -- the parts are factor-critical
  · have hlt : (D.erase d).card < n := by
      rw [← hn, Finset.card_erase_of_mem hd]
      have h1 := Finset.card_le_card (fun a ha => inU D hD a ha : D ⊆ U)
      have h2 := Finset.card_pos.2 ⟨d, hd⟩
      omega
    obtain ⟨Y, Q, hQ⟩ := ih _ hlt (D.erase d) rfl
    by_contra hcon
    have h1 : Y.card < Q.card := by
      by_contra h
      exact hcon (hQ.matchable (by omega))
    have h2 := card_parts hQ.toParts hQ.cover
    rw [Finset.card_erase_of_mem hd] at h2
    have h3 := Nat.odd_iff.1 (hP.part D hD).2
    have h4 : Y.card + 2 ≤ Q.card := by omega
    have Yd : ∀ a ∈ Y, a ≠ d ∧ a ∈ D := fun a ha => Finset.mem_erase.1 (hQ.sub ha)
    have Qd : ∀ C ∈ Q, ∀ a ∈ C, (a ≠ d ∧ a ∈ D) ∧ a ∉ Y := fun C hC a ha => by
      have := Finset.mem_sdiff.1 ((hQ.part C hC).1 ha)
      exact ⟨Finset.mem_erase.1 this.1, this.2⟩
    have hd' : d ∉ S ∪ Y := fun h => by
      rcases Finset.mem_union.1 h with h | h
      · exact notS D hD d hd h
      · exact (Yd d h).1 rfl
    have memS' : ∀ a, a ∈ insert d (S ∪ Y) ↔ a = d ∨ a ∈ S ∨ a ∈ Y := fun a => by simp
    have h5 := hmax (insert d (S ∪ Y)) (P.erase D ∪ Q) ⟨?_, ?_, ?_, ?_⟩
    · have e1 : (P.erase D ∪ Q).card = P.card - 1 + Q.card := by
        rw [Finset.card_union_of_disjoint, Finset.card_erase_of_mem hD]
        refine Finset.disjoint_left.2 fun C hC hC' => ?_
        obtain ⟨a, ha⟩ := Finset.card_pos.1 (hQ.part C hC').2.pos
        exact (Finset.mem_erase.1 hC).1 (hP.disj C (Finset.mem_of_mem_erase hC) D hD a ha (Qd C hC' a ha).1.2)
      have e2 : (insert d (S ∪ Y)).card = S.card + Y.card + 1 := by
        rw [Finset.card_insert_of_notMem hd', Finset.card_union_of_disjoint]
        exact Finset.disjoint_left.2 fun a ha ha' => notS D hD a (Yd a ha').2 ha
      have := Finset.card_pos.2 ⟨D, hD⟩
      rw [e1, e2] at h5
      omega
    · intro a ha
      rcases (memS' a).1 ha with rfl | h | h
      · exact inU D hD a hd
      · exact hP.sub h
      · exact inU D hD a (Yd a h).2
    · intro C hC
      rcases Finset.mem_union.1 hC with hC | hC
      · have hC' := Finset.mem_erase.1 hC
        refine ⟨fun a ha => Finset.mem_sdiff.2 ⟨inU C hC'.2 a ha, fun h => ?_⟩, (hP.part C hC'.2).2⟩
        rcases (memS' a).1 h with rfl | h | h
        · exact hC'.1 (hP.disj C hC'.2 D hD a ha hd)
        · exact notS C hC'.2 a ha h
        · exact hC'.1 (hP.disj C hC'.2 D hD a ha (Yd a h).2)
      · refine ⟨fun a ha => Finset.mem_sdiff.2 ⟨inU D hD a (Qd C hC a ha).1.2, fun h => ?_⟩, (hQ.part C hC).2⟩
        rcases (memS' a).1 h with rfl | h | h
        · exact (Qd C hC a ha).1.1 rfl
        · exact notS D hD a (Qd C hC a ha).1.2 h
        · exact (Qd C hC a ha).2 h
    · intro C hC C' hC' a ha ha'
      rcases Finset.mem_union.1 hC with hC | hC <;> rcases Finset.mem_union.1 hC' with hC' | hC'
      · exact hP.disj C (Finset.mem_of_mem_erase hC) C' (Finset.mem_of_mem_erase hC') a ha ha'
      · exact absurd (hP.disj C (Finset.mem_of_mem_erase hC) D hD a ha (Qd C' hC' a ha').1.2) (Finset.mem_erase.1 hC).1
      · exact absurd (hP.disj C' (Finset.mem_of_mem_erase hC') D hD a ha' (Qd C hC a ha).1.2) (Finset.mem_erase.1 hC').1
      · exact hQ.disj C hC C' hC' a ha ha'
    · intro C hC a ha b hb hab
      have hb' := Finset.mem_sdiff.1 hb
      have hb2 : b ≠ d ∧ b ∉ S ∧ b ∉ Y := by simpa using hb'.2
      have hb3 : b ∈ U \ S := Finset.mem_sdiff.2 ⟨hb'.1, hb2.2.1⟩
      rcases Finset.mem_union.1 hC with hC | hC
      · exact hP.closed C (Finset.mem_of_mem_erase hC) a ha b hb3 hab
      · have := hP.closed D hD a (Qd C hC a ha).1.2 b hb3 hab
        exact hQ.closed C hC a ha b (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hb2.1, this⟩, hb2.2.2⟩) hab
  -- Hall's condition
  · by_contra hcon
    set N := P.filter fun D => ∃ s ∈ X, ∃ a ∈ D, H.Adj s a
    have h5 := hmax (S \ X) (P \ N) ⟨Finset.sdiff_subset.trans hP.sub, ?_, ?_, ?_⟩
    · have e1 := Finset.card_sdiff_add_card_eq_card hX
      have e2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun D => ∃ s ∈ X, ∃ a ∈ D, H.Adj s a) P)
      change (P \ N).card + N.card = _ at e2
      omega
    · intro D hD
      have hD := (Finset.mem_sdiff.1 hD).1
      exact ⟨fun a ha => Finset.mem_sdiff.2 ⟨inU D hD a ha, fun h => notS D hD a ha (Finset.mem_sdiff.1 h).1⟩, (hP.part D hD).2⟩
    · intro D hD D' hD'
      exact hP.disj D (Finset.mem_sdiff.1 hD).1 D' (Finset.mem_sdiff.1 hD').1
    · intro D hD a ha b hb hab
      have hD' := Finset.mem_sdiff.1 hD
      have hb' := Finset.mem_sdiff.1 hb
      refine hP.closed D hD'.1 a ha b (Finset.mem_sdiff.2 ⟨hb'.1, fun hbS => hb'.2 (Finset.mem_sdiff.2 ⟨hbS, fun hbX => ?_⟩)⟩) hab
      exact hD'.2 (Finset.mem_filter.2 ⟨hD'.1, b, hbX, a, ha, hab.symm⟩)

/-- **The matching decomposition** exists for every finite set of vertices of every graph. -/
theorem exists_decomposition (H : SimpleGraph W) (U : Finset W) : ∃ S P, Decomposition H U S P :=
  exists_decomposition_aux H _ U rfl

end SharedDegree
