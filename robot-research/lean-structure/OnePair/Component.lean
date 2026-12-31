import OnePair.Small

/-! # The component with eighteen rays, from the horizontal pair theorem (math-model 051d, section 1) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive OneSide

namespace OnePair

variable {V : Type} [Fintype V] {x : V → E} {v : V}

/-- The choices of the forcing side never extend over the rest. -/
theorem no_glue (hx : RayCritical x) {K : (outside x v).ConnectedComponent} {S : Set V} (h1 : Choice x v S)
    (h2 : Extends x v (part K) S) : ¬Extends x v (rest K) S := by
  intro h3
  have hr := hx.ks.isRays
  have sp := split_parts (v := v) hr
  have hs : Split x v (fun b : Bool => if b then part K else rest K) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (_ | _); exacts [Set.sdiff_subset, sp.sub K]
    · intro w hw
      by_cases h : w ∈ part K
      exacts [⟨true, h⟩, ⟨false, hw, h⟩]
    · have key : ∀ a ∈ part K, ∀ b ∈ rest K, ¬Orth x a b := fun a ha b hb o => by
        obtain ⟨L, hL⟩ := sp.cover b hb.1
        exact hb.2 (sp.cross K L a ha b hL o ▸ hL)
      rintro (_ | _) (_ | _) a ha b hb o
      exacts [rfl, absurd (orth_symm o) (key b hb a ha), absurd o (key a ha b hb), rfl]
    · rintro (_ | _) (_ | _) a ha hb
      exacts [rfl, absurd hb ha.2, absurd ha hb.2, rfl]
  refine (isKS_iff.1 hx.ks).2 (hs.glue hr h1 ?_)
  rintro (_ | _); exacts [h3, h2]

/-- What the horizontal pair theorem says for a side. -/
theorem side_pairs (hP : HorizontalPairs) (hr : IsRays x) {A : Set V} (hA : A ⊆ active x v) (hz : AllZero x (side x v A) v)
    (hc : A.ncard ≤ 17) : (∀ h k h' k', Two x v h k → Two x v h' k' →
      (∀ S, Choice x v S → Extends x v A S → h ∈ S ∨ k ∈ S) → (∀ S, Choice x v S → Extends x v A S → h' ∈ S ∨ k' ∈ S) →
        s(h, k) = s(h', k')) ∧
      (A.ncard ≤ 16 → ∀ h k, Two x v h k → ¬∀ S, Choice x v S → Extends x v A S → h ∈ S ∨ k ∈ S) := by
  classical
  let C := side x v A
  let y : C → E := fun w => x w
  let v' : C := ⟨v, Or.inl rfl⟩
  have hy : IsRays y := isRays_sub hr
  have hf : Forced y v' := fun c hc hv => hz _ (isColouring_image hc) ⟨v', hv, rfl⟩
  have act : Subtype.val '' (active y v') = A := by
    ext w
    constructor
    · rintro ⟨⟨w, hw⟩, ⟨h1, h2⟩, rfl⟩
      rcases hw with e | e | e
      exacts [absurd (Subtype.ext e) h1, absurd e h2, e]
    · intro h
      exact ⟨⟨w, Or.inr (Or.inr h)⟩, ⟨fun e => (hA h).1 (congrArg Subtype.val e), (hA h).2⟩, rfl⟩
  have card : (active y v').ncard = A.ncard := by
    conv_rhs => rw [← act]
    exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm
  have : Fintype C := Fintype.ofFinite _
  obtain ⟨h1, h2⟩ := hP C y v' hy hf (by rw [card]; exact hc)
  have mem : ∀ {h}, Orth x v h → h ∈ C := fun h => Or.inr (Or.inl h)
  have two : ∀ {h k} (t : Two x v h k), Two y v' ⟨h, mem t.left⟩ ⟨k, mem t.right⟩ := fun t =>
    ⟨t.left, t.right, fun e => t.ne (congrArg Subtype.val e), t.apart⟩
  have forb : ∀ {h k} (t : Two x v h k), (∀ S, Choice x v S → Extends x v A S → h ∈ S ∨ k ∈ S) →
      ForbidsZeroZero y ⟨h, mem t.left⟩ ⟨k, mem t.right⟩ := by
    intro h k t H c hc
    have hc' := isColouring_image hc
    obtain ⟨k1, k2⟩ := of_colouring hr hc' (hz _ hc')
    have get : ∀ {g} (hg : g ∈ C), g ∈ (Subtype.val '' c) ∩ horizontal x v → (⟨g, hg⟩ : C) ∈ c := by
      rintro g hg ⟨⟨w, hw, e⟩, -⟩
      have : (⟨g, hg⟩ : C) = w := Subtype.ext e.symm
      rw [this]; exact hw
    exact (H _ k1 k2).imp (get _) (get _)
  refine ⟨fun h k h' k' t t' H H' => ?_, fun h16 h k t H => ?_⟩
  · have := h1 _ _ _ _ (two t) (two t') (forb t H) (forb t' H')
    exact congrArg (Sym2.map Subtype.val) this
  · exact h2 (by rw [card]; exact h16) _ _ (two t) (forb t H)

/-- Two other horizontal rays, not at a right angle to `h`. -/
theorem two_others (hr : IsRays x) {h : V} (vh : Orth x v h) (h4 : 4 ≤ (horizontal x v).ncard) :
    ∃ k k', k ≠ k' ∧ Two x v h k ∧ Two x v h k' := by
  classical
  let M : Set V := {k | Orth x v k ∧ Orth x h k}
  have hM : M.ncard ≤ 1 := (Set.ncard_le_one_iff (Set.toFinite _)).2 fun {a b} ha hb => mate_unique hr vh ha.1 hb.1 ha.2 hb.2
  have : 1 < (horizontal x v \ (insert h M)).ncard := by
    have h1 := Set.ncard_le_ncard_sdiff_add_ncard (horizontal x v) (insert h M) (Set.toFinite _)
    have h2 := Set.ncard_insert_le h M
    omega
  obtain ⟨k, hk, k', hk', hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 this
  have two : ∀ {k}, k ∈ horizontal x v \ (insert h M) → Two x v h k := fun {k} hk =>
    ⟨vh, hk.1, fun e => hk.2 (Or.inl e.symm), fun o => hk.2 (Or.inr ⟨hk.1, o⟩)⟩
  exact ⟨k, k', hne, two hk, two hk'⟩

/-- **A component that forces `v` to 0 has at least eighteen rays**, for any number of rays in the system, if few active
rays are outside it: at most seven; or eight, and then at most five horizontal rays or at most sixteen in the component. -/
theorem eighteen_of_few (hP : HorizontalPairs) (hx : RayCritical x) {K : (outside x v).ConnectedComponent}
    (hK : AllZero x (side x v (part K)) v) (h4 : 4 ≤ (horizontal x v).ncard)
    (h8 : (rest K).ncard ≤ 7 ∨ (rest K).ncard = 8 ∧ ((horizontal x v).ncard ≤ 5 ∨ (part K).ncard ≤ 16)) :
    18 ≤ (part K).ncard := by
  classical
  by_contra hlt
  have hr := hx.ks.isRays
  obtain ⟨p1, p2⟩ := side_pairs hP hr ((split_parts (v := v) hr).sub K) hK (by omega)
  have off : ∀ h, Orth x v h → ∃ S, Choice x v S ∧ Extends x v (part K) S ∧ h ∉ S := by
    intro h vh
    by_contra hn
    push Not at hn
    obtain ⟨k, k', hne, t, t'⟩ := two_others hr vh h4
    have := p1 h k h k' t t' (fun S a b => Or.inl (hn S a b)) fun S a b => Or.inl (hn S a b)
    rcases Sym2.eq_iff.1 this with ⟨-, e⟩ | ⟨e, -⟩
    exacts [hne e, t'.ne e]
  have bad : ∀ S, Choice x v S → Extends x v (part K) S → Bad x v (rest K) S := fun S a b => ⟨a, no_glue hx a b⟩
  rcases small_side (B := rest K) hr (Set.sdiff_subset : rest K ⊆ active x v) (by omega) with h | ⟨h, vh, H⟩ | ⟨h, k, t, H, h'⟩
  · obtain ⟨a, vh⟩ : (horizontal x v).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨S, a, b, -⟩ := off a vh
    exact h S (bad S a b)
  · obtain ⟨S, a, b, c⟩ := off h vh
    exact c (H S (bad S a b))
  · have H1 : ∀ S, Choice x v S → Extends x v (part K) S → h ∈ S ∨ k ∈ S := fun S a b => H S (bad S a b)
    rcases h' with ⟨h', k', t', H', ne⟩ | ⟨e8, h6⟩
    · exact ne (p1 h k h' k' t t' H1 fun S a b => H' S (bad S a b))
    · exact p2 (by omega) h k t H1

/-- **The component theorem** (math-model 051d), from the horizontal pair theorem, the searches at 15 and 16 active rays and
"a forced 1 needs 23 rays".  In a ray-critical real KS system with at most 31 rays let `v` be any ray.  Exactly one component
`K` of `G - N[v]` forbids `v = 1` together with `v` and its neighbours, and it has at least 18 rays (and with `v` and its
neighbours at least 23). -/
theorem eighteen_component_of (h : Enumeration) (h16 : OnlyOne16) (h1 : ForcedOne.OneNeeds 23) (hP : HorizontalPairs)
    (hx : RayCritical x) (hn : Fintype.card V ≤ 31) (v : V) :
    ∃ K : (outside x v).ConnectedComponent, AllZero x (side x v (part K)) v ∧ 18 ≤ (part K).ncard ∧
      23 ≤ 1 + (horizontal x v).ncard + (part K).ncard ∧
      ∀ L : (outside x v).ConnectedComponent, AllZero x (side x v (part L)) v → L = K := by
  obtain ⟨K, hK, hu⟩ := forcing_unique h h16 h1 hx hn v
  have hr := hx.ks.isRays
  obtain ⟨h15, h23⟩ := side_ge h h16 h1 smallSides hx hn hK
  have e1 := ncard_side hr ((split_parts (v := v) hr).sub K)
  have e2 := card_rest hr K
  refine ⟨K, hK, ?_, by omega, hu⟩
  by_contra hlt
  exact hlt (eighteen_of_few hP hx hK (by omega) (by omega))

/-- **`G - N[v]` is connected** if `v` has at least `n - 21` neighbours: 8, 9, 10 for 29, 30, 31 rays. -/
theorem connected_of_degree (h : Enumeration) (h16 : OnlyOne16) (h1 : ForcedOne.OneNeeds 23) (hP : HorizontalPairs)
    (hx : RayCritical x) (hn : Fintype.card V ≤ 31) {v : V} (hd : Fintype.card V ≤ (horizontal x v).ncard + 21) :
    (outside x v).Connected := by
  obtain ⟨K, -, h18, -, -⟩ := eighteen_component_of h h16 h1 hP hx hn v
  have hr := hx.ks.isRays
  have e1 := ncard_side hr ((split_parts (v := v) hr).sub K)
  have e2 := card_rest hr K
  have e3 := components_le hx K
  have : Nonempty (outside x v).ConnectedComponent := ⟨K⟩
  have pos : 0 < Nat.card (outside x v).ConnectedComponent := Nat.card_pos
  have one : Nat.card (outside x v).ConnectedComponent = 1 := by omega
  obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.1 one
  obtain ⟨a, -⟩ := K.exists_rep
  have : Nonempty {w // w ∈ active x v} := ⟨a⟩
  exact ⟨fun a b => SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)⟩

/-- The component theorem, with the searches as hypotheses. -/
theorem eighteen_component' (h : Enumeration) (h16 : OnlyOne16) (h17 : ForcedOne.PrescribedAt17) (hP : HorizontalPairs)
    (hx : RayCritical x) (hn : Fintype.card V ≤ 31) (v : V) :
    ∃ K : (outside x v).ConnectedComponent, AllZero x (side x v (part K)) v ∧ 18 ≤ (part K).ncard ∧
      23 ≤ 1 + (horizontal x v).ncard + (part K).ncard ∧
      ∀ L : (outside x v).ConnectedComponent, AllZero x (side x v (part L)) v → L = K :=
  eighteen_component_of h h16 (ForcedOne.oneNeeds_23 h h16 h17) hP hx hn v

end OnePair
