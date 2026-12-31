import TwelveUnknown.Completion

/-! # There is only one pair of loose bases joined by a right angle (072g, section 7) -/

open scoped InnerProductSpace
open TriangleRules BowTies LinearRelations OneCut

namespace TwelveUnknown

variable {V : Type} {x : V → E} {f g f' g' : Fin 3 → V} {p q s t p' q' s' t' : V}

/-- A **loose base** `t` with the outside contacts `z`: every ray of the base has exactly one more right angle. -/
structure LooseBase (x : V → E) (t z : Fin 3 → V) : Prop where
  inj : Function.Injective t
  adj : ∀ i j, i ≠ j → (orthGraph x).Adj (t i) (t j)
  out : ∀ i, z i ∉ Set.range t
  contact : ∀ i, (orthGraph x).Adj (t i) (z i)
  only : ∀ i v, (orthGraph x).Adj (t i) v → (∃ j, v = t j) ∨ v = z i

theorem LoosePair.left (h : LoosePair x f g p q s t) : LooseBase x f ![g 0, p, q] := by
  refine ⟨h.f_inj, h.f_base, fun i => ?_, fun i => ?_, fun i v a => ?_⟩
  · fin_cases i
    exacts [fun ⟨j, hj⟩ => h.apart j 0 hj, fun ⟨j, hj⟩ => h.hp.1 (Or.inl ⟨j, hj⟩), fun ⟨j, hj⟩ => h.hq.1 (Or.inl ⟨j, hj⟩)]
  · fin_cases i
    exacts [h.axis, h.hp.2, h.hq.2]
  · rcases h.only_f i v a with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl h, Or.inr rfl, Or.inr rfl, Or.inr rfl]

/-- The two bases can be exchanged. -/
theorem LoosePair.symm (h : LoosePair x f g p q s t) : LoosePair x g f s t p q := by
  have e : sixSet g f = sixSet f g := Set.union_comm _ _
  refine ⟨h.g_inj, h.f_inj, fun i j k => h.apart j i k.symm, h.g_base, h.f_base, h.axis.symm, by rw [e]; exact h.hs, by rw [e]; exact h.ht, by rw [e]; exact h.hp,
    by rw [e]; exact h.hq, h.only_g, h.only_f, fun c hc => ?_⟩
  rw [e] at hc
  obtain ⟨a, b, c, d⟩ := h.forced c hc
  exact ⟨c, d, a, b⟩

theorem LoosePair.right (h : LoosePair x f g p q s t) : LooseBase x g ![f 0, s, t] := h.symm.left

theorem LooseBase.base {t z : Fin 3 → V} (hr : IsRays x) (h : LooseBase x t z) {T : Fin 3 → V} (hT : IsBase x T) {k i : Fin 3} (e : T k = t i) (j : Fin 3) :
    ∃ l, T l = t j := by
  have adj := fun {a b : V} => SmallCuts.adj_iff hr (a := a) (b := b)
  -- no slot of the base is the contact of `t i`
  have no : ∀ l, T l ≠ z i := fun l hl => by
    have kl : k ≠ l := by rintro rfl; exact h.out i ⟨i, by rw [← e, hl]⟩
    obtain ⟨m, km, lm⟩ : ∃ m : Fin 3, k ≠ m ∧ l ≠ m := by clear * -; revert k l; decide
    have a1 : (orthGraph x).Adj (t i) (T m) := by rw [← e]; exact adj.2 (hT k m km)
    have a2 : (orthGraph x).Adj (T m) (z i) := by rw [← hl]; exact adj.2 (hT m l lm.symm)
    rcases h.only i _ a1 with ⟨n, hn⟩ | hn
    · rw [hn] at a1 a2
      have ni : i ≠ n := by rintro rfl; exact a1.1 rfl
      obtain ⟨r, r1, r2⟩ : ∃ r : Fin 3, r ≠ i ∧ r ≠ n := by clear * -; revert i n; decide
      exact no_ring_of_four hr (a := t i) (b := t r) (c := t n) (d := z i) (fun e => ni (h.inj e)) (fun e => h.out i ⟨r, e⟩) (h.adj i r r1.symm).2
        (h.adj r n r2).2 a2.2 (sym0 (h.contact i).2)
    · exact a2.1 hn
  have ins : ∀ l, ∃ n, T l = t n := fun l => by
    by_cases kl : k = l
    · exact ⟨i, by rw [← kl]; exact e⟩
    · have : (orthGraph x).Adj (t i) (T l) := by rw [← e]; exact adj.2 (hT k l kl)
      exact (h.only i _ this).resolve_right (no l)
  choose n hn using ins
  have ni : Function.Injective n := fun a b hab => by
    by_contra ab; exact (adj.2 (hT a b ab)).1 (by rw [hn a, hn b, hab])
  obtain ⟨l, hl⟩ := (Finite.injective_iff_surjective.1 ni) j
  exact ⟨l, by rw [hn l, hl]⟩

/-- Add selected rays `S ⊆ B` to a colouring of `A`. -/
theorem extend {A B c S : Set V} (hr : IsRays x) (hc : IsColouring x A c) (hS : S ⊆ B) (h1 : ∀ a ∈ S, ∀ d ∈ S, ¬(orthGraph x).Adj a d)
    (h2 : ∀ a ∈ S, ∀ d ∈ c, ¬(orthGraph x).Adj a d) (h3 : ∀ T : Fin 3 → V, IsBase x T → ∀ k, T k ∈ B → T k ∉ A → ∃ i, T i ∈ S) : IsColouring x (A ∪ B) (c ∪ S) := by
  have adj := fun {a b : V} => SmallCuts.adj_iff hr (a := a) (b := b)
  refine ⟨Set.union_subset_union hc.subset hS, ?_, fun T hT hA => ?_⟩
  · rintro a (ha | ha) d (hd | hd) ad o
    exacts [hc.not_orth a ha d hd ad o, h2 d hd a ha (adj.2 (sym0 o)), h2 a ha d hd (adj.2 o), h1 a ha d hd (adj.2 o)]
  · by_cases h : ∀ i, T i ∈ A
    · obtain ⟨i, hi⟩ := hc.meets T hT h; exact ⟨i, Or.inl hi⟩
    · push Not at h
      obtain ⟨k, hk⟩ := h
      obtain ⟨i, hi⟩ := h3 T hT k ((hA k).resolve_left hk) hk
      exact ⟨i, Or.inr hi⟩

variable [Fintype V]

theorem six_card (h : LoosePair x f g p q s t) : (sixSet f g).ncard = 6 := by
  rw [sixSet, Set.ncard_union_eq (Set.disjoint_left.2 (by rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; exact h.apart i j hj.symm)),
    ← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ h.f_inj, Set.ncard_image_of_injective _ h.g_inj, Set.ncard_univ]
  simp

/-- **A forced contact is in no other loose base** (the text: there is no path of three loose bases). -/
theorem forced_not_loose (hx : RayCritical x) (T : Thresholds) (hn : Fintype.card V ≤ 31) (h : LoosePair x f g p q s t) {r : V}
    (hr' : ∀ c, IsColouring x (sixSet f g)ᶜ c → r ∈ c) {u z : Fin 3 → V} (hu : LooseBase x u z) (dis : Disjoint (sixSet f g) (Set.range u)) : r ∉ Set.range u := by
  rintro ⟨i, rfl⟩
  have hr := hx.ks.isRays
  obtain ⟨j, ij⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
  set A := (sixSet f g ∪ Set.range u)ᶜ with hA
  have cA : A.ncard ≤ 22 := by
    have c1 : (sixSet f g ∪ Set.range u).ncard = 9 := by
      rw [Set.ncard_union_eq dis, six_card h, ← Set.image_univ, Set.ncard_image_of_injective _ hu.inj, Set.ncard_univ]; simp
    have : (sixSet f g ∪ Set.range u).ncard + A.ncard = Fintype.card V := by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    omega
  have hiA : ∀ k, u k ∉ A := fun k h => h (Or.inr ⟨k, rfl⟩)
  obtain ⟨c, hc, hz⟩ : ∃ c, IsColouring x A c ∧ z j ∉ c := by
    by_cases k : z j ∈ A
    · exact T_zero hr T (by omega) k
    · obtain ⟨c, hc⟩ := SmallCuts.col hx (hiA i); exact ⟨c, hc, fun h => k (hc.subset h)⟩
  have key := extend (B := Set.range u) (S := {u j}) hr hc (by rintro _ rfl; exact ⟨j, rfl⟩) (by rintro _ rfl _ rfl a; exact a.1 rfl)
    (by
      rintro _ rfl d hd a
      rcases hu.only j d a with ⟨k, rfl⟩ | rfl
      exacts [hiA k (hc.subset hd), hz hd])
    (by
      rintro S hS k ⟨m, hm⟩ -
      obtain ⟨l, hl⟩ := hu.base hr hS hm.symm j
      exact ⟨l, hl⟩)
  have e : A ∪ Set.range u = (sixSet f g)ᶜ := by
    ext v
    constructor
    · rintro (h | h)
      exacts [fun h' => h (Or.inl h'), fun h' => Set.disjoint_left.1 dis h' h]
    · intro h
      by_cases k : v ∈ Set.range u
      exacts [Or.inr k, Or.inl fun h' => h'.elim h k]
  rw [e] at key
  rcases hr' _ key with h | h
  exacts [hiA i (hc.subset h), ij (hu.inj h).symm]

/-- **Uniqueness, as a pattern in the graph**: two such pairs consist of the same six rays. -/
theorem loose_unique (hx : RayCritical x) (T : Thresholds) (hn : Fintype.card V ≤ 31) (h : LoosePair x f g p q s t) (h' : LoosePair x f' g' p' q' s' t') :
    sixSet f g = sixSet f' g' := by
  have hr := hx.ks.isRays
  have adj := fun {a b : V} => SmallCuts.adj_iff hr (a := a) (b := b)
  -- two loose bases with a common ray are equal
  have meet : ∀ {u z u' z' : Fin 3 → V}, LooseBase x u z → LooseBase x u' z' → (∃ i j, u i = u' j) → Set.range u = Set.range u' := by
    have : ∀ {u z u' z' : Fin 3 → V}, LooseBase x u z → LooseBase x u' z' → (∃ i j, u i = u' j) → Set.range u' ⊆ Set.range u := by
      rintro u z u' z' hu hu' ⟨i, j, e⟩ _ ⟨k, rfl⟩
      obtain ⟨l, hl⟩ := hu'.base hr (T := u) (fun a b ab => (hu.adj a b ab).2) e k
      exact ⟨l, hl⟩
    intro u z u' z' hu hu' ⟨i, j, e⟩
    exact (this hu' hu ⟨j, i, e.symm⟩).antisymm (this hu hu' ⟨i, j, e⟩)
  have forced : ∀ {r : V}, r = p ∨ r = q ∨ r = s ∨ r = t → ∀ c, IsColouring x (sixSet f g)ᶜ c → r ∈ c := by
    rintro r hr c hc
    obtain ⟨a1, a2, a3, a4⟩ := h.forced c hc
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  -- a loose base is one of the two bases, or contains no contact and no ray of the first pair
  have alt : ∀ {u z : Fin 3 → V}, LooseBase x u z → Set.range u = Set.range f ∨ Set.range u = Set.range g ∨
      (Disjoint (sixSet f g) (Set.range u) ∧ ∀ v ∈ sixSet f g, ∀ w ∈ Set.range u, ¬(orthGraph x).Adj v w) := by
    intro u z hu
    by_cases h1 : ∃ i j, u i = f j
    · exact Or.inl (meet hu h.left h1)
    by_cases h2 : ∃ i j, u i = g j
    · exact Or.inr (Or.inl (meet hu h.right h2))
    push Not at h1 h2
    have dis : Disjoint (sixSet f g) (Set.range u) := by
      rw [Set.disjoint_left]; rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) ⟨j, hj⟩
      exacts [h1 j i hj, h2 j i hj]
    refine Or.inr (Or.inr ⟨dis, ?_⟩)
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) w hw a
    · rcases h.only_f i w a with ⟨j, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Set.disjoint_left.1 dis (Or.inl ⟨j, rfl⟩) hw
      · exact Set.disjoint_left.1 dis (Or.inr ⟨0, rfl⟩) hw
      · exact forced_not_loose hx T hn h (forced (Or.inl rfl)) hu dis hw
      · exact forced_not_loose hx T hn h (forced (Or.inr (Or.inl rfl))) hu dis hw
    · rcases h.only_g i w a with ⟨j, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact Set.disjoint_left.1 dis (Or.inr ⟨j, rfl⟩) hw
      · exact Set.disjoint_left.1 dis (Or.inl ⟨0, rfl⟩) hw
      · exact forced_not_loose hx T hn h (forced (Or.inr (Or.inr (Or.inl rfl)))) hu dis hw
      · exact forced_not_loose hx T hn h (forced (Or.inr (Or.inr (Or.inr rfl)))) hu dis hw
  have dfg : Set.range f' ≠ Set.range g' := fun e => by
    obtain ⟨j, hj⟩ : f' 0 ∈ Set.range g' := e ▸ ⟨0, rfl⟩
    exact h'.apart 0 j hj.symm
  have ax := h'.axis
  rcases alt h'.left with e | e | ⟨d1, n1⟩ <;> rcases alt h'.right with e' | e' | ⟨d2, n2⟩
  · exact absurd (e.trans e'.symm) dfg
  · rw [sixSet, sixSet, e, e']
  · exact absurd ax (n2 _ (Or.inl (e ▸ ⟨0, rfl⟩)) _ ⟨0, rfl⟩)
  · rw [sixSet, sixSet, e, e', Set.union_comm]
  · exact absurd (e.trans e'.symm) dfg
  · exact absurd ax (n2 _ (Or.inr (e ▸ ⟨0, rfl⟩)) _ ⟨0, rfl⟩)
  · exact absurd ax.symm (n1 _ (Or.inl (e' ▸ ⟨0, rfl⟩)) _ ⟨0, rfl⟩)
  · exact absurd ax.symm (n1 _ (Or.inr (e' ▸ ⟨0, rfl⟩)) _ ⟨0, rfl⟩)
  -- two disjoint pairs without a right angle between them
  exfalso
  have dis : Disjoint (sixSet f g) (sixSet f' g') := Set.disjoint_union_right.2 ⟨d1, d2⟩
  set A := (sixSet f g ∪ sixSet f' g')ᶜ with hA
  have cA : A.ncard ≤ 19 := by
    have c1 : (sixSet f g ∪ sixSet f' g').ncard = 12 := by rw [Set.ncard_union_eq dis, six_card h, six_card h']
    have : (sixSet f g ∪ sixSet f' g').ncard + A.ncard = Fintype.card V := by rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    omega
  have p1 : p ∈ A := by
    rintro (k | k)
    · exact h.hp.1 k
    · rcases k with k | k
      exacts [n1 _ (Or.inl ⟨1, rfl⟩) _ k h.hp.2, n2 _ (Or.inl ⟨1, rfl⟩) _ k h.hp.2]
  have p2 : p' ∈ A := by
    rintro (k | k)
    · exact n1 _ k _ ⟨1, rfl⟩ h'.hp.2.symm
    · exact h'.hp.1 k
  obtain ⟨c, hc, h1, h2⟩ := T_zeros hr T cA p1 p2
  have out : ∀ v ∈ sixSet f' g', v ∉ A := fun v hv k => k (Or.inr hv)
  have n0 : ¬(orthGraph x).Adj (f' 1) (g' 0) := fun a => by
    rcases h'.only_f 1 _ a with ⟨j, k⟩ | ⟨k, -⟩ | ⟨-, k⟩ | ⟨k, -⟩
    exacts [h'.apart j 0 k.symm, absurd k (by decide), h'.hp.1 (Or.inr ⟨0, k⟩), absurd k (by decide)]
  have key := extend (B := sixSet f' g') (S := {f' 1, g' 0}) hr hc (by rintro _ (rfl | rfl); exacts [Or.inl ⟨1, rfl⟩, Or.inr ⟨0, rfl⟩])
    (by rintro _ (rfl | rfl) _ (rfl | rfl) a; exacts [a.1 rfl, n0 a, n0 a.symm, a.1 rfl])
    (by
      rintro _ (rfl | rfl) d hd a
      · rcases h'.only_f 1 d a with ⟨j, rfl⟩ | ⟨k, -⟩ | ⟨-, rfl⟩ | ⟨k, -⟩
        exacts [out _ (Or.inl ⟨j, rfl⟩) (hc.subset hd), absurd k (by decide), h2 hd, absurd k (by decide)]
      · rcases h'.only_g 0 d a with ⟨j, rfl⟩ | ⟨-, rfl⟩ | ⟨k, -⟩ | ⟨k, -⟩
        exacts [out _ (Or.inr ⟨j, rfl⟩) (hc.subset hd), out _ (Or.inl ⟨0, rfl⟩) (hc.subset hd), absurd k (by decide), absurd k (by decide)])
    (by
      rintro S hS k (⟨m, hm⟩ | ⟨m, hm⟩) -
      · obtain ⟨l, hl⟩ := h'.left.base hr hS hm.symm 1; exact ⟨l, Or.inl hl⟩
      · obtain ⟨l, hl⟩ := h'.right.base hr hS hm.symm 0; exact ⟨l, Or.inr hl⟩)
  have e : A ∪ sixSet f' g' = (sixSet f g)ᶜ := by
    ext v
    constructor
    · rintro (h | h)
      exacts [fun h' => h (Or.inl h'), fun h' => Set.disjoint_left.1 dis h' h]
    · intro h
      by_cases k : v ∈ sixSet f' g'
      exacts [Or.inr k, Or.inl fun h' => h'.elim h k]
  rw [e] at key
  rcases (h.forced _ key).1 with k | k | k
  exacts [h1 k, p1 (Or.inr (k ▸ Or.inl ⟨1, rfl⟩)), p1 (Or.inr (k ▸ Or.inr ⟨0, rfl⟩))]

end TwelveUnknown
