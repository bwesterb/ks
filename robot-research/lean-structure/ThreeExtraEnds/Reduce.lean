import ThreeExtraEnds.Core

/-!
# Minimal lists: the set `S` of the decomposition

`Two.cover`: a colouring outside `S` is enough, as long as the shared rays that it forbids do not spoil the matching of `S`.
`Min.lost`: in a minimal list with `S` not empty, every colouring outside `S` contains `p` and `q`, and `h`, `g` spoil two different parts.
`Min.empty`: if `h = g`, then `S` is empty.
-/

open Classical
open SharedDegree TwoExtraEnds

namespace ThreeExtraEnds

/-- **A decomposition for a smaller graph** `H'`: the parts in `P₁` stay, the rest `Q` outside `S` is decomposed again. -/
theorem refine_parts {W : Type} [DecidableEq W] {H : SimpleGraph W} {U S : Finset W} {P₁ : Finset (Finset W)} (hs : Parts H U S P₁)
    {H' : SimpleGraph W} (hle : H' ≤ H) (hc : ∀ D ∈ P₁, FactorCritical H' D)
    (hh : ∀ X ⊆ S, X.card ≤ (nbh H' P₁ X).card) :
    ∃ S' P', Decomposition H' U S' P' ∧ S ⊆ S' := by
  set Q := (U \ S) \ P₁.biUnion id with hQ
  have mQ : ∀ a, a ∈ Q ↔ (a ∈ U ∧ a ∉ S) ∧ ∀ D ∈ P₁, a ∉ D := fun a => by simp [hQ]
  obtain ⟨S₂, P₂, h2⟩ := exists_decomposition H' Q
  have notS : ∀ D ∈ P₁, ∀ a ∈ D, a ∈ U ∧ a ∉ S := fun D hD a ha => Finset.mem_sdiff.1 ((hs.part D hD).1 ha)
  have in2 : ∀ D ∈ P₂, ∀ a ∈ D, a ∈ Q ∧ a ∉ S₂ := fun D hD a ha => Finset.mem_sdiff.1 ((h2.part D hD).1 ha)
  have cross : ∀ D ∈ P₁, ∀ D' ∈ P₂, ∀ a ∈ D, a ∉ D' := fun D hD D' hD' a ha ha' => ((mQ a).1 (in2 D' hD' a ha').1).2 D hD ha
  refine ⟨S ∪ S₂, P₁ ∪ P₂, { sub := ?_, part := ?_, disj := ?_, closed := ?_, cover := ?_, critical := ?_, hall := ?_ },
    Finset.subset_union_left⟩
  · exact Finset.union_subset hs.sub fun a ha => ((mQ a).1 (h2.sub ha)).1.1
  · intro D hD
    rcases Finset.mem_union.1 hD with hD | hD
    · refine ⟨fun a ha => Finset.mem_sdiff.2 ⟨(notS D hD a ha).1, fun h => ?_⟩, (hs.part D hD).2⟩
      rcases Finset.mem_union.1 h with h | h
      · exact (notS D hD a ha).2 h
      · exact ((mQ a).1 (h2.sub h)).2 D hD ha
    · refine ⟨fun a ha => Finset.mem_sdiff.2 ⟨((mQ a).1 (in2 D hD a ha).1).1.1, fun h => ?_⟩, (h2.part D hD).2⟩
      rcases Finset.mem_union.1 h with h | h
      · exact ((mQ a).1 (in2 D hD a ha).1).1.2 h
      · exact (in2 D hD a ha).2 h
  · intro D hD D' hD' a ha ha'
    rcases Finset.mem_union.1 hD with hD | hD <;> rcases Finset.mem_union.1 hD' with hD' | hD'
    · exact hs.disj D hD D' hD' a ha ha'
    · exact absurd ha' (cross D hD D' hD' a ha)
    · exact absurd ha (cross D' hD' D hD a ha')
    · exact h2.disj D hD D' hD' a ha ha'
  · intro D hD a ha b hb hab
    obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hb
    rw [Finset.mem_union, not_or] at b2
    rcases Finset.mem_union.1 hD with hD | hD
    · exact hs.closed D hD a ha b (Finset.mem_sdiff.2 ⟨b1, b2.1⟩) (hle hab)
    · refine h2.closed D hD a ha b (Finset.mem_sdiff.2 ⟨(mQ b).2 ⟨⟨b1, b2.1⟩, fun D' hD' hb' => ?_⟩, b2.2⟩) hab
      have ha' := (mQ a).1 (in2 D hD a ha).1
      exact ha'.2 D' hD' (hs.closed D' hD' b hb' a (Finset.mem_sdiff.2 ha'.1) (hle hab.symm))
  · intro a ha h
    rw [Finset.mem_union, not_or] at h
    by_cases h3 : ∃ D ∈ P₁, a ∈ D
    · obtain ⟨D, hD, h3⟩ := h3; exact ⟨D, Finset.mem_union_left _ hD, h3⟩
    · push Not at h3
      obtain ⟨D, hD, h4⟩ := h2.cover a ((mQ a).2 ⟨⟨ha, h.1⟩, h3⟩) h.2
      exact ⟨D, Finset.mem_union_right _ hD, h4⟩
  · intro D hD
    rcases Finset.mem_union.1 hD with hD | hD
    · exact hc D hD
    · exact h2.critical D hD
  · intro X hX
    have e : X.card ≤ (X ∩ S).card + (X ∩ S₂).card := by
      refine (Finset.card_le_card fun a ha => ?_).trans (Finset.card_union_le _ _)
      rw [← Finset.inter_union_distrib_left]; exact Finset.mem_inter.2 ⟨ha, hX ha⟩
    have g1 := hh (X ∩ S) Finset.inter_subset_right
    have g2 : _ ≤ (nbh H' P₂ (X ∩ S₂)).card := h2.hall (X ∩ S₂) Finset.inter_subset_right
    have hd : Disjoint (nbh H' P₁ (X ∩ S)) (nbh H' P₂ (X ∩ S₂)) := Finset.disjoint_left.2 fun D hD hD' => by
      have k1 := (mem_nbh.1 hD).1
      have k2 := (mem_nbh.1 hD').1
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (h2.part D k2).2.pos
      exact cross D k1 D k2 a ha ha
    have g3 : nbh H' P₁ (X ∩ S) ∪ nbh H' P₂ (X ∩ S₂) ⊆ nbh H' (P₁ ∪ P₂) X := by
      intro D hD
      rcases Finset.mem_union.1 hD with hD | hD <;> obtain ⟨k1, s, hs, k2⟩ := mem_nbh.1 hD
      · exact mem_nbh.2 ⟨Finset.mem_union_left _ k1, s, (Finset.mem_inter.1 hs).1, k2⟩
      · exact mem_nbh.2 ⟨Finset.mem_union_right _ k1, s, (Finset.mem_inter.1 hs).1, k2⟩
    have g4 := Finset.card_le_card g3
    rw [Finset.card_union_of_disjoint hd] at g4
    change X.card ≤ (nbh H' (P₁ ∪ P₂) X).card
    omega

variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}

/-- **A colouring outside `S` is enough**, if the allowed edges still match `S`. -/
theorem Two.cover (E : Two G T h g p q) {S : Finset (Finset V)} {P₁ : Finset (Finset (Finset V))} (hs : Parts (baseGraph V) T S P₁)
    {c : Set V} (hc : Ind G c) (hm : ∀ A ∈ T, A ∉ S → ∃ v ∈ A, v ∈ c)
    (hcr : ∀ D ∈ P₁, FactorCritical (Use (Ok h g p q c)) D) (hh : ∀ X ⊆ S, X.card ≤ (nbh (Use (Ok h g p q c)) P₁ X).card) : Colourable G T := by
  obtain ⟨S', P', h1, h2⟩ := refine_parts hs (H' := Use (Ok h g p q c)) use_le hcr hh
  obtain ⟨c', g1, g2, g3, g4⟩ := finish E.setting h1 (ind_cut2 hc) (E.ok_self hc) fun A hA hAS => hm A hA fun h => hAS (h2 h)
  exact ⟨c', E.clean g1 g3 g4, g2⟩

/-- The shared ray `v` touches the part `D`: it lies in a base of `D` and in another base, of `D` or of `S`. -/
def Touch (S : Finset (Finset V)) (v : V) (D : Finset (Finset V)) : Prop :=
  ∃ A ∈ D, ∃ B, A ≠ B ∧ v ∈ A ∧ v ∈ B ∧ (B ∈ D ∨ B ∈ S)

variable {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}

theorem Two.touch_unique (E : Two G T h g p q) (hs : Strict (baseGraph V) T S P C) {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P)
    {v : V} (h1 : Touch S v D) (h2 : Touch S v D') : D = D' := by
  obtain ⟨A, hA, B, n, vA, vB, hB⟩ := h1
  obtain ⟨A', hA', B', n', vA', vB', hB'⟩ := h2
  have hDT : ∀ D ∈ P, ∀ A ∈ D, A ∈ T ∧ A ∉ S := fun D hD A hA => Finset.mem_sdiff.1 ((hs.parts.part D hD).1 hA)
  have hBT : B ∈ T := hB.elim (fun h => (hDT D hD B h).1) fun h => hs.parts.sub h
  rcases E.two A (hDT D hD A hA).1 B hBT A' (hDT D' hD' A' hA').1 v vA vB vA' with e | e | e
  · exact absurd e n
  · exact hs.parts.disj D hD D' hD' A hA (e ▸ hA')
  · rcases hB with hB | hB
    · exact hs.parts.disj D hD D' hD' B hB (e ▸ hA')
    · exact absurd (e ▸ hB) (hDT D' hD' A' hA').2

/-- A part that is lost is touched by a forbidden ray. -/
theorem touch_of_lost (hs : Strict (baseGraph V) T S P C) {R : V → Prop} {X : Finset (Finset V)} (hX : X ⊆ S) {D : Finset (Finset V)}
    (hD : D ∈ nbh (baseGraph V) P X) (hn : D ∉ nbh (Use R) (P.filter fun D => FactorCritical (Use R) D) X) : ∃ v, ¬R v ∧ Touch S v D := by
  obtain ⟨h1, s, hs1, a, ha, h2, v, h3, h4⟩ := mem_nbh.1 hD
  by_cases h5 : FactorCritical (Use R) D
  · refine ⟨v, fun hv => hn (mem_nbh.2 ⟨Finset.mem_filter.2 ⟨h1, h5⟩, s, hs1, a, ha, h2, v, hv, h3, h4⟩), a, ha, s, h2.symm, h4, h3,
      Or.inr (hX hs1)⟩
  · by_contra! hcon
    refine h5 fun A hA => matchable_use (hs.critical D h1 A hA) fun v hv ⟨B, hB, B', hB', n, b1, b2⟩ => ?_
    exact hcon v hv ⟨B, Finset.mem_of_mem_erase hB, B', n, b1, b2, Or.inl (Finset.mem_of_mem_erase hB')⟩

/-- **What happens if `S` is not empty.**  `X` is a set of bases of `S` with only one part more than members; two of its parts are
touched by `h` and by `g`, and the colouring contains `p` and `q`. -/
theorem Two.lost (E : Two G T h g p q) (hbad : ¬Colourable G T) (hs : Strict (baseGraph V) T S P C) {c : Set V} (hc : Ind G c)
    (hm : ∀ A ∈ T, A ∉ S → ∃ v ∈ A, v ∈ c) :
    p ∈ c ∧ q ∈ c ∧ ∃ X ⊆ S, X.Nonempty ∧ (nbh (baseGraph V) P X).card = X.card + 1 ∧
      ∃ D ∈ nbh (baseGraph V) P X, ∃ D' ∈ nbh (baseGraph V) P X, D ≠ D' ∧ Touch S h D ∧ Touch S g D' ∧
        D ∉ nbh (Use (Ok h g p q c)) (P.filter fun D => FactorCritical (Use (Ok h g p q c)) D) X ∧
        D' ∉ nbh (Use (Ok h g p q c)) (P.filter fun D => FactorCritical (Use (Ok h g p q c)) D) X := by
  set R := Ok h g p q c with hR
  set P₁ := P.filter fun D => FactorCritical (Use R) D with hP1
  have hp1 : Parts (baseGraph V) T S P₁ := ⟨hs.parts.sub, fun D hD => hs.parts.part D (Finset.mem_filter.1 hD).1,
    fun D hD D' hD' => hs.parts.disj D (Finset.mem_filter.1 hD).1 D' (Finset.mem_filter.1 hD').1,
    fun D hD => hs.parts.closed D (Finset.mem_filter.1 hD).1⟩
  have hall : ¬∀ X ⊆ S, X.card ≤ (nbh (Use R) P₁ X).card := fun hh => hbad (E.cover hp1 hc hm (fun D hD => (Finset.mem_filter.1 hD).2) hh)
  push Not at hall
  obtain ⟨X, hX, hlt⟩ := hall
  have hne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hlt
  have h3 := hs.strict X hX hne
  set L := nbh (baseGraph V) P X \ nbh (Use R) P₁ X with hL
  have h5 : (nbh (baseGraph V) P X).card ≤ L.card + (nbh (Use R) P₁ X).card := Finset.card_le_card_sdiff_add_card
  have inP : ∀ D ∈ L, D ∈ P ∧ D ∈ nbh (baseGraph V) P X := fun D hD => ⟨(mem_nbh.1 (Finset.mem_sdiff.1 hD).1).1, (Finset.mem_sdiff.1 hD).1⟩
  have ht : ∀ D ∈ L, (p ∈ c ∧ Touch S h D) ∨ (q ∈ c ∧ Touch S g D) := fun D hD => by
    obtain ⟨v, hv, h6⟩ := touch_of_lost hs hX (Finset.mem_sdiff.1 hD).1 (Finset.mem_sdiff.1 hD).2
    simp only [hR, Ok, not_and_or, not_imp, not_not] at hv
    rcases hv with ⟨h7, rfl⟩ | ⟨h7, rfl⟩
    · exact Or.inl ⟨h7, h6⟩
    · exact Or.inr ⟨h7, h6⟩
  obtain ⟨D, hD, D', hD', n⟩ := Finset.one_lt_card.1 (by omega : 1 < L.card)
  have two : L.card ≤ 2 := by
    by_contra! h7
    obtain ⟨a, b, d, ha, hb, hd, n1, n2, n3⟩ := Finset.two_lt_card_iff.1 h7
    have kh : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Touch S h x → Touch S h y → False := fun x hx y hy n h1 h2 =>
      n (E.touch_unique hs (inP x hx).1 (inP y hy).1 h1 h2)
    have kg : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Touch S g x → Touch S g y → False := fun x hx y hy n h1 h2 =>
      n (E.touch_unique hs (inP x hx).1 (inP y hy).1 h1 h2)
    rcases ht a ha with ⟨-, a1⟩ | ⟨-, a1⟩ <;> rcases ht b hb with ⟨-, b1⟩ | ⟨-, b1⟩
    · exact kh a ha b hb n1 a1 b1
    · rcases ht d hd with ⟨-, d1⟩ | ⟨-, d1⟩
      · exact kh a ha d hd n2 a1 d1
      · exact kg b hb d hd n3 b1 d1
    · rcases ht d hd with ⟨-, d1⟩ | ⟨-, d1⟩
      · exact kh b hb d hd n3 b1 d1
      · exact kg a ha d hd n2 a1 d1
    · exact kg a ha b hb n1 a1 b1
  have u1 := fun h1 h2 => n (E.touch_unique hs (inP D hD).1 (inP D' hD').1 (v := h) h1 h2)
  have u2 := fun h1 h2 => n (E.touch_unique hs (inP D hD).1 (inP D' hD').1 (v := g) h1 h2)
  have fin : ∀ D ∈ L, ∀ D' ∈ L, D ≠ D' → (p ∈ c ∧ Touch S h D) → (q ∈ c ∧ Touch S g D') → p ∈ c ∧ q ∈ c ∧ ∃ X ⊆ S, X.Nonempty ∧ (nbh (baseGraph V) P X).card = X.card + 1 ∧
      ∃ D ∈ nbh (baseGraph V) P X, ∃ D' ∈ nbh (baseGraph V) P X, D ≠ D' ∧ Touch S h D ∧ Touch S g D' ∧ D ∉ nbh (Use R) P₁ X ∧ D' ∉ nbh (Use R) P₁ X :=
    fun D hD D' hD' n a b => ⟨a.1, b.1, X, hX, hne, by omega, D, (inP D hD).2, D', (inP D' hD').2, n, a.2, b.2,
      (Finset.mem_sdiff.1 hD).2, (Finset.mem_sdiff.1 hD').2⟩
  rcases ht D hD with a | a <;> rcases ht D' hD' with b | b
  · exact (u1 a.2 b.2).elim
  · exact fin D hD D' hD' n a b
  · exact fin D' hD' D hD n.symm b a
  · exact (u2 a.2 b.2).elim

/-- **One shared ray: `S` is empty.** -/
theorem Min.empty (E : Min G T h h p q) (hs : Strict (baseGraph V) T S P C) : S = ∅ := by
  by_contra hne
  obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨c, hc, hm⟩ := E.least (T.filter fun B => B ∉ S) (Finset.filter_ssubset.2 ⟨A, hs.parts.sub hA, fun h => h hA⟩)
  obtain ⟨-, -, X, -, -, -, D, hD, D', hD', n, t1, t2, -⟩ := E.lost E.bad hs hc fun B hB hBS => hm B (Finset.mem_filter.2 ⟨hB, hBS⟩)
  exact n (E.touch_unique hs (mem_nbh.1 hD).1 (mem_nbh.1 hD').1 t1 t2)

/-- **`C` is empty** if neither `h` nor `g` is inside it. -/
theorem Min.empty_C (E : Min G T h g p q) (hs : Strict (baseGraph V) T ∅ P C) (h1 : ¬Inside h C) (h2 : ¬Inside g C) : C = ∅ := by
  by_contra hne
  obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨c, hc, hm⟩ := E.least (T.filter fun B => B ∉ C) (Finset.filter_ssubset.2 ⟨A, Two.subC hs hA, fun h => h hA⟩)
  exact E.bad (E.close hs hc (fun D hD => Done.full fun B hB => hm B (Finset.mem_filter.2 ⟨Two.subD hs hD hB, fun h => hs.disjC D hD B hB h⟩))
    (E.done_C hs (fun _ => h1) fun _ => h2))

end ThreeExtraEnds
