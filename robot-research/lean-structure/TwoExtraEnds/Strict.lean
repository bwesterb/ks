import TwoExtraEnds.Factor

/-!
# The decomposition with strict inequalities (math-model 041e, section 1; 041b, section 1)

From the decomposition of 041 the largest tight set is put aside.  `S` is the set `A` of the text, `P` the components of `D`,
`C` the rest.  Exposed vertices are not mentioned.
-/

open Classical
open SharedDegree

namespace TwoExtraEnds
variable {W : Type} [DecidableEq W] {H : SimpleGraph W} {U : Finset W}

/-- The members of `P` with an edge to `X`. -/
noncomputable def nbh (H : SimpleGraph W) (P : Finset (Finset W)) (X : Finset W) : Finset (Finset W) :=
  P.filter fun D => ∃ s ∈ X, ∃ a ∈ D, H.Adj s a

omit [DecidableEq W] in
theorem mem_nbh {P : Finset (Finset W)} {X : Finset W} {D : Finset W} :
    D ∈ nbh H P X ↔ D ∈ P ∧ ∃ s ∈ X, ∃ a ∈ D, H.Adj s a := by simp [nbh]

/-- **The decomposition of section 1**: `S` (in the text `A`), odd factor-critical parts `P` without an edge to the rest outside
`S`, and `C` with a perfect matching; every nonempty subset of `S` has edges to more parts than it has members. -/
structure Strict (H : SimpleGraph W) (U S : Finset W) (P : Finset (Finset W)) (C : Finset W) : Prop where
  parts : Parts H U S P
  subC : C ⊆ U \ S
  disjC : ∀ D ∈ P, ∀ a ∈ D, a ∉ C
  cover : ∀ a ∈ U, a ∉ S → (∃ D ∈ P, a ∈ D) ∨ a ∈ C
  critical : ∀ D ∈ P, FactorCritical H D
  matched : Matchable H C
  strict : ∀ X ⊆ S, X.Nonempty → X.card < (nbh H P X).card

theorem exists_strict (H : SimpleGraph W) (U : Finset W) : ∃ S P C, Strict H U S P C := by
  obtain ⟨S, P, hP⟩ := exists_decomposition H U
  obtain ⟨X, hX, hmax⟩ := (S.powerset.filter fun X => (nbh H P X).card ≤ X.card).exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨by simp, by simp [nbh]⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hX hmax
  obtain ⟨hXS, hXt⟩ := hX
  have notS : ∀ D ∈ P, ∀ a ∈ D, a ∈ U ∧ a ∉ S := fun D hD a ha => Finset.mem_sdiff.1 ((hP.part D hD).1 ha)
  have eN : ∀ Y, (P.filter fun D => ∃ s ∈ Y, ∃ a ∈ D, H.Adj s a) = nbh H P Y := fun Y => rfl
  have hN : ∀ D ∈ nbh H P X, D ∈ P := fun D hD => (mem_nbh.1 hD).1
  have dc : Decomposition H (X ∪ (nbh H P X).biUnion id) X (nbh H P X) :=
    { sub := Finset.subset_union_left
      part := fun D hD => ⟨fun a ha => Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, hD, ha⟩),
        fun h => (notS D (hN D hD) a ha).2 (hXS h)⟩, (hP.part D (hN D hD)).2⟩
      disj := fun D hD D' hD' => hP.disj D (hN D hD) D' (hN D' hD')
      closed := fun D hD a ha b hb hab => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
        obtain ⟨D', hD', hb'⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 h1).resolve_left h2)
        exact hP.closed D (hN D hD) a ha b (Finset.mem_sdiff.2 (notS D' (hN D' hD') b hb')) hab
      cover := fun a ha h2 => by
        obtain ⟨D', hD', hb'⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 ha).resolve_left h2)
        exact ⟨D', hD', hb'⟩
      critical := fun D hD => hP.critical D (hN D hD)
      hall := fun Y hY => (hP.hall Y (hY.trans hXS)).trans (Finset.card_le_card fun D hD => by
        rw [eN] at hD
        obtain ⟨h1, s, hs, h2⟩ := mem_nbh.1 hD
        exact Finset.mem_filter.2 ⟨mem_nbh.2 ⟨h1, s, hY hs, h2⟩, s, hs, h2⟩) }
  refine ⟨S \ X, P \ nbh H P X, X ∪ (nbh H P X).biUnion id, ⟨⟨Finset.sdiff_subset.trans hP.sub, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    dc.matchable hXt, ?_⟩⟩
  · intro D hD
    have hD' := (Finset.mem_sdiff.1 hD).1
    exact ⟨fun a ha => Finset.mem_sdiff.2 ⟨(notS D hD' a ha).1, fun h => (notS D hD' a ha).2 (Finset.mem_sdiff.1 h).1⟩, (hP.part D hD').2⟩
  · exact fun D hD D' hD' => hP.disj D (Finset.mem_sdiff.1 hD).1 D' (Finset.mem_sdiff.1 hD').1
  · intro D hD a ha b hb hab
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hD
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hb
    refine hP.closed D h1 a ha b (Finset.mem_sdiff.2 ⟨h3, fun h => ?_⟩) hab
    by_cases h5 : b ∈ X
    · exact h2 (mem_nbh.2 ⟨h1, b, h5, a, ha, hab.symm⟩)
    · exact h4 (Finset.mem_sdiff.2 ⟨h, h5⟩)
  · intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact Finset.mem_sdiff.2 ⟨hP.sub (hXS h), fun h' => (Finset.mem_sdiff.1 h').2 h⟩
    · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 h
      have := notS D (hN D hD) a h
      exact Finset.mem_sdiff.2 ⟨this.1, fun h' => this.2 (Finset.mem_sdiff.1 h').1⟩
  · intro D hD a ha h
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hD
    rcases Finset.mem_union.1 h with h | h
    · exact (notS D h1 a ha).2 (hXS h)
    · obtain ⟨D', hD', h⟩ := Finset.mem_biUnion.1 h
      exact h2 (hP.disj D h1 D' (hN D' hD') a ha h ▸ hD')
  · intro a ha h
    by_cases h1 : a ∈ S
    · refine Or.inr (Finset.mem_union_left _ ?_)
      by_contra h2; exact h (Finset.mem_sdiff.2 ⟨h1, h2⟩)
    · obtain ⟨D, hD, hd⟩ := hP.cover a ha h1
      by_cases h2 : D ∈ nbh H P X
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, h2, hd⟩))
      · exact Or.inl ⟨D, Finset.mem_sdiff.2 ⟨hD, h2⟩, hd⟩
  · exact fun D hD a ha => hP.critical D (Finset.mem_sdiff.1 hD).1 a ha
  · intro Y hY hne
    have hYS : Y ⊆ S := hY.trans Finset.sdiff_subset
    have hd : Disjoint X Y := Finset.disjoint_left.2 fun a h1 h2 => (Finset.mem_sdiff.1 (hY h2)).2 h1
    have h1 : X.card + Y.card < (nbh H P (X ∪ Y)).card := by
      by_contra hcon
      rw [← Finset.card_union_of_disjoint hd] at hcon
      have := hmax (X ∪ Y) ⟨Finset.union_subset hXS hYS, not_lt.1 hcon⟩
      rw [Finset.card_union_of_disjoint hd] at this
      have := hne.card_pos
      omega
    have h2 : nbh H P (X ∪ Y) ⊆ nbh H P X ∪ nbh H (P \ nbh H P X) Y := fun D hD => by
      obtain ⟨h3, s, hs, h4⟩ := mem_nbh.1 hD
      by_cases h5 : D ∈ nbh H P X
      · exact Finset.mem_union_left _ h5
      · rcases Finset.mem_union.1 hs with h6 | h6
        · exact absurd (mem_nbh.2 ⟨h3, s, h6, h4⟩) h5
        · exact Finset.mem_union_right _ (mem_nbh.2 ⟨Finset.mem_sdiff.2 ⟨h3, h5⟩, s, h6, h4⟩)
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    omega

/-- **A decomposition for a smaller graph** `H'`: the parts in `P₁` stay, the rest `Q` outside `S` is decomposed again. -/
theorem Strict.refine {S C : Finset W} {P : Finset (Finset W)} (hs : Strict H U S P C) {H' : SimpleGraph W} (hle : H' ≤ H)
    {P₁ : Finset (Finset W)} (h1 : P₁ ⊆ P) (hc : ∀ D ∈ P₁, FactorCritical H' D)
    (hh : ∀ X ⊆ S, X.card ≤ (nbh H' P₁ X).card) :
    ∃ S' P', Decomposition H' U S' P' ∧ S ⊆ S' := by
  set Q := (U \ S) \ P₁.biUnion id with hQ
  have mQ : ∀ a, a ∈ Q ↔ (a ∈ U ∧ a ∉ S) ∧ ∀ D ∈ P₁, a ∉ D := fun a => by simp [hQ]
  obtain ⟨S₂, P₂, h2⟩ := exists_decomposition H' Q
  have notS : ∀ D ∈ P, ∀ a ∈ D, a ∈ U ∧ a ∉ S := fun D hD a ha => Finset.mem_sdiff.1 ((hs.parts.part D hD).1 ha)
  have in2 : ∀ D ∈ P₂, ∀ a ∈ D, a ∈ Q ∧ a ∉ S₂ := fun D hD a ha => Finset.mem_sdiff.1 ((h2.part D hD).1 ha)
  have cross : ∀ D ∈ P₁, ∀ D' ∈ P₂, ∀ a ∈ D, a ∉ D' := fun D hD D' hD' a ha ha' => ((mQ a).1 (in2 D' hD' a ha').1).2 D hD ha
  refine ⟨S ∪ S₂, P₁ ∪ P₂, { sub := ?_, part := ?_, disj := ?_, closed := ?_, cover := ?_, critical := ?_, hall := ?_ },
    Finset.subset_union_left⟩
  · exact Finset.union_subset hs.parts.sub fun a ha => ((mQ a).1 (h2.sub ha)).1.1
  · intro D hD
    rcases Finset.mem_union.1 hD with hD | hD
    · refine ⟨fun a ha => Finset.mem_sdiff.2 ⟨(notS D (h1 hD) a ha).1, fun h => ?_⟩, (hs.parts.part D (h1 hD)).2⟩
      rcases Finset.mem_union.1 h with h | h
      · exact (notS D (h1 hD) a ha).2 h
      · exact ((mQ a).1 (h2.sub h)).2 D hD ha
    · refine ⟨fun a ha => Finset.mem_sdiff.2 ⟨((mQ a).1 (in2 D hD a ha).1).1.1, fun h => ?_⟩, (h2.part D hD).2⟩
      rcases Finset.mem_union.1 h with h | h
      · exact ((mQ a).1 (in2 D hD a ha).1).1.2 h
      · exact (in2 D hD a ha).2 h
  · intro D hD D' hD' a ha ha'
    rcases Finset.mem_union.1 hD with hD | hD <;> rcases Finset.mem_union.1 hD' with hD' | hD'
    · exact hs.parts.disj D (h1 hD) D' (h1 hD') a ha ha'
    · exact absurd ha' (cross D hD D' hD' a ha)
    · exact absurd ha (cross D' hD' D hD a ha')
    · exact h2.disj D hD D' hD' a ha ha'
  · intro D hD a ha b hb hab
    obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hb
    rw [Finset.mem_union, not_or] at b2
    rcases Finset.mem_union.1 hD with hD | hD
    · exact hs.parts.closed D (h1 hD) a ha b (Finset.mem_sdiff.2 ⟨b1, b2.1⟩) (hle hab)
    · refine h2.closed D hD a ha b (Finset.mem_sdiff.2 ⟨(mQ b).2 ⟨⟨b1, b2.1⟩, fun D' hD' hb' => ?_⟩, b2.2⟩) hab
      have ha' := (mQ a).1 (in2 D hD a ha).1
      exact ha'.2 D' hD' (hs.parts.closed D' (h1 hD') b hb' a (Finset.mem_sdiff.2 ha'.1) (hle hab.symm))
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

end TwoExtraEnds
