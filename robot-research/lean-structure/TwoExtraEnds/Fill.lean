import TwoExtraEnds.Cover

/-!
# One contact outside the bases: what is enough for a colouring

`Exc`: the situation of the proof, as a statement about a graph `G`.  `Exc.cover`: it is enough to meet all bases outside `S`.
`Exc.choice_avoid`, `Exc.choice_safe`: it is enough to choose one boundary ray in each part without a right angle other than `hz`,
if `z` is not chosen, or if the matchings that complete the choice avoid `h`.
-/

set_option linter.unusedSectionVars false

open Classical
open SharedDegree
open NoFourfold (NoSquare)

namespace TwoExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h z : V}

/-- `G` without the edge `hz`. -/
def cut (G : SimpleGraph V) (h z : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a = h ∧ b = z) ∨ (a = z ∧ b = h))
  symm := ⟨fun _ _ e => ⟨e.1.symm, fun f => e.2 (by tauto)⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

/-- **The situation**: `T` is an uncolourable list of cliques of three vertices in a graph without a ring of four, on at most 30
vertices; `h` is the only vertex in two of them with a neighbour outside the two, and `z` is this only neighbour. -/
structure Exc (G : SimpleGraph V) (T : Finset (Finset V)) (h z : V) : Prop where
  square : NoSquare G
  three : ∀ t ∈ T, t.card = 3
  clique : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b
  two : ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C
  only : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ v, v ∈ A → v ∈ B → ∀ C ∈ T, ∀ w ∈ C, G.Adj v w → w ∈ A ∨ w ∈ B ∨ (v = h ∧ w = z)
  away : ∀ A ∈ T, h ∈ A → z ∉ A
  shared : IsShared T h
  private_z : ¬IsShared T z
  adj : G.Adj h z
  small : Small G T 30
  fixed : Fixed G T
  card : (T.biUnion id).card ≤ 30
  bad : ¬Colourable G T

theorem Ind.cut {c : Set V} (hc : Ind G c) : Ind (cut G h z) c := fun a ha b hb e => hc a ha b hb e.1

theorem ind_of_cut {c : Set V} (hc : Ind (TwoExtraEnds.cut G h z) c) (hn : h ∉ c ∨ z ∉ c) : Ind G c := fun a ha b hb e =>
  hc a ha b hb ⟨e, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto⟩

/-- `h` lies in two bases of `D`. -/
def Inside (h : V) (D : Finset (Finset V)) : Prop := ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ h ∈ A ∧ h ∈ B

theorem matchable_avoid {U : Finset (Finset V)} (hU : Matchable (baseGraph V) U) (hn : ¬Inside h U) : Matchable (Use (· ≠ h)) U := by
  obtain ⟨m, hm⟩ := hU
  refine ⟨m, fun A hA => ?_⟩
  obtain ⟨h1, ⟨h2, v, h3, h4⟩, h5⟩ := hm A hA
  exact ⟨h1, ⟨h2, v, fun e => hn ⟨A, hA, m A, h1, h2, e ▸ h3, e ▸ h4⟩, h3, h4⟩, h5⟩

namespace Exc
variable (E : Exc G T h z)
include E

theorem setting : Setting (cut G h z) T := by
  refine ⟨fun a b c d h1 h2 h3 h4 => E.square a b c d h1.1 h2.1 h3.1 h4.1, E.three, fun t ht a ha b hb n => ⟨E.clique t ht a ha b hb n, ?_⟩,
    E.two, fun A hA B hB n v h1 h2 C hC w hw e => ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact E.away t ht ha hb
    · exact E.away t ht hb ha
  · rcases E.only A hA B hB n v h1 h2 C hC w hw e.1 with h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3
    · exact absurd (Or.inl h3) e.2

/-- **Meeting all bases outside `S` is enough.** -/
theorem cover {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)} (hs : Strict (baseGraph V) T S P C)
    {c : Set V} (hc : Ind G c) (hm : ∀ A ∈ T, A ∉ S → ∃ v ∈ A, v ∈ c) : False := by
  by_cases hh : h ∈ c
  · have hz : z ∉ c := fun hz => hc h hh z hz E.adj
    obtain ⟨S', P', h1, h2⟩ := hs.refine (H' := Use fun _ => True) use_le subset_rfl (by rw [use_true]; exact hs.critical) (by
      rw [use_true]
      intro X hX
      rcases X.eq_empty_or_nonempty with rfl | hne
      · simp
      · exact (hs.strict X hX hne).le)
    obtain ⟨c', g1, g2, -, g3⟩ := finish E.setting h1 hc.cut (fun _ _ => trivial) fun A hA hAS => hm A hA fun h => hAS (h2 h)
    exact E.bad ⟨c', ind_of_cut g1 (Or.inr fun e => (g3 z e).elim hz E.private_z), g2⟩
  · set P₁ := P.filter fun D => FactorCritical (Use (· ≠ h)) D with hP1
    have bad : ∀ X ⊆ S, ∀ D ∈ nbh (baseGraph V) P X, D ∉ nbh (Use (· ≠ h)) P₁ X →
        D ∈ P ∧ ∃ A ∈ D, ∃ B, h ∈ A ∧ h ∈ B ∧ B ∈ T ∧ A ≠ B ∧ ∀ D' ∈ P, B ∈ D' → D' = D := fun X hX D hD hn => by
      obtain ⟨h1, s, hs1, a, ha, h2, v, h3, h4⟩ := mem_nbh.1 hD
      have hDT : ∀ A ∈ D, A ∈ T := fun A hA => (Finset.mem_sdiff.1 ((hs.parts.part D h1).1 hA)).1
      refine ⟨h1, ?_⟩
      by_cases h5 : D ∈ P₁
      · have hv : v = h := by
          by_contra hv
          exact hn (mem_nbh.2 ⟨h5, s, hs1, a, ha, h2, v, hv, h3, h4⟩)
        subst hv
        exact ⟨a, ha, s, h4, h3, hs.parts.sub (hX hs1), h2.symm, fun D' hD' h6 =>
          absurd (hX hs1) (Finset.mem_sdiff.1 ((hs.parts.part D' hD').1 h6)).2⟩
      · have : Inside h D := by
          by_contra hi
          exact h5 (Finset.mem_filter.2 ⟨h1, fun A hA => matchable_avoid (hs.critical D h1 A hA) fun ⟨B, hB, B', hB', h6⟩ =>
            hi ⟨B, Finset.mem_of_mem_erase hB, B', Finset.mem_of_mem_erase hB', h6⟩⟩)
        obtain ⟨A, hA, B, hB, n, h6, h7⟩ := this
        exact ⟨A, hA, B, h6, h7, hDT B hB, n, fun D' hD' h8 => hs.parts.disj D' hD' D h1 B h8 hB⟩
    obtain ⟨S', P', h1, h2⟩ := hs.refine (H' := Use (· ≠ h)) use_le (Finset.filter_subset _ _) (P₁ := P₁)
      (fun D hD => (Finset.mem_filter.1 hD).2) (by
      intro X hX
      rcases X.eq_empty_or_nonempty with rfl | hne
      · simp
      have h3 := hs.strict X hX hne
      have h4 : (nbh (baseGraph V) P X \ nbh (Use (· ≠ h)) P₁ X).card ≤ 1 := by
        refine Finset.card_le_one.2 fun D hD D' hD' => ?_
        obtain ⟨d1, d2⟩ := Finset.mem_sdiff.1 hD
        obtain ⟨d3, d4⟩ := Finset.mem_sdiff.1 hD'
        obtain ⟨e1, A, e2, B, e3, e4, e5, e6, e7⟩ := bad X hX D d1 d2
        obtain ⟨f1, A', f2, -, f3, -⟩ := bad X hX D' d3 d4
        have hDT : ∀ D ∈ P, ∀ A ∈ D, A ∈ T := fun D hD A hA => (Finset.mem_sdiff.1 ((hs.parts.part D hD).1 hA)).1
        rcases E.two A (hDT D e1 A e2) B e5 A' (hDT D' f1 A' f2) h e3 e4 f3 with g | g | g
        · exact absurd g e6
        · exact hs.parts.disj D e1 D' f1 A e2 (g ▸ f2)
        · exact (e7 D' f1 (g ▸ f2)).symm
      have h5 := Finset.card_le_card_sdiff_add_card (t := nbh (Use (· ≠ h)) P₁ X) (s := nbh (baseGraph V) P X)
      omega)
    obtain ⟨c', g1, g2, g3, -⟩ := finish E.setting h1 hc.cut (fun v hv (e : v = h) => hh (e ▸ hv)) fun A hA hAS => hm A hA fun h => hAS (h2 h)
    exact E.bad ⟨c', ind_of_cut g1 (Or.inl fun e => g3 h e rfl), g2⟩

variable {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)} (hs : Strict (baseGraph V) T S P C)
include hs

/-- Rays `c` for some bases and a matching for the others. -/
theorem fill {M : Finset (Finset V)} (hM : ∀ A ∈ M, A ∈ T ∧ A ∉ S) {c : Set V} (hc : Ind (cut G h z) c)
    (ho : (z ∉ c ∧ Matchable (baseGraph V) M) ∨ (h ∉ c ∧ Matchable (Use (· ≠ h)) M))
    (hr : ∀ A ∈ T, A ∉ S → A ∉ M → ∃ v ∈ A, v ∈ c ∧ ∀ B ∈ M, v ∉ B) : False := by
  set T₀ := T.filter fun A => A ∉ S
  have h0 : T₀ ⊆ T := Finset.filter_subset _ _
  have hsh : ∀ v, IsShared T₀ v → IsShared T v := fun v ⟨A, hA, B, hB, h⟩ => ⟨A, h0 hA, B, h0 hB, h⟩
  have hMT : M ⊆ T₀ := fun A hA => Finset.mem_filter.2 (hM A hA)
  have hr' : ∀ A ∈ T₀, A ∉ M → ∃ v ∈ A, v ∈ c ∧ ∀ B ∈ M, v ∉ B := fun A hA => hr A (Finset.mem_filter.1 hA).1 (Finset.mem_filter.1 hA).2
  rcases ho with ⟨hz, hm⟩ | ⟨hh, hm⟩
  · obtain ⟨c', g1, g2, -, g3⟩ := repair (E.setting.mono h0) hMT (R := fun _ => True) (by rw [use_true]; exact hm) hc (fun _ _ => trivial) hr'
    exact E.cover hs (ind_of_cut g1 (Or.inr fun e => (g3 z e).elim hz fun f => E.private_z (hsh z f))) fun A hA hAS =>
      g2 A (Finset.mem_filter.2 ⟨hA, hAS⟩)
  · obtain ⟨c', g1, g2, g3, -⟩ := repair (E.setting.mono h0) hMT hm hc (fun v hv (e : v = h) => hh (e ▸ hv)) hr'
    exact E.cover hs (ind_of_cut g1 (Or.inl fun e => g3 h e rfl)) fun A hA hAS => g2 A (Finset.mem_filter.2 ⟨hA, hAS⟩)

/-- The bases in the parts. -/
theorem parts_sub {D : Finset (Finset V)} (hD : D ∈ P) {A : Finset V} (hA : A ∈ D) : A ∈ T ∧ A ∉ S :=
  Finset.mem_sdiff.1 ((hs.parts.part D hD).1 hA)

omit E in
/-- The decomposition of the list of all bases in the parts. -/
theorem dec : Decomposition (baseGraph V) (P.biUnion id) ∅ P where
  sub := by simp
  part := fun D hD => ⟨fun A hA => by simpa using ⟨D, hD, hA⟩, (hs.parts.part D hD).2⟩
  disj := hs.parts.disj
  closed := fun D hD a ha b hb hab => by
    obtain ⟨D', hD', hb'⟩ := Finset.mem_biUnion.1 (Finset.mem_sdiff.1 hb).1
    exact hs.parts.closed D hD a ha b ((hs.parts.part D' hD').1 hb') hab
  cover := fun a ha _ => by
    obtain ⟨D', hD', hb'⟩ := Finset.mem_biUnion.1 ha
    exact ⟨D', hD', hb'⟩
  critical := hs.critical
  hall := fun X hX => by rw [Finset.subset_empty.1 hX]; simp

theorem subT : P.biUnion id ⊆ T := fun A hA => by
  obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
  exact (E.parts_sub hs hD hA).1

theorem setD : Setting (cut G h z) (P.biUnion id) := E.setting.mono (E.subT hs)

theorem disj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) {A B : Finset V} (hA : A ∈ D) (hB : B ∈ D') {v : V}
    (h1 : v ∈ A) (h2 : v ∈ B) : D = D' := by
  by_contra hne
  exact (E.setD hs).rays_disj (dec hs) hD hD' hne (mem_biU.2 ⟨A, hA, h1⟩) (mem_biU.2 ⟨B, hB, h2⟩)

theorem disjC {D : Finset (Finset V)} (hD : D ∈ P) {A B : Finset V} (hA : A ∈ D) (hB : B ∈ C) {v : V}
    (h1 : v ∈ A) (h2 : v ∈ B) : False :=
  hs.disjC D hD B (hs.parts.closed D hD A hA B (hs.subC hB) ⟨fun e => hs.disjC D hD A hA (e ▸ hB), v, h1, h2⟩) hB

/-- **The rays**: parts and `C` together. -/
theorem sum_rays : ∑ D ∈ P, (D.biUnion id).card + (C.biUnion id).card ≤ 30 := by
  refine le_trans (Nat.add_le_add_right ((E.setD hs).sum_rays (dec hs)) _) (le_trans ?_ E.card)
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨A, hA, hv⟩ := mem_biU.1 hv
    · exact mem_biU.2 ⟨A, E.subT hs hA, hv⟩
    · exact mem_biU.2 ⟨A, (Finset.mem_sdiff.1 (hs.subC hA)).1, hv⟩
  · refine Finset.disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨A, hA, h1⟩ := mem_biU.1 hv
    obtain ⟨B, hB, h2⟩ := mem_biU.1 hv'
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    exact E.disjC hs hD hA hB h1 h2

/-- `h` is inside at most one of the parts and `C`. -/
theorem crit_avoid {D : Finset (Finset V)} (hD : D ∈ P) (hn : ¬Inside h D) : FactorCritical (Use (· ≠ h)) D := fun A hA =>
  matchable_avoid (hs.critical D hD A hA) fun ⟨B, hB, B', hB', h6⟩ =>
    hn ⟨B, Finset.mem_of_mem_erase hB, B', Finset.mem_of_mem_erase hB', h6⟩

theorem inside_unique {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (h1 : Inside h D) (h2 : Inside h D') : D = D' := by
  obtain ⟨A, hA, -, -, -, hhA, -⟩ := h1
  obtain ⟨B, hB, -, -, -, hhB, -⟩ := h2
  exact E.disj hs hD hD' hA hB hhA hhB

theorem inside_C {D : Finset (Finset V)} (hD : D ∈ P) (h1 : Inside h D) : ¬Inside h C := fun ⟨B, hB, _, _, _, hhB, _⟩ => by
  obtain ⟨A, hA, -, -, -, hhA, -⟩ := h1
  exact E.disjC hs hD hA hB hhA hhB

/-- A choice `b` of boundary rays at the bases `a`, and one matching for the rest. -/
theorem choice {b : Finset (Finset V) → V} {a : Finset (Finset V) → Finset V} (hb : ∀ D ∈ P, IsBoundary D (b D) ∧ a D ∈ D ∧ b D ∈ a D)
    (hi : ∀ D ∈ P, ∀ D' ∈ P, D ≠ D' → ¬(cut G h z).Adj (b D) (b D'))
    (ho : (∀ D ∈ P, b D ≠ z) ∨ (∀ D ∈ P, b D ≠ h ∧ Matchable (Use (· ≠ h)) (D.erase (a D))) ∧ Matchable (Use (· ≠ h)) C) : False := by
  have hdisj : ∀ D ∈ P, ∀ D' ∈ P, ∀ A, A ∈ D.erase (a D) → A ∈ D'.erase (a D') → D = D' := fun D hD D' hD' A h1 h2 =>
    hs.parts.disj D hD D' hD' A (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
  have hdC : Disjoint (P.biUnion fun D => D.erase (a D)) C := Finset.disjoint_left.2 fun A h1 h2 => by
    obtain ⟨D, hD, h1⟩ := Finset.mem_biUnion.1 h1
    exact hs.disjC D hD A (Finset.mem_of_mem_erase h1) h2
  refine E.fill hs (M := (P.biUnion fun D => D.erase (a D)) ∪ C) (c := {v | ∃ D ∈ P, v = b D}) ?_ ?_ ?_ ?_
  · intro A hA
    rcases Finset.mem_union.1 hA with hA | hA
    · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
      exact E.parts_sub hs hD (Finset.mem_of_mem_erase hA)
    · exact Finset.mem_sdiff.1 (hs.subC hA)
  · rintro _ ⟨D, hD, rfl⟩ _ ⟨D', hD', rfl⟩ e
    by_cases h1 : D = D'
    · subst h1; exact e.ne rfl
    · exact hi D hD D' hD' h1 e
  · rcases ho with ho | ⟨ho, hC⟩
    · exact Or.inl ⟨fun ⟨D, hD, e⟩ => ho D hD e.symm, munion
        (matchable_biUnion hdisj fun D hD => hs.critical D hD _ (hb D hD).2.1) hs.matched hdC⟩
    · exact Or.inr ⟨fun ⟨D, hD, e⟩ => (ho D hD).1 e.symm, munion
        (matchable_biUnion hdisj fun D hD => (ho D hD).2) hC hdC⟩
  · intro A hA hAS hAM
    rw [Finset.mem_union, not_or] at hAM
    obtain ⟨D, hD, hAD⟩ := (hs.cover A hA hAS).resolve_right hAM.2
    have e : A = a D := by
      by_contra n
      exact hAM.1 (Finset.mem_biUnion.2 ⟨D, hD, Finset.mem_erase.2 ⟨n, hAD⟩⟩)
    refine ⟨b D, e ▸ (hb D hD).2.2, ⟨D, hD, rfl⟩, fun B hB hbB => ?_⟩
    rcases Finset.mem_union.1 hB with hB | hB
    · obtain ⟨D', hD', hB⟩ := Finset.mem_biUnion.1 hB
      obtain ⟨n, hB⟩ := Finset.mem_erase.1 hB
      have := E.disj hs hD hD' hAD hB (e ▸ (hb D hD).2.2) hbB
      subst this
      exact n ((hb D hD).1.2 B hB _ (hb D hD).2.1 hbB (hb D hD).2.2)
    · exact E.disjC hs hD hAD hB (e ▸ (hb D hD).2.2) hbB

/-- **A choice without `z`.** -/
theorem choice_avoid {b : Finset (Finset V) → V} (hb : ∀ D ∈ P, IsBoundary D (b D))
    (hi : ∀ D ∈ P, ∀ D' ∈ P, D ≠ D' → ¬(cut G h z).Adj (b D) (b D')) (hz : ∀ D ∈ P, b D ≠ z) : False := by
  have hex : ∀ D ∈ P, ∃ A ∈ D, b D ∈ A := fun D hD => (hb D hD).1
  choose! a ha hba using hex
  exact E.choice hs (fun D hD => ⟨hb D hD, ha D hD, hba D hD⟩) hi (Or.inl hz)

/-- `v` is a *safe* boundary ray of `F`: at its base `F` can be completed without `h`. -/
def Safe (h : V) (F : Finset (Finset V)) (v : V) : Prop :=
  IsBoundary F v ∧ ∃ A ∈ F, v ∈ A ∧ Matchable (Use (· ≠ h)) (F.erase A)

/-- **A choice with a safe ray** in the part that contains `h`. -/
theorem choice_safe {F : Finset (Finset V)} (hF : F ∈ P) (hh : Inside h F) {b : Finset (Finset V) → V}
    (hb : ∀ D ∈ P, IsBoundary D (b D)) (hi : ∀ D ∈ P, ∀ D' ∈ P, D ≠ D' → ¬(cut G h z).Adj (b D) (b D')) (hS : Safe h F (b F)) : False := by
  obtain ⟨-, A₀, hA0, hbA, hM⟩ := hS
  have hex : ∀ D ∈ P, ∃ A ∈ D, b D ∈ A := fun D hD => (hb D hD).1
  choose! a ha hba using hex
  have e : a F = A₀ := (hb F hF).2 _ (ha F hF) _ hA0 (hba F hF) hbA
  refine E.choice hs (fun D hD => ⟨hb D hD, ha D hD, hba D hD⟩) hi (Or.inr ⟨fun D hD => ⟨fun eh => ?_, ?_⟩,
    matchable_avoid hs.matched (E.inside_C hs hF hh)⟩)
  · obtain ⟨A, hA, B, hB, n, h1, h2⟩ := hh
    have hDF := E.disj hs hD hF (ha D hD) hA (hba D hD) (eh ▸ h1)
    subst hDF
    exact n ((hb D hD).2 A hA B hB (eh ▸ h1) (eh ▸ h2))
  · by_cases hDF : D = F
    · subst hDF; rw [e]; exact hM
    · exact E.crit_avoid hs hD (fun h1 => hDF (E.inside_unique hs hD hF h1 hh)) _ (ha D hD)

/-- **A colouring of all parts but one.**  `p` is a boundary ray of `F`, at the base `A₀`. -/
theorem all_but {F : Finset (Finset V)} (hF : F ∈ P) {A₀ : Finset V} (hA : A₀ ∈ F) {p : V} (hp : p ∈ A₀) (hb : IsBoundary F p)
    (hM : Matchable (Use (· ≠ h)) (F.erase A₀)) {c : Set V} (hc : Ind G c) (hpc : p ∈ c)
    (hm : ∀ D ∈ P, D ≠ F → ∀ A ∈ D, ∃ v ∈ A, v ∈ c) (hC : Matchable (Use (· ≠ h)) C ∨ ∀ A ∈ C, ∃ v ∈ A, v ∈ c) : False := by
  have ho : ∀ M, Matchable (Use (· ≠ h)) M → (z ∉ c ∧ Matchable (baseGraph V) M) ∨ (h ∉ c ∧ Matchable (Use (· ≠ h)) M) := fun M hM => by
    by_cases hh : h ∈ c
    · exact Or.inl ⟨fun hz => hc h hh z hz E.adj, Matchable.mono use_le hM⟩
    · exact Or.inr ⟨hh, hM⟩
  have key : ∀ A ∈ T, A ∉ S → A ∉ F.erase A₀ → A ∉ C → ∃ v ∈ A, v ∈ c ∧ (∀ B ∈ F.erase A₀, v ∉ B) ∧ ∀ B ∈ C, v ∉ B := fun A hAT hAS hAM hAC => by
    obtain ⟨D, hD, hAD⟩ := (hs.cover A hAT hAS).resolve_right hAC
    by_cases hDF : D = F
    · subst hDF
      have e : A = A₀ := by by_contra n; exact hAM (Finset.mem_erase.2 ⟨n, hAD⟩)
      subst e
      refine ⟨p, hp, hpc, fun B hB hpB => ?_, fun B hB hpB => E.disjC hs hD hAD hB hp hpB⟩
      obtain ⟨n, hB⟩ := Finset.mem_erase.1 hB
      exact n (hb.2 B hB _ hA hpB hp)
    · obtain ⟨v, hv, hvc⟩ := hm D hD hDF A hAD
      exact ⟨v, hv, hvc, fun B hB hvB => hDF (E.disj hs hD hF hAD (Finset.mem_of_mem_erase hB) hv hvB),
        fun B hB hvB => E.disjC hs hD hAD hB hv hvB⟩
  rcases hC with hC | hC
  · have hd : Disjoint (F.erase A₀) C := Finset.disjoint_left.2 fun A h1 h2 => hs.disjC F hF A (Finset.mem_of_mem_erase h1) h2
    refine E.fill hs (M := F.erase A₀ ∪ C) (fun A hA => ?_) hc.cut (ho _ (munion hM hC hd)) fun A hAT hAS hAM => ?_
    · rcases Finset.mem_union.1 hA with hA | hA
      · exact E.parts_sub hs hF (Finset.mem_of_mem_erase hA)
      · exact Finset.mem_sdiff.1 (hs.subC hA)
    · rw [Finset.mem_union, not_or] at hAM
      obtain ⟨v, h1, h2, h3, h4⟩ := key A hAT hAS hAM.1 hAM.2
      exact ⟨v, h1, h2, fun B hB => (Finset.mem_union.1 hB).elim (h3 B) (h4 B)⟩
  · refine E.fill hs (M := F.erase A₀) (fun A hA => E.parts_sub hs hF (Finset.mem_of_mem_erase hA)) hc.cut (ho _ hM) fun A hAT hAS hAM => ?_
    by_cases hAC : A ∈ C
    · obtain ⟨v, hv, hvc⟩ := hC A hAC
      exact ⟨v, hv, hvc, fun B hB hvB => E.disjC hs hF (Finset.mem_of_mem_erase hB) hAC hvB hv⟩
    · obtain ⟨v, h1, h2, h3, -⟩ := key A hAT hAS hAM hAC
      exact ⟨v, h1, h2, h3⟩

/-- A colouring of at most seven bases outside `F` in which a ray of `F` is 1. -/
theorem seven {F : Finset (Finset V)} (hF : F ∈ P) {A₀ : Finset V} (hA : A₀ ∈ F) {p : V} (hp : p ∈ A₀) {X : Finset (Finset V)}
    (hX : ∀ A ∈ X, (∃ D ∈ P, D ≠ F ∧ A ∈ D) ∨ A ∈ C) (h7 : X.card ≤ 7) : ∃ c, Ind G c ∧ p ∈ c ∧ ∀ A ∈ X, ∃ v ∈ A, v ∈ c := by
  refine E.fixed X (fun A hA => ?_) p (fun A hA' hpA => ?_) h7
  · rcases hX A hA with ⟨D, hD, -, hA⟩ | hA
    · exact (E.parts_sub hs hD hA).1
    · exact (Finset.mem_sdiff.1 (hs.subC hA)).1
  · rcases hX A hA' with ⟨D, hD, n, hA'⟩ | hA'
    · exact n (E.disj hs hD hF hA' hA hpA hp)
    · exact E.disjC hs hF hA hA' hp hpA

/-- At most seven bases in the other parts (and `C`, if it needs `h`). -/
theorem all_but_seven {F : Finset (Finset V)} (hF : F ∈ P) {p : V} (hS : Safe h F p)
    (h7 : ∑ D ∈ P.erase F, D.card ≤ 7 ∧ Matchable (Use (· ≠ h)) C ∨ ∑ D ∈ P.erase F, D.card + C.card ≤ 7) : False := by
  obtain ⟨hb, A₀, hA, hp, hM⟩ := hS
  have mem : ∀ A ∈ (P.erase F).biUnion id, ∃ D ∈ P, D ≠ F ∧ A ∈ D := fun A hA => by
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    exact ⟨D, Finset.mem_of_mem_erase hD, (Finset.mem_erase.1 hD).1, hA⟩
  have mem' : ∀ D ∈ P, D ≠ F → ∀ A ∈ D, A ∈ (P.erase F).biUnion id := fun D hD n A hA =>
    Finset.mem_biUnion.2 ⟨D, Finset.mem_erase.2 ⟨n, hD⟩, hA⟩
  rcases h7 with ⟨h7, hC⟩ | h7
  · obtain ⟨c, hc, hpc, hm⟩ := E.seven hs hF hA hp (fun A hA => Or.inl (mem A hA)) (Finset.card_biUnion_le.trans h7)
    exact E.all_but hs hF hA hp hb hM hc hpc (fun D hD n A hA => hm A (mem' D hD n A hA)) (Or.inl hC)
  · obtain ⟨c, hc, hpc, hm⟩ := E.seven hs hF hA hp (X := (P.erase F).biUnion id ∪ C)
      (fun A hA => (Finset.mem_union.1 hA).imp (mem A) id)
      ((Finset.card_union_le _ _).trans ((Nat.add_le_add_right Finset.card_biUnion_le _).trans h7))
    exact E.all_but hs hF hA hp hb hM hc hpc (fun D hD n A hA => hm A (Finset.mem_union_left _ (mem' D hD n A hA)))
      (Or.inr fun A hA => hm A (Finset.mem_union_right _ hA))

/-- **Choosing another ray than `z`** in the part of `z`, at most seven bases in the other parts. -/
theorem other_ray {F : Finset (Finset V)} (hF : F ∈ P) (hz : IsBoundary F z) {p : V} (hp : IsBoundary F p) (hpz : p ≠ z)
    (h7 : ∑ D ∈ P.erase F, D.card ≤ 7) : False := by
  obtain ⟨A₀, hA, hpA⟩ := hp.1
  obtain ⟨c, hc, hpc, hm⟩ := E.seven hs hF hA hpA (X := (P.erase F).biUnion id) (fun A hA => by
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    exact Or.inl ⟨D, Finset.mem_of_mem_erase hD, (Finset.mem_erase.1 hD).1, hA⟩) (Finset.card_biUnion_le.trans h7)
  have hex : ∀ D ∈ P, ∃ v, IsBoundary D v ∧ v ∈ c ∧ v ≠ z := fun D hD => by
    by_cases e : D = F
    · subst e; exact ⟨p, hp, hpc, hpz⟩
    · obtain ⟨v, h1, h2⟩ := boundary_of_colouring E.setting.plain (fun A hA => (E.parts_sub hs hD hA).1) (hs.parts.part D hD).2 hc.cut
        fun A hA => hm A (Finset.mem_biUnion.2 ⟨D, Finset.mem_erase.2 ⟨e, hD⟩, hA⟩)
      refine ⟨v, h1, h2, fun ez => ?_⟩
      obtain ⟨A, hA, h3⟩ := h1.1
      obtain ⟨B, hB, h4⟩ := hz.1
      exact e (E.disj hs hD hF hA hB h3 (ez ▸ h4))
  have : Nonempty V := ⟨z⟩
  choose! b h1 h2 h3 using hex
  exact E.choice_avoid hs h1 (fun D hD D' hD' _ => hc.cut _ (h2 D hD) _ (h2 D' hD')) h3

/-- The choice of 041 exists, with the possible exception of the contact `hz`. -/
theorem exists_choice : HasChoice (cut G h z) P := by
  have : Nonempty V := ⟨z⟩
  have hc : ((P.biUnion id).biUnion id).card ≤ 30 := (Finset.card_le_card fun v hv => by
    obtain ⟨A, hA, hv⟩ := mem_biU.1 hv; exact mem_biU.2 ⟨A, E.subT hs hA, hv⟩).trans E.card
  exact (E.setD hs).fit (dec hs) (by norm_num) hc (fun F hF hd h3 => by
      obtain ⟨c, h1, h2⟩ := E.small F (hF.trans (E.subT hs)) hd h3; exact ⟨c, Ind.cut h1, h2⟩)
    fun F hF v hv h7 => by
      obtain ⟨c, h1, h2⟩ := E.fixed F (hF.trans (E.subT hs)) v hv h7; exact ⟨c, Ind.cut h1, h2⟩

/-- `z` is a boundary ray of some part. -/
theorem z_boundary : ∃ D ∈ P, IsBoundary D z := by
  by_contra! hno
  obtain ⟨b, h1, h2⟩ := E.exists_choice hs
  exact E.choice_avoid hs h1 h2 fun D hD e => hno D hD (e ▸ h1 D hD)

/-- **`h` is inside a part, or inside `C` and every perfect matching of `C` uses it.** -/
theorem inside_or : (∃ F ∈ P, Inside h F) ∨ ¬Matchable (Use (· ≠ h)) C := by
  by_contra! hno
  obtain ⟨hno, hC⟩ := hno
  have hS : Setting G (P.biUnion id) := by
    refine ⟨E.square, fun t ht => E.three t (E.subT hs ht), ⟨fun t ht => E.clique t (E.subT hs ht),
      fun A hA B hB C hC => E.two A (E.subT hs hA) B (E.subT hs hB) C (E.subT hs hC), fun A hA B hB n v h1 h2 C hC w hw e => ?_⟩⟩
    rcases E.only A (E.subT hs hA) B (E.subT hs hB) n v h1 h2 C (E.subT hs hC) w hw e with h3 | h3 | ⟨rfl, -⟩
    · exact Or.inl h3
    · exact Or.inr h3
    · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
      obtain ⟨D', hD', hB⟩ := Finset.mem_biUnion.1 hB
      have := E.disj hs hD hD' hA hB h1 h2
      subst this
      exact absurd ⟨A, hA, B, hB, n, h1, h2⟩ (hno D hD)
  have : Nonempty V := ⟨z⟩
  have hc : ((P.biUnion id).biUnion id).card ≤ 30 := (Finset.card_le_card fun v hv => by
    obtain ⟨A, hA, hv⟩ := mem_biU.1 hv; exact mem_biU.2 ⟨A, E.subT hs hA, hv⟩).trans E.card
  obtain ⟨b, h1, h2⟩ := hS.fit (dec hs) (by norm_num) hc (fun F hF => E.small F (hF.trans (E.subT hs)))
    fun F hF => E.fixed F (hF.trans (E.subT hs))
  have hex : ∀ D ∈ P, ∃ A ∈ D, b D ∈ A := fun D hD => (h1 D hD).1
  choose! a ha hba using hex
  by_cases hz : ∀ D ∈ P, b D ≠ z
  · exact E.choice_avoid hs h1 (fun D hD D' hD' n e => h2 D hD D' hD' n e.1) hz
  · push Not at hz
    obtain ⟨D₀, hD0, e0⟩ := hz
    refine E.choice hs (fun D hD => ⟨h1 D hD, ha D hD, hba D hD⟩) (fun D hD D' hD' n e => h2 D hD D' hD' n e.1)
      (Or.inr ⟨fun D hD => ⟨fun e => ?_, E.crit_avoid hs hD (hno D hD) _ (ha D hD)⟩, hC⟩)
    by_cases n : D = D₀
    · subst n; exact E.adj.ne (e.symm.trans e0)
    · exact h2 D hD D₀ hD0 n (by rw [e, e0]; exact E.adj)

end Exc

end TwoExtraEnds
