import SharedPair.Base

/-!
# One extra pair between two shared rays: ways to a colouring

`Joined G T h g`: the only right angle outside the bases that involves a shared ray joins `h` and `g`.  `off G h g`: `G` without this edge.
A set without an edge misses `h` or `g`.  If it misses `h`, only the shared ray `h` must be avoided by the matchings (`Joined.close`,
`Joined.cover`).  So everything is as for ONE exceptional ray (math-model 041b), and the set `S` of the decomposition is empty at once
(`Least.S_empty`): shorter than section 1 of the text.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open NoFourfold (NoSquare)

namespace SharedPair
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g : V}

/-- `G` without the edge `hg`. -/
def off (G : SimpleGraph V) (h g : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a = h ∧ b = g) ∨ (a = g ∧ b = h))
  symm := ⟨fun _ _ e => ⟨e.1.symm, fun f => e.2 (by tauto)⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

/-- **The situation**, for a graph. -/
structure Joined (G : SimpleGraph V) (T : Finset (Finset V)) (h g : V) : Prop where
  square : NoSquare G
  three : ∀ t ∈ T, t.card = 3
  clique : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b
  two : ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C
  only : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ v, v ∈ A → v ∈ B → ∀ C ∈ T, ∀ w ∈ C, G.Adj v w →
    w ∈ A ∨ w ∈ B ∨ (v = h ∧ w = g) ∨ (v = g ∧ w = h)
  away : ∀ A ∈ T, h ∈ A → g ∉ A
  adj : G.Adj h g
  ten : ∀ F ⊆ T, F.card ≤ 10 → Colourable G F
  fixed : Fixed G T
  avoid : ∀ a b : V, ∀ F ⊆ T, F.card ≤ 7 → ∃ c : Set V, Ind G c ∧ a ∉ c ∧ b ∉ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c
  card : (T.biUnion id).card ≤ 30

/-- Minimal without a colouring. -/
structure Least (G : SimpleGraph V) (T : Finset (Finset V)) (h g : V) : Prop extends Joined G T h g where
  bad : ¬Colourable G T
  least : ∀ T₀ ⊂ T, Colourable G T₀

theorem Joined.swap (E : Joined G T h g) : Joined G T g h :=
  ⟨E.square, E.three, E.clique, E.two, fun A hA B hB n v h1 h2 C hC w hw e => by have := E.only A hA B hB n v h1 h2 C hC w hw e; tauto,
    fun A hA h1 h2 => E.away A hA h2 h1, E.adj.symm, E.ten, E.fixed, E.avoid, E.card⟩

theorem Least.swap (E : Least G T h g) : Least G T g h := ⟨E.toJoined.swap, E.bad, E.least⟩

theorem Joined.mono (E : Joined G T h g) {T₀ : Finset (Finset V)} (hs : T₀ ⊆ T) : Joined G T₀ h g where
  square := E.square
  three := fun t ht => E.three t (hs ht)
  clique := fun t ht => E.clique t (hs ht)
  two := fun A hA B hB C hC => E.two A (hs hA) B (hs hB) C (hs hC)
  only := fun A hA B hB n v h1 h2 C hC => E.only A (hs hA) B (hs hB) n v h1 h2 C (hs hC)
  away := fun A hA => E.away A (hs hA)
  adj := E.adj
  ten := fun F hF => E.ten F (hF.trans hs)
  fixed := fun F hF => E.fixed F (hF.trans hs)
  avoid := fun a b F hF => E.avoid a b F (hF.trans hs)
  card := (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hs)).trans E.card

theorem Joined.setting (E : Joined G T h g) : Setting (off G h g) T := by
  refine ⟨fun a b c d h1 h2 h3 h4 => E.square a b c d h1.1 h2.1 h3.1 h4.1, E.three, fun t ht a ha b hb n => ⟨E.clique t ht a ha b hb n, ?_⟩,
    E.two, fun A hA B hB n v h1 h2 C hC w hw e => ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact E.away t ht ha hb
    · exact E.away t ht hb ha
  · rcases E.only A hA B hB n v h1 h2 C hC w hw e.1 with h3 | h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3
    · exact absurd (Or.inl h3) e.2
    · exact absurd (Or.inr h3) e.2

theorem ind_off {c : Set V} (hc : Ind G c) : Ind (off G h g) c := fun a ha b hb e => hc a ha b hb e.1

theorem ind_of_off {c : Set V} (hc : Ind (off G h g) c) (h1 : h ∉ c) : Ind G c := fun a ha b hb e =>
  hc a ha b hb ⟨e, by rintro (⟨rfl, -⟩ | ⟨-, rfl⟩); exacts [h1 ha, h1 hb]⟩

/-- A set without an edge misses `h` or `g`. -/
theorem Joined.miss (E : Joined G T h g) {c : Set V} (hc : Ind G c) : h ∉ c ∨ g ∉ c := by
  by_contra! hcon; exact hc h hcon.1 g hcon.2 E.adj

theorem ind_del {c : Set V} (hc : Ind G c) (u : V) : Ind G (c \ {u}) := fun a ha b hb => hc a ha.1 b hb.1

/-- **A colouring outside `S` is enough** (`h` forbidden). -/
theorem Joined.cover (E : Joined G T h g) {S : Finset (Finset V)} {P₁ : Finset (Finset (Finset V))} (hs : Parts (baseGraph V) T S P₁)
    {c : Set V} (hc : Ind G c) (hh : h ∉ c) (hm : ∀ A ∈ T, A ∉ S → ∃ v ∈ A, v ∈ c)
    (hcr : ∀ D ∈ P₁, FactorCritical (Use (· ≠ h)) D) (hall : ∀ X ⊆ S, X.card ≤ (nbh (Use (· ≠ h)) P₁ X).card) : Colourable G T := by
  obtain ⟨S', P', h1, h2⟩ := refine_parts hs (H' := Use (· ≠ h)) use_le hcr hall
  obtain ⟨c', g1, g2, g3, -⟩ := finish E.setting h1 (ind_off hc) (fun v hv e => hh (e ▸ hv)) fun A hA hAS => hm A hA fun h => hAS (h2 h)
  exact ⟨c', ind_of_off g1 fun h => g3 _ h rfl, g2⟩

namespace Joined
variable (E : Joined G T h g) {P : Finset (Finset (Finset V))} {C : Finset (Finset V)} (hs : Strict (baseGraph V) T ∅ P C)
include E hs

/-- **Finishing the parts one by one** (`h` forbidden). -/
theorem close {c : Set V} (hc : Ind G c) (hh : h ∉ c) (h1 : ∀ D ∈ P, Done (· ≠ h) c D) (h2 : Done (· ≠ h) c C) : Colourable G T := by
  have : Nonempty (Finset (Finset V)) := ⟨∅⟩
  choose! M hMD hM hr using h1
  obtain ⟨N, hNC, hN, hr'⟩ := h2
  have mend : ∀ {M : Finset (Finset V)}, M ⊆ T → Matchable (Use (· ≠ h)) M → (∀ A ∈ T, A ∉ M → ∃ v ∈ A, v ∈ c ∧ ∀ B ∈ M, v ∉ B) → Colourable G T :=
    fun hMT hM hr => by
      obtain ⟨c', g1, g2, g3, -⟩ := repair E.setting hMT hM (ind_off hc) (fun v hv e => hh (e ▸ hv)) hr
      exact ⟨c', ind_of_off g1 fun h => g3 _ h rfl, g2⟩
  refine mend (M := P.biUnion M ∪ N) (fun A hA => ?_) (munion (matchable_biUnion (fun D hD D' hD' A a b =>
    hs.parts.disj D hD D' hD' A (hMD D hD a) (hMD D' hD' b)) hM) hN ?_) fun A hA hAM => ?_
  · rcases Finset.mem_union.1 hA with hA | hA
    · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
      exact Two.subD hs hD (hMD D hD hA)
    · exact Two.subC hs (hNC hA)
  · refine Finset.disjoint_left.2 fun A a b => ?_
    obtain ⟨D, hD, a⟩ := Finset.mem_biUnion.1 a
    exact hs.disjC D hD A (hMD D hD a) (hNC b)
  · rw [Finset.mem_union, not_or] at hAM
    rcases Two.cases_mem hs hA with ⟨D, hD, hAD⟩ | hAC
    · obtain ⟨v, v1, v2, v3⟩ := hr D hD A hAD fun h => hAM.1 (Finset.mem_biUnion.2 ⟨D, hD, h⟩)
      refine ⟨v, v1, v2, fun B hB hvB => ?_⟩
      rcases Finset.mem_union.1 hB with hB | hB
      · obtain ⟨D', hD', hB⟩ := Finset.mem_biUnion.1 hB
        have := E.setting.disj hs hD hD' hAD (hMD D' hD' hB) v1 hvB
        subst this
        exact v3 B hB hvB
      · exact Two.disjC hs hD hAD (hNC hB) v1 hvB
    · obtain ⟨v, v1, v2, v3⟩ := hr' A hAC hAM.2
      refine ⟨v, v1, v2, fun B hB hvB => ?_⟩
      rcases Finset.mem_union.1 hB with hB | hB
      · obtain ⟨D', hD', hB⟩ := Finset.mem_biUnion.1 hB
        exact Two.disjC hs hD' (hMD D' hD' hB) hAC hvB v1
      · exact v3 B hB hvB

omit E in
/-- A boundary ray for a part that does not contain `h` inside. -/
theorem done_bd {D : Finset (Finset V)} (hD : D ∈ P) {c : Set V} {v : V} (hv : IsBoundary D v) (hvc : v ∈ c) (hn : ¬Inside h D) :
    Done (· ≠ h) c D := by
  obtain ⟨A, hA, hvA⟩ := hv.1
  refine Done.bd hv hvc hA hvA (matchable_use (hs.critical D hD A hA) fun u hu ⟨B, hB, B', hB', r⟩ => ?_)
  obtain rfl := not_not.1 hu
  exact hn ⟨B, Finset.mem_of_mem_erase hB, B', Finset.mem_of_mem_erase hB', r⟩

omit E hs in
theorem done_match {C₂ : Finset (Finset V)} (hM : Matchable (baseGraph V) C₂) {c : Set V} (hn : ¬Inside h C₂) : Done (· ≠ h) c C₂ :=
  Done.match (matchable_use hM fun u hu hi => hn (not_not.1 hu ▸ hi))

omit hs in
/-- A ray inside `D` lies in no other base. -/
theorem inside_only {D : Finset (Finset V)} (hD : D ⊆ T) {u : V} (hu : Inside u D) {B : Finset V} (hB : B ∈ T) (hBD : B ∉ D) : u ∉ B := fun h => by
  obtain ⟨A₁, h1, A₂, h2, n, k1, k2⟩ := hu
  rcases E.two A₁ (hD h1) A₂ (hD h2) B hB u k1 k2 h with e | e | e
  · exact n e
  · exact hBD (e ▸ h1)
  · exact hBD (e ▸ h2)

/-- A colouring of the bases of a part contains a boundary ray. -/
theorem bd_of {D : Finset (Finset V)} (hD : D ∈ P) {c : Set V} (hc : Ind G c) (hm : ∀ A ∈ D, ∃ v ∈ A, v ∈ c) : ∃ v, IsBoundary D v ∧ v ∈ c :=
  E.setting.bd_of hs hD (ind_off hc) hm

end Joined

namespace Least
variable (E : Least G T h g)
include E

/-- **`h` is shared**: otherwise this is math-model 041g for `g`. -/
theorem shared : IsShared T h := by
  by_contra hn
  refine E.bad (one_ray (h := g) (p := h) (q := h) ⟨E.square, E.three, E.clique, E.two, fun A hA B hB n v v1 v2 C hC w hw e => ?_,
    fun A hA h1 h2 => E.away A hA h2 h1, fun A hA h1 h2 => E.away A hA h2 h1, hn, hn, E.adj.symm, E.adj.symm, E.ten, E.fixed, E.avoid, E.card⟩)
  rcases E.only A hA B hB n v v1 v2 C hC w hw e with h3 | h3 | ⟨rfl, -⟩ | h3
  · exact Or.inl h3
  · exact Or.inr (Or.inl h3)
  · exact absurd ⟨A, hA, B, hB, n, v1, v2⟩ hn
  · exact Or.inr (Or.inr (Or.inl h3))

/-- **An ordinary leaf is impossible** (section 3 of the text): `D` meets only the base `Z`, in the ray `u`. -/
theorem no_leaf {D Z : Finset V} (hD : D ∈ T) (hZ : Z ∈ T) (n : D ≠ Z) {u : V} (u1 : u ∈ D) (u2 : u ∈ Z) (uh : u ≠ h) (ug : u ≠ g)
    (hall : ∀ B ∈ T, (baseGraph V).Adj D B → B = Z) : False := by
  obtain ⟨c, hc, hm⟩ := E.least (T.erase Z) (Finset.erase_ssubset hZ)
  have hs : Parts (baseGraph V) T {Z} {{D}} := by
    refine ⟨by simpa using hZ, fun X hX => ?_, fun X hX Y hY A _ _ => ?_, fun X hX A hA B hB e => ?_⟩
    · rw [Finset.mem_singleton.1 hX]; exact ⟨by simp [hD, n], by simp⟩
    · rw [Finset.mem_singleton.1 hX, Finset.mem_singleton.1 hY]
    · rw [Finset.mem_singleton.1 hX] at hA ⊢
      rw [Finset.mem_singleton.1 hA] at e
      obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hB
      exact absurd (Finset.mem_singleton.2 (hall B b1 e)) b2
  have key : ∀ w, u ≠ w → (∀ X ∈ ({{D}} : Finset (Finset (Finset V))), FactorCritical (Use (· ≠ w)) X) ∧
      ∀ X ⊆ ({Z} : Finset (Finset V)), X.card ≤ (nbh (Use (· ≠ w)) {{D}} X).card := fun w hw => by
    refine ⟨fun X hX A hA => ?_, fun X hX => ?_⟩
    · rw [Finset.mem_singleton.1 hX] at hA ⊢
      rw [Finset.mem_singleton.1 hA, Finset.erase_singleton]; exact matchable_empty _
    · rcases Finset.subset_singleton_iff.1 hX with rfl | rfl
      · simp
      · rw [Finset.card_singleton]
        exact Finset.card_pos.2 ⟨{D}, mem_nbh.2 ⟨by simp, Z, by simp, D, by simp, n.symm, u, hw, u2, u1⟩⟩
  have hm' : ∀ A ∈ T, A ∉ ({Z} : Finset (Finset V)) → ∃ v ∈ A, v ∈ c := fun A hA hn => hm A (Finset.mem_erase.2 ⟨by simpa using hn, hA⟩)
  rcases E.miss hc with h1 | h1
  · exact E.bad (E.cover hs hc h1 hm' (key h uh).1 (key h uh).2)
  · exact E.bad (E.toJoined.swap.cover hs hc h1 hm' (key g ug).1 (key g ug).2)

variable {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}

theorem miss_S (hs : Strict (baseGraph V) T S P C) (hne : S.Nonempty) {c : Set V} (hc : Ind G c) (hh : h ∉ c)
    (hm : ∀ A ∈ T, A ∉ S → ∃ v ∈ A, v ∈ c) : False := by
  set P₁ := P.filter fun D => FactorCritical (Use (· ≠ h)) D with hP1
  have hp1 : Parts (baseGraph V) T S P₁ := ⟨hs.parts.sub, fun D hD => hs.parts.part D (Finset.mem_filter.1 hD).1,
    fun D hD D' hD' => hs.parts.disj D (Finset.mem_filter.1 hD).1 D' (Finset.mem_filter.1 hD').1,
    fun D hD => hs.parts.closed D (Finset.mem_filter.1 hD).1⟩
  have hall : ¬∀ X ⊆ S, X.card ≤ (nbh (Use (· ≠ h)) P₁ X).card := fun hh' =>
    E.bad (E.cover hp1 hc hh hm (fun D hD => (Finset.mem_filter.1 hD).2) hh')
  push Not at hall
  obtain ⟨X, hX, hlt⟩ := hall
  have hXn : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hlt
  have h3 := hs.strict X hX hXn
  have h5 : (nbh (baseGraph V) P X).card ≤ (nbh (baseGraph V) P X \ nbh (Use (· ≠ h)) P₁ X).card + (nbh (Use (· ≠ h)) P₁ X).card :=
    Finset.card_le_card_sdiff_add_card
  obtain ⟨D, hD, D', hD', n⟩ := Finset.one_lt_card.1 (by omega : 1 < (nbh (baseGraph V) P X \ nbh (Use (· ≠ h)) P₁ X).card)
  have ht : ∀ D ∈ nbh (baseGraph V) P X \ nbh (Use (· ≠ h)) P₁ X, D ∈ P ∧ Touch S h D := fun D hD => by
    obtain ⟨v, hv, h6⟩ := touch_of_lost hs hX (Finset.mem_sdiff.1 hD).1 (Finset.mem_sdiff.1 hD).2
    exact ⟨(mem_nbh.1 (Finset.mem_sdiff.1 hD).1).1, not_not.1 hv ▸ h6⟩
  obtain ⟨p1, A, hA, B, n1, vA, vB, hB⟩ := ht D hD
  obtain ⟨p2, A', hA', B', n', vA', vB', hB'⟩ := ht D' hD'
  have hDT : ∀ D ∈ P, ∀ A ∈ D, A ∈ T ∧ A ∉ S := fun D hD A hA => Finset.mem_sdiff.1 ((hs.parts.part D hD).1 hA)
  have hBT : B ∈ T := hB.elim (fun h => (hDT D p1 B h).1) fun h => hs.parts.sub h
  rcases E.two A (hDT D p1 A hA).1 B hBT A' (hDT D' p2 A' hA').1 h vA vB vA' with e | e | e
  · exact absurd e n1
  · exact n (hs.parts.disj D p1 D' p2 A hA (e ▸ hA'))
  · rcases hB with hB | hB
    · exact n (hs.parts.disj D p1 D' p2 B hB (e ▸ hA'))
    · exact absurd (e ▸ hB) (hDT D' p2 A' hA').2

/-- **`S` is empty** (section 1 of the text). -/
theorem S_empty (hs : Strict (baseGraph V) T S P C) : S = ∅ := by
  by_contra hne
  have hne := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨A, hA⟩ := id hne
  obtain ⟨c, hc, hm⟩ := E.least (T.filter fun B => B ∉ S) (Finset.filter_ssubset.2 ⟨A, hs.parts.sub hA, fun h => h hA⟩)
  have hm' : ∀ B ∈ T, B ∉ S → ∃ v ∈ B, v ∈ c := fun B hB hBS => hm B (Finset.mem_filter.2 ⟨hB, hBS⟩)
  rcases E.miss hc with h1 | h1
  · exact E.miss_S hs hne hc h1 hm'
  · exact E.swap.miss_S hs hne hc h1 hm'

variable (hs : Strict (baseGraph V) T ∅ P C)
include hs

/-- **A piece of `C` without `h` and `g` is impossible** (end of section 1): `C₁` has no common ray with the rest of `C`. -/
theorem no_piece {C₁ : Finset (Finset V)} (hC : C₁ ⊆ C) (hne : C₁.Nonempty) (hcl : ∀ A ∈ C₁, ∀ B ∈ C, (baseGraph V).Adj A B → B ∈ C₁)
    (h1 : ¬Inside h C₁) (h2 : ¬Inside g C₁) : False := by
  obtain ⟨A, hA⟩ := id hne
  obtain ⟨m, hm⟩ := hs.matched
  have hM : Matchable (baseGraph V) C₁ := ⟨m, fun B hB => by
    obtain ⟨a, b, d⟩ := hm B (hC hB); exact ⟨hcl B hB _ a b, b, d⟩⟩
  obtain ⟨c, hc, hc'⟩ := E.least (T.filter fun B => B ∉ C₁) (Finset.filter_ssubset.2 ⟨A, Two.subC hs (hC hA), fun h => h hA⟩)
  have dn : ∀ u, ¬Inside u C₁ → Done (· ≠ u) c C := fun u hu =>
    ⟨C₁, hC, matchable_use hM fun w hw hi => hu (not_not.1 hw ▸ hi), fun B hB hBn => by
      obtain ⟨v, v1, v2⟩ := hc' B (Finset.mem_filter.2 ⟨Two.subC hs hB, hBn⟩)
      exact ⟨v, v1, v2, fun Z hZ hvZ => hBn (hcl Z hZ B hB ⟨fun e => hBn (e ▸ hZ), v, hvZ, v1⟩)⟩⟩
  have dp : ∀ u, ∀ D ∈ P, Done (· ≠ u) c D := fun u D hD => Done.full fun B hB => hc' B (Finset.mem_filter.2 ⟨Two.subD hs hD hB,
    fun h => hs.disjC D hD B hB (hC h)⟩)
  rcases E.miss hc with k | k
  · exact E.bad (E.close hs hc k (dp h) (dn h h1))
  · exact E.bad (E.toJoined.swap.close hs hc k (dp g) (dn g h2))

theorem C_empty (h1 : ¬Inside h C) (h2 : ¬Inside g C) : C = ∅ := by
  by_contra hne
  exact E.no_piece hs subset_rfl (Finset.nonempty_iff_ne_empty.2 hne) (fun _ _ B hB _ => hB) h1 h2

/-- **`h` is needed in every perfect matching of `C`**. -/
theorem need (hin : Inside h C) : ¬Matchable (Use (· ≠ h)) C := fun hM => by
  have hne : C.Nonempty := by obtain ⟨A, hA, -⟩ := hin; exact ⟨A, hA⟩
  obtain ⟨A, hA⟩ := id hne
  obtain ⟨c, hc, hc'⟩ := E.least (T.filter fun B => B ∉ C) (Finset.filter_ssubset.2 ⟨A, Two.subC hs hA, fun h => h hA⟩)
  refine E.bad (E.close hs (ind_del hc h) (by simp) (fun D hD => Done.full fun B hB => ?_) (Done.match hM))
  have hBC : B ∉ C := hs.disjC D hD B hB
  obtain ⟨v, v1, v2⟩ := hc' B (Finset.mem_filter.2 ⟨Two.subD hs hD hB, hBC⟩)
  exact ⟨v, v1, v2, fun e => E.inside_only (Two.subC hs) hin (Two.subD hs hD hB) hBC ((show v = h from e) ▸ v1)⟩

/-- **At least eight bases outside every part.** -/
theorem all_but {D : Finset (Finset V)} (hD : D ∈ P) : 8 + D.card ≤ T.card := by
  by_contra hcard
  have h7 : (T \ D).card ≤ 7 := by have := (Two.card_out hs hD).1; omega
  -- the colouring from a boundary ray
  have get : ∀ v, IsBoundary D v → ∃ c : Set V, Ind G c ∧ v ∈ c ∧ ∀ B ∈ T, B ∉ D → ∃ a ∈ B, a ∈ c := fun v hv => by
    obtain ⟨A, hA, hvA⟩ := hv.1
    obtain ⟨c, hc, hvc, hm⟩ := E.fixed (T \ D) Finset.sdiff_subset v (fun B hB hvB => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hB
      rcases Two.cases_mem hs h1 with ⟨D', hD', h3⟩ | h3
      · exact h2 (E.setting.disj hs hD hD' hA h3 hvA hvB ▸ h3)
      · exact Two.disjC hs hD hA h3 hvA hvB) h7
    exact ⟨c, hc, hvc, fun B hB hBD => hm B (Finset.mem_sdiff.2 ⟨hB, hBD⟩)⟩
  have fin : ∀ {h g : V}, Least G T h g → ∀ {c : Set V}, Ind G c → h ∉ c → Done (· ≠ h) c D → (∀ B ∈ T, B ∉ D → ∃ a ∈ B, a ∈ c) → False :=
    fun {h g} E {c} hc hh hD' hm => E.bad (E.close hs hc hh (fun D₁ hD1 => by
      by_cases e : D₁ = D
      · exact e ▸ hD'
      · exact Done.full fun B hB => hm B (Two.subD hs hD1 hB) fun h => e (hs.parts.disj D₁ hD1 D hD B hB h))
      (Done.full fun B hB => hm B (Two.subC hs hB) fun h => hs.disjC D hD B h hB))
  have ins : ∀ {h g : V}, Least G T h g → Inside h D → False := fun {h g} E hh => by
    obtain ⟨v, hv, A, hA, hvA, hM⟩ := E.setting.exists_safe hs hD hh
    obtain ⟨c, hc, hvc, hm⟩ := get v hv
    have vh : v ≠ h := fun e => by
      obtain ⟨A₁, h1, A₂, h2, n, k1, k2⟩ := hh
      exact n (hv.2 A₁ h1 A₂ h2 (e ▸ k1) (e ▸ k2))
    refine fin E (ind_del hc h) (by simp) (Done.bd hv ⟨hvc, vh⟩ hA hvA hM) fun B hB hBD => ?_
    obtain ⟨a, a1, a2⟩ := hm B hB hBD
    exact ⟨a, a1, a2, fun e => E.inside_only (Two.subD hs hD) hh hB hBD ((show a = h from e) ▸ a1)⟩
  by_cases h1 : Inside h D
  · exact ins E h1
  by_cases h2 : Inside g D
  · exact ins E.swap h2
  obtain ⟨v, hv⟩ := E.setting.exists_bd hs hD
  obtain ⟨c, hc, hvc, hm⟩ := get v hv
  rcases E.miss hc with k | k
  · exact fin E hc k (Joined.done_bd hs hD hv hvc h1) hm
  · exact fin E.swap hc k (Joined.done_bd hs hD hv hvc h2) hm

end Least

end SharedPair
