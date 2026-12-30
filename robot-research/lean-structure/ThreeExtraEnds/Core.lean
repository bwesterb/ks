import ThreeExtraEnds.Graph
import TwoExtraEnds.Hits

/-!
# Two extra pairs: the situation, and what is enough for a colouring

`Two G T h g p q`: a list of cliques of three in a graph without a ring of four, on at most 30 vertices; a vertex in two cliques has
no neighbour outside them except `h`–`p` and `g`–`q`, and `p`, `q` lie in one clique each.  `h = g` and `p = q` are allowed.
`Min`: in addition `T` has no colouring and every proper sublist has one.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}

/-- `G` without the edges `hp` and `gq`. -/
def cut2 (G : SimpleGraph V) (h g p q : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a = h ∧ b = p) ∨ (a = p ∧ b = h) ∨ (a = g ∧ b = q) ∨ (a = q ∧ b = g))
  symm := ⟨fun _ _ e => ⟨e.1.symm, fun f => e.2 (by tauto)⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

/-- **The situation.** -/
structure Two (G : SimpleGraph V) (T : Finset (Finset V)) (h g p q : V) : Prop where
  square : NoSquare G
  three : ∀ t ∈ T, t.card = 3
  clique : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b
  two : ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C
  only : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ v, v ∈ A → v ∈ B → ∀ C ∈ T, ∀ w ∈ C, G.Adj v w →
    w ∈ A ∨ w ∈ B ∨ (v = h ∧ w = p) ∨ (v = g ∧ w = q)
  away_h : ∀ A ∈ T, h ∈ A → p ∉ A
  away_g : ∀ A ∈ T, g ∈ A → q ∉ A
  priv_p : ¬IsShared T p
  priv_q : ¬IsShared T q
  adj_h : G.Adj h p
  adj_g : G.Adj g q
  ten : ∀ F ⊆ T, F.card ≤ 10 → Colourable G F
  fixed : Fixed G T
  avoid : ∀ a b : V, ∀ F ⊆ T, F.card ≤ 7 → ∃ c : Set V, Ind G c ∧ a ∉ c ∧ b ∉ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c
  card : (T.biUnion id).card ≤ 30

/-- Minimal without a colouring. -/
structure Min (G : SimpleGraph V) (T : Finset (Finset V)) (h g p q : V) : Prop extends Two G T h g p q where
  bad : ¬Colourable G T
  least : ∀ T₀ ⊂ T, Colourable G T₀

theorem isShared_mono {T₀ : Finset (Finset V)} (hs : T₀ ⊆ T) {v : V} : IsShared T₀ v → IsShared T v :=
  fun ⟨A, hA, B, hB, h⟩ => ⟨A, hs hA, B, hs hB, h⟩

theorem Two.mono (E : Two G T h g p q) {T₀ : Finset (Finset V)} (hs : T₀ ⊆ T) : Two G T₀ h g p q where
  square := E.square
  three := fun t ht => E.three t (hs ht)
  clique := fun t ht => E.clique t (hs ht)
  two := fun A hA B hB C hC => E.two A (hs hA) B (hs hB) C (hs hC)
  only := fun A hA B hB n v h1 h2 C hC => E.only A (hs hA) B (hs hB) n v h1 h2 C (hs hC)
  away_h := fun A hA => E.away_h A (hs hA)
  away_g := fun A hA => E.away_g A (hs hA)
  priv_p := fun h => E.priv_p (isShared_mono hs h)
  priv_q := fun h => E.priv_q (isShared_mono hs h)
  adj_h := E.adj_h
  adj_g := E.adj_g
  ten := fun F hF => E.ten F (hF.trans hs)
  fixed := fun F hF => E.fixed F (hF.trans hs)
  avoid := fun a b F hF => E.avoid a b F (hF.trans hs)
  card := (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hs)).trans E.card

/-- The two pairs may be exchanged. -/
theorem Two.swap (E : Two G T h g p q) : Two G T g h q p where
  square := E.square
  three := E.three
  clique := E.clique
  two := E.two
  only := fun A hA B hB n v h1 h2 C hC w hw e => by have := E.only A hA B hB n v h1 h2 C hC w hw e; tauto
  away_h := E.away_g
  away_g := E.away_h
  priv_p := E.priv_q
  priv_q := E.priv_p
  adj_h := E.adj_g
  adj_g := E.adj_h
  ten := E.ten
  fixed := E.fixed
  avoid := E.avoid
  card := E.card

theorem Min.swap (E : Min G T h g p q) : Min G T g h q p := ⟨E.toTwo.swap, E.bad, E.least⟩

/-- **Enough for "no such list"**: no minimal one. -/
theorem Two.colourable_of (hno : ∀ T₀, ¬Min G T₀ h g p q) : ∀ n, ∀ T : Finset (Finset V), T.card = n → Two G T h g p q → Colourable G T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT E
    by_contra hbad
    exact hno T ⟨E, hbad, fun T₀ h0 => ih _ (hT ▸ Finset.card_lt_card h0) T₀ rfl (E.mono h0.1)⟩

theorem ind_cut2 {c : Set V} (hc : Ind G c) : Ind (cut2 G h g p q) c := fun a ha b hb e => hc a ha b hb e.1

theorem ind_of_cut2 {c : Set V} (hc : Ind (ThreeExtraEnds.cut2 G h g p q) c) (h1 : h ∈ c → p ∉ c) (h2 : g ∈ c → q ∉ c) : Ind G c :=
  fun a ha b hb e => hc a ha b hb ⟨e, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto⟩

/-- `h` lies in two bases of `D`. -/
def Inside (h : V) (D : Finset (Finset V)) : Prop := ∃ A ∈ D, ∃ B ∈ D, A ≠ B ∧ h ∈ A ∧ h ∈ B

/-- The shared rays that a matching may use besides the set `c`. -/
def Ok (h g p q : V) (c : Set V) (v : V) : Prop := (p ∈ c → v ≠ h) ∧ (q ∈ c → v ≠ g)

theorem matchable_use {R : V → Prop} {U : Finset (Finset V)} (hU : Matchable (baseGraph V) U)
    (hn : ∀ v, ¬R v → ¬Inside v U) : Matchable (Use R) U := by
  obtain ⟨m, hm⟩ := hU
  refine ⟨m, fun A hA => ?_⟩
  obtain ⟨h1, ⟨h2, v, h3, h4⟩, h5⟩ := hm A hA
  exact ⟨h1, ⟨h2, v, by_contra fun e => hn v e ⟨A, hA, m A, h1, h2, h3, h4⟩, h3, h4⟩, h5⟩

theorem use_mono {R R' : V → Prop} (hR : ∀ v, R v → R' v) : Use R ≤ Use R' := fun _ _ ⟨n, v, h0, h1, h2⟩ => ⟨n, v, hR v h0, h1, h2⟩

/-- `D` is finished by the 1s of `c` and a matching `M` of the rest. -/
def Done (R : V → Prop) (c : Set V) (D : Finset (Finset V)) : Prop :=
  ∃ M ⊆ D, Matchable (Use R) M ∧ ∀ A ∈ D, A ∉ M → ∃ v ∈ A, v ∈ c ∧ ∀ B ∈ M, v ∉ B

theorem matchable_empty {W : Type*} [DecidableEq W] (H : SimpleGraph W) : Matchable H ∅ := ⟨id, by simp⟩

theorem Done.full {R : V → Prop} {c : Set V} {D : Finset (Finset V)} (h : ∀ A ∈ D, ∃ v ∈ A, v ∈ c) : Done R c D :=
  ⟨∅, by simp, matchable_empty _, fun A hA _ => by obtain ⟨v, h1, h2⟩ := h A hA; exact ⟨v, h1, h2, by simp⟩⟩

theorem Done.match {R : V → Prop} {c : Set V} {D : Finset (Finset V)} (h : Matchable (Use R) D) : Done R c D :=
  ⟨D, subset_rfl, h, fun _ hA hn => absurd hA hn⟩

theorem Done.bd {R : V → Prop} {c : Set V} {D : Finset (Finset V)} {v : V} (hv : IsBoundary D v) (hc : v ∈ c) {A : Finset V} (hA : A ∈ D)
    (hvA : v ∈ A) (hM : Matchable (Use R) (D.erase A)) : Done R c D :=
  ⟨D.erase A, Finset.erase_subset _ _, hM, fun B hB hBn => by
    have e : B = A := by by_contra n; exact hBn (Finset.mem_erase.2 ⟨n, hB⟩)
    subst e
    refine ⟨v, hvA, hc, fun C hC hvC => ?_⟩
    obtain ⟨n, hC⟩ := Finset.mem_erase.1 hC
    exact n (hv.2 C hC B hA hvC hvA)⟩

namespace Two
variable (E : Two G T h g p q)
include E

theorem setting : Setting (cut2 G h g p q) T := by
  refine ⟨fun a b c d h1 h2 h3 h4 => E.square a b c d h1.1 h2.1 h3.1 h4.1, E.three, fun t ht a ha b hb n => ⟨E.clique t ht a ha b hb n, ?_⟩,
    E.two, fun A hA B hB n v h1 h2 C hC w hw e => ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact E.away_h t ht ha hb
    · exact E.away_h t ht hb ha
    · exact E.away_g t ht ha hb
    · exact E.away_g t ht hb ha
  · rcases E.only A hA B hB n v h1 h2 C hC w hw e.1 with h3 | h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3
    · exact absurd (Or.inl h3) e.2
    · exact absurd (Or.inr (Or.inr (Or.inl h3))) e.2

theorem ok_self {c : Set V} (hc : Ind G c) : ∀ v ∈ c, Ok h g p q c v := fun v hv =>
  ⟨fun hp e => hc v hv p hp (e ▸ E.adj_h), fun hq e => hc v hv q hq (e ▸ E.adj_g)⟩

/-- From a set for the cut graph to a colouring. -/
theorem clean {c c' : Set V} (g1 : Ind (cut2 G h g p q) c') (g3 : ∀ v ∈ c', Ok h g p q c v) (g4 : ∀ v ∈ c', v ∈ c ∨ IsShared T v) : Ind G c' :=
  ind_of_cut2 g1 (fun hh hp => (g3 h hh).1 ((g4 p hp).resolve_right E.priv_p) rfl)
    (fun hh hq => (g3 g hh).2 ((g4 q hq).resolve_right E.priv_q) rfl)

/-- **Some 1s and a matching for the rest.** -/
theorem mend {M : Finset (Finset V)} (hMT : M ⊆ T) {c : Set V} (hc : Ind G c) (hM : Matchable (Use (Ok h g p q c)) M)
    (hr : ∀ A ∈ T, A ∉ M → ∃ v ∈ A, v ∈ c ∧ ∀ B ∈ M, v ∉ B) : Colourable G T := by
  obtain ⟨c', g1, g2, g3, g4⟩ := repair E.setting hMT hM (ind_cut2 hc) (E.ok_self hc) hr
  exact ⟨c', E.clean g1 g3 g4, g2⟩

variable {P : Finset (Finset (Finset V))} {C : Finset (Finset V)} (hs : Strict (baseGraph V) T ∅ P C)
include hs

omit E in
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

omit E in
theorem subD {D : Finset (Finset V)} (hD : D ∈ P) : D ⊆ T := fun _ hA => (Finset.mem_sdiff.1 ((hs.parts.part D hD).1 hA)).1

omit E in
theorem subC : C ⊆ T := fun _ hA => (Finset.mem_sdiff.1 (hs.subC hA)).1

omit E in
theorem subT : P.biUnion id ⊆ T := fun A hA => by
  obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
  exact subD hs hD hA

omit E in
theorem cases_mem {A : Finset V} (hA : A ∈ T) : (∃ D ∈ P, A ∈ D) ∨ A ∈ C := hs.cover A hA (by simp)

theorem setD : Setting (cut2 G h g p q) (P.biUnion id) := E.setting.mono (subT hs)

theorem disj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) {A B : Finset V} (hA : A ∈ D) (hB : B ∈ D') {v : V}
    (h1 : v ∈ A) (h2 : v ∈ B) : D = D' := by
  by_contra hne
  exact (E.setD hs).rays_disj (dec hs) hD hD' hne (mem_biU.2 ⟨A, hA, h1⟩) (mem_biU.2 ⟨B, hB, h2⟩)

omit E in
theorem disjC {D : Finset (Finset V)} (hD : D ∈ P) {A B : Finset V} (hA : A ∈ D) (hB : B ∈ C) {v : V}
    (h1 : v ∈ A) (h2 : v ∈ B) : False :=
  hs.disjC D hD B (hs.parts.closed D hD A hA B (hs.subC hB) ⟨fun e => hs.disjC D hD A hA (e ▸ hB), v, h1, h2⟩) hB

/-- **Finishing the parts one by one.** -/
theorem close {c : Set V} (hc : Ind G c) (h1 : ∀ D ∈ P, Done (Ok h g p q c) c D) (h2 : Done (Ok h g p q c) c C) : Colourable G T := by
  have : Nonempty (Finset (Finset V)) := ⟨∅⟩
  choose! M hMD hM hr using h1
  obtain ⟨N, hNC, hN, hr'⟩ := h2
  refine E.mend (M := P.biUnion M ∪ N) (fun A hA => ?_) hc (munion (matchable_biUnion (fun D hD D' hD' A a b =>
    hs.parts.disj D hD D' hD' A (hMD D hD a) (hMD D' hD' b)) hM) hN ?_) fun A hA hAM => ?_
  · rcases Finset.mem_union.1 hA with hA | hA
    · obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
      exact subD hs hD (hMD D hD hA)
    · exact subC hs (hNC hA)
  · refine Finset.disjoint_left.2 fun A a b => ?_
    obtain ⟨D, hD, a⟩ := Finset.mem_biUnion.1 a
    exact hs.disjC D hD A (hMD D hD a) (hNC b)
  · rw [Finset.mem_union, not_or] at hAM
    rcases cases_mem hs hA with ⟨D, hD, hAD⟩ | hAC
    · obtain ⟨v, v1, v2, v3⟩ := hr D hD A hAD fun h => hAM.1 (Finset.mem_biUnion.2 ⟨D, hD, h⟩)
      refine ⟨v, v1, v2, fun B hB hvB => ?_⟩
      rcases Finset.mem_union.1 hB with hB | hB
      · obtain ⟨D', hD', hB⟩ := Finset.mem_biUnion.1 hB
        have := E.disj hs hD hD' hAD (hMD D' hD' hB) v1 hvB
        subst this
        exact v3 B hB hvB
      · exact disjC hs hD hAD (hNC hB) v1 hvB
    · obtain ⟨v, v1, v2, v3⟩ := hr' A hAC hAM.2
      refine ⟨v, v1, v2, fun B hB hvB => ?_⟩
      rcases Finset.mem_union.1 hB with hB | hB
      · obtain ⟨D', hD', hB⟩ := Finset.mem_biUnion.1 hB
        exact disjC hs hD' (hMD D' hD' hB) hAC hvB v1
      · exact v3 B hB hvB

theorem inside_unique {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) {v : V} (h1 : Inside v D) (h2 : Inside v D') : D = D' := by
  obtain ⟨A, hA, -, -, -, hhA, -⟩ := h1
  obtain ⟨B, hB, -, -, -, hhB, -⟩ := h2
  exact E.disj hs hD hD' hA hB hhA hhB

omit E in
theorem inside_C {D : Finset (Finset V)} (hD : D ∈ P) {v : V} (h1 : Inside v D) : ¬Inside v C := fun ⟨B, hB, _, _, _, hhB, _⟩ => by
  obtain ⟨A, hA, -, -, -, hhA, -⟩ := h1
  exact disjC hs hD hA hB hhA hhB

/-- A shared ray is inside a part or inside `C`. -/
theorem inside_or {v : V} (hv : IsShared T v) : (∃ D ∈ P, Inside v D) ∨ Inside v C := by
  obtain ⟨A, hA, B, hB, n, h1, h2⟩ := hv
  rcases cases_mem hs hA with ⟨D, hD, hA⟩ | hA <;> rcases cases_mem hs hB with ⟨D', hD', hB⟩ | hB
  · have := E.disj hs hD hD' hA hB h1 h2
    subst this
    exact Or.inl ⟨D, hD, A, hA, B, hB, n, h1, h2⟩
  · exact (disjC hs hD hA hB h1 h2).elim
  · exact (disjC hs hD' hB hA h2 h1).elim
  · exact Or.inr ⟨A, hA, B, hB, n, h1, h2⟩

/-! ### Counting -/

theorem sum_rays : ∑ D ∈ P, (D.biUnion id).card + (C.biUnion id).card ≤ 30 := by
  refine le_trans (Nat.add_le_add_right ((E.setD hs).sum_rays (dec hs)) _) (le_trans ?_ E.card)
  rw [← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨A, hA, hv⟩ := mem_biU.1 hv
    · exact mem_biU.2 ⟨A, subT hs hA, hv⟩
    · exact mem_biU.2 ⟨A, subC hs hA, hv⟩
  · refine Finset.disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨A, hA, h1⟩ := mem_biU.1 hv
    obtain ⟨B, hB, h2⟩ := mem_biU.1 hv'
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA
    exact disjC hs hD hA hB h1 h2

theorem table {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card ≠ 1) :
    (D.card = 5 ∧ (bd D).card = 5 ∧ (D.biUnion id).card = 10) ∨ (D.card = 7 ∧ 5 ≤ (bd D).card ∧ 13 ≤ (D.biUnion id).card) ∨
      (D.card = 9 ∧ 3 ≤ (bd D).card ∧ 15 ≤ (D.biUnion id).card) ∨
      (11 ≤ D.card ∧ 1 ≤ (bd D).card ∧ 17 ≤ (D.biUnion id).card) :=
  E.setting.table (subD hs hD) (hs.parts.part D hD).2 (hs.critical D hD) h1

theorem bd_out {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (hne : D ≠ D') {v : V} (hv : IsBoundary D v) :
    v ∉ D'.biUnion id := fun h' => by
  obtain ⟨A, hA, h1⟩ := hv.1
  obtain ⟨B, hB, h2⟩ := mem_biU.1 h'
  exact hne (E.disj hs hD hD' hA hB h1 h2)

/-- Hits of a boundary ray on another part. -/
theorem hits {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (hne : D ≠ D') (h1 : D'.card ≠ 1) {v : V} (hv : IsBoundary D v) :
    2 * ((bd D').filter fun u => G.Adj v u).card + 1 ≤ D'.card := by
  have hn := E.bd_out hs hD hD' hne hv
  have hT := subD hs hD'
  -- the count of `hits_half`, for `G` itself
  set X := (bd D').filter fun u => G.Adj v u with hX
  have mX : ∀ u ∈ X, IsBoundary D' u ∧ G.Adj v u := fun u hu => ⟨mem_bd.1 (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2⟩
  have hc := hs.critical D' hD'
  have hex : ∀ u ∈ X, ∃ A ∈ D', u ∈ A := fun u hu => (mX u hu).1.1
  choose! a ha hua using hex
  have ainj : ∀ u ∈ X, ∀ v ∈ X, a u = a v → u = v := fun u hu v hv e =>
    Finset.card_le_one.1 (bd_le_one E.setting hT hc h1 (ha u hu)) u (Finset.mem_filter.2 ⟨hua u hu, (mX u hu).1⟩) v
      (Finset.mem_filter.2 ⟨e ▸ hua v hv, (mX v hv).1⟩)
  have apart : ∀ u ∈ X, ∀ w ∈ X, ¬(baseGraph V).Adj (a u) (a w) := fun u hu w hw ⟨hn', s, sA, sB⟩ => by
    have su : s ≠ u := fun e => hn' ((mX u hu).1.2 _ (ha u hu) _ (ha w hw) (hua u hu) (e ▸ sB))
    have sv : s ≠ w := fun e => hn' ((mX w hw).1.2 _ (ha u hu) _ (ha w hw) (e ▸ sA) (hua w hw))
    exact nosq E.square (a := v) (b := s) (fun e => hn (mem_biU.2 ⟨_, ha u hu, e ▸ sA⟩)) (fun e => hn' (by rw [e])) (mX u hu).2 (mX w hw).2
      (E.clique _ (hT (ha u hu)) _ sA _ (hua u hu) su) (E.clique _ (hT (ha w hw)) _ sB _ (hua w hw) sv)
  rcases X.eq_empty_or_nonempty with e | ⟨u, hu⟩
  · rw [e, Finset.card_empty]; have := (hs.parts.part D' hD').2.pos; omega
  · obtain ⟨B, hB⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (Setting.two_le_nb hc h1 (ha u hu)))
    obtain ⟨hBD, hB⟩ := mem_nb.1 hB
    obtain ⟨m, hm⟩ := hc B hBD
    have hIB : ∀ v ∈ X, a v ∈ D'.erase B := fun v hv => Finset.mem_erase.2 ⟨fun e => apart u hu v hv (e ▸ hB), ha v hv⟩
    have hd : Disjoint (X.image a) (X.image fun v => m (a v)) := Finset.disjoint_left.2 fun A h2 h3 => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨v', hv', e⟩ := Finset.mem_image.1 h3
      exact apart v' hv' v hv (e ▸ (hm _ (hIB v' hv')).2.1)
    have hsub : X.image a ∪ (X.image fun v => m (a v)) ⊆ D'.erase B := fun A hA => by
      rcases Finset.mem_union.1 hA with hA | hA <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
      · exact hIB v hv
      · exact (hm _ (hIB v hv)).1
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn fun u hu v hv e => ainj u hu v hv e,
      Finset.card_image_of_injOn fun u hu v hv e => ainj u hu v hv (by
        have : m (m (a u)) = m (m (a v)) := congrArg m e
        rwa [(hm _ (hIB u hu)).2.2, (hm _ (hIB v hv)).2.2] at this), Finset.card_erase_of_mem hBD] at h2
    have := Finset.card_pos.2 ⟨B, hBD⟩
    omega

theorem single {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : ∃ B, D = {B} ∧ B ∈ T ∧ B.card = 3 ∧ ∀ v ∈ B, IsBoundary D v := by
  obtain ⟨B, hB, h2, -, h3⟩ := (E.setD hs).single (dec hs) hD h1
  exact ⟨B, h2, subT hs hB, E.three B (subT hs hB), h3⟩

theorem exists_bd {D : Finset (Finset V)} (hD : D ∈ P) : ∃ v, IsBoundary D v := (E.setD hs).exists_boundary (dec hs) hD

/-- **Sums over the parts**: single bases `O`, others `N`. -/
theorem sums : ∃ O N : Finset (Finset (Finset V)), (∀ D, D ∈ O ↔ D ∈ P ∧ D.card = 1) ∧ (∀ D, D ∈ N ↔ D ∈ P ∧ D.card ≠ 1) ∧
    3 * O.card + ∑ D ∈ N, (D.biUnion id).card + (C.biUnion id).card ≤ 30 ∧
    ∑ D ∈ P, D.card = O.card + ∑ D ∈ N, D.card ∧ T.card ≤ O.card + ∑ D ∈ N, D.card + C.card := by
  have split : ∀ f : Finset (Finset V) → ℕ, ∑ D ∈ P, f D = ∑ D ∈ P.filter (fun D => D.card = 1), f D + ∑ D ∈ P.filter (fun D => ¬D.card = 1), f D :=
    fun f => (Finset.sum_filter_add_sum_filter_not P _ f).symm
  have e : ∑ D ∈ P, D.card = (P.filter fun D => D.card = 1).card + ∑ D ∈ P.filter (fun D => ¬D.card = 1), D.card := by
    rw [split, Finset.sum_congr rfl (g := fun _ => 1) fun D hD => (Finset.mem_filter.1 hD).2]; simp
  refine ⟨P.filter fun D => D.card = 1, P.filter fun D => ¬D.card = 1, by simp, by simp, ?_, e, ?_⟩
  · have h1 := E.sum_rays hs
    rw [split, Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    · exact h1
    · obtain ⟨hD, h2⟩ := Finset.mem_filter.1 hD
      exact ((E.setD hs).single (dec hs) hD h2).choose_spec.2.2.1
  · rw [← e]
    refine (Finset.card_le_card (t := P.biUnion id ∪ C) fun A hA => ?_).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_biUnion_le _))
    rcases cases_mem hs hA with ⟨D, hD, h⟩ | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨D, hD, h⟩)
    · exact Finset.mem_union_right _ h

omit E in
/-- The bases outside one part. -/
theorem card_out {F : Finset (Finset V)} (hF : F ∈ P) : (T \ F).card + F.card = T.card ∧ ∑ D ∈ P, D.card + C.card ≤ T.card := by
  refine ⟨Finset.card_sdiff_add_card_eq_card (subD hs hF), ?_⟩
  rw [← Finset.card_biUnion fun D hD D' hD' n => Finset.disjoint_left.2 fun A a b => n (hs.parts.disj D hD D' hD' A a b),
    ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun A hA => ?_
    rcases Finset.mem_union.1 hA with h | h
    · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 h; exact subD hs hD h
    · exact subC hs h
  · refine Finset.disjoint_left.2 fun A a b => ?_
    obtain ⟨D, hD, a⟩ := Finset.mem_biUnion.1 a
    exact hs.disjC D hD A a b

/-- A boundary ray in `c` for a part, if a shared ray that is not allowed is not inside. -/
theorem done_of {D : Finset (Finset V)} (hD : D ∈ P) {c : Set V} {v : V} (hv : IsBoundary D v) (hvc : v ∈ c)
    (h1 : p ∈ c → ¬Inside h D) (h2 : q ∈ c → ¬Inside g D) : Done (Ok h g p q c) c D := by
  obtain ⟨A, hA, hvA⟩ := hv.1
  refine Done.bd hv hvc hA hvA (matchable_use (hs.critical D hD A hA) fun u hu ⟨B, hB, B', hB', r⟩ => ?_)
  have hi : Inside u D := ⟨B, Finset.mem_of_mem_erase hB, B', Finset.mem_of_mem_erase hB', r⟩
  unfold Ok at hu
  by_cases a : p ∈ c
  · by_cases b : u = h
    · exact h1 a (b ▸ hi)
    · by_cases c' : q ∈ c
      · by_cases d : u = g
        · exact h2 c' (d ▸ hi)
        · exact hu ⟨fun _ => b, fun _ => d⟩
      · exact hu ⟨fun _ => b, fun x => absurd x c'⟩
  · by_cases c' : q ∈ c
    · by_cases d : u = g
      · exact h2 c' (d ▸ hi)
      · exact hu ⟨fun x => absurd x a, fun _ => d⟩
    · exact hu ⟨fun x => absurd x a, fun x => absurd x c'⟩

/-- `C` by its matching. -/
theorem done_C {c : Set V} (h1 : p ∈ c → ¬Inside h C) (h2 : q ∈ c → ¬Inside g C) : Done (Ok h g p q c) c C := by
  refine Done.match (matchable_use hs.matched fun u hu hi => ?_)
  unfold Ok at hu
  by_cases a : p ∈ c <;> by_cases b : q ∈ c <;> by_cases d : u = h <;> by_cases e : u = g <;>
    first
      | exact h1 a (d ▸ hi)
      | exact h2 b (e ▸ hi)
      | exact hu ⟨fun x => by first | exact d | exact absurd x a, fun x => by first | exact e | exact absurd x b⟩

/-- **All but one part.** `v` a boundary ray of `F` at the base `A`, at most seven bases outside `F`. -/
theorem all_but {F : Finset (Finset V)} (hF : F ∈ P) {A : Finset V} (hA : A ∈ F) {v : V} (hvA : v ∈ A) (hv : IsBoundary F v)
    (h7 : T.card ≤ 7 + F.card) (hM : ∀ c : Set V, Ind G c → v ∈ c → Matchable (Use (Ok h g p q c)) (F.erase A)) : Colourable G T := by
  obtain ⟨c, hc, hvc, hm⟩ := E.fixed (T \ F) Finset.sdiff_subset v (fun B hB hvB => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hB
    rcases cases_mem hs h1 with ⟨D, hD, h3⟩ | h3
    · exact h2 (E.disj hs hF hD hA h3 hvA hvB ▸ h3)
    · exact disjC hs hF hA h3 hvA hvB) (by have := (card_out hs hF).1; omega)
  have hm' : ∀ D ∈ P, D ≠ F → ∀ B ∈ D, ∃ a ∈ B, a ∈ c := fun D hD n B hB =>
    hm B (Finset.mem_sdiff.2 ⟨subD hs hD hB, fun h => n (hs.parts.disj D hD F hF B hB h)⟩)
  refine E.close hs hc (fun D hD => ?_) (Done.full fun B hB => hm B (Finset.mem_sdiff.2 ⟨subC hs hB, fun h => hs.disjC F hF B h hB⟩))
  by_cases e : D = F
  · subst e; exact Done.bd hv hvc hA hvA (hM c hc hvc)
  · exact Done.full (hm' D hD e)

/-- A colouring of a part contains a boundary ray. -/
theorem bd_of {D : Finset (Finset V)} (hD : D ∈ P) {c : Set V} (hc : Ind G c) (hm : ∀ A ∈ D, ∃ v ∈ A, v ∈ c) : ∃ v, IsBoundary D v ∧ v ∈ c :=
  boundary_of_colouring E.setting.plain (subD hs hD) (hs.parts.part D hD).2 (ind_cut2 hc) hm

/-- **Boundary rays without `p` and `q` for all parts.** -/
theorem close_avoid {c : Set V} (hc : Ind G c) (hp : p ∉ c) (hq : q ∉ c) (hm : ∀ D ∈ P, ∃ v, IsBoundary D v ∧ v ∈ c) : Colourable G T :=
  E.close hs hc (fun D hD => by
    obtain ⟨v, h1, h2⟩ := hm D hD
    exact E.done_of hs hD h1 h2 (fun h => absurd h hp) fun h => absurd h hq) (E.done_C hs (fun h => absurd h hp) fun h => absurd h hq)

/-- At most seven bases in the parts: avoid both. -/
theorem seven_avoid (h7 : ∑ D ∈ P, D.card ≤ 7) : Colourable G T := by
  obtain ⟨c, hc, hp, hq, hm⟩ := E.avoid p q (P.biUnion id) (subT hs) (Finset.card_biUnion_le.trans h7)
  exact E.close_avoid hs hc hp hq fun D hD => E.bd_of hs hD hc fun A hA => hm A (Finset.mem_biUnion.2 ⟨D, hD, hA⟩)

end Two

end ThreeExtraEnds
