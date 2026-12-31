import OneHighRay.Close

/-!
# Boundary rays for the parts, without the rays orthogonal to `h`

`Pos`: the list `T` of the bases that miss `h`, on at most 26 rays, its decomposition, and the set `Z` of its at most two rays orthogonal to `h`.
`Pos.choose`: boundary rays outside `Z` for all parts, no two orthogonal, or one of two special kinds of lists (`Sole`, `Tough`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds ThreeExtraEnds
open NoFourfold (NoSquare)

namespace OneHighRay
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {S C : Finset (Finset V)} {P : Finset (Finset (Finset V))} {h : V} {Z : Finset V}

/-- At most eight bases leave a given ray outside them free (math-model 027c). -/
def Fixed8 (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  ∀ F ⊆ T, ∀ v, (∀ t ∈ F, v ∉ t) → F.card ≤ 8 → ∃ c : Set V, Ind G c ∧ v ∈ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c

/-- **The bases that miss `h`.** -/
structure Pos (G : SimpleGraph V) (T S : Finset (Finset V)) (P : Finset (Finset (Finset V))) (C : Finset (Finset V)) (h : V) (Z : Finset V) : Prop where
  set : Setting G T
  strict : Strict (baseGraph V) T S P C
  rays : (T.biUnion id).card ≤ 26
  miss : ∀ A ∈ T, h ∉ A
  mZ : ∀ w, w ∈ Z ↔ (∃ A ∈ T, w ∈ A) ∧ G.Adj h w
  Z2 : Z.card ≤ 2
  priv : ∀ z ∈ Z, ¬IsShared T z
  fix : Fixed8 G T
  nine : ∀ D ⊆ T, D.card = 9 → (∀ B ∈ D, Matchable (baseGraph V) (D.erase B)) → 5 ≤ (bd D).card

/-- Boundary rays outside `Z` for all parts. -/
def Good (G : SimpleGraph V) (P : Finset (Finset (Finset V))) (Z : Finset V) : Prop :=
  ∃ c : Set V, Ind G c ∧ (∀ z ∈ Z, z ∉ c) ∧ ∀ D ∈ P, ∃ v ∈ c, IsBoundary D v

/-- Among the rays of `X` three are not all joined to the same outside ray, if no outside ray is joined to all of `X`. -/
theorem triple (hG : NoSquare G) {X R : Finset V} (h3 : 3 ≤ X.card) (hR : ∀ z ∈ R, (X.filter fun u => G.Adj z u).card < X.card) :
    ∃ Y ⊆ X, Y.card = 3 ∧ ∀ z ∈ R, (Y.filter fun u => G.Adj z u).card ≤ 2 := by
  by_contra! hcon
  obtain ⟨a, b, d, ha, hb, hd, nab, nad, nbd⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < X.card)
  have key : ∀ c ∈ X, c ≠ a → c ≠ b → ∃ z ∈ R, G.Adj z a ∧ G.Adj z b ∧ G.Adj z c := fun c hc n1 n2 => by
    have e : ({a, b, c} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨a, b, c, nab, n1.symm, n2.symm, rfl⟩
    obtain ⟨z, hz, h⟩ := hcon {a, b, c} (by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption) e
    have : ({a, b, c} : Finset V).filter (fun u => G.Adj z u) = {a, b, c} := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have h' := Finset.filter_eq_self.1 this
    exact ⟨z, hz, h' a (by simp), h' b (by simp), h' c (by simp)⟩
  obtain ⟨z, hz, z1, z2, z3⟩ := key d hd nad.symm nbd.symm
  refine absurd (hR z hz) (not_lt.2 (Finset.card_le_card fun c hc => Finset.mem_filter.2 ⟨hc, ?_⟩))
  by_cases e1 : c = a
  · exact e1 ▸ z1
  by_cases e2 : c = b
  · exact e2 ▸ z2
  obtain ⟨w, -, w1, w2, w3⟩ := key c hc e1 e2
  by_cases e : z = w
  · exact e ▸ w3
  · exact (nosq hG e nab z1 z2 w1 w2).elim

theorem swap1 {a b c d : Prop} (h : a ∨ b ∨ c ∨ d) : b ∨ a ∨ c ∨ d := by tauto
theorem swap2 {a b c d : Prop} (h : a ∨ b ∨ c ∨ d) : a ∨ b ∨ d ∨ c := by tauto

namespace Pos
variable (E : Pos G T S P C h Z)
include E

theorem mem {D : Finset (Finset V)} (hD : D ∈ P) {A : Finset V} (hA : A ∈ D) : A ∈ T ∧ A ∉ S := Finset.mem_sdiff.1 ((E.strict.parts.part D hD).1 hA)

theorem subP : P.biUnion id ⊆ T := fun A hA => by
  obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA; exact (E.mem hD hA).1

/-- The list of the bases in the parts. -/
theorem listP : Setting G (P.biUnion id) := E.set.mono E.subP

theorem strictP : Strict (baseGraph V) (P.biUnion id) ∅ P ∅ where
  parts := (Exc.dec E.strict).toParts
  subC := by simp
  disjC := by simp
  cover := fun A hA _ => by
    obtain ⟨D, hD, hA⟩ := Finset.mem_biUnion.1 hA; exact Or.inl ⟨D, hD, hA⟩
  critical := E.strict.critical
  matched := matchable_empty _
  strict := fun X hX hn => by rw [Finset.subset_empty.1 hX] at hn; simp at hn

theorem disj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) {A B : Finset V} (hA : A ∈ D) (hB : B ∈ D') {v : V} (h1 : v ∈ A) (h2 : v ∈ B) : D = D' :=
  E.listP.disj E.strictP hD hD' hA hB h1 h2

theorem bdT {D : Finset (Finset V)} (hD : D ∈ P) {v : V} (hv : v ∈ bd D) : ∃ A ∈ T, v ∈ A := by
  obtain ⟨A, hA, h1⟩ := (mem_bd.1 hv).1; exact ⟨A, (E.mem hD hA).1, h1⟩

theorem dj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') : Dj (bd D) (bd D') := fun v h1 h2 => by
  obtain ⟨A, hA, v1⟩ := (mem_bd.1 h1).1
  obtain ⟨B, hB, v2⟩ := (mem_bd.1 h2).1
  exact n (E.disj hD hD' hA hB v1 v2)

theorem single {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : ∃ B, D = {B} ∧ B ∈ T ∧ bd D = B := by
  obtain ⟨B, hB, h2, h3, h4⟩ := E.listP.single1 E.strictP hD h1
  refine ⟨B, hB, E.subP h2, ?_⟩
  ext v
  refine ⟨fun hv => ?_, fun hv => mem_bd.2 (h4 v hv)⟩
  obtain ⟨A, hA, h⟩ := (mem_bd.1 hv).1
  rw [hB, Finset.mem_singleton] at hA; exact hA ▸ h

theorem sing {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : Cl G (bd D) := by
  obtain ⟨B, -, h2, h3⟩ := E.single hD h1
  rw [h3]; exact ⟨E.set.three B h2, E.set.plain.clique B h2⟩

theorem table {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card ≠ 1) :
    (D.card = 5 ∧ (bd D).card = 5 ∧ (D.biUnion id).card = 10) ∨ (D.card = 7 ∧ 5 ≤ (bd D).card ∧ 13 ≤ (D.biUnion id).card) ∨
      (D.card = 9 ∧ 5 ≤ (bd D).card ∧ 16 ≤ (D.biUnion id).card) ∨
      (11 ≤ D.card ∧ 1 ≤ (bd D).card ∧ 17 ≤ (D.biUnion id).card ∧ ((bd D).card ≠ 1 → 3 ≤ (bd D).card ∧ 18 ≤ (D.biUnion id).card)) := by
  have hT : D ⊆ T := fun A hA => (E.mem hD hA).1
  have r := E.set.card_rays hT
  have o := (E.strict.parts.part D hD).2
  have o' := o
  obtain ⟨k, hk⟩ := o'
  rcases E.set.table hT o (E.strict.critical D hD) h1 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have := E.nine D hT h.1 (E.strict.critical D hD)
    exact Or.inr (Or.inr (Or.inl ⟨h.1, this, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2, fun n => by omega⟩))

theorem hits {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card ≠ 1) {v : V} (hv : v ∉ D.biUnion id) :
    2 * ((bd D).filter fun u => G.Adj v u).card + 1 ≤ D.card := E.listP.hits E.strictP hD h1 hv

/-- The hits of a boundary ray of another part. -/
theorem hits' {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') (h1 : D'.card ≠ 1) {X : Finset V} (hX : X ⊆ bd D') {v : V} (hv : v ∈ bd D) :
    2 * (X.filter fun u => G.Adj v u).card + 1 ≤ D'.card := by
  have := E.hits hD' h1 (E.listP.bd_out E.strictP hD hD' n (mem_bd.1 hv))
  have := Finset.card_le_card (Finset.filter_subset_filter (fun u => G.Adj v u) hX)
  omega

theorem bd_of {D : Finset (Finset V)} (hD : D ∈ P) {c : Set V} (hc : Ind G c) (hm : ∀ A ∈ D, ∃ v ∈ A, v ∈ c) : ∃ v ∈ c, IsBoundary D v := by
  obtain ⟨v, h1, h2⟩ := E.listP.bd_of E.strictP hD hc hm; exact ⟨v, h2, h1⟩

/-- **The rays**: single bases, the other parts `N`. -/
theorem sums : ∃ O N : Finset (Finset (Finset V)), (∀ D, D ∈ O ↔ D ∈ P ∧ D.card = 1) ∧ (∀ D, D ∈ N ↔ D ∈ P ∧ D.card ≠ 1) ∧
    3 * O.card + ∑ D ∈ N, (D.biUnion id).card ≤ 26 ∧ ∑ D ∈ P, D.card = O.card + ∑ D ∈ N, D.card := by
  have split : ∀ f : Finset (Finset V) → ℕ, ∑ D ∈ P, f D = ∑ D ∈ P.filter (fun D => D.card = 1), f D + ∑ D ∈ P.filter (fun D => ¬D.card = 1), f D :=
    fun f => (Finset.sum_filter_add_sum_filter_not P _ f).symm
  refine ⟨P.filter fun D => D.card = 1, P.filter fun D => ¬D.card = 1, by simp, by simp, ?_, ?_⟩
  · have h1 := (E.listP.sum_rays (Exc.dec E.strict)).trans ((Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ E.subP)).trans E.rays)
    rw [split, Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    · exact h1
    · obtain ⟨hD, h2⟩ := Finset.mem_filter.1 hD
      obtain ⟨B, h3, h4, -⟩ := E.single hD h2
      rw [h3, Finset.singleton_biUnion]; exact E.set.three B h4
  · rw [split, Finset.sum_congr rfl (g := fun _ => 1) fun D hD => (Finset.mem_filter.1 hD).2]; simp

/-! ### The rays outside `Z` -/

omit E in
theorem av_card (D : Finset (Finset V)) : (bd D \ Z).card + (bd D ∩ Z).card = (bd D).card := Finset.card_sdiff_add_card_inter _ _

theorem zsum {R : Finset (Finset (Finset V))} (hR : R ⊆ P) : ∑ D ∈ R, (bd D ∩ Z).card ≤ 2 := by
  rw [← Finset.card_biUnion fun D hD D' hD' n => Finset.disjoint_left.2 fun v h1 h2 =>
    E.dj (hR hD) (hR hD') n v (Finset.mem_inter.1 h1).1 (Finset.mem_inter.1 h2).1]
  refine (Finset.card_le_card fun v hv => ?_).trans E.Z2
  obtain ⟨D, -, h⟩ := Finset.mem_biUnion.1 hv; exact (Finset.mem_inter.1 h).2

/-- A base that misses `h` has at most one ray orthogonal to `h`. -/
theorem one_hit {A : Finset V} (hA : A ∈ T) {u v : V} (hu : u ∈ A) (hv : v ∈ A) (h1 : u ∈ Z) (h2 : v ∈ Z) : u = v :=
  hit_le E.set.square (E.set.three A hA) (E.set.plain.clique A hA) (E.miss A hA) hu hv ((E.mZ u).1 h1).2 ((E.mZ v).1 h2).2

theorem zone {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : (bd D ∩ Z).card ≤ 1 := by
  obtain ⟨B, -, h2, h3⟩ := E.single hD h1
  rw [h3]
  exact Finset.card_le_one.2 fun u hu v hv => E.one_hit h2 (Finset.mem_inter.1 hu).1 (Finset.mem_inter.1 hv).1 (Finset.mem_inter.1 hu).2 (Finset.mem_inter.1 hv).2

/-- The parts of one base with a ray of `Z`, and the others: two or three allowed rays. -/
theorem av1 {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : 2 ≤ (bd D \ Z).card := by
  have := av_card (Z := Z) D; have := E.zone hD h1; have := (E.sing hD h1).1; omega

/-- At most eight bases in all parts. -/
theorem few (h8 : ∑ D ∈ P, D.card ≤ 8) : Good G P Z := by
  obtain ⟨c, h1, h2, h3⟩ := E.fix (P.biUnion id) E.subP h (fun A hA => E.miss A (E.subP hA)) (Finset.card_biUnion_le.trans h8)
  exact ⟨c, h1, fun z hz hzc => h1 h h2 z hzc ((E.mZ z).1 hz).2, fun D hD => E.bd_of hD h1 fun A hA => h3 A (Finset.mem_biUnion.2 ⟨D, hD, hA⟩)⟩

/-- A boundary ray `v` of `F` and at most eight bases in the other parts, none of them with a ray of `Z`. -/
theorem beside {F : Finset (Finset V)} (hF : F ∈ P) {v : V} (hv : v ∈ bd F) (hvZ : v ∉ Z) (h8 : ∑ D ∈ P.erase F, D.card ≤ 8)
    (hZ : ∀ D ∈ P.erase F, Disjoint (bd D) Z) : Good G P Z := by
  obtain ⟨A, hA, hvA⟩ := (mem_bd.1 hv).1
  obtain ⟨c, h1, h2, h3⟩ := E.fix ((P.erase F).biUnion id) (fun B hB => E.subP (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _) hB)) v
    (fun B hB hvB => by
      obtain ⟨D, hD, hB⟩ := Finset.mem_biUnion.1 hB
      obtain ⟨n, hD⟩ := Finset.mem_erase.1 hD
      exact n (E.disj hD hF hB hA hvB hvA)) (Finset.card_biUnion_le.trans h8)
  refine ⟨{w | w ∈ c ∧ w ∉ Z}, fun a ha b hb => h1 a ha.1 b hb.1, fun z hz h => h.2 hz, fun D hD => ?_⟩
  by_cases e : D = F
  · subst e; exact ⟨v, ⟨h2, hvZ⟩, mem_bd.1 hv⟩
  · have hD' := Finset.mem_erase.2 ⟨e, hD⟩
    obtain ⟨w, w1, w2⟩ := E.bd_of hD h1 fun A hA => h3 A (Finset.mem_biUnion.2 ⟨D, hD', hA⟩)
    exact ⟨w, ⟨w1, Finset.disjoint_left.1 (hZ D hD') (mem_bd.2 w2)⟩, w2⟩

/-- A row gives a choice. -/
theorem of_sets {c : Set V} (hc : Ind G c) (hZ : ∀ v ∈ c, v ∉ Z) (h1 : ∀ D ∈ P, ∃ v ∈ bd D \ Z, v ∈ c) : Good G P Z :=
  ⟨c, hc, fun z hz h => hZ z h hz, fun D hD => by
    obtain ⟨v, v1, v2⟩ := h1 D hD; exact ⟨v, v2, mem_bd.1 (Finset.mem_sdiff.1 v1).1⟩⟩

set_option maxHeartbeats 1000000 in
/-- **One larger part `F` with at least three boundary rays, and single bases, one of them with a ray of `Z`.** -/
theorem one_large {F : Finset (Finset V)} (hF : F ∈ P) (h1 : F.card ≠ 1) (hs : ∀ D ∈ P.erase F, D.card = 1) (h3 : (bd F).card ≠ 1)
    (hr : 3 * (P.erase F).card + (F.biUnion id).card ≤ 26) (hz : ∃ D ∈ P.erase F, ¬Disjoint (bd D) Z) :
    Good G P Z ∨ (F.card = 5 ∧ (P.erase F).card = 5) ∨ (F.card = 7 ∧ (P.erase F).card = 4 ∧ bd F ∩ Z = ∅) := by
  have hG := E.set.square
  have tF := E.table hF h1
  have mP : ∀ {D}, D ∈ P.erase F → D ∈ P ∧ D ≠ F := fun h => ⟨Finset.mem_of_mem_erase h, (Finset.mem_erase.1 h).1⟩
  have cl : ∀ {D}, D ∈ P.erase F → Cl G (bd D) := fun h => E.sing (mP h).1 (hs _ h)
  have dd : ∀ {D D'}, D ∈ P.erase F → D' ∈ P.erase F → D ≠ D' → Dj (bd D) (bd D') := fun h1 h2 n => E.dj (mP h1).1 (mP h2).1 n
  have a2 : ∀ {D}, D ∈ P.erase F → 2 ≤ (bd D \ Z).card := fun h => E.av1 (mP h).1 (hs _ h)
  have sd : ∀ {D : Finset (Finset V)}, bd D \ Z ⊆ bd D := fun {D} => Finset.sdiff_subset
  have dX : ∀ {D X}, D ∈ P.erase F → X ⊆ bd F → Dj (bd D) X := fun h hX v v1 v2 => E.dj (mP h).1 hF (mP h).2 v v1 (hX v2)
  set O₁ := (P.erase F).filter fun D => ¬Disjoint (bd D) Z with hO1
  have a3 : ∀ {D}, D ∈ P.erase F → D ∉ O₁ → 3 ≤ (bd D \ Z).card := fun {D} h h' => by
    have : Disjoint (bd D) Z := by by_contra n; exact h' (Finset.mem_filter.2 ⟨h, n⟩)
    rw [Finset.sdiff_eq_self_of_disjoint this]; exact (cl h).1.ge
  have z1 : O₁.card + (bd F ∩ Z).card ≤ 2 := by
    have k := E.zsum (R := insert F O₁) (Finset.insert_subset hF ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))
    rw [Finset.sum_insert (by simp [hO1])] at k
    have := Finset.card_nsmul_le_sum O₁ (fun D => (bd D ∩ Z).card) 1 fun D hD => by
      have := (Finset.mem_filter.1 hD).2
      rw [Finset.disjoint_iff_inter_eq_empty] at this
      exact Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 this)
    simp only [smul_eq_mul, mul_one] at this
    omega
  have z0 : 1 ≤ O₁.card := by
    obtain ⟨D, hD, h⟩ := hz; exact Finset.card_pos.2 ⟨D, Finset.mem_filter.2 ⟨hD, h⟩⟩
  have aF := av_card (Z := Z) F
  have b3 : 3 ≤ (bd F).card := by rcases tF with h | h | h | h <;> [omega; omega; omega; exact (h.2.2.2 h3).1]
  have pos : O₁.card ≤ (P.erase F).card := Finset.card_le_card (Finset.filter_subset (fun D => ¬Disjoint (bd D) Z) (P.erase F))
  have nz : ∀ {D : Finset (Finset V)} {X : Finset V} {v}, X ⊆ bd D \ Z → v ∈ X → v ∉ Z := fun h h' => (Finset.mem_sdiff.1 (h h')).2
  have capF : ∀ {D X}, D ∈ P.erase F → X ⊆ bd F → F.card = 5 ∨ X.card ≤ 2 → Cap G (bd D) X := fun {D X} hD hX hc z hz => by
    rcases hc with hc | hc
    · have := E.hits' (mP hD).1 hF (mP hD).2 h1 hX hz; omega
    · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hc
  -- three rays with the condition on hits
  have three : ∀ k : ℕ, k ≤ (bd F \ Z).card → 3 ≤ k → F.card < 2 * k + 1 → ∃ X ⊆ bd F \ Z, X.card = 3 ∧ ∀ {D}, D ∈ P.erase F → Cap G (bd D) X := fun k k1 k2 k3 => by
    obtain ⟨X, x1, x2, x3⟩ := triple hG (X := bd F \ Z) (R := (P.erase F).biUnion bd) (by omega) fun z hz => by
      obtain ⟨D, hD, hz⟩ := Finset.mem_biUnion.1 hz
      have := E.hits' (mP hD).1 hF (mP hD).2 h1 sd hz; omega
    exact ⟨X, x1, x2, fun {D} hD z hz => x3 z (Finset.mem_biUnion.2 ⟨D, hD, hz⟩)⟩
  have hcases : (P.erase F).card = 1 ∨ (P.erase F).card = 2 ∨ (P.erase F).card = 3 ∨ (P.erase F).card = 4 ∨ 5 ≤ (P.erase F).card := by omega
  rcases hcases with e | e | e | e | e
  · obtain ⟨K, hK⟩ := Finset.card_eq_one.1 e
    have mK : K ∈ P.erase F := by rw [hK]; simp
    obtain ⟨a, ha, b, hb, hab⟩ := free_pair hG (X := bd K \ Z) (Y := bd F \ Z) (a2 mK) (by omega)
    refine Or.inl (E.of_sets (ind_two hab) (by
      rintro v (rfl | rfl); exacts [(Finset.mem_sdiff.1 ha).2, (Finset.mem_sdiff.1 hb).2]) fun D hD => ?_)
    by_cases n : D = F
    · exact ⟨b, n ▸ hb, by simp⟩
    · have := Finset.mem_erase.2 ⟨n, hD⟩
      rw [hK, Finset.mem_singleton] at this; exact ⟨a, this ▸ ha, by simp⟩
  · obtain ⟨K, L, n, hK⟩ := Finset.card_eq_two.1 e
    have mK : K ∈ P.erase F := by rw [hK]; simp
    have mL : L ∈ P.erase F := by rw [hK]; simp
    obtain ⟨y, hy, a, ha, b, hb, n1, n2, n3⟩ := pick2 hG (cl mK).1 (cl mL).1 (cl mK).2 (cl mL).2 (dd mK mL n) (sd (D := K)) (sd (D := L)) (a2 mK) (a2 mL)
      (Y := bd F \ Z) (by omega) (fun y hy h => dX mK sd y h hy) (fun y hy h => dX mL sd y h hy)
    refine Or.inl (E.of_sets (ind_three n1 n2 n3) (by
      rintro v (rfl | rfl | rfl); exacts [(Finset.mem_sdiff.1 hy).2, (Finset.mem_sdiff.1 ha).2, (Finset.mem_sdiff.1 hb).2]) fun D hD => ?_)
    by_cases n : D = F
    · exact ⟨y, n ▸ hy, by simp⟩
    · have := Finset.mem_erase.2 ⟨n, hD⟩
      rw [hK] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [⟨a, ha, by simp⟩, ⟨b, hb, by simp⟩]
  · -- three single bases
    refine Or.inl ?_
    obtain ⟨X, x1, x2, x3⟩ := Finset.exists_subsuperset_card_eq (n := O₁.card) (Finset.filter_subset (fun D => ¬Disjoint (bd D) Z) (P.erase F)) le_rfl pos
    have fin : ∀ {K₁ K₂ K₃ : Finset (Finset V)} {X : Finset V}, P.erase F = {K₁, K₂, K₃} → X ⊆ bd F \ Z → (∃ c : Set V, Ind G c ∧
        (∀ v ∈ c, v ∈ bd K₁ \ Z ∨ v ∈ bd K₂ \ Z ∨ v ∈ bd K₃ \ Z ∨ v ∈ X) ∧ (∃ v ∈ bd K₁ \ Z, v ∈ c) ∧ (∃ v ∈ bd K₂ \ Z, v ∈ c) ∧ (∃ v ∈ bd K₃ \ Z, v ∈ c) ∧ ∃ v ∈ X, v ∈ c) → Good G P Z := by
      rintro K₁ K₂ K₃ X hK hX ⟨c, c1, c2, c3, c4, c5, v, v1, v2⟩
      refine E.of_sets c1 (fun v hv => ?_) fun D hD => ?_
      · rcases c2 v hv with h | h | h | h
        exacts [(Finset.mem_sdiff.1 h).2, (Finset.mem_sdiff.1 h).2, (Finset.mem_sdiff.1 h).2, nz hX h]
      · by_cases n : D = F
        · exact ⟨v, n ▸ hX v1, v2⟩
        · have := Finset.mem_erase.2 ⟨n, hD⟩
          rw [hK] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> assumption
    by_cases o : O₁.card = 1
    · obtain ⟨K₁, h1'⟩ := Finset.card_eq_one.1 o
      have m1 : K₁ ∈ P.erase F := (Finset.mem_filter.1 (show K₁ ∈ O₁ by rw [h1']; simp)).1
      obtain ⟨K₂, K₃, n23, h2'⟩ := Finset.card_eq_two.1 (show ((P.erase F).erase K₁).card = 2 by rw [Finset.card_erase_of_mem m1, e])
      obtain ⟨n2, m2⟩ := Finset.mem_erase.1 (show K₂ ∈ (P.erase F).erase K₁ by rw [h2']; simp)
      obtain ⟨n3, m3⟩ := Finset.mem_erase.1 (show K₃ ∈ (P.erase F).erase K₁ by rw [h2']; simp)
      obtain ⟨X, hX, hX2⟩ := Finset.exists_subset_card_eq (show 2 ≤ (bd F \ Z).card by omega)
      have hX' := hX.trans sd
      have q : ∀ {D}, D ∈ P.erase F → Cap G (bd D) X := fun h => capF h hX' (Or.inr hX2.le)
      exact fin (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) (by rw [← Finset.insert_erase m1, h2']) hX
        (row3 hG fitF (fun g => Rows.RowF.choice) (by norm_num) (cl m1) (cl m2) (cl m3) (dd m1 m2 n2.symm) (dd m1 m3 n3.symm) (dd m2 m3 n23) sd sd sd
          (a2 m1) (a3 m2 (by rw [h1']; simpa using n2)) (a3 m3 (by rw [h1']; simpa using n3)) hX2.ge (dX m1 hX') (dX m2 hX') (dX m3 hX') (q m1) (q m2) (q m3))
    · have o2 : O₁.card = 2 := by omega
      obtain ⟨K₁, K₂, n12, h1'⟩ := Finset.card_eq_two.1 o2
      have m1 : K₁ ∈ P.erase F := (Finset.mem_filter.1 (show K₁ ∈ O₁ by rw [h1']; simp)).1
      have m2 : K₂ ∈ P.erase F := (Finset.mem_filter.1 (show K₂ ∈ O₁ by rw [h1']; simp)).1
      obtain ⟨K₃, h2'⟩ := Finset.card_eq_one.1 (show (((P.erase F).erase K₁).erase K₂).card = 1 by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n12.symm, m2⟩), Finset.card_erase_of_mem m1, e])
      obtain ⟨n3, m3⟩ := Finset.mem_erase.1 (show K₃ ∈ ((P.erase F).erase K₁).erase K₂ by rw [h2']; simp)
      obtain ⟨n3', m3⟩ := Finset.mem_erase.1 m3
      obtain ⟨X, hX, hX2, q⟩ := three (bd F \ Z).card le_rfl (by omega) (by omega)
      have hX' := hX.trans sd
      exact fin (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) (by rw [← Finset.insert_erase m1, ← Finset.insert_erase (Finset.mem_erase.2 ⟨n12.symm, m2⟩), h2']) hX
        (rowA hG (cl m1) (cl m2) (cl m3) (dd m1 m2 n12) (dd m1 m3 n3'.symm) (dd m2 m3 n3.symm) sd sd sd
          (a2 m1) (a2 m2) (a3 m3 (by rw [h1']; simp [n3, n3'])) hX2.ge (dX m1 hX') (dX m2 hX') (dX m3 hX') (q m1) (q m2) (q m3))
  · -- four single bases
    have fin : ∀ {K₁ K₂ K₃ K₄ : Finset (Finset V)} {X : Finset V}, P.erase F = {K₁, K₂, K₃, K₄} → X ⊆ bd F \ Z → (∃ c : Set V, Ind G c ∧
        (∀ v ∈ c, v ∈ bd K₁ \ Z ∨ v ∈ bd K₂ \ Z ∨ v ∈ bd K₃ \ Z ∨ v ∈ bd K₄ \ Z ∨ v ∈ X) ∧ (∃ v ∈ bd K₁ \ Z, v ∈ c) ∧ (∃ v ∈ bd K₂ \ Z, v ∈ c) ∧ (∃ v ∈ bd K₃ \ Z, v ∈ c) ∧
          (∃ v ∈ bd K₄ \ Z, v ∈ c) ∧ ∃ v ∈ X, v ∈ c) → Good G P Z := by
      rintro K₁ K₂ K₃ K₄ X hK hX ⟨c, c1, c2, c3, c4, c5, c6, v, v1, v2⟩
      refine E.of_sets c1 (fun v hv => ?_) fun D hD => ?_
      · rcases c2 v hv with h | h | h | h | h
        exacts [(Finset.mem_sdiff.1 h).2, (Finset.mem_sdiff.1 h).2, (Finset.mem_sdiff.1 h).2, (Finset.mem_sdiff.1 h).2, nz hX h]
      · by_cases n : D = F
        · exact ⟨v, n ▸ hX v1, v2⟩
        · have := Finset.mem_erase.2 ⟨n, hD⟩
          rw [hK] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl <;> assumption
    have h57 : F.card = 5 ∨ F.card = 7 := by omega
    by_cases o : O₁.card = 1
    · refine Or.inl ?_
      obtain ⟨K₁, h1'⟩ := Finset.card_eq_one.1 o
      have m1 : K₁ ∈ P.erase F := (Finset.mem_filter.1 (show K₁ ∈ O₁ by rw [h1']; simp)).1
      obtain ⟨K₂, K₃, K₄, n23, n24, n34, h2'⟩ := Finset.card_eq_three.1 (show ((P.erase F).erase K₁).card = 3 by rw [Finset.card_erase_of_mem m1, e])
      obtain ⟨n2, m2⟩ := Finset.mem_erase.1 (show K₂ ∈ (P.erase F).erase K₁ by rw [h2']; simp)
      obtain ⟨n3, m3⟩ := Finset.mem_erase.1 (show K₃ ∈ (P.erase F).erase K₁ by rw [h2']; simp)
      obtain ⟨n4, m4⟩ := Finset.mem_erase.1 (show K₄ ∈ (P.erase F).erase K₁ by rw [h2']; simp)
      obtain ⟨X, hX, hX2, q⟩ := three (bd F \ Z).card le_rfl (by omega) (by omega)
      have hX' := hX.trans sd
      exact fin (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) (K₄ := K₄) (by rw [← Finset.insert_erase m1, h2']) hX
        (row4 hG fitT (fun g => Rows.RowT.choice) (by norm_num) (cl m1) (cl m2) (cl m3) (cl m4) (dd m1 m2 n2.symm) (dd m1 m3 n3.symm) (dd m1 m4 n4.symm)
          (dd m2 m3 n23) (dd m2 m4 n24) (dd m3 m4 n34) sd sd sd sd (a2 m1) (a3 m2 (by rw [h1']; simpa using n2)) (a3 m3 (by rw [h1']; simpa using n3))
          (a3 m4 (by rw [h1']; simpa using n4)) hX2.ge (dX m1 hX') (dX m2 hX') (dX m3 hX') (dX m4 hX') (q m1) (q m2) (q m3) (q m4))
    · have o2 : O₁.card = 2 := by omega
      have zF : bd F ∩ Z = ∅ := Finset.card_eq_zero.1 (by omega)
      rcases h57 with h5 | h7
      · refine Or.inl ?_
        obtain ⟨K₁, K₂, n12, h1'⟩ := Finset.card_eq_two.1 o2
        have m1 : K₁ ∈ P.erase F := (Finset.mem_filter.1 (show K₁ ∈ O₁ by rw [h1']; simp)).1
        have m2 : K₂ ∈ P.erase F := (Finset.mem_filter.1 (show K₂ ∈ O₁ by rw [h1']; simp)).1
        have m2' := Finset.mem_erase.2 ⟨n12.symm, m2⟩
        obtain ⟨K₃, K₄, n34, h2'⟩ := Finset.card_eq_two.1 (show (((P.erase F).erase K₁).erase K₂).card = 2 by
          rw [Finset.card_erase_of_mem m2', Finset.card_erase_of_mem m1, e])
        obtain ⟨n3, m3⟩ := Finset.mem_erase.1 (show K₃ ∈ ((P.erase F).erase K₁).erase K₂ by rw [h2']; simp)
        obtain ⟨n3', m3⟩ := Finset.mem_erase.1 m3
        obtain ⟨n4, m4⟩ := Finset.mem_erase.1 (show K₄ ∈ ((P.erase F).erase K₁).erase K₂ by rw [h2']; simp)
        obtain ⟨n4', m4⟩ := Finset.mem_erase.1 m4
        have q : ∀ {D}, D ∈ P.erase F → Cap G (bd D) (bd F \ Z) := fun h => capF h sd (Or.inl h5)
        exact fin (K₁ := K₁) (K₂ := K₂) (K₃ := K₃) (K₄ := K₄) (by rw [← Finset.insert_erase m1, ← Finset.insert_erase m2', h2']) subset_rfl
          (row4 hG fitB (fun g => Rows.RowB.choice) (by norm_num) (cl m1) (cl m2) (cl m3) (cl m4) (dd m1 m2 n12) (dd m1 m3 n3'.symm) (dd m1 m4 n4'.symm)
            (dd m2 m3 n3.symm) (dd m2 m4 n4.symm) (dd m3 m4 n34) sd sd sd sd (a2 m1) (a2 m2) (a3 m3 (by rw [h1']; simp [n3, n3'])) (a3 m4 (by rw [h1']; simp [n4, n4']))
            (by omega) (dX m1 sd) (dX m2 sd) (dX m3 sd) (dX m4 sd) (q m1) (q m2) (q m3) (q m4))
      · exact Or.inr (Or.inr ⟨h7, e, zF⟩)
  · exact Or.inr (Or.inl (by omega))

set_option maxHeartbeats 1000000 in
/-- **Two parts of five bases and two single bases** (a case that the text leaves out). -/
theorem two_two {F J K L : Finset (Finset V)} (hF : F ∈ P) (hJ : J ∈ P) (n : F ≠ J) (f5 : F.card = 5) (j5 : J.card = 5)
    (all : ∀ D ∈ P, D = F ∨ D = J ∨ D = K ∨ D = L) (hK : K ∈ P ∧ K ≠ F ∧ K ≠ J) (hL : L ∈ P ∧ L ≠ F ∧ L ≠ J) (nKL : K ≠ L) (k1 : K.card = 1) (l1 : L.card = 1)
    (hz : (bd L ∩ Z).card ≤ (bd K ∩ Z).card) (hz' : (bd J ∩ Z).card ≤ (bd F ∩ Z).card) : Good G P Z := by
  have hG := E.set.square
  have sd : ∀ {D : Finset (Finset V)}, bd D \ Z ⊆ bd D := fun {D} => Finset.sdiff_subset
  obtain ⟨kP, kF, kJ⟩ := hK
  obtain ⟨lP, lF, lJ⟩ := hL
  have z4 : (bd F ∩ Z).card + (bd J ∩ Z).card + (bd K ∩ Z).card + (bd L ∩ Z).card ≤ 2 := by
    have := E.zsum (R := {F, J, K, L}) (by intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD; rcases hD with rfl | rfl | rfl | rfl <;> assumption)
    rwa [Finset.sum_insert (by simp [n, kF.symm, lF.symm]), Finset.sum_insert (by simp [kJ.symm, lJ.symm]), Finset.sum_pair nKL, ← add_assoc, ← add_assoc] at this
  have aF := av_card (Z := Z) F
  have aJ := av_card (Z := Z) J
  have aK := av_card (Z := Z) K
  have aL := av_card (Z := Z) L
  have bF : (bd F).card = 5 := by rcases E.table hF (by omega) with h | h | h | h <;> omega
  have bJ : (bd J).card = 5 := by rcases E.table hJ (by omega) with h | h | h | h <;> omega
  have cK := E.sing kP k1
  have cL := E.sing lP l1
  have k3 := cK.1
  have l3 := cL.1
  have cap : ∀ {D D'}, D ∈ P → D' ∈ P → D ≠ D' → D'.card = 5 → ∀ {Y}, Y ⊆ bd D → Cap G Y (bd D' \ Z) := fun hD hD' nD h5 Y hY z hz => by
    have := E.hits' hD hD' nD (by omega) sd (hY hz); omega
  have djs : ∀ {D D'}, D ∈ P → D' ∈ P → D ≠ D' → Dj (bd D) (bd D' \ Z) := fun hD hD' nD v v1 v2 => E.dj hD hD' nD v v1 (sd v2)
  have fin : ∀ {X Y : Finset V}, ((X = bd F \ Z ∧ Y = bd J \ Z) ∨ (X = bd J \ Z ∧ Y = bd F \ Z)) → (∃ c : Set V, Ind G c ∧ (∀ v ∈ c, v ∈ bd L \ Z ∨ v ∈ bd K \ Z ∨ v ∈ X ∨ v ∈ Y) ∧
      (∃ v ∈ bd L \ Z, v ∈ c) ∧ (∃ v ∈ bd K \ Z, v ∈ c) ∧ (∃ v ∈ X, v ∈ c) ∧ ∃ v ∈ Y, v ∈ c) → Good G P Z := by
    rintro X Y hXY ⟨c, c1, c2, c3, c4, c5, c6⟩
    refine E.of_sets c1 (fun v hv => ?_) fun D hD => ?_
    · rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c2 v hv with h | h | h | h <;> exact (Finset.mem_sdiff.1 h).2
    · rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases all D hD with rfl | rfl | rfl | rfl <;> assumption
  have dLK := E.dj lP kP nKL.symm
  have dKL := E.dj kP lP nKL
  have z1 := E.zone kP (k1)
  by_cases o1 : (bd L ∩ Z).card = 1
  · -- 2, 2 | 5, 5
    have r := row2 hG fitC (fun g => Rows.RowC.choice) (by norm_num) (by norm_num) cL cK dLK (sd (D := L)) (sd (D := K)) (by omega) (by omega)
        (X := bd F \ Z) (Y := bd J \ Z) (by omega) (by omega)
      (djs lP hF lF) (djs kP hF kF) (djs lP hJ lJ) (djs kP hJ kJ) (fun v v1 v2 => E.dj hF hJ n v (sd v1) (sd v2))
      (cap lP hF lF f5 subset_rfl) (cap kP hF kF f5 subset_rfl) (cap hJ hF n.symm f5 sd) (cap lP hJ lJ j5 subset_rfl) (cap kP hJ kJ j5 subset_rfl) (cap hF hJ n j5 sd)
    exact fin (Or.inl ⟨rfl, rfl⟩) r
  by_cases o2 : (bd K ∩ Z).card = 1
  · -- 2, 3 | 4, 5
    obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := row2 hG fitD (fun g => Rows.RowD.choice) (by norm_num) (by norm_num) cK cL dKL (sd (D := K)) (sd (D := L)) (by omega) (by omega)
      (X := bd F \ Z) (Y := bd J \ Z) (by omega) (by omega)
      (djs kP hF kF) (djs lP hF lF) (djs kP hJ kJ) (djs lP hJ lJ) (fun v v1 v2 => E.dj hF hJ n v (sd v1) (sd v2))
      (cap kP hF kF f5 subset_rfl) (cap lP hF lF f5 subset_rfl) (cap hJ hF n.symm f5 sd) (cap kP hJ kJ j5 subset_rfl) (cap lP hJ lJ j5 subset_rfl) (cap hF hJ n j5 sd)
    exact fin (Or.inl ⟨rfl, rfl⟩) ⟨c, c1, fun v hv => by have := c2 v hv; tauto, c4, c3, c5, c6⟩
  · -- 3, 3 | 4, 2
    have r := row2 hG fitK (fun g => Rows.RowK.choice) (by norm_num) (by norm_num) cL cK dLK (sd (D := L)) (sd (D := K)) (by omega) (by omega)
        (X := bd J \ Z) (Y := bd F \ Z) (by omega) (by omega)
      (djs lP hJ lJ) (djs kP hJ kJ) (djs lP hF lF) (djs kP hF kF) (fun v v1 v2 => E.dj hF hJ n v (sd v2) (sd v1))
      (cap lP hJ lJ j5 subset_rfl) (cap kP hJ kJ j5 subset_rfl) (cap hF hJ n j5 sd) (cap lP hF lF f5 subset_rfl) (cap kP hF kF f5 subset_rfl) (cap hJ hF n.symm f5 sd)
    exact fin (Or.inr ⟨rfl, rfl⟩) r

set_option maxHeartbeats 1000000 in
/-- **Two larger parts.** -/
theorem two_large {F J : Finset (Finset V)} (hF : F ∈ P) (hJ : J ∈ P) (n : F ≠ J) (f1 : F.card ≠ 1) (j1 : J.card ≠ 1)
    (hs : ∀ D ∈ (P.erase F).erase J, D.card = 1) (hr : 3 * ((P.erase F).erase J).card + (F.biUnion id).card + (J.biUnion id).card ≤ 26) (hle : F.card ≤ J.card) :
    Good G P Z := by
  have hG := E.set.square
  have tF := E.table hF f1
  have tJ := E.table hJ j1
  have aF := av_card (Z := Z) F
  have aJ := av_card (Z := Z) J
  have sd : ∀ {D : Finset (Finset V)}, bd D \ Z ⊆ bd D := fun {D} => Finset.sdiff_subset
  have mP : ∀ {D}, D ∈ (P.erase F).erase J → D ∈ P ∧ D ≠ F ∧ D ≠ J := fun h =>
    ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h), (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1, (Finset.mem_erase.1 h).1⟩
  have cl : ∀ {D}, D ∈ (P.erase F).erase J → Cl G (bd D) := fun h => E.sing (mP h).1 (hs _ h)
  have a2 : ∀ {D}, D ∈ (P.erase F).erase J → 2 ≤ (bd D \ Z).card := fun h => E.av1 (mP h).1 (hs _ h)
  have dFJ := E.dj hF hJ n
  have hc : ((P.erase F).erase J).card = 0 ∨ ((P.erase F).erase J).card = 1 ∨ ((P.erase F).erase J).card = 2 := by omega
  have all : ∀ D ∈ P, D = F ∨ D = J ∨ D ∈ (P.erase F).erase J := fun D hD => by
    by_cases h1 : D = F
    · exact Or.inl h1
    by_cases h2 : D = J
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hD⟩⟩))
  have zFJ : (bd F ∩ Z).card + (bd J ∩ Z).card ≤ 2 := by
    have := E.zsum (R := {F, J}) (by intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD; rcases hD with rfl | rfl <;> assumption)
    rwa [Finset.sum_pair n] at this
  rcases hc with e | e | e
  · obtain ⟨a, ha, b, hb, hab⟩ := free_pair hG (X := bd F \ Z) (Y := bd J \ Z) (by omega) (by omega)
    refine E.of_sets (ind_two hab) (by rintro v (rfl | rfl); exacts [(Finset.mem_sdiff.1 ha).2, (Finset.mem_sdiff.1 hb).2]) fun D hD => ?_
    rw [Finset.card_eq_zero.1 e] at all
    rcases all D hD with rfl | rfl | h
    exacts [⟨a, ha, by simp⟩, ⟨b, hb, by simp⟩, absurd h (by simp)]
  · obtain ⟨K, hK⟩ := Finset.card_eq_one.1 e
    have mK : K ∈ (P.erase F).erase J := by rw [hK]; simp
    obtain ⟨kP, kF, kJ⟩ := mP mK
    have z3 : (bd F ∩ Z).card + (bd J ∩ Z).card + (bd K ∩ Z).card ≤ 2 := by
      have := E.zsum (R := {F, J, K}) (by intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD; rcases hD with rfl | rfl | rfl <;> assumption)
      rwa [Finset.sum_insert (by simp [n, kF.symm]), Finset.sum_pair kJ.symm, ← add_assoc] at this
    have aK := av_card (Z := Z) K
    have cK := cl mK
    have fin : ∀ a ∈ bd F \ Z, ∀ b ∈ bd J \ Z, ∀ k ∈ bd K \ Z, ¬G.Adj a b → ¬G.Adj a k → ¬G.Adj b k → Good G P Z := fun a ha b hb k hk n1 n2 n3 => by
      refine E.of_sets (ind_three n1 n2 n3) (by
        rintro v (rfl | rfl | rfl); exacts [(Finset.mem_sdiff.1 ha).2, (Finset.mem_sdiff.1 hb).2, (Finset.mem_sdiff.1 hk).2]) fun D hD => ?_
      rcases all D hD with rfl | rfl | h
      · exact ⟨a, ha, by simp⟩
      · exact ⟨b, hb, by simp⟩
      · rw [hK, Finset.mem_singleton] at h; exact ⟨k, h ▸ hk, by simp⟩
    have hit : ∀ {D}, D ∈ P → D ≠ K → ∀ v ∈ bd D, ((bd K).filter fun u => G.Adj v u).card ≤ 1 := fun {D} hD nD v hv =>
      Finset.card_le_one.2 fun a ha b hb => hit_le hG cK.1 cK.2 (E.dj hD kP nD v hv) (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1
        (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    have hF5 : F.card = 5 := by omega
    by_cases kz : (bd K ∩ Z).card = 0
    · obtain ⟨a, ha, b, hb, hab⟩ := free_pair hG (X := bd F \ Z) (Y := bd J \ Z) (by omega) (by omega)
      have k3 : bd K \ Z = bd K := Finset.eq_of_subset_of_card_le sd (by omega)
      obtain ⟨k, hk, k1, k2⟩ : ∃ k ∈ bd K, ¬G.Adj a k ∧ ¬G.Adj b k := by
        by_contra! hcon
        have h1 : bd K ⊆ ((bd K).filter fun u => G.Adj a u) ∪ ((bd K).filter fun u => G.Adj b u) := fun k hk => by
          by_cases g : G.Adj a k
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, g⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, hcon k hk g⟩)
        have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        have := hit hF kF.symm a (sd ha)
        have := hit hJ kJ.symm b (sd hb)
        have := cK.1
        omega
      exact fin a ha b hb k (by rw [k3]; exact hk) hab k1 k2
    · have kz1 := E.zone kP (hs K mK)
      obtain ⟨k, k', nk, hkk⟩ := Finset.card_eq_two.1 (show (bd K \ Z).card = 2 by have := cK.1; omega)
      have mk : k ∈ bd K \ Z := by rw [hkk]; simp
      have mk' : k' ∈ bd K \ Z := by rw [hkk]; simp
      -- one of the two hits at most half of the other part
      obtain ⟨u, hu, u2⟩ : ∃ u ∈ bd K \ Z, 2 ≤ ((bd J \ Z).filter fun v => ¬G.Adj u v).card := by
        have s1 := Finset.card_filter_add_card_filter_not (s := bd J \ Z) (fun v => G.Adj k v)
        have s2 := Finset.card_filter_add_card_filter_not (s := bd J \ Z) (fun v => G.Adj k' v)
        have s3 : ((bd J \ Z).filter fun v => G.Adj k v).card + ((bd J \ Z).filter fun v => G.Adj k' v).card ≤ (bd J \ Z).card := by
          rw [← Finset.card_union_of_disjoint]
          · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
            obtain ⟨v1, v2⟩ := Finset.mem_filter.1 h1
            have v3 := (Finset.mem_filter.1 h2).2
            exact nk (hit_le hG cK.1 cK.2 (E.dj hJ kP kJ.symm v (sd v1)) (sd mk) (sd mk') v2.symm v3.symm)
        by_cases g : 2 ≤ ((bd J \ Z).filter fun v => ¬G.Adj k v).card
        · exact ⟨k, mk, g⟩
        · exact ⟨k', mk', by omega⟩
      have h1 := E.hits' kP hF kF f1 (sd (D := F)) (sd hu)
      have h2 := Finset.card_filter_add_card_filter_not (s := bd F \ Z) (fun v => G.Adj u v)
      obtain ⟨a, ha, b, hb, hab⟩ := free_pair hG (X := (bd F \ Z).filter fun v => ¬G.Adj u v) (Y := (bd J \ Z).filter fun v => ¬G.Adj u v) (by omega) u2
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      exact fin a a1 b b1 u hu hab (fun g => a2 g.symm) fun g => b2 g.symm
  · -- two parts of five bases and two single bases
    have hF5 : F.card = 5 := by omega
    have hJ5 : J.card = 5 := by omega
    obtain ⟨K, L, nKL, hK⟩ := Finset.card_eq_two.1 e
    have key := fun (K L : Finset (Finset V)) nKL (mK : K ∈ (P.erase F).erase J) (mL : L ∈ (P.erase F).erase J) (F' J' : Finset (Finset V)) all hz hF hJ n f5 j5 hK hL hz' =>
      E.two_two (F := F') (J := J') (K := K) (L := L) hF hJ n f5 j5 all hK hL nKL (hs K mK) (hs L mL) hz hz'
    have mK : K ∈ (P.erase F).erase J := by rw [hK]; simp
    have mL : L ∈ (P.erase F).erase J := by rw [hK]; simp
    have all' : ∀ D ∈ P, D = F ∨ D = J ∨ D = K ∨ D = L := fun D hD => by
      have := all D hD; rw [hK] at this; simpa using this
    rcases le_total (bd L ∩ Z).card (bd K ∩ Z).card with h1 | h1 <;> rcases le_total (bd J ∩ Z).card (bd F ∩ Z).card with h2 | h2
    · exact key K L nKL mK mL F J all' h1 hF hJ n hF5 hJ5 (mP mK) (mP mL) h2
    · exact key K L nKL mK mL J F (fun D hD => swap1 (all' D hD)) h1 hJ hF n.symm hJ5 hF5 ⟨(mP mK).1, (mP mK).2.symm⟩ ⟨(mP mL).1, (mP mL).2.symm⟩ h2
    · exact key L K nKL.symm mL mK F J (fun D hD => swap2 (all' D hD)) h1 hF hJ n hF5 hJ5 (mP mL) (mP mK) h2
    · exact key L K nKL.symm mL mK J F (fun D hD => swap1 (swap2 (all' D hD))) h1 hJ hF n.symm hJ5 hF5 ⟨(mP mL).1, (mP mL).2.symm⟩ ⟨(mP mK).1, (mP mK).2.symm⟩ h2

/-- One part `F` of at least eleven bases with only one boundary ray, single bases beside it. -/
def Sole (P : Finset (Finset (Finset V))) : Prop := ∃ F ∈ P, 11 ≤ F.card ∧ (bd F).card = 1 ∧ ∀ D ∈ P.erase F, D.card = 1

/-- A part `F` of five bases and five single bases, or of seven bases and four single bases; one of the single bases, in the second case two of them,
have a ray of `Z`. -/
def Tough (P : Finset (Finset (Finset V))) (Z : Finset V) : Prop := ∃ F ∈ P, (∀ D ∈ P.erase F, D.card = 1) ∧ (∃ D ∈ P.erase F, ¬Disjoint (bd D) Z) ∧
  ((F.card = 5 ∧ (P.erase F).card = 5) ∨ (F.card = 7 ∧ (P.erase F).card = 4 ∧ bd F ∩ Z = ∅))

/-- **The choice**, but for two kinds of lists. -/
theorem choose : Good G P Z ∨ Sole P ∨ Tough P Z := by
  obtain ⟨O, N, mO, mN, hr, hsum⟩ := E.sums
  have tN := fun D (hD : D ∈ N) => E.table ((mN D).1 hD).1 ((mN D).1 hD).2
  have rest : ∀ D ∈ P, D ∉ N → D ∈ O := fun D hD h1 => (mO D).2 ⟨hD, by by_contra h2; exact h1 ((mN D).2 ⟨hD, h2⟩)⟩
  have hN2 : N.card ≤ 2 := by
    have := Finset.card_nsmul_le_sum N (fun D => (D.biUnion id).card) 10 fun D hD => by have := tN D hD; omega
    rw [smul_eq_mul] at this; omega
  have hc : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 := by omega
  rcases hc with e | e | e
  · rw [Finset.card_eq_zero.1 e, Finset.sum_empty] at hr hsum
    exact Or.inl (E.few (by omega))
  · obtain ⟨F, hN⟩ := Finset.card_eq_one.1 e
    obtain ⟨hF, f1⟩ := (mN F).1 (by rw [hN]; simp)
    rw [hN, Finset.sum_singleton] at hr hsum
    have hO : P.erase F = O := by
      ext D
      rw [Finset.mem_erase]
      refine ⟨fun ⟨n, hD⟩ => rest D hD (by rw [hN]; simpa using n), fun hD => ⟨?_, ((mO D).1 hD).1⟩⟩
      rintro rfl; exact f1 ((mO D).1 hD).2
    have hs : ∀ D ∈ P.erase F, D.card = 1 := fun D hD => ((mO D).1 (hO ▸ hD)).2
    have tF := E.table hF f1
    by_cases b1 : (bd F).card = 1
    · exact Or.inr (Or.inl ⟨F, hF, by omega, b1, hs⟩)
    by_cases hz : ∃ D ∈ P.erase F, ¬Disjoint (bd D) Z
    · rcases E.one_large hF f1 hs b1 (by rw [hO]; exact hr) hz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨F, hF, hs, hz, h⟩)
    · push Not at hz
      have aF := av_card (Z := Z) F
      have k := Finset.card_le_card (Finset.inter_subset_right (s₁ := bd F) (s₂ := Z))
      have := E.Z2
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (bd F \ Z).card by rcases tF with h | h | h | h <;> [omega; omega; omega; (have := h.2.2.2 b1; omega)])
      obtain ⟨v1, v2⟩ := Finset.mem_sdiff.1 hv
      refine Or.inl (E.beside hF v1 v2 ?_ hz)
      rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul, mul_one, hO]
      omega
  · obtain ⟨F, J, n, hN⟩ := Finset.card_eq_two.1 e
    obtain ⟨hF, f1⟩ := (mN F).1 (by rw [hN]; simp)
    obtain ⟨hJ, j1⟩ := (mN J).1 (by rw [hN]; simp)
    rw [hN, Finset.sum_pair n] at hr
    have hO : (P.erase F).erase J = O := by
      ext D
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun ⟨n2, n1, hD⟩ => rest D hD (by rw [hN]; simp [n1, n2]), fun hD => ⟨?_, ?_, ((mO D).1 hD).1⟩⟩
      · rintro rfl; exact j1 ((mO D).1 hD).2
      · rintro rfl; exact f1 ((mO D).1 hD).2
    have hs : ∀ D ∈ (P.erase F).erase J, D.card = 1 := fun D hD => ((mO D).1 (hO ▸ hD)).2
    refine Or.inl ?_
    rcases le_total F.card J.card with h | h
    · exact E.two_large hF hJ n f1 j1 hs (by rw [hO]; omega) h
    · have e' : (P.erase J).erase F = (P.erase F).erase J := Finset.erase_right_comm
      exact E.two_large hJ hF n.symm j1 f1 (by rw [e']; exact hs) (by rw [e', hO]; omega) h

end Pos

end OneHighRay
