import SecondSphere.Six

/-! # Two choices, `h` marks one base: the two directions (052h, sections 3 and 4) -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace SecondSphere
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {B B' : Finset V}

/-- Case 2 with `τ = 1`: the edge `h h'` of the second sphere, `B` the only base with the mark `h'`, `B'` the only one with the mark `h`. -/
structure Swap (G : SimpleGraph V) (x : V) (B B' : Finset V) (h h' : V) : Prop where
  K : Spec G x B
  K' : Spec G x B'
  mB : Mark G x h' B
  mB' : Mark G x h B'
  e : G.Adj h h'

section
variable {h h' : V}

lemma Swap.symm (S : Swap G x B B' h h') : Swap G x B' B h' h := ⟨S.K', S.K, S.mB', S.mB, S.e.symm⟩

lemma Swap.ne (H : Sys G) (S : Swap G x B B' h h') : B ≠ B' := by
  intro e; exact S.e.ne (H.mark S.mB' (e ▸ S.mB))

/-- The group of `h'` is the single base `B'`. -/
lemma Swap.grp_h (H : Sys G) (S : Swap G x B B' h h') : grp G x B h' = {B'} := by
  ext t; rw [mem_grp, Finset.mem_singleton]
  constructor
  · rintro ⟨-, tB, m, hm, a⟩
    obtain rfl := matching H.h4 H.nr S.mB.s hm.s S.mB'.s a.symm S.e.symm
    exact S.K'.uni m t S.mB'.mem hm
  · rintro rfl; exact ⟨S.mB'.un, (S.ne H).symm, h, S.mB', S.e⟩

/-- No mark is joined to a choice in `B` and to one in `B'`. -/
lemma Swap.cross (H : Sys G) (S : Swap G x B B' h h') {M y z : V} (sM : M ∈ second G x) (Mh : M ≠ h) (Mh' : M ≠ h') (yB : y ∈ B) (yh : y ≠ h') (zB : z ∈ B') (zh : z ≠ h)
    (a : G.Adj M y) (b : G.Adj M z) : False := by
  have fy := H.rest S.mB yB yh
  have fz := H.rest S.mB' zB zh
  exact H.pent b fz.2.symm S.e fy.2 a.symm Mh Mh' (sf S.mB.s fz.1).symm (fun e => H.no_third S.mB'.s S.mB.s S.e fz.1 fz.2.symm (e ▸ fy.2.symm)) (sf S.mB'.s fy.1)

/-- A base of the group of a choice in `B'` remains in the other direction. -/
lemma Swap.grp_rem (H : Sys G) (S : Swap G x B B' h h') {z : V} (zB : z ∈ B') (zh : z ≠ h) : grp G x B' z ⊆ Rem G x B := by
  intro t ht
  obtain ⟨ut, tB', M, hM, a⟩ := mem_grp.1 ht
  have tB : t ≠ B := by
    rintro rfl
    obtain rfl := H.mark hM S.mB
    exact S.e.ne (H.mark S.mB' ⟨S.mB'.un, hM.s, H.two S.mB'.un S.mB'.mem zB zh.symm S.e.symm a⟩)
  have Mh : M ≠ h := fun e => tB' (S.K'.uni M t (e ▸ S.mB'.mem) hM)
  have Mh' : M ≠ h' := fun e => tB (S.K.uni M t (e ▸ S.mB.mem) hM)
  refine mem_Rem.2 ⟨ut, tB, fun m hm b bB c => ?_⟩
  obtain rfl := H.mark hm hM
  by_cases e : b = h'
  · subst e; exact Mh (matching H.h4 H.nr S.mB.s hm.s S.mB'.s c.symm S.e.symm)
  · exact S.cross H hm.s Mh Mh' bB e zB zh c a

lemma Swap.rem_cases (H : Sys G) (S : Swap G x B B' h h') {z1 z2 : V} (hB : B' = {z1, z2, h}) {t : Finset V} (ht : t ∈ Rem G x B) :
    t ∈ grp G x B' z1 ∪ grp G x B' z2 ∨ t ∈ Rem G x B' := by
  obtain ⟨ut, tB, no⟩ := mem_Rem.1 ht
  have tB' : t ≠ B' := by rintro rfl; exact no h S.mB' h' S.mB.mem S.e
  by_cases r : t ∈ Rem G x B'
  · exact .inr r
  rw [mem_Rem] at r; push Not at r
  obtain ⟨m, hm, b, bB, a⟩ := r ut tB'
  rw [hB] at bB; simp only [Finset.mem_insert, Finset.mem_singleton] at bB
  left; rw [Finset.mem_union, mem_grp, mem_grp]
  rcases bB with rfl | rfl | rfl
  · exact .inl ⟨ut, tB', m, hm, a⟩
  · exact .inr ⟨ut, tB', m, hm, a⟩
  · obtain rfl := matching H.h4 H.nr S.mB'.s hm.s S.mB.s a.symm S.e
    exact absurd (S.K.uni m t S.mB.mem hm) tB

lemma Sys.grp_disj (H : Sys G) (K : Spec G x B) {b b' : V} (hb : b ∈ B) (hb' : b' ∈ B) (ne : b ≠ b') : Disjoint (grp G x B b) (grp G x B b') :=
  Finset.disjoint_left.2 fun t h h' => by
    obtain ⟨-, tB, m, hm, a⟩ := mem_grp.1 h
    obtain ⟨-, -, m', hm', a'⟩ := mem_grp.1 h'
    obtain rfl := H.mark hm hm'
    exact ne (H.uniq K (K.nB hm tB) a a' hb hb')

variable {y z : V} {t t' : Finset V} {R R' : V}

/-- **Blocking between single-base marks cannot go in both directions.** -/
lemma no_mutual (H : Sys G) (O : One G x B y t R) (O' : One G x B' z t' R') (h1 : Blk G R' t' R t) (h2 : Blk G R t R' t') (ne : R ≠ R') : False := by
  obtain ⟨u, ut, uR, a, un⟩ := h1
  obtain ⟨u', ut', uR', a', un'⟩ := h2
  exact un (H.sq (H.rest O.mR ut uR).2 a a' (H.rest O'.mR ut' uR').2 ne ▸ ut')

/-- If no base remains in both directions and only two remain in the second one. -/
lemma Swap.uneven (H : Sys G) (S : Swap G x B B' h h') {z1 z2 : V} (hB : B' = {z1, z2, h}) (O : One G x B y t R) (O' : One G x B' z1 t' R')
    (hr : Rem G x B ⊆ grp G x B' z1 ∪ grp G x B' z2) (c : (Rem G x B').card = 2) (yh : y ≠ h') : False := by
  have tr : t ∈ Rem G x B' := S.symm.grp_rem H O.yB yh (mem_grp.2 ⟨O.mR.un, O.tB, R, O.mR, O.adj⟩)
  obtain ⟨sA, A, sC, C, P⟩ := rem_two_of S.K' c
  -- `R` blocks at `t'`
  have b1 : Blk G R t R' t' := by
    rcases P.all t tr with rfl | rfl
    · rw [H.mark O.mR P.mA]; exact H.blkA S.K' O' P
    · rw [H.mark O.mR P.mC]; exact H.blkA S.K' O' P.symm
  have key : ∀ s A u, s ∈ Rem G x B → Mark G x A s → u ∈ t → u ≠ R → G.Adj A u → u ∉ s → G.Adj A z2 := by
    intro s A u hs hA ut uR a us
    rcases Finset.mem_union.1 (hr hs) with g | g
    · rw [O'.grp_eq H, Finset.mem_singleton] at g
      subst g
      obtain rfl := H.mark hA O'.mR
      exact (no_mutual H O O' ⟨u, ut, uR, a, us⟩ b1 (rem_ne O hs hA).symm).elim
    · obtain ⟨-, -, m, hm, a'⟩ := mem_grp.1 g
      rwa [H.mark hA hm]
  obtain ⟨u, v, s, A, s', C, ut, vt, uv, uR, vR, hs, hs', ne, hA, hC, a, us, b, vs, n⟩ := H.pair S.K O
  exact n z2 (key s A u hs hA ut uR a us).symm (key s' C v hs' hC vt vR b vs).symm

/-- Three remaining bases with the marks `A1`, `A2`, `E`: which pairs block opposite alternatives. -/
lemma Sys.three (H : Sys G) (K : Spec G x B) (O : One G x B y t R) {s1 s2 s0 : Finset V} {A1 A2 E : V} (h1 : Mark G x A1 s1) (h2 : Mark G x A2 s2) (h0 : Mark G x E s0)
    (all : ∀ s ∈ Rem G x B, s = s1 ∨ s = s2 ∨ s = s0) :
    (Blk G A1 s1 R t ∧ Blk G A2 s2 R t ∧ NoCN G A1 A2) ∨ (Blk G A1 s1 R t ∧ Blk G E s0 R t ∧ NoCN G E A1) ∨ (Blk G A2 s2 R t ∧ Blk G E s0 R t ∧ NoCN G E A2) := by
  obtain ⟨u, v, s, A, s', C, ut, vt, uv, uR, vR, hs, hs', ne, hA, hC, a, us, b, vs, n⟩ := H.pair K O
  have p : Blk G A s R t := ⟨u, ut, uR, a, us⟩
  have q : Blk G C s' R t := ⟨v, vt, vR, b, vs⟩
  rcases all s hs with rfl | rfl | rfl <;> rcases all s' hs' with rfl | rfl | rfl
  · exact absurd rfl ne
  · rw [H.mark h1 hA, H.mark h2 hC]; exact .inl ⟨p, q, n⟩
  · rw [H.mark h1 hA, H.mark h0 hC]; exact .inr (.inl ⟨p, q, n.symm⟩)
  · rw [H.mark h1 hC, H.mark h2 hA]; exact .inl ⟨q, p, n.symm⟩
  · exact absurd rfl ne
  · rw [H.mark h2 hA, H.mark h0 hC]; exact .inr (.inr ⟨p, q, n.symm⟩)
  · rw [H.mark h1 hC, H.mark h0 hA]; exact .inr (.inl ⟨q, p, n⟩)
  · rw [H.mark h2 hC, H.mark h0 hA]; exact .inr (.inr ⟨q, p, n⟩)
  · exact absurd rfl ne

lemma blk_cn (H : Sys G) (O : One G x B y t R) {A : V} {s : Finset V} (h : Blk G A s R t) (n : NoCN G A R) : False := by
  obtain ⟨u, ut, uR, a, -⟩ := h
  exact n u a.symm (H.rest O.mR ut uR).2.symm

/-- **Two choices and `τ = 1` need more than seven untouched bases.** -/
theorem Swap.eight (H : Sys G) (S : Swap G x B B' h h') (hD : (unt G x).card ≤ 7) : False := by
  obtain ⟨y1, y2, hB, h12, h13, h23⟩ := triple S.K.un S.mB.mem
  obtain ⟨z1, z2, hB', k12, k13, k23⟩ := triple S.K'.un S.mB'.mem
  have m1 : y1 ∈ B := by simp [hB]
  have m2 : y2 ∈ B := by simp [hB]
  have n1 : z1 ∈ B' := by simp [hB']
  have n2 : z2 ∈ B' := by simp [hB']
  have fy1 := (H.rest S.mB m1 h13).1
  have fy2 := (H.rest S.mB m2 h23).1
  have fz1 := (H.rest S.mB' n1 k13).1
  have fz2 := (H.rest S.mB' n2 k23).1
  have sp := H.split S.K hB h12 h13 h23
  have sp' := H.split S.K' hB' k12 k13 k23
  rw [S.grp_h H, Finset.card_singleton] at sp
  rw [S.symm.grp_h H, Finset.card_singleton] at sp'
  have g1 := H.grp_card S.K m1
  have g2 := H.grp_card S.K m2
  have g1' := H.grp_card S.K' n1
  have g2' := H.grp_card S.K' n2
  have sub : grp G x B' z1 ∪ grp G x B' z2 ⊆ Rem G x B := Finset.union_subset (S.grp_rem H n1 k13) (S.grp_rem H n2 k23)
  have sub' : grp G x B y1 ∪ grp G x B y2 ⊆ Rem G x B' := Finset.union_subset (S.symm.grp_rem H m1 h13) (S.symm.grp_rem H m2 h23)
  have cu := Finset.card_union_of_disjoint (H.grp_disj S.K' n1 n2 k12)
  have cu' := Finset.card_union_of_disjoint (H.grp_disj S.K m1 m2 h12)
  have le := Finset.card_le_card sub
  have le' := Finset.card_le_card sub'
  by_cases e : (Rem G x B).card = (grp G x B' z1).card + (grp G x B' z2).card
  · have r1 : Rem G x B ⊆ grp G x B' z1 ∪ grp G x B' z2 := (Finset.eq_of_subset_of_card_le sub (by omega)).symm.subset
    have r2 : Rem G x B' ⊆ grp G x B y1 ∪ grp G x B y2 := (Finset.eq_of_subset_of_card_le sub' (by omega)).symm.subset
    have hBs : B = {y2, y1, h'} := by rw [hB, Finset.insert_comm]
    have hBs' : B' = {z2, z1, h} := by rw [hB', Finset.insert_comm]
    by_cases c : (grp G x B y1).card + (grp G x B y2).card = 2
    · obtain ⟨t, R, O⟩ := one_of m1 fy1 (by omega)
      by_cases c1 : (grp G x B' z1).card = 1
      · obtain ⟨t', R', O'⟩ := one_of n1 fz1 c1
        exact S.uneven H hB' O O' r1 (by omega) h13
      · obtain ⟨t', R', O'⟩ := one_of n2 fz2 (by omega)
        exact S.uneven H hBs' O O' (by rwa [Finset.union_comm]) (by omega) h13
    · obtain ⟨t', R', O'⟩ := one_of n1 fz1 (by omega)
      by_cases c1 : (grp G x B y1).card = 1
      · obtain ⟨t, R, O⟩ := one_of m1 fy1 c1
        exact S.symm.uneven H hB O' O r2 (by omega) k13
      · obtain ⟨t, R, O⟩ := one_of m2 fy2 (by omega)
        exact S.symm.uneven H hBs O' O (by rwa [Finset.union_comm]) (by omega) k13
  · -- one base remains in both directions
    obtain ⟨t1, R1, O1⟩ := one_of m1 fy1 (by omega)
    obtain ⟨t2, R2, O2⟩ := one_of m2 fy2 (by omega)
    obtain ⟨t1', R1', O1'⟩ := one_of n1 fz1 (by omega)
    obtain ⟨t2', R2', O2'⟩ := one_of n2 fz2 (by omega)
    obtain ⟨s0, hs0, ns0⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (grp G x B' z1 ∪ grp G x B' z2).card < (Rem G x B).card by omega)
    have hs0' : s0 ∈ Rem G x B' := (S.rem_cases H hB' hs0).resolve_left ns0
    have ns0' : s0 ∉ grp G x B y1 ∪ grp G x B y2 := fun h => by
      have : ∃ b ∈ B, s0 ∈ grp G x B b := by rcases Finset.mem_union.1 h with h | h; exacts [⟨_, m1, h⟩, ⟨_, m2, h⟩]
      obtain ⟨b, bB, h⟩ := this
      obtain ⟨-, -, m, hm, a⟩ := mem_grp.1 h
      exact (mem_Rem.1 hs0).2.2 m hm b bB a
    obtain ⟨E, hE⟩ := S.K.mkd s0 (mem_Rem.1 hs0).1 (mem_Rem.1 hs0).2.1
    have all : ∀ s ∈ Rem G x B, s = t1' ∨ s = t2' ∨ s = s0 := fun s hs => by
      have := Finset.eq_of_subset_of_card_le (Finset.insert_subset hs0 sub) (by rw [Finset.card_insert_of_notMem ns0]; omega)
      rw [← this, Finset.mem_insert, Finset.mem_union, O1'.grp_eq H, O2'.grp_eq H, Finset.mem_singleton, Finset.mem_singleton] at hs
      tauto
    have all' : ∀ s ∈ Rem G x B', s = t1 ∨ s = t2 ∨ s = s0 := fun s hs => by
      have := Finset.eq_of_subset_of_card_le (Finset.insert_subset hs0' sub') (by rw [Finset.card_insert_of_notMem ns0']; omega)
      rw [← this, Finset.mem_insert, Finset.mem_union, O1.grp_eq H, O2.grp_eq H, Finset.mem_singleton, Finset.mem_singleton] at hs
      tauto
    have r1' : t1' ∈ Rem G x B := sub (Finset.mem_union_left _ (by rw [O1'.grp_eq H]; simp))
    have r2' : t2' ∈ Rem G x B := sub (Finset.mem_union_right _ (by rw [O2'.grp_eq H]; simp))
    have p1 := H.three S.K O1 O1'.mR O2'.mR hE all
    have p2 := H.three S.K O2 O1'.mR O2'.mR hE all
    have p1' := H.three S.K' O1' O1.mR O2.mR hE all'
    have p2' := H.three S.K' O2' O1.mR O2.mR hE all'
    have m11 := fun a b => no_mutual H O1 O1' a b (rem_ne O1 r1' O1'.mR).symm
    have m12 := fun a b => no_mutual H O1 O2' a b (rem_ne O1 r2' O2'.mR).symm
    have m21 := fun a b => no_mutual H O2 O1' a b (rem_ne O2 r1' O1'.mR).symm
    have m22 := fun a b => no_mutual H O2 O2' a b (rem_ne O2 r2' O2'.mR).symm
    have e1 := fun a b => blk_cn H O1 (A := E) (s := s0) a b
    have e2 := fun a b => blk_cn H O2 (A := E) (s := s0) a b
    have e1' := fun a b => blk_cn H O1' (A := E) (s := s0) a b
    have e2' := fun a b => blk_cn H O2' (A := E) (s := s0) a b
    clear all all' sub sub' cu cu' le le' sp sp'
    grind

end

end SecondSphere
