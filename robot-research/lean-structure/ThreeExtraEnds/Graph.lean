import TwoExtraEnds.Factor

/-!
# At least two safe vertices (math-model 041f, section 2, "At least two choices")

`avoid_two`: in a factor-critical graph of maximum degree three an edge can be avoided by leaving out a vertex of degree two
*other than a given one*, if there is another vertex of degree two at all.
-/

open Classical
open SharedDegree TwoExtraEnds

namespace ThreeExtraEnds
variable {W : Type} [DecidableEq W] {H : SimpleGraph W} {F : Finset W}

/-- The edges leaving `D`, as ordered pairs. -/
noncomputable def leaving (H : SimpleGraph W) (F D : Finset W) : Finset (W × W) := (D ×ˢ (F \ D)).filter fun p => H.Adj p.1 p.2

theorem leaving_add (H : SimpleGraph W) {D : Finset W} (hD : D ⊆ F) :
    (leaving H F D).card + ∑ a ∈ D, deg H D a = ∑ a ∈ D, deg H F a := by
  rw [leaving, Finset.card_filter, Finset.sum_product, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [deg, deg, ← Finset.card_filter, ← Finset.card_union_of_disjoint]
  · congr 1; ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    have := @hD b
    tauto
  · refine Finset.disjoint_left.2 fun b h1 h2 => ?_
    simp only [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
    exact h1.1.2 h2.1

/-- A nonempty proper subset has an edge to the rest. -/
theorem leaving_pos (hF : FactorCritical H F) {D : Finset W} (hD : D ⊆ F) (h1 : D.Nonempty) (h2 : (F \ D).Nonempty) :
    ∃ a ∈ D, ∃ b ∈ F, b ∉ D ∧ H.Adj a b := by
  by_contra! hno
  obtain ⟨t, ht⟩ := h1
  obtain ⟨s, hs⟩ := h2
  obtain ⟨hsF, hsD⟩ := Finset.mem_sdiff.1 hs
  have e1 : Even D.card := by
    obtain ⟨m, hm⟩ := hF s hsF
    refine even_of_matchable (H := H) ⟨m, fun a ha => ?_⟩
    obtain ⟨g1, g2, g3⟩ := hm a (Finset.mem_erase.2 ⟨fun e => hsD (e ▸ ha), hD ha⟩)
    refine ⟨?_, g2, g3⟩
    by_contra h
    exact hno a ha _ (Finset.mem_erase.1 g1).2 h g2
  have e2 : Even (F \ D).card := by
    obtain ⟨m, hm⟩ := hF t (hD ht)
    refine even_of_matchable (H := H) ⟨m, fun a ha => ?_⟩
    obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 ha
    obtain ⟨g1, g2, g3⟩ := hm a (Finset.mem_erase.2 ⟨fun e => a2 (e ▸ ht), a1⟩)
    refine ⟨Finset.mem_sdiff.2 ⟨(Finset.mem_erase.1 g1).2, fun h => hno _ h a a1 a2 g2.symm⟩, g2, g3⟩
  have e3 : F.card = (F \ D).card + D.card := (Finset.card_sdiff_add_card_eq_card hD).symm
  have e4 := even_of_matchable (hF t (hD ht))
  rw [Finset.card_erase_of_mem (hD ht)] at e4
  have := Finset.card_pos.2 ⟨t, hD ht⟩
  obtain ⟨a, ha⟩ := e1; obtain ⟨b, hb⟩ := e2; obtain ⟨c, hc⟩ := e4
  omega

theorem avoid_two {H' : SimpleGraph W} (hF : FactorCritical H F) (h1 : 1 < F.card) (h3 : ∀ a ∈ F, deg H F a ≤ 3) {u v : W}
    (hH : ∀ a ∈ F, ∀ b ∈ F, H.Adj a b → H'.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) {o y : W} (hy : y ∈ F) (hy2 : deg H F y = 2)
    (hyo : y ≠ o) : ∃ a ∈ F, a ≠ o ∧ deg H F a = 2 ∧ Matchable H' (F.erase a) := by
  set Q := F.filter fun a => deg H F a = 2 ∧ a ≠ o with hQ
  set U : Finset (Option W) := Finset.insertNone F with hU
  have sU : ∀ a, some a ∈ U ↔ a ∈ F := fun a => by simp [hU]
  have nU : none ∈ U := by simp [hU]
  obtain ⟨S, P, hP⟩ := exists_decomposition (addVertex H' Q) U
  by_cases hle : P.card ≤ S.card
  · obtain ⟨m, hm⟩ := hP.matchable hle
    obtain ⟨g1, g2, g3⟩ := hm none nU
    obtain ⟨a, ha⟩ : ∃ a, m none = some a := by
      cases e : m none with
      | none => rw [e] at g2; exact g2.elim
      | some a => exact ⟨a, rfl⟩
    rw [ha] at g2 g3
    have hq : a ∈ Q := g2
    refine ⟨a, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.2, (Finset.mem_filter.1 hq).2.1, fun b => (m (some b)).getD b, fun b hb => ?_⟩
    obtain ⟨n1, n2⟩ := Finset.mem_erase.1 hb
    obtain ⟨k1, k2, k3⟩ := hm (some b) ((sU b).2 n2)
    obtain ⟨d, hd⟩ : ∃ d, m (some b) = some d := by
      cases e : m (some b) with
      | none => rw [e, ha] at k3; exact absurd (Option.some.inj k3).symm n1
      | some d => exact ⟨d, rfl⟩
    rw [hd] at k1 k2 k3
    simp only [hd, Option.getD_some, k3, and_true]
    refine ⟨Finset.mem_erase.2 ⟨fun e => ?_, (sU d).1 k1⟩, k2⟩
    rw [e, g3] at k3
    exact Option.some_ne_none _ k3.symm
  exfalso
  have notS : ∀ D ∈ P, ∀ a ∈ D, a ∉ S := fun D hD a ha => (Finset.mem_sdiff.1 ((hP.part D hD).1 ha)).2
  have inU : ∀ D ∈ P, ∀ a ∈ D, a ∈ U := fun D hD a ha => (Finset.mem_sdiff.1 ((hP.part D hD).1 ha)).1
  have hodd : F.card % 2 = 1 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
    have := even_of_matchable (hF a ha)
    rw [Finset.card_erase_of_mem ha] at this
    obtain ⟨k, hk⟩ := this; omega
  have hge : S.card + 2 ≤ P.card := by
    have := card_parts hP.toParts hP.cover
    rw [hU, Finset.card_insertNone] at this
    omega
  let r : Finset (Option W) → Finset W := fun D => F.filter fun a => some a ∈ D
  have mr : ∀ D a, a ∈ r D ↔ a ∈ F ∧ some a ∈ D := fun D a => by simp [r]
  have cr : ∀ D ⊆ U, none ∉ D → (r D).card = D.card := fun D hD hn => by
    rw [← Finset.card_map Function.Embedding.some]
    congr 1; ext a
    simp only [Finset.mem_map, mr, Function.Embedding.some_apply]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hb.2
    · intro ha
      cases a with
      | none => exact absurd ha hn
      | some a => exact ⟨a, ⟨(sU a).1 (hD ha), ha⟩, rfl⟩
  have rd : ∀ D ∈ P, ∀ D' ∈ P, ∀ a, a ∈ r D → a ∈ r D' → D = D' := fun D hD D' hD' a h h' =>
    hP.disj D hD D' hD' _ ((mr _ _).1 h).2 ((mr _ _).1 h').2
  have leave : ∀ D ∈ P, ∀ a ∈ r D, ∀ b ∈ F, H.Adj a b → b ∉ r D → b ∈ r S ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) :=
    fun D hD a ha b hb hab hbD => by
      rcases hH a ((mr _ _).1 ha).1 b hb hab with h | h
      · refine Or.inl ((mr _ _).2 ⟨hb, ?_⟩)
        by_contra hS
        exact hbD ((mr _ _).2 ⟨hb, hP.closed D hD _ ((mr _ _).1 ha).2 (some b) (Finset.mem_sdiff.2 ⟨(sU b).2 hb, hS⟩) h⟩)
      · exact Or.inr h
  by_cases hn : none ∈ S
  · have hPn : ∀ D ∈ P, none ∉ D := fun D hD h => notS D hD _ h hn
    have od : ∀ D ∈ P, Odd (r D).card := fun D hD => by rw [cr D (inU D hD) (hPn D hD)]; exact (hP.part D hD).2
    have hTc : (r S).card + 1 = S.card := by
      rw [← Finset.card_erase_add_one hn, ← cr (S.erase none) ((Finset.erase_subset _ _).trans hP.sub) (by simp)]
      congr 2; ext a; simp [mr]
    have ruv : ({u, v} : Finset W).card ≤ 2 := Finset.card_le_two
    by_cases hT : (r S).Nonempty
    · obtain ⟨t, ht⟩ := hT
      obtain ⟨m, hm⟩ := hF t ((mr _ _).1 ht).1
      have sub : ∀ D ∈ P, r D ⊆ F.erase t := fun D hD a ha => Finset.mem_erase.2
        ⟨fun e => notS D hD _ ((mr _ _).1 ha).2 (e ▸ ((mr _ _).1 ht).2), ((mr _ _).1 ha).1⟩
      have ex : ∀ D ∈ P, ∃ a ∈ r D, m a ∉ r D := fun D hD => exit hm (sub D hD) (od D hD)
      have : Nonempty W := ⟨t⟩
      choose! a ha ha' using ex
      have mm : ∀ D ∈ P, m (a D) ∈ F.erase t ∧ H.Adj (a D) (m (a D)) ∧ m (m (a D)) = a D := fun D hD => hm _ (sub D hD (ha D hD))
      have hc : P.card ≤ ((r S).erase t ∪ {u, v}).card := by
        refine Finset.card_le_card_of_injOn (fun D => if m (a D) ∈ r S then m (a D) else a D) (fun D hD => ?_) fun D hD D' hD' e => ?_
        · have hD := Finset.mem_coe.1 hD
          have h5 := Finset.mem_erase.1 (mm D hD).1
          rw [Finset.mem_coe]
          simp only
          split_ifs with h
          · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨h5.1, h⟩)
          · refine Finset.mem_union_right _ ?_
            rcases leave D hD _ (ha D hD) _ h5.2 (mm D hD).2.1 (ha' D hD) with h6 | h6 | h6
            · exact absurd h6 h
            · simp [h6.1]
            · simp [h6.1]
        · have hD := Finset.mem_coe.1 hD
          have hD' := Finset.mem_coe.1 hD'
          have nr : ∀ D ∈ P, a D ∉ r S := fun D hD h => notS D hD _ ((mr _ _).1 (ha D hD)).2 ((mr _ _).1 h).2
          have key : a D = a D' := by
            simp only at e
            split_ifs at e with p q q
            · rw [← (mm D hD).2.2, e, (mm D' hD').2.2]
            · exact absurd (e ▸ p) (nr D' hD')
            · exact absurd (e ▸ q) (nr D hD)
            · exact e
          exact rd D hD D' hD' _ (ha D hD) (key ▸ ha D' hD')
      have h8 := hc.trans (Finset.card_union_le _ _)
      rw [Finset.card_erase_of_mem ht] at h8
      have := Finset.card_pos.2 ⟨t, ht⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      have ex : ∀ D ∈ P, ∃ a ∈ r D, a ∈ ({u, v} : Finset W) := fun D hD => by
        obtain ⟨D', hD', hne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) D
        obtain ⟨t, ht⟩ := Finset.card_pos.1 (od D' hD').pos
        obtain ⟨m, hm⟩ := hF t ((mr _ _).1 ht).1
        have sub : r D ⊆ F.erase t := fun a ha => Finset.mem_erase.2
          ⟨fun e => hne (rd D' hD' D hD t ht (e ▸ ha)), ((mr _ _).1 ha).1⟩
        obtain ⟨a, ha, ha'⟩ := exit hm sub (od D hD)
        obtain ⟨k1, k2, -⟩ := hm a (sub ha)
        rcases leave D hD a ha _ (Finset.mem_erase.1 k1).2 k2 ha' with h6 | h6 | h6
        · rw [hT] at h6; simp at h6
        · exact ⟨a, ha, by simp [h6.1]⟩
        · exact ⟨a, ha, by simp [h6.1]⟩
      have : Nonempty W := ⟨u⟩
      choose! a ha ha' using ex
      have := Finset.card_le_card_of_injOn a (fun D hD => ha' D hD) fun D hD D' hD' e => rd D hD D' hD' _ (ha D hD) (e ▸ ha D' hD')
      rw [hT, Finset.card_empty] at hTc
      omega
  -- the new vertex lies in the part `Z`
  obtain ⟨Z, hZ, nZ⟩ := hP.cover none nU hn
  have hPn : ∀ D ∈ P.erase Z, none ∉ D := fun D hD h => (Finset.mem_erase.1 hD).1 (hP.disj D (Finset.mem_erase.1 hD).2 Z hZ _ h nZ)
  have hTc : (r S).card = S.card := cr S hP.sub hn
  have odr : ∀ D ∈ P.erase Z, Odd (r D).card := fun D hD => by
    have hD' := (Finset.mem_erase.1 hD).2
    rw [cr D (inU D hD') (hPn D hD)]; exact (hP.part D hD').2
  have d3 : ∀ D ∈ P.erase Z, ∀ a ∈ r D, a ≠ o → deg H F a = 3 := fun D hD a ha hao => by
    have h5 := h3 a ((mr _ _).1 ha).1
    have h6 := two_le_deg hF h1 ((mr _ _).1 ha).1
    by_contra h7
    have h8 : a ∈ Q := Finset.mem_filter.2 ⟨((mr _ _).1 ha).1, by omega, hao⟩
    exact hPn D hD (hP.closed D (Finset.mem_erase.1 hD).2 _ ((mr _ _).1 ha).2 none (Finset.mem_sdiff.2 ⟨nU, hn⟩) h8)
  have c3 : ∀ D ∈ P.erase Z, o ∉ r D → 3 ≤ (leaving H F (r D)).card := fun D hD ho =>
    three_le_cut hF (fun a ha => ((mr _ _).1 ha).1) (odr D hD) fun a ha => d3 D hD a ha fun e => ho (e ▸ ha)
  have other : ∀ D ∈ P, (F \ r D).Nonempty ∨ r D = ∅ := fun D hD => by
    by_cases e : r D = ∅
    · exact Or.inr e
    obtain ⟨D', hD', hne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) D
    by_cases e' : D' = Z
    · by_cases hz : (r Z).Nonempty
      · obtain ⟨t, ht⟩ := hz
        exact Or.inl ⟨t, Finset.mem_sdiff.2 ⟨((mr _ _).1 ht).1, fun h => hne (e' ▸ rd Z hZ D hD t ht h)⟩⟩
      · -- then `y` lies in `S`
        have hyQ : y ∈ Q := Finset.mem_filter.2 ⟨hy, hy2, hyo⟩
        refine Or.inl ⟨y, Finset.mem_sdiff.2 ⟨hy, fun h => ?_⟩⟩
        have := hP.closed D hD _ ((mr _ _).1 h).2 none (Finset.mem_sdiff.2 ⟨nU, hn⟩) hyQ
        exact hne (e'.trans (hP.disj Z hZ D hD _ nZ this))
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (odr D' (Finset.mem_erase.2 ⟨e', hD'⟩)).pos
      exact Or.inl ⟨t, Finset.mem_sdiff.2 ⟨((mr _ _).1 ht).1, fun h => hne (rd D' hD' D hD t ht h)⟩⟩
  have c2 : ∀ D ∈ P.erase Z, 2 ≤ (leaving H F (r D)).card := fun D hD => by
    by_cases ho : o ∈ r D
    · have hD' := (Finset.mem_erase.1 hD).2
      have hsub : r D ⊆ F := fun a ha => ((mr _ _).1 ha).1
      have k1 := leaving_add H hsub
      obtain ⟨k, hk⟩ := even_pairs H (r D)
      have ne : r D ≠ ∅ := fun e => by rw [e] at ho; simp at ho
      obtain ⟨a, ha, b, hb, hbD, hab⟩ := leaving_pos hF hsub ⟨o, ho⟩ ((other D hD').resolve_right ne)
      have k2 : 0 < (leaving H F (r D)).card := Finset.card_pos.2 ⟨(a, b), by
        simp only [leaving, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]; exact ⟨⟨ha, hb, hbD⟩, hab⟩⟩
      have k3 := Finset.sum_erase_add (r D) (fun a => deg H F a) ho
      rw [Finset.sum_congr rfl fun a ha => d3 D hD a (Finset.mem_of_mem_erase ha) (Finset.mem_erase.1 ha).1, Finset.sum_const,
        Finset.card_erase_of_mem ho, smul_eq_mul] at k3
      have k4 := h3 o (hsub ho)
      have k5 := two_le_deg hF h1 (hsub ho)
      by_cases k6 : deg H F o = 3
      · have k7 : ∀ a ∈ r D, deg H F a = 3 := fun a ha => by
          by_cases e : a = o
          · rw [e, k6]
          · exact d3 D hD a ha e
        have k8 : 3 ≤ (leaving H F (r D)).card := three_le_cut hF hsub (odr D hD) k7
        omega
      · obtain ⟨l, hl⟩ := odr D hD
        have k7 := Finset.card_pos.2 ⟨o, ho⟩
        omega
    · have := c3 D hD ho; omega
  have hdis : ∀ D ∈ P.erase Z, ∀ D' ∈ P.erase Z, D ≠ D' → Disjoint (leaving H F (r D)) (leaving H F (r D')) := fun D hD D' hD' hne =>
    Finset.disjoint_left.2 fun p hp hp' => by
      simp only [leaving, Finset.mem_filter, Finset.mem_product] at hp hp'
      exact hne (rd D (Finset.mem_erase.1 hD).2 D' (Finset.mem_erase.1 hD').2 _ hp.1.1 hp'.1.1)
  -- lower bound
  have low : 3 * (P.erase Z).card ≤ ∑ D ∈ P.erase Z, (leaving H F (r D)).card + 1 := by
    have k1 : ∀ D ∈ P.erase Z, 3 ≤ (leaving H F (r D)).card + (if o ∈ r D then 1 else 0) := fun D hD => by
      split_ifs with ho
      · have := c2 D hD; omega
      · exact c3 D hD ho
    have k2 := Finset.card_nsmul_le_sum _ _ _ k1
    rw [Finset.sum_add_distrib, ← Finset.card_filter, smul_eq_mul, mul_comm] at k2
    have k3 : ((P.erase Z).filter fun D => o ∈ r D).card ≤ 1 := Finset.card_le_one.2 fun D hD D' hD' => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hD
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hD'
      exact rd D (Finset.mem_erase.1 a1).2 D' (Finset.mem_erase.1 b1).2 o a2 b2
    omega
  -- upper bound
  let e : W → Finset W := fun b => F.filter fun a => H.Adj b a ∧ a ∉ r Z
  have e3 : ∀ b ∈ r S, (e b).card ≤ 3 := fun b hb => (Finset.card_le_card fun a ha => by
    simp only [e, Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩).trans (h3 b ((mr _ _).1 hb).1)
  let w : Finset (W × W) := ({(u, v), (v, u)} : Finset (W × W)).filter fun p => p.1 ∉ r Z
  have hsub : (P.erase Z).biUnion (fun D => leaving H F (r D)) ⊆ ((r S).biUnion fun b => (e b).image fun a => (a, b)) ∪ w := by
    rintro ⟨a, b⟩ hab
    obtain ⟨D, hD, h5⟩ := Finset.mem_biUnion.1 hab
    simp only [leaving, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at h5
    have haZ : a ∉ r Z := fun h => (Finset.mem_erase.1 hD).1 (rd D (Finset.mem_erase.1 hD).2 Z hZ a h5.1.1 h)
    rcases leave D (Finset.mem_erase.1 hD).2 a h5.1.1 b h5.1.2.1 h5.2 h5.1.2.2 with h6 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, h6, Finset.mem_image.2 ⟨a, Finset.mem_filter.2
        ⟨((mr _ _).1 h5.1.1).1, h5.2.symm, haZ⟩, rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨by simp, haZ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨by simp, haZ⟩)
  have h5 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_biUnion hdis] at h5
  have h6 : (((r S).biUnion fun b => (e b).image fun a => (a, b))).card ≤ ∑ b ∈ r S, (e b).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ => Finset.card_image_le)
  have h7 : ({(u, v), (v, u)} : Finset (W × W)).card ≤ 2 := Finset.card_le_two
  have h7' : w.card ≤ 2 := (Finset.card_filter_le _ _).trans h7
  have h8 : ∑ b ∈ r S, (e b).card ≤ 3 * (r S).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum e3
  rw [Finset.card_erase_of_mem hZ] at low
  -- one edge less
  have less : (∃ b ∈ r S, (e b).card ≤ 2) → False := fun ⟨b, hb, h9⟩ => by
    have k1 := Finset.sum_erase_add (r S) (fun b => (e b).card) hb
    have k2 : ∑ b ∈ (r S).erase b, (e b).card ≤ 3 * ((r S).erase b).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun b hb => e3 b (Finset.mem_of_mem_erase hb)
    rw [Finset.card_erase_of_mem hb] at k2
    have := Finset.card_pos.2 ⟨b, hb⟩
    omega
  have hyQ : y ∈ Q := Finset.mem_filter.2 ⟨hy, hy2, hyo⟩
  by_cases hyS : some y ∈ S
  · refine less ⟨y, (mr _ _).2 ⟨hy, hyS⟩, ?_⟩
    rw [← hy2]
    exact Finset.card_le_card fun a ha => by simp only [e, Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
  have hyZ : y ∈ r Z := by
    obtain ⟨D, hD, hyD⟩ := hP.cover (some y) ((sU y).2 hy) hyS
    have := hP.closed D hD _ hyD none (Finset.mem_sdiff.2 ⟨nU, hn⟩) hyQ
    exact (mr _ _).2 ⟨hy, hP.disj D hD Z hZ _ this nZ ▸ hyD⟩
  obtain ⟨a, ha, b, hb, hbZ, hab⟩ := leaving_pos hF (D := r Z) (fun a ha => ((mr _ _).1 ha).1) ⟨y, hyZ⟩
    ((other Z hZ).resolve_right fun h => by rw [h] at hyZ; simp at hyZ)
  have wless : a = u ∨ a = v → False := fun h => by
    have : w ⊂ ({(u, v), (v, u)} : Finset (W × W)) := by
      refine Finset.filter_ssubset.2 ?_
      rcases h with rfl | rfl
      · exact ⟨(a, v), by simp, fun h => h ha⟩
      · exact ⟨(a, u), by simp, fun h => h ha⟩
    have := Finset.card_lt_card this
    omega
  rcases leave Z hZ a ha b hb hab hbZ with h9 | h9 | h9
  · refine less ⟨b, h9, ?_⟩
    have : e b ⊂ F.filter fun c => H.Adj b c := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, fun h => ?_⟩
      · simp only [e, Finset.mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.1⟩
      · have : a ∈ e b := by rw [h]; exact Finset.mem_filter.2 ⟨((mr _ _).1 ha).1, hab.symm⟩
        exact (Finset.mem_filter.1 this).2.2 ha
    have := Finset.card_lt_card this
    have := h3 b hb
    unfold deg at this
    omega
  · exact wless (Or.inl h9.1)
  · exact wless (Or.inr h9.1)

end ThreeExtraEnds
