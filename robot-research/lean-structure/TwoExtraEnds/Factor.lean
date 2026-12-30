import TwoExtraEnds.Statement
import SharedDegree.Reduction

/-!
# Avoiding an edge of a factor-critical graph (math-model 041e, section 2)

As in the text: a new vertex `none` joined to all vertices of degree two, and the matching decomposition of 041.
-/

open Classical
open SharedDegree

namespace TwoExtraEnds
variable {W : Type} [DecidableEq W] {H : SimpleGraph W} {F : Finset W}

omit [DecidableEq W] in
theorem even_pairs (H : SimpleGraph W) (D : Finset W) : Even (∑ a ∈ D, deg H D a) := by
  have e : ∑ a ∈ D, deg H D a = ((D ×ˢ D).filter fun p => H.Adj p.1 p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => by rw [deg, Finset.card_filter]
  rw [e]
  have : (∑ _p ∈ (D ×ˢ D).filter (fun p => H.Adj p.1 p.2), (1 : ZMod 2)) = 0 :=
    Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => by decide)
      (fun p hp _ h => (Finset.mem_filter.1 hp).2.ne (congrArg Prod.snd h))
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩) fun p _ => rfl
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff_even).1 this

/-- An odd set has a vertex matched to the outside. -/
theorem exit {D M : Finset W} {m : W → W} (hm : ∀ a ∈ M, m a ∈ M ∧ H.Adj a (m a) ∧ m (m a) = a) (hD : D ⊆ M) (ho : Odd D.card) :
    ∃ a ∈ D, m a ∉ D := by
  by_contra! hno
  exact Nat.not_even_iff_odd.2 ho (even_of_matchable (H := H) ⟨m, fun a ha => ⟨hno a ha, (hm a (hD ha)).2⟩⟩)

theorem two_le_deg (hF : FactorCritical H F) (h1 : 1 < F.card) {a : W} (ha : a ∈ F) : 2 ≤ deg H F a := by
  have step : ∀ c ∈ F, a ≠ c → ∃ b ∈ F, H.Adj a b ∧ b ≠ c := fun c hc hne => by
    obtain ⟨m, hm⟩ := hF c hc
    obtain ⟨h2, h3, -⟩ := hm a (Finset.mem_erase.2 ⟨hne, ha⟩)
    exact ⟨m a, (Finset.mem_erase.1 h2).2, h3, (Finset.mem_erase.1 h2).1⟩
  obtain ⟨c, hc, hne⟩ := Finset.exists_mem_ne h1 a
  obtain ⟨b, hb, hab, -⟩ := step c hc hne.symm
  obtain ⟨b', hb', hab', hne'⟩ := step b hb hab.ne
  exact Finset.one_lt_card.2 ⟨b', by simp [hb', hab'], b, by simp [hb, hab], hne'⟩

/-- An odd set of vertices of degree three has at least three edges to the rest. -/
theorem three_le_cut (hF : FactorCritical H F) {D : Finset W} (hD : D ⊆ F) (ho : Odd D.card) (h3 : ∀ a ∈ D, deg H F a = 3) :
    3 ≤ ((D ×ˢ (F \ D)).filter fun p => H.Adj p.1 p.2).card := by
  set c := ((D ×ˢ (F \ D)).filter fun p => H.Adj p.1 p.2).card with hc
  have e : c + ∑ a ∈ D, deg H D a = 3 * D.card := by
    rw [hc, Finset.card_filter, Finset.sum_product, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← h3 a ha, deg, deg, ← Finset.card_filter, ← Finset.card_union_of_disjoint]
    · congr 1; ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      have := @hD b
      tauto
    · refine Finset.disjoint_left.2 fun b h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
      exact h1.1.2 h2.1
  have h4 := even_pairs H D
  have h5 : c % 2 = 1 := by
    obtain ⟨k, hk⟩ := ho; obtain ⟨l, hl⟩ := h4; omega
  by_contra hlt
  have h6 : c = 1 := by omega
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_eq_one.1 (hc.symm.trans h6)
  have h7 : (a, b) ∈ (D ×ˢ (F \ D)).filter fun p => H.Adj p.1 p.2 := by rw [hab]; simp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at h7
  obtain ⟨m, hm⟩ := hF b h7.1.2.1
  have hsub : D ⊆ F.erase b := fun z hz => Finset.mem_erase.2 ⟨fun e => h7.1.2.2 (e ▸ hz), hD hz⟩
  obtain ⟨z, hz, hz'⟩ := exit hm hsub ho
  obtain ⟨g1, g2, -⟩ := hm z (hsub hz)
  have h8 : (z, m z) ∈ (D ×ˢ (F \ D)).filter fun p => H.Adj p.1 p.2 := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    exact ⟨⟨hz, (Finset.mem_erase.1 g1).2, hz'⟩, g2⟩
  rw [hab, Finset.mem_singleton] at h8
  exact (Finset.mem_erase.1 g1).1 (congrArg Prod.snd h8)

/-- `H'` with a new vertex joined to the members of `Q`. -/
def addVertex (H' : SimpleGraph W) (Q : Finset W) : SimpleGraph (Option W) where
  Adj a b := match a, b with
    | some a, some b => H'.Adj a b
    | some a, none => a ∈ Q
    | none, some b => b ∈ Q
    | none, none => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun a h => by cases a <;> first | exact h.ne rfl | exact h⟩

theorem avoid {H' : SimpleGraph W} (hF : FactorCritical H F) (h1 : 1 < F.card) (h3 : ∀ a ∈ F, deg H F a ≤ 3) {u v : W}
    (hH : ∀ a ∈ F, ∀ b ∈ F, H.Adj a b → H'.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    ∃ a ∈ F, deg H F a = 2 ∧ Matchable H' (F.erase a) := by
  set Q := F.filter fun a => deg H F a = 2 with hQ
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
    refine ⟨a, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2, fun b => (m (some b)).getD b, fun b hb => ?_⟩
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
  -- an edge leaving a part ends in `S` or is the deleted one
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
  · obtain ⟨Z, hZ, nZ⟩ := hP.cover none nU hn
    have hPn : ∀ D ∈ P.erase Z, none ∉ D := fun D hD h => (Finset.mem_erase.1 hD).1 (hP.disj D (Finset.mem_erase.1 hD).2 Z hZ _ h nZ)
    have hTc : (r S).card = S.card := cr S hP.sub hn
    have d3 : ∀ D ∈ P.erase Z, ∀ a ∈ r D, deg H F a = 3 := fun D hD a ha => by
      have h5 := h3 a ((mr _ _).1 ha).1
      have h6 := two_le_deg hF h1 ((mr _ _).1 ha).1
      by_contra h7
      have h8 : a ∈ Q := Finset.mem_filter.2 ⟨((mr _ _).1 ha).1, by omega⟩
      exact hPn D hD (hP.closed D (Finset.mem_erase.1 hD).2 _ ((mr _ _).1 ha).2 none (Finset.mem_sdiff.2 ⟨nU, hn⟩) h8)
    let c : Finset (Option W) → Finset (W × W) := fun D => (r D ×ˢ (F \ r D)).filter fun p => H.Adj p.1 p.2
    have c3 : ∀ D ∈ P.erase Z, 3 ≤ (c D).card := fun D hD => by
      have hD' := (Finset.mem_erase.1 hD).2
      exact three_le_cut hF (fun a ha => ((mr _ _).1 ha).1) (by rw [cr D (inU D hD') (hPn D hD)]; exact (hP.part D hD').2) (d3 D hD)
    have hsub : (P.erase Z).biUnion c ⊆ ((r S).biUnion fun b => (F.filter fun a => H.Adj b a).image fun a => (a, b)) ∪ {(u, v), (v, u)} := by
      rintro ⟨a, b⟩ hab
      obtain ⟨D, hD, h5⟩ := Finset.mem_biUnion.1 hab
      simp only [c, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at h5
      rcases leave D (Finset.mem_erase.1 hD).2 a h5.1.1 b h5.1.2.1 h5.2 h5.1.2.2 with h6 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, h6, Finset.mem_image.2 ⟨a, Finset.mem_filter.2
          ⟨((mr _ _).1 h5.1.1).1, h5.2.symm⟩, rfl⟩⟩)
      · simp
      · simp
    have h5 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h6 : (((r S).biUnion fun b => (F.filter fun a => H.Adj b a).image fun a => (a, b))).card ≤ (r S).card * 3 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun b hb => Finset.card_image_le.trans (h3 b ((mr _ _).1 hb).1)
    have h7 : ({(u, v), (v, u)} : Finset (W × W)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_biUnion fun D hD D' hD' hne => Finset.disjoint_left.2 fun p hp hp' => by
      simp only [c, Finset.mem_filter, Finset.mem_product] at hp hp'
      exact hne (rd D (Finset.mem_erase.1 hD).2 D' (Finset.mem_erase.1 hD').2 _ hp.1.1 hp'.1.1)] at h5
    have h8 := Finset.card_nsmul_le_sum _ _ _ c3
    rw [smul_eq_mul, Finset.card_erase_of_mem hZ] at h8
    omega

/-- **Section 2.** -/
theorem avoidEdge : AvoidEdge := fun {W} _ H F hF h1 h3 u v => by
  have := avoid (H' := H.deleteEdges {s(u, v)}) (u := u) (v := v) (F := F) (H := H) (fun a ha => by convert hF a ha) h1
    (fun a ha => h3 a ha) fun a _ b _ hab => by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      tauto
  obtain ⟨a, ha, h4, h5⟩ := this
  exact ⟨a, ha, h4, by convert h5⟩

end TwoExtraEnds
