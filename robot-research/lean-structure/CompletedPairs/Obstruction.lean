import SharedDegree.Matching

/-! # Matchings that cover the required vertices (section 5), for any finite graph -/

open scoped Classical
open Finset SharedDegree

namespace CompletedPairs

variable {W : Type} [Fintype W] {K : SimpleGraph W}

/-- A matching that covers `Q`, as a partner function. -/
def Covers (K : SimpleGraph W) (Q : Finset W) : Prop := ∃ X, Q ⊆ X ∧ Matchable K X

theorem covers_iff (Q : Finset W) : Covers K Q ↔ ∃ M : K.Subgraph, M.IsMatching ∧ (Q : Set W) ⊆ M.verts := by
  constructor
  · rintro ⟨X, hQ, m, h⟩
    refine ⟨⟨(X : Set W), fun a b => a ∈ X ∧ m a = b, fun {a b} ⟨ha, e⟩ => e ▸ (h a ha).2.1, fun {a b} k => k.1, ⟨fun a b ⟨ha, e⟩ => ?_⟩⟩, fun a ha => ⟨m a, ⟨ha, rfl⟩, fun b hb => hb.2.symm⟩, hQ⟩
    exact ⟨e ▸ (h a ha).1, e ▸ (h a ha).2.2⟩
  · rintro ⟨M, hM, hQ⟩
    let m : W → W := fun a => if h : ∃ b, M.Adj a b then h.choose else a
    have hm : ∀ a b, M.Adj a b → m a = b := fun a b k => by
      have h : ∃ b, M.Adj a b := ⟨b, k⟩
      have : m a = h.choose := dif_pos h
      rw [this]; exact hM.eq_of_adj_left h.choose_spec k
    refine ⟨univ.filter fun a => a ∈ M.verts, fun a ha => mem_filter.2 ⟨mem_univ _, hQ ha⟩, m, fun a ha => ?_⟩
    obtain ⟨b, k, -⟩ := hM (mem_filter.1 ha).2
    rw [hm a b k]
    exact ⟨mem_filter.2 ⟨mem_univ _, k.snd_mem⟩, k.adj_sub, hm b a k.symm⟩

/-- **The easy half**: each odd part inside `Q` sends a matching edge to its own vertex of `U`. -/
theorem parts_le {Q U : Finset W} {P : Finset (Finset W)} (h : Covers K Q) (p : Parts K univ U P) (hQ : ∀ D ∈ P, D ⊆ Q) : #P ≤ #U := by
  obtain ⟨X, QX, m, hm⟩ := h
  have ex : ∀ D ∈ P, ∃ a ∈ D, m a ∈ U := by
    intro D hD
    by_contra k
    push Not at k
    have inD : ∀ a ∈ D, m a ∈ D := fun a ha => p.closed D hD a ha _ (mem_sdiff.2 ⟨mem_univ _, k a ha⟩) (hm a (QX (hQ D hD ha))).2.1
    have s : ∑ _a ∈ D, (1 : ZMod 2) = 0 := sum_involution (fun a _ => m a) (fun _ _ => by decide) (fun a ha _ e => (hm a (QX (hQ D hD ha))).2.1.ne e.symm) inD
      fun a ha => (hm a (QX (hQ D hD ha))).2.2
    rw [sum_const, nsmul_eq_mul, mul_one] at s
    have := (ZMod.natCast_eq_zero_iff _ 2).1 s
    have o := (p.part D hD).2
    rw [Nat.odd_iff] at o; omega
  rcases P.eq_empty_or_nonempty with rfl | ⟨D0, h0⟩
  · simp
  haveI : Nonempty W := ⟨(ex D0 h0).choose⟩
  choose! f f1 f2 using ex
  refine card_le_card_of_injOn (fun D => m (f D)) f2 fun D hD D' hD' e => ?_
  have e : m (f D) = m (f D') := e
  have : f D = f D' := by rw [← (hm _ (QX (hQ D hD (f1 D hD)))).2.2, e, (hm _ (QX (hQ D' hD' (f1 D' hD')))).2.2]
  exact p.disj D hD D' hD' _ (f1 D hD) (this ▸ f1 D' hD')

/-- **The other half**, from the decomposition of 041 section 1: no added dummies and no parity count are needed. -/
theorem covers_of {Q : Finset W} (h : ∀ U P, Parts K univ U P → (∀ D ∈ P, D ⊆ Q) → #P ≤ #U) : Covers K Q := by
  obtain ⟨S, P, d⟩ := exists_decomposition K univ
  obtain ⟨f, hf, hfR⟩ := d.exists_matching
  let R : S → P → Prop := fun s D => ∃ a ∈ (D : Finset W), K.Adj s a
  let C : Set P := {D | (D : Finset W) ⊆ Q}
  -- the parts inside `Q` can be matched into `S`
  obtain ⟨g, hg, hgR⟩ : ∃ g : C → S, Function.Injective g ∧ ∀ b : C, R (g b) b := by
    let t : C → Finset S := fun D => univ.filter fun s => R s D.1
    obtain ⟨g, hg, h'⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 fun Y => by
      let Y' : Finset (Finset W) := Y.image fun D => (D.1 : Finset W)
      let U : Finset W := (Y.biUnion t).image Subtype.val
      have memU : ∀ b (hb : b ∈ S) D, D ∈ Y → R ⟨b, hb⟩ D.1 → b ∈ U := fun b hb D hD r => mem_image.2 ⟨⟨b, hb⟩, mem_biUnion.2 ⟨D, hD, mem_filter.2 ⟨mem_univ _, r⟩⟩, rfl⟩
      have US : U ⊆ S := fun b hb => by obtain ⟨s, -, rfl⟩ := mem_image.1 hb; exact s.2
      have := h U Y' ⟨subset_univ _, fun D hD => ?_, fun D hD D' hD' => ?_, fun D hD a ha b hb k => ?_⟩ fun D hD => ?_
      · rwa [card_image_of_injective _ fun a b e => Subtype.ext (Subtype.ext e), card_image_of_injective _ Subtype.val_injective] at this
      · obtain ⟨D, -, rfl⟩ := mem_image.1 hD
        have q := d.part _ D.1.2
        exact ⟨fun a ha => mem_sdiff.2 ⟨mem_univ _, fun aU => (mem_sdiff.1 (q.1 ha)).2 (US aU)⟩, q.2⟩
      · obtain ⟨D, -, rfl⟩ := mem_image.1 hD
        obtain ⟨D', -, rfl⟩ := mem_image.1 hD'
        exact d.disj _ D.1.2 _ D'.1.2
      · obtain ⟨D, hY, rfl⟩ := mem_image.1 hD
        by_cases bS : b ∈ S
        · exact absurd (memU b bS D hY ⟨a, ha, k.symm⟩) (mem_sdiff.1 hb).2
        · exact d.closed _ D.1.2 a ha b (mem_sdiff.2 ⟨mem_univ _, bS⟩) k
      · obtain ⟨D, -, rfl⟩ := mem_image.1 hD; exact D.2
    exact ⟨g, hg, fun b => by have := h' b; simpa only [t, mem_filter, mem_univ, true_and] using this⟩
  obtain ⟨k, ki, kR, kC⟩ := swap R C f hf hfR g hg hgR
  have hole : ∀ D ∈ P, ∃ a ∈ D, ¬D ⊆ Q → a ∉ Q := fun D hD => by
    by_cases q : D ⊆ Q
    · obtain ⟨a, ha⟩ := card_pos.1 (d.part D hD).2.pos; exact ⟨a, ha, fun n => absurd q n⟩
    · obtain ⟨a, ha, n⟩ := not_subset.1 q; exact ⟨a, ha, fun _ => n⟩
  rcases isEmpty_or_nonempty W with em | ⟨⟨w0⟩⟩
  · exact ⟨∅, fun a _ => (em.false a).elim, id, fun a => (em.false a).elim⟩
  haveI : Nonempty W := ⟨w0⟩
  choose! z z1 z2 using hole
  let k' : W → Finset W := fun s => if hs : s ∈ S then k ⟨s, hs⟩ else ∅
  have hk : ∀ s (hs : s ∈ S), k' s = k ⟨s, hs⟩ := fun s hs => dif_pos hs
  refine ⟨_, fun a ha => ?_, glue d.toParts d.cover d.critical (h := k') (hole := z) (fun s hs s' hs' e => ?_) (fun s hs => ?_) z1⟩
  · simp only [mem_filter, mem_univ, true_and]
    intro D hD no e
    by_cases q : D ⊆ Q
    · obtain ⟨s, hs⟩ := kC ⟨D, hD⟩ q
      exact no s s.2 (by rw [hk s s.2, Subtype.coe_eta, hs])
    · exact z2 D hD q (e ▸ ha)
  · rw [hk s hs, hk s' hs'] at e
    exact congrArg Subtype.val (ki (Subtype.ext e))
  · rw [hk s hs]; exact ⟨(k ⟨s, hs⟩).2, kR ⟨s, hs⟩⟩

/-! ### Connected components -/

/-- The vertices outside `U`. -/
abbrev Out (U : Finset W) := {w : W // w ∉ U}

/-- The graph after deleting `U`. -/
abbrev del (K : SimpleGraph W) (U : Finset W) : SimpleGraph (Out U) := K.comap Subtype.val

/-- The vertices of a component of `K - U`. -/
noncomputable def verts {U : Finset W} (c : (del K U).ConnectedComponent) : Finset W := univ.filter fun w => ∃ h : w ∉ U, (del K U).connectedComponentMk ⟨w, h⟩ = c

/-- **The number of odd components of `K - U` with all vertices in `Q`.** -/
noncomputable def oddIn (K : SimpleGraph W) (Q U : Finset W) : ℕ := #(univ.filter fun c : (del K U).ConnectedComponent => Odd #(verts c) ∧ verts c ⊆ Q)

theorem verts_disj {U : Finset W} {c d : (del K U).ConnectedComponent} {a : W} (hc : a ∈ verts c) (hd : a ∈ verts d) : c = d := by
  obtain ⟨h, e⟩ := (mem_filter.1 hc).2
  obtain ⟨h', e'⟩ := (mem_filter.1 hd).2
  exact e.symm.trans e'

theorem oddIn_parts (Q U : Finset W) : ∃ P, Parts K univ U P ∧ (∀ D ∈ P, D ⊆ Q) ∧ #P = oddIn K Q U := by
  refine ⟨(univ.filter fun c : (del K U).ConnectedComponent => Odd #(verts c) ∧ verts c ⊆ Q).image verts, ⟨subset_univ _, fun D hD => ?_, fun D hD D' hD' a ha ha' => ?_, fun D hD a ha b hb k => ?_⟩, fun D hD => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hD
    exact ⟨fun a ha => mem_sdiff.2 ⟨mem_univ _, (mem_filter.1 ha).2.1⟩, (mem_filter.1 hc).2.1⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hD
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hD'
    rw [verts_disj ha ha']
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hD
    obtain ⟨h, e⟩ := (mem_filter.1 ha).2
    have hb := (mem_sdiff.1 hb).2
    refine mem_filter.2 ⟨mem_univ _, hb, ?_⟩
    rw [← e]
    exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show (del K U).Adj ⟨b, hb⟩ ⟨a, h⟩ from k.symm))
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hD; exact (mem_filter.1 hc).2.2
  · refine card_image_of_injOn fun c hc d hd e => ?_
    obtain ⟨a, ha⟩ := card_pos.1 (mem_filter.1 hc).2.1.pos
    exact verts_disj ha (show a ∈ verts d from e ▸ ha)

theorem parts_oddIn {Q U : Finset W} {P : Finset (Finset W)} (p : Parts K univ U P) (hQ : ∀ D ∈ P, D ⊆ Q) : #P ≤ oddIn K Q U := by
  have ex : ∀ D ∈ P, ∃ c : (del K U).ConnectedComponent, Odd #(verts c) ∧ verts c ⊆ D := by
    intro D hD
    -- a component that meets `D` lies in `D`
    have cl : ∀ c : (del K U).ConnectedComponent, ∀ a ∈ D, a ∈ verts c → verts c ⊆ D := by
      intro c a aD ac b bc
      obtain ⟨ha, ea⟩ := (mem_filter.1 ac).2
      obtain ⟨hb, eb⟩ := (mem_filter.1 bc).2
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (ea.trans eb.symm)
      have : ∀ u v : Out U, (del K U).Walk u v → u.1 ∈ D → v.1 ∈ D := by
        intro u v w
        induction w with
        | nil => exact id
        | @cons u v x k _ ih => exact fun hu => ih (p.closed D hD u.1 hu v.1 (mem_sdiff.2 ⟨mem_univ _, v.2⟩) k)
      exact this _ _ w aD
    by_contra k
    push Not at k
    have e : D = (univ.filter fun c : (del K U).ConnectedComponent => verts c ⊆ D).biUnion verts := by
      ext a
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      refine ⟨fun ha => ?_, fun ⟨c, hc, ha⟩ => hc ha⟩
      have n := (mem_sdiff.1 ((p.part D hD).1 ha)).2
      have m : a ∈ verts ((del K U).connectedComponentMk ⟨a, n⟩) := mem_filter.2 ⟨mem_univ _, n, rfl⟩
      exact ⟨_, cl _ a ha m, m⟩
    have o := (p.part D hD).2
    rw [e, card_biUnion fun c _ d _ n => Finset.disjoint_left.2 fun a h1 h2 => n (verts_disj h1 h2)] at o
    refine (Nat.not_odd_iff_even.2 ?_) o
    exact even_sum _ fun c hc => by
      by_contra q
      exact k c (Nat.not_even_iff_odd.1 q) (mem_filter.1 hc).2
  rcases P.eq_empty_or_nonempty with rfl | ⟨D0, h0⟩
  · simp
  haveI : Nonempty (del K U).ConnectedComponent := ⟨(ex D0 h0).choose⟩
  choose! c c1 c2 using ex
  refine card_le_card_of_injOn c (fun D hD => mem_coe.2 (mem_filter.2 ⟨mem_univ _, c1 D hD, (c2 D hD).trans (hQ D hD)⟩)) fun D hD D' hD' e => ?_
  obtain ⟨a, ha⟩ := card_pos.1 (c1 D hD).pos
  exact p.disj D hD D' hD' a (c2 D hD ha) (c2 D' hD' (e ▸ ha))

/-- **The exact obstruction**: there is a matching that covers all required vertices exactly if no set `U` leaves more than `|U|` odd components made of required vertices only. -/
theorem matching_iff (K : SimpleGraph W) (Q : Finset W) : (∃ M : K.Subgraph, M.IsMatching ∧ (Q : Set W) ⊆ M.verts) ↔ ∀ U, oddIn K Q U ≤ #U := by
  rw [← covers_iff]
  constructor
  · intro h U
    obtain ⟨P, p, hQ, e⟩ := oddIn_parts (K := K) Q U
    rw [← e]; exact parts_le h p hQ
  · exact fun h => covers_of fun U P p hQ => (parts_oddIn p hQ).trans (h U)

end CompletedPairs
