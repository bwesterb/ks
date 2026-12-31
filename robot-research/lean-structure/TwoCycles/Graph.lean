import TwoCycles.Cycles
import FrameRings.Frames
import Mathlib.Algebra.Field.ZMod

/-!
# From the choice lemma to cyclically oriented right angles (060l, section 3)

`packs_extra`: in an uncolourable graph with a cyclic orientation, after deleting any set `Z` of extra pairs with `|Z| + m ≤ 3`, `m < 3`, there are `m`
disjoint sets of extra pairs, each unbalanced together with the edges in bases.
-/

open SimpleGraph FrameRings Set

namespace TwoCycles

variable {V : Type} {G : SimpleGraph V}

/-- The extra pairs. -/
abbrev ExtraEdge (G : SimpleGraph V) := {e : Sym2 V // ∃ v w, e = s(v, w) ∧ ExtraPair G v w}

/-- One end of an extra pair; `tgt` is the other. -/
noncomputable def src (e : ExtraEdge G) : V := (Quot.out e.1).1
/-- The other end. -/
noncomputable def tgt (e : ExtraEdge G) : V := (Quot.out e.1).2

theorem ends_eq (e : ExtraEdge G) : s(src e, tgt e) = e.1 := Quot.out_eq e.1

theorem ExtraPair.symm {v w : V} (h : ExtraPair G v w) : ExtraPair G w v := ⟨h.1.symm, fun ⟨u, a, b⟩ => h.2 ⟨u, b, a⟩⟩

theorem extra_of_eq {e : ExtraEdge G} {v w : V} (h : e.1 = s(v, w)) : ExtraPair G v w := by
  obtain ⟨a, b, h1, h2⟩ := e.2
  rw [h1] at h
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h2, h2.symm]

theorem extra_ends (e : ExtraEdge G) : ExtraPair G (src e) (tgt e) := extra_of_eq (ends_eq e).symm

theorem adj_iff {v w : V} : G.Adj v w ↔ InBase G v w ∨ ExtraPair G v w := by
  unfold InBase ExtraPair; rw [← and_or_left]; exact ⟨fun h => ⟨h, Classical.em _⟩, fun h => h.1⟩

/-- The equations of the edges in bases. -/
def baseEqs (O : Orientation G) : Set (V × V × ZMod 3) := {r | InBase G r.1 r.2.1 ∧ r.2.2 = O.arrow r.1 r.2.1}

/-- The gain of an extra pair. -/
noncomputable def extraGain (O : Orientation G) (e : ExtraEdge G) : ZMod 3 := O.arrow (src e) (tgt e)

/-- The graph of the edges in bases and the extra pairs of `S`. -/
def partGraph (S : Set (ExtraEdge G)) : SimpleGraph V where
  Adj v w := InBase G v w ∨ ∃ e ∈ S, e.1 = s(v, w)
  symm := ⟨fun _ _ h => h.imp (fun h => (baseGraph G).symm.symm _ _ h) fun ⟨e, h1, h2⟩ => ⟨e, h1, h2.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.1.ne rfl) fun ⟨_, _, h2⟩ => (extra_of_eq h2).1.ne rfl⟩

theorem partGraph_le (S : Set (ExtraEdge G)) : partGraph S ≤ G := fun _ _ h => h.elim (fun h => h.1) fun ⟨_, _, h2⟩ => (extra_of_eq h2).1

theorem sat_part (O : Orientation G) {S : Set (ExtraEdge G)} {h : V → ZMod 3} :
    Sat (baseEqs O ∪ eqs src tgt (extraGain O) S) h ↔ ∀ v w, (partGraph S).Adj v w → h w - h v = O.arrow v w := by
  rw [sat_union, sat_eqs]
  constructor
  · rintro ⟨h1, h2⟩ v w (hb | ⟨e, he, h3⟩)
    · exact h1 _ _ _ ⟨hb, rfl⟩
    · have h4 := h2 e he
      rw [← ends_eq] at h3
      have h5 := (extra_ends e).1
      rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h4
      · rw [O.anti _ _ h5]; rw [extraGain] at h4; rw [← h4]; ring
  · intro h1
    exact ⟨fun u v g hg => (h1 _ _ (Or.inl hg.1)).trans hg.2.symm, fun e he => h1 _ _ (Or.inr ⟨e, he, (ends_eq e).symm⟩)⟩

theorem arrow_ne (O : Orientation G) {v w : V} (h : G.Adj v w) : O.arrow v w ≠ 0 := by
  rcases O.one v w h with e | e <;> rw [e] <;> decide

theorem step3 : ∀ a c : ZMod 3, c ≠ 0 → a = 0 ∨ a + c = 0 ∨ a + c + c = 0 := by decide

/-- Potentials that respect the bases and give no extra pair two zeros are a colouring. -/
theorem colourable_of_potential (O : Orientation G) {h : V → ZMod 3} (h1 : Sat (baseEqs O) h) (h2 : ∀ e : ExtraEdge G, ¬(h (src e) = 0 ∧ h (tgt e) = 0)) :
    Colourable G := by
  refine ⟨{v | h v = 0}, fun v hv w hw ha => ?_, fun T hT => ?_⟩
  · have hv : h v = 0 := hv
    have hw : h w = 0 := hw
    rcases adj_iff.1 ha with hb | hb
    · refine arrow_ne O ha ?_
      rw [← h1 _ _ _ (show (v, w, O.arrow v w) ∈ baseEqs O from ⟨hb, rfl⟩)]; simp [hv, hw]
    · have h3 := ends_eq ⟨s(v, w), v, w, rfl, hb⟩
      refine h2 ⟨s(v, w), v, w, rfl, hb⟩ ?_
      rcases Sym2.eq_iff.1 h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> exact ⟨by assumption, by assumption⟩
  · classical
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 hT
    have e1 := h1 _ _ _ (show (a, b, O.arrow a b) ∈ baseEqs O from ⟨⟨hab, c, hac.symm, hbc.symm⟩, rfl⟩)
    have e2 := h1 _ _ _ (show (b, c, O.arrow b c) ∈ baseEqs O from ⟨⟨hbc, a, hab, hac⟩, rfl⟩)
    rw [← O.cyclic a b c hab hbc hac.symm] at e2
    have e3 : h b = h a + O.arrow a b := by rw [← e1]; ring
    have e4 : h c = h a + O.arrow a b + O.arrow a b := by rw [← e3]; rw [← e2]; ring
    rcases step3 (h a) _ (arrow_ne O hab) with e | e | e
    · exact ⟨a, by simp, e⟩
    · exact ⟨b, by simp, e3.trans e⟩
    · exact ⟨c, by simp, e4.trans e⟩

/-- **The use of the choice lemma.**  Delete any set `Z` of extra pairs; there remain `m` disjoint sets, if `|Z| + m ≤ 3` and `m ≤ 2`. -/
theorem packs_extra [Finite V] (O : Orientation G) (hG : ¬Colourable G) (Z : Finset (ExtraEdge G)) {m : ℕ} (hm : m < 3) (hZ : Z.card + m ≤ 3) :
    Packs (baseEqs O) src tgt (extraGain O) {e | e ∉ Z} m := by
  classical
  have := Fintype.ofFinite (ExtraEdge G)
  by_contra hc
  by_cases hD : Balanced (baseEqs O)
  · obtain ⟨h, h1, h2, h3⟩ := choice (s := src) (t := tgt) (g := extraGain O) (a := fun _ => 0) (b := fun _ => 0) (X := Z)
      (p := fun e => src e.1) (r := fun e => tgt e.1) (a' := fun _ => 0) (b' := fun _ => 0)
      (fun e => by simpa [extraGain] using (arrow_ne O (extra_ends e).1).symm) (m := m) (by rw [ZMod.card]; exact hm) (by rw [ZMod.card, Fintype.card_coe]; exact hZ)
      (Finset.univ.filter fun e => e ∉ Z) _ hD (by simpa using hc)
    refine hG (colourable_of_potential O h1 fun e => ?_)
    by_cases he : e ∈ Z
    · exact h3 ⟨e, he⟩
    · exact h2 e (by simpa using he)
  · exact hc ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ _ => disjoint_empty _, fun _ hb => hD (hb.imp fun h hh => hh.mono subset_union_left)⟩

/-! ### Part 1: edge-disjoint cycles in the ray graph -/

theorem anti_part (O : Orientation G) {H : SimpleGraph V} (hH : H ≤ G) : Anti H O.arrow := fun a b h => O.anti a b (hH h)

/-- **A cycle can be made reduced**: if the edges in bases and `S` are unbalanced, there is a simple cycle with nonzero gain in them that uses at most
one edge of every base. -/
theorem exists_reduced (O : Orientation G) {S : Set (ExtraEdge G)} (h : ¬Balanced (baseEqs O ∪ eqs src tgt (extraGain O) S)) :
    ∃ (a : V) (p : (partGraph S).Walk a a), p.IsCycle ∧ gain O.arrow p ≠ 0 ∧
      ∀ b x z, G.Adj b x → G.Adj x z → G.Adj z b → s(b, x) ∈ p.edges → s(b, z) ∉ p.edges := by
  have hγ := anti_part O (partGraph_le S)
  obtain ⟨a, p, h1, h2⟩ := exists_shortest (H := partGraph S) hγ fun ⟨k, hk⟩ => h ⟨k, (sat_part O).2 hk⟩
  refine ⟨a, p, h1, h2.1, fun b x z a1 a2 a3 e1 e2 => h2.no_shortcut hγ e1 e2 (Or.inl ⟨a2, b, a1, a3.symm⟩) ?_⟩
  rw [← O.cyclic b x z a1 a2 a3, O.anti _ _ a3, ← O.cyclic x z b a2 a3 a1, ← O.cyclic b x z a1 a2 a3]
  generalize O.arrow b x = c
  revert c; decide

/-- Off a reduced cycle the rest is still unbalanced: every edge of a base can be replaced by the two others. -/
theorem second_cycle (O : Orientation G) {S S' : Set (ExtraEdge G)} (hS : Disjoint S S')
    (h' : ¬Balanced (baseEqs O ∪ eqs src tgt (extraGain O) S')) {a : V} {p : (partGraph S).Walk a a}
    (hp : ∀ b x z, G.Adj b x → G.Adj x z → G.Adj z b → s(b, x) ∈ p.edges → s(b, z) ∉ p.edges) :
    ∃ (b : V) (q : (partGraph S').Walk b b), q.IsCycle ∧ gain O.arrow q ≠ 0 ∧ ∀ e ∈ q.edges, e ∉ p.edges := by
  have hγ := anti_part O (partGraph_le S')
  have hle : (partGraph S').deleteEdges {e | e ∈ p.edges} ≤ partGraph S' := deleteEdges_le _
  have hn : ¬∃ h : V → ZMod 3, ∀ u v, ((partGraph S').deleteEdges {e | e ∈ p.edges}).Adj u v → h v - h u = O.arrow u v := by
    rintro ⟨k, hk⟩
    refine h' ⟨k, (sat_part O).2 fun v w hvw => ?_⟩
    simp only [deleteEdges_adj, mem_ofPred_eq] at hk
    by_cases he : s(v, w) ∈ p.edges
    · rcases hvw with hb | ⟨e, he', h3⟩
      · obtain ⟨hb, u, a1, a2⟩ := hb
        have k1 := hk v u ⟨Or.inl ⟨a1.symm, w, hb.symm, a2.symm⟩, hp v w u hb a2.symm a1 he⟩
        have k2 := hk u w ⟨Or.inl ⟨a2, v, a1.symm, hb⟩, fun h => hp w v u hb.symm a1.symm a2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])⟩
        have c1 := O.cyclic v w u hb a2.symm a1
        have c2 := O.cyclic w u v a2.symm a1 hb
        have : k w - k v = O.arrow v u + O.arrow u w := by rw [← k1, ← k2]; ring
        rw [this, O.anti u v a1, O.anti w u a2.symm, ← c2, ← c1]
        generalize O.arrow v w = c
        revert c; decide
      · exfalso
        have h4 := p.adj_of_mem_edges he
        rcases h4 with h4 | ⟨e', h5, h6⟩
        · exact (extra_of_eq h3).2 h4.2
        · exact Set.disjoint_left.1 hS h5 (by rwa [show e' = e from Subtype.ext (h6.trans h3.symm)])
    · exact hk v w ⟨hvw, he⟩
  obtain ⟨b, q, h1, h2⟩ := exists_shortest (H := (partGraph S').deleteEdges {e | e ∈ p.edges}) (fun a b h => hγ a b (hle h)) (γ := O.arrow) hn
  refine ⟨b, q.mapLe hle, (Walk.isCycle_mapLe hle).2 h1, by rw [gain_mapLe]; exact h2.1, fun e he => ?_⟩
  rw [Walk.edges_mapLe_eq_edges] at he
  have := q.edges_subset_edgeSet he
  rw [edgeSet_deleteEdges] at this
  exact this.2

/-! ### The graph of rays and frames -/

/-- The bases, and the extra pairs in `S`. -/
def Allowed (S : Set (ExtraEdge G)) (F : FrameRings.Frame G) : Prop := Frame.IsBase F ∨ ∃ e ∈ S, ∀ v ∈ e.1, v ∈ F

/-- The rays and the allowed frames. -/
def ringGraph (S : Set (ExtraEdge G)) : SimpleGraph (V ⊕ FrameRings.Frame G) where
  Adj p q := (rayFrameGraph G).Adj p q ∧ ∀ F, p = .inr F ∨ q = .inr F → Allowed S F
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun F hF => h.2 F hF.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem ringGraph_le (S : Set (ExtraEdge G)) : ringGraph S ≤ rayFrameGraph G := fun _ _ h => h.1

theorem anti_slots (L : Slots G) : Anti (rayFrameGraph G) (slotGain L) := by
  rintro (v | F) (w | F') h
  · exact h.elim
  · exact (neg_neg (slotGain L (.inr F') (.inl v))).symm
  · rfl
  · exact h.elim

theorem Fits.eq {O : Orientation G} {L : Slots G} (hL : Fits O L) {F : FrameRings.Frame G} {v w : V} (hv : v ∈ F) (hw : w ∈ F) (hvw : v ≠ w) :
    slotGain L (.inr F) (.inl w) - slotGain L (.inr F) (.inl v) = O.arrow v w := hL F v hv w hw hvw

theorem not_potential_frames {O : Orientation G} {L : Slots G} (hL : Fits O L) {S : Set (ExtraEdge G)}
    (h : ¬Balanced (baseEqs O ∪ eqs src tgt (extraGain O) S)) :
    ¬∃ k : V ⊕ FrameRings.Frame G → ZMod 3, ∀ p q, (ringGraph S).Adj p q → k q - k p = slotGain L p q := by
  rintro ⟨k, hk⟩
  refine h ⟨fun v => k (.inl v), (sat_part O).2 fun v w hvw => ?_⟩
  obtain ⟨F, hv, hw, hF⟩ : ∃ F : FrameRings.Frame G, v ∈ F ∧ w ∈ F ∧ Allowed S F := by
    rcases hvw with ⟨hb, u, a1, a2⟩ | ⟨e, he, h3⟩
    · classical
      exact ⟨⟨{v, w, u}, Or.inl (is3Clique_iff.2 ⟨_, _, _, hb, a1.symm, a2.symm, rfl⟩)⟩, mem_frame.2 (by simp), mem_frame.2 (by simp),
        Or.inl (is3Clique_iff.2 ⟨_, _, _, hb, a1.symm, a2.symm, rfl⟩)⟩
    · obtain ⟨F, hv, hw⟩ := exists_frame (extra_of_eq h3).1
      exact ⟨F, hv, hw, Or.inr ⟨e, he, fun u hu => by rw [h3, Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption⟩⟩
  have hF' : ∀ F', (Sum.inr F : V ⊕ FrameRings.Frame G) = .inr F' ∨ (Sum.inl v : V ⊕ FrameRings.Frame G) = .inr F' → Allowed S F' := by
    rintro F' (e | e) <;> simp at e; rwa [← e]
  have hF'' : ∀ F', (Sum.inr F : V ⊕ FrameRings.Frame G) = .inr F' ∨ (Sum.inl w : V ⊕ FrameRings.Frame G) = .inr F' → Allowed S F' := by
    rintro F' (e | e) <;> simp at e; rwa [← e]
  have h1 := hk (.inr F) (.inl v) ⟨hv, hF'⟩
  have h2 := hk (.inr F) (.inl w) ⟨hw, hF''⟩
  rw [← hL.eq hv hw ((partGraph_le S) hvw).ne, ← h1, ← h2]; ring

theorem potential_frames {O : Orientation G} {L : Slots G} (hL : Fits O L) {S : Set (ExtraEdge G)}
    (h : Balanced (baseEqs O ∪ eqs src tgt (extraGain O) S)) :
    ∃ k : V ⊕ FrameRings.Frame G → ZMod 3, ∀ p q, (ringGraph S).Adj p q → k q - k p = slotGain L p q := by
  obtain ⟨h, hh⟩ := h
  rw [sat_part] at hh
  have hne : ∀ F : FrameRings.Frame G, ∃ v, v ∈ F := fun F => by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by have := F.two_le; omega : 0 < F.1.card); exact ⟨a, ha⟩
  choose f hf using hne
  have key : ∀ F v, v ∈ F → Allowed S F → h v - (h (f F) - slotGain L (.inr F) (.inl (f F))) = slotGain L (.inr F) (.inl v) := by
    intro F v hv hF
    by_cases e : f F = v
    · rw [e]; ring
    have h1 : (partGraph S).Adj (f F) v := by
      have ha := F.adj (hf F) hv e
      rcases adj_iff.1 ha with hb | hb
      · exact Or.inl hb
      · right
        rcases hF with hF | ⟨e', he, hF⟩
        · exfalso
          obtain ⟨u, hu, hu'⟩ : ∃ u ∈ F.1, u ∉ ({f F, v} : Set V) := by
            classical
            by_contra hc
            push Not at hc
            have := Finset.card_le_card (show F.1 ⊆ {f F, v} from fun u hu => by simpa using hc u hu)
            have h2 := Finset.card_le_two (a := f F) (b := v)
            rw [hF.card_eq] at this; omega
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hu'
          exact hb.2 ⟨u, F.adj hu (hf F) hu'.1, F.adj hu hv hu'.2⟩
        · refine ⟨e', he, ?_⟩
          have h2 := extra_ends e'
          have m1 := hF (src e') (by rw [← ends_eq]; simp)
          have m2 := hF (tgt e') (by rw [← ends_eq]; simp)
          have k1 : ∀ u ∈ F, u = src e' ∨ u = tgt e' := fun u hu => by
            by_contra hc
            push Not at hc
            exact h2.2 ⟨u, F.adj hu m1 hc.1, F.adj hu m2 hc.2⟩
          rw [← ends_eq]
          rcases k1 _ (hf F) with e1 | e1 <;> rcases k1 _ hv with e2 | e2
          · exact absurd (e1.trans e2.symm) e
          · rw [e1, e2]
          · rw [e1, e2]; exact Sym2.eq_swap
          · exact absurd (e1.trans e2.symm) e
    have h2 := hh _ _ h1
    rw [← hL.eq (hf F) hv e] at h2
    linear_combination h2
  refine ⟨Sum.elim h fun F => h (f F) - slotGain L (.inr F) (.inl (f F)), ?_⟩
  rintro (v | F) (w | F') ha
  · exact ha.1.elim
  · have := key F' v ha.1 (ha.2 F' (Or.inr rfl))
    have e : slotGain L (.inl v) (.inr F') = -slotGain L (.inr F') (.inl v) := rfl
    rw [e, ← this]; simp
  · exact key F w ha.1 (ha.2 F (Or.inl rfl))
  · exact ha.1.elim

theorem allowed_of_mem {S : Set (ExtraEdge G)} {p q : V ⊕ FrameRings.Frame G} (c : (ringGraph S).Walk p q) {F : FrameRings.Frame G} {v : V}
    (h : s(.inl v, .inr F) ∈ c.edges) : Allowed S F := (c.adj_of_mem_edges h).2 F (Or.inr rfl)

/-- Two different extra pairs are different frames. -/
theorem allowed_disjoint {S S' : Set (ExtraEdge G)} (hS : Disjoint S S') {F : FrameRings.Frame G} (h : Allowed S F) (h' : Allowed S' F) : Frame.IsBase F := by
  rcases h with h | ⟨e, he, h⟩
  · exact h
  rcases h' with h' | ⟨e', he', h'⟩
  · exact h'
  exfalso
  have m1 := h (src e) (by rw [← ends_eq]; simp)
  have m2 := h (tgt e) (by rw [← ends_eq]; simp)
  have k1 : ∀ u ∈ F, u = src e ∨ u = tgt e := fun u hu => by
    by_contra hc
    push Not at hc
    exact (extra_ends e).2 ⟨u, F.adj hu m1 hc.1, F.adj hu m2 hc.2⟩
  have m1' := k1 _ (h' (src e') (by rw [← ends_eq]; simp))
  have m2' := k1 _ (h' (tgt e') (by rw [← ends_eq]; simp))
  have hne := (extra_ends e').1.ne
  refine Set.disjoint_left.1 hS he (?_ : e ∈ S')
  suffices h : e = e' by rwa [h]
  apply Subtype.ext
  rw [← ends_eq e, ← ends_eq e']
  rcases m1' with e1 | e1 <;> rcases m2' with e2 | e2
  · exact absurd (e1.trans e2.symm) hne
  · rw [e1, e2]
  · rw [e1, e2]; exact Sym2.eq_swap
  · exact absurd (e1.trans e2.symm) hne

/-- An unbalanced simple cycle in the graph of rays and frames that uses only bases and the extra pairs of `S`. -/
theorem exists_frame_cycle {O : Orientation G} {L : Slots G} (hL : Fits O L) {S : Set (ExtraEdge G)}
    (h : ¬Balanced (baseEqs O ∪ eqs src tgt (extraGain O) S)) :
    ∃ (a : V ⊕ FrameRings.Frame G) (c : (rayFrameGraph G).Walk a a), c.IsCycle ∧ gain (slotGain L) c ≠ 0 ∧
      ∀ v F, s(.inl v, .inr F) ∈ c.edges → Allowed S F := by
  obtain ⟨a, c, h1, h2⟩ := exists_shortest (H := ringGraph S) (fun a b h => anti_slots L a b h.1) (not_potential_frames hL h)
  refine ⟨a, c.mapLe (ringGraph_le S), (Walk.isCycle_mapLe _).2 h1, by rw [gain_mapLe]; exact h2.1, fun v F hF => ?_⟩
  rw [Walk.edges_mapLe_eq_edges] at hF
  exact allowed_of_mem c hF

theorem avoid3 : ∀ a b : ZMod 3, ∃ r, r ≠ a ∧ r ≠ b := by decide

/-- **No single incidence meets all unbalanced cycles.**  An uncolourable graph, any slots, any ray `v₀` in a frame `F₀`: there is an unbalanced simple
cycle in the graph of rays and frames that does not pass between `v₀` and `F₀`. -/
theorem avoid_incidence (hG : ¬Colourable G) (L : Slots G) (v₀ : V) (F₀ : FrameRings.Frame G) :
    ∃ (a : V ⊕ FrameRings.Frame G) (c : (rayFrameGraph G).Walk a a), c.IsCycle ∧ gain (slotGain L) c ≠ 0 ∧ s(.inl v₀, .inr F₀) ∉ c.edges := by
  have hle : (rayFrameGraph G).deleteEdges {s(.inl v₀, .inr F₀)} ≤ rayFrameGraph G := deleteEdges_le _
  have hn : ¬∃ h : V ⊕ FrameRings.Frame G → ZMod 3, ∀ u v, ((rayFrameGraph G).deleteEdges {s(.inl v₀, .inr F₀)}).Adj u v → h v - h u = slotGain L u v := by
    rintro ⟨k, hk⟩
    obtain ⟨r, r1, r2⟩ := avoid3 (k (.inl v₀)) (k (.inr F₀) + slotGain L (.inr F₀) (.inl v₀))
    have key : ∀ F v, v ∈ F → (k (.inl v) = r ↔ k (.inr F) + slotGain L (.inr F) (.inl v) = r) := by
      intro F v hv
      by_cases e : v = v₀ ∧ F = F₀
      · obtain ⟨rfl, rfl⟩ := e
        exact ⟨fun h => absurd h.symm r1, fun h => absurd h.symm r2⟩
      · have ha : ((rayFrameGraph G).deleteEdges {s(.inl v₀, .inr F₀)}).Adj (.inr F) (.inl v) := by
          rw [deleteEdges_adj]
          refine ⟨hv, fun h => e ?_⟩
          rcases Sym2.eq_iff.1 (mem_singleton_iff.1 h) with ⟨h, -⟩ | ⟨h, h'⟩
          · simp at h
          · exact ⟨Sum.inl_injective h', Sum.inr_injective h⟩
        have := hk _ _ ha
        rw [← this]; constructor <;> intro h <;> rw [← h] <;> ring
    refine hG ⟨{v | k (.inl v) = r}, fun v hv w hw ha => ?_, fun T hT => ?_⟩
    · obtain ⟨F, h1, h2⟩ := exists_frame ha
      have e1 := (key F v h1).1 hv
      have e2 := (key F w h2).1 hw
      exact ha.ne (L.inj F v h1 w h2 (add_left_cancel (e1.trans e2.symm) : slotGain L (.inr F) (.inl v) = slotGain L (.inr F) (.inl w)))
    · let F : FrameRings.Frame G := ⟨T, Or.inl hT⟩
      have hinj : Set.InjOn (L.place F) T := fun v hv w hw e => L.inj F v hv w hw e
      have himg : T.image (L.place F) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn hinj, hT.card_eq, Fintype.card_fin]
      obtain ⟨v, hv, e⟩ := Finset.mem_image.1 (himg ▸ Finset.mem_univ (show Fin 3 from r - k (.inr F)))
      refine ⟨v, hv, (key F v hv).2 ?_⟩
      have : slotGain L (.inr F) (.inl v) = r - k (.inr F) := e
      rw [this]; ring
  obtain ⟨a, c, h1, h2⟩ := exists_shortest (H := (rayFrameGraph G).deleteEdges {s(.inl v₀, .inr F₀)}) (γ := slotGain L) (fun a b h => anti_slots L a b (hle h)) hn
  refine ⟨a, c.mapLe hle, (Walk.isCycle_mapLe _).2 h1, by rw [gain_mapLe]; exact h2.1, fun he => ?_⟩
  rw [Walk.edges_mapLe_eq_edges] at he
  have := c.edges_subset_edgeSet he
  rw [edgeSet_deleteEdges] at this
  exact this.2 rfl

end TwoCycles
