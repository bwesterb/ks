import FrameRings.GraphLemma
import FrameRings.Statement

/-! # Frames of a graph: colourings and connectivity (sections 1 to 5, without angles) -/

open SimpleGraph

namespace FrameRings

variable {V : Type} {G : SimpleGraph V}

theorem mem_frame {F : Frame G} {v : V} : v ∈ F ↔ v ∈ F.1 := Iff.rfl

theorem Frame.isClique (F : Frame G) : G.IsClique F.1 := by
  rcases F.2 with h | ⟨h, -⟩ <;> exact h.isClique

theorem Frame.adj (F : Frame G) {a b : V} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) : G.Adj a b := F.isClique ha hb hab

theorem Frame.card_le (F : Frame G) : F.1.card ≤ 3 := by
  rcases F.2 with h | ⟨h, -⟩ <;> rw [h.card_eq]
  omega

theorem Frame.two_le (F : Frame G) : 2 ≤ F.1.card := by
  rcases F.2 with h | ⟨h, -⟩ <;> rw [h.card_eq]
  omega

/-- A frame has a ray different from a given one. -/
theorem Frame.exists_ne (F : Frame G) (v : V) : ∃ u ∈ F, u ≠ v :=
  Finset.exists_mem_ne (by have := F.two_le; omega) v

/-- Every edge is in a frame. -/
theorem exists_frame {a b : V} (h : G.Adj a b) : ∃ F : Frame G, a ∈ F ∧ b ∈ F := by
  classical
  by_cases k : ∃ u, G.Adj u a ∧ G.Adj u b
  · obtain ⟨u, ha, hb⟩ := k
    have hF : IsFrameSet G {a, b, u} := Or.inl (is3Clique_iff.2 ⟨a, b, u, h, ha.symm, hb.symm, rfl⟩)
    exact ⟨⟨_, hF⟩, mem_frame.2 (by simp), mem_frame.2 (by simp)⟩
  · have hF : IsFrameSet G {a, b} := by
      refine Or.inr ⟨⟨?_, Finset.card_pair h.ne⟩, fun u => ?_⟩
      · rw [Finset.coe_pair, isClique_pair]; exact fun _ => h
      · by_contra hn
        push Not at hn
        exact k ⟨u, hn a (by simp), hn b (by simp)⟩
    exact ⟨⟨_, hF⟩, mem_frame.2 (by simp), mem_frame.2 (by simp)⟩

/-! ### Choices are colourings -/

variable {L : Slots G}

/-- One slot per frame, the same decision for a ray in all its frames: a colouring. -/
theorem colourable_of_choice {s : Frame G → Fin 3}
    (h : ∀ F F' : Frame G, ∀ v ∈ F, v ∈ F' → s F = L.place F v → s F' = L.place F' v) : Colourable G := by
  refine ⟨{v | ∃ F : Frame G, v ∈ F ∧ s F = L.place F v}, ?_, ?_⟩
  · rintro v ⟨F, hF, e⟩ w ⟨F', hF', e'⟩ hvw
    obtain ⟨F'', hv, hw⟩ := exists_frame hvw
    have := L.inj F'' v hv w hw ((h F F'' v hF hv e).symm.trans (h F' F'' w hF' hw e'))
    exact hvw.ne this
  · intro t ht
    let F : Frame G := ⟨t, Or.inl ht⟩
    -- the three rays of a base fill the three slots
    have : Finset.image (L.place F) t = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn fun v hv w hw e => L.inj F v hv w hw e, ht.card_eq]; rfl
    obtain ⟨v, hv, e⟩ := Finset.mem_image.1 (this ▸ Finset.mem_univ (s F))
    exact ⟨v, hv, F, hv, e.symm⟩

theorem colourable_of_consistent {σ : Links (frameGraph G) (Fin 3)} (hσ : KeepsRays L σ) {s : Frame G → Fin 3}
    (hs : Consistent σ s) : Colourable G := by
  refine colourable_of_choice (L := L) (s := s) fun F F' v hv hv' e => ?_
  by_cases k : F = F'
  · subst k; exact e
  · rw [← hs F F' ⟨k, v, hv, hv'⟩, e, hσ F F' k v hv hv']

theorem colourable_of_consistent_ray {m : V → Frame G → Equiv.Perm (Fin 3)} (hm : IsIncidence L m)
    {s : V ⊕ Frame G → Fin 3} (hs : Consistent (incidence m) s) : Colourable G := by
  have key : ∀ (F : Frame G), ∀ v ∈ F, (s (.inr F) = L.place F v ↔ s (.inl v) = 0) := by
    intro F v hv
    have h : m v F (s (.inr F)) = s (.inl v) := hs (.inr F) (.inl v) hv
    rw [← h, ← hm F v hv, (m v F).injective.eq_iff]
  exact colourable_of_choice (L := L) (s := fun F => s (.inr F)) fun F F' v hv hv' e =>
    (key F' v hv').2 ((key F v hv).1 e)

/-- A permutation of the three slots that takes `a` to 0, and `b` to 0 or 1. -/
theorem exists_perm : ∀ a b : Fin 3, ∃ π : Equiv.Perm (Fin 3), π a = 0 ∧ π b = if a = b then 0 else 1 := by decide +kernel

/-- **Section 5, from a colouring to maps** (no condition on connectivity). -/
theorem exists_incidence_of_colourable (L : Slots G) (h : Colourable G) :
    ∃ m, IsIncidence L m ∧ ∃ s, Consistent (incidence m) s := by
  classical
  obtain ⟨c, h1, h2⟩ := h
  -- the chosen slot of a frame
  have hF : ∀ F : Frame G, ∃ i, ∀ v ∈ F, (L.place F v = i ↔ v ∈ c) := by
    intro F
    by_cases k : ∃ v ∈ F, v ∈ c
    · obtain ⟨v, hv, hvc⟩ := k
      refine ⟨L.place F v, fun w hw => ⟨fun e => L.inj F w hw v hv e ▸ hvc, fun hwc => ?_⟩⟩
      by_contra e
      exact h1 w hwc v hvc (F.adj hw hv fun e' => e (e' ▸ rfl))
    · push Not at k
      have h2' : F.1.card < 3 := by
        rcases F.2 with h | ⟨h, -⟩
        · obtain ⟨v, hv, hvc⟩ := h2 _ h
          exact absurd hvc (k v hv)
        · rw [h.card_eq]; omega
      obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin 3)), i ∉ F.1.image (L.place F) :=
        Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt Finset.card_image_le (by simpa using h2'))
      exact ⟨i, fun v hv => iff_of_false (fun e => hi (Finset.mem_image.2 ⟨v, hv, e⟩)) (k v hv)⟩
  choose i hi using hF
  choose π h3 h4 using exists_perm
  refine ⟨fun v F => π (L.place F v) (i F), fun F v _ => h3 _ _, Sum.elim (fun v => if v ∈ c then 0 else 1) i, ?_⟩
  have key : ∀ (F : Frame G), ∀ v ∈ F, π (L.place F v) (i F) (i F) = if v ∈ c then 0 else 1 := by
    intro F v hv
    rw [h4]; simp only [hi F v hv]
  rintro (v | F) (w | F') h
  · exact h.elim
  · show (π (L.place F' v) (i F'))⁻¹ (if v ∈ c then 0 else 1) = i F'
    rw [Equiv.Perm.inv_eq_iff_eq]; exact (key F' v h).symm
  · exact key F w h
  · exact h.elim

/-! ### Connectivity of the two graphs -/

/-- Reading a walk of rays as a sequence of frames.  `f` lists the allowed frames; every edge of `G'` is in one. -/
theorem frames_reachable {G' : SimpleGraph V} {T : Type} (f : T → Frame G)
    (hG : ∀ a b, G'.Adj a b → ∃ t, a ∈ f t ∧ b ∈ f t) {a b : V} (p : G'.Walk a b) :
    ∀ t t', a ∈ f t → b ∈ f t' → (∀ t t', f t = f t' → t = t') → ((frameGraph G).comap f).Reachable t t' := by
  have step : ∀ (a : V) (t t' : T), a ∈ f t → a ∈ f t' → (∀ t t', f t = f t' → t = t') →
      ((frameGraph G).comap f).Reachable t t' := by
    intro a t t' h h' hf
    by_cases k : t = t'
    · subst k; exact .refl _
    · exact Adj.reachable ⟨fun e => k (hf _ _ e), a, h, h'⟩
  induction p with
  | nil => exact fun t t' h h' hf => step _ t t' h h' hf
  | cons h p ih =>
    intro t t' h1 h2 hf
    obtain ⟨u, h3, h4⟩ := hG _ _ h
    exact (step _ t u h1 h3 hf).trans (ih u t' h4 h2 hf)

theorem frameGraph_preconnected (h : G.Preconnected) : (frameGraph G).Preconnected := by
  intro F F'
  obtain ⟨a, ha, -⟩ := F.exists_ne (Classical.choice (by
    obtain ⟨a, -⟩ := Finset.card_pos.1 (by have := F.two_le; omega : 0 < F.1.card); exact ⟨a⟩))
  obtain ⟨b, hb, -⟩ := F'.exists_ne a
  exact frames_reachable (T := Frame G) (fun F => F) (fun a b h => exists_frame h) (h a b).some F F' ha hb fun _ _ e => e

/-- Edges that are not inside `F` are in another frame. -/
theorem other_frame {F : Frame G} {a b : V} (h : (G.deleteEdges {e | ∀ v ∈ e, v ∈ F}).Adj a b) :
    ∃ F', F' ≠ F ∧ a ∈ F' ∧ b ∈ F' := by
  rw [deleteEdges_adj] at h
  obtain ⟨F', h1, h2⟩ := exists_frame h.1
  refine ⟨F', ?_, h1, h2⟩
  rintro rfl
  exact h.2 (by simp [h1, h2])

/-- **Section 3: the frame graph has no cut point.** -/
theorem frameGraph_noCut (h : FrameTough G) : NoCut (frameGraph G) := by
  rintro F₀ ⟨F, hF⟩ ⟨F', hF'⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by have := F.two_le; omega : 0 < F.1.card)
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by have := F'.two_le; omega : 0 < F'.1.card)
  refine frames_reachable (G' := G.deleteEdges {e | ∀ v ∈ e, v ∈ F₀}) (T := {w // w ≠ F₀}) Subtype.val
    (fun a b h => ?_) (h F₀ a b).some ⟨F, hF⟩ ⟨F', hF'⟩ ha hb fun _ _ e => Subtype.ext e
  obtain ⟨F'', h1, h2, h3⟩ := other_frame h
  exact ⟨⟨F'', h1⟩, h2, h3⟩

/-- Connectivity of the graph of rays and frames, restricted to allowed points `P`. -/
theorem rayFrame_reachable (P : V ⊕ Frame G → Prop) {A : Type} (g : A → V) {G' : SimpleGraph A} (hc : G'.Preconnected)
    (hP : ∀ a, P (.inl (g a))) (hg : ∀ v, P (.inl v) → ∃ a, g a = v)
    (he : ∀ a b, G'.Adj a b → ∃ F, P (.inr F) ∧ g a ∈ F ∧ g b ∈ F) (hF : ∀ F, P (.inr F) → ∃ v ∈ F, P (.inl v)) :
    ((rayFrameGraph G).comap (Subtype.val : {p // P p} → V ⊕ Frame G)).Preconnected := by
  set K := (rayFrameGraph G).comap (Subtype.val : {p // P p} → V ⊕ Frame G) with hK
  have rays : ∀ a b, K.Reachable ⟨.inl (g a), hP a⟩ ⟨.inl (g b), hP b⟩ := by
    intro a b
    obtain ⟨p⟩ := hc a b
    induction p with
    | nil => exact .refl _
    | @cons u w b h p ih =>
      obtain ⟨F, h1, h2, h3⟩ := he _ _ h
      have e1 : K.Adj ⟨.inl (g u), hP u⟩ ⟨.inr F, h1⟩ := h2
      have e2 : K.Adj ⟨.inr F, h1⟩ ⟨.inl (g w), hP w⟩ := h3
      exact (e1.reachable.trans e2.reachable).trans ih
  have all : ∀ q : {p // P p}, ∃ a, K.Reachable q ⟨.inl (g a), hP a⟩ := by
    rintro ⟨v | F, h⟩
    · obtain ⟨a, rfl⟩ := hg v h
      exact ⟨a, .refl _⟩
    · obtain ⟨v, hv, hv'⟩ := hF F h
      obtain ⟨a, rfl⟩ := hg v hv'
      have e : K.Adj ⟨.inr F, h⟩ ⟨.inl (g a), hP a⟩ := hv
      exact ⟨a, e.reachable⟩
  intro q q'
  obtain ⟨a, ha⟩ := all q
  obtain ⟨b, hb⟩ := all q'
  exact (ha.trans (rays a b)).trans hb.symm

theorem rayFrameGraph_preconnected (h : G.Preconnected) : (rayFrameGraph G).Preconnected := by
  have := rayFrame_reachable (G := G) (fun _ => True) (A := V) id h (fun _ => trivial) (fun v _ => ⟨v, rfl⟩)
    (fun a b h => by obtain ⟨F, h1, h2⟩ := exists_frame h; exact ⟨F, trivial, h1, h2⟩)
    (fun F _ => by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by have := F.two_le; omega : 0 < F.1.card)
      exact ⟨a, ha, trivial⟩)
  exact fun p q => (this ⟨p, trivial⟩ ⟨q, trivial⟩).map
    (⟨Subtype.val, fun h => h⟩ : (rayFrameGraph G).comap (Subtype.val : {_p // True} → V ⊕ Frame G) →g rayFrameGraph G)

/-- **Section 4: the graph of rays and frames has no cut point.** -/
theorem rayFrameGraph_noCut (h : FrameTough G) (h2 : NoCut G) : NoCut (rayFrameGraph G) := by
  rintro (v₀ | F₀)
  · refine rayFrame_reachable (G := G) (fun p => p ≠ .inl v₀) (A := {w // w ≠ v₀}) Subtype.val (h2 v₀)
      (fun a e => a.2 (Sum.inl_injective e)) (fun v hv => ⟨⟨v, fun e => hv (e ▸ rfl)⟩, rfl⟩) (fun a b h => ?_)
      fun F _ => ?_
    · obtain ⟨F, k1, k2⟩ := exists_frame (G := G) h
      exact ⟨F, by simp, k1, k2⟩
    · obtain ⟨u, hu, huv⟩ := F.exists_ne v₀
      exact ⟨u, hu, fun e => huv (Sum.inl_injective e)⟩
  · refine rayFrame_reachable (G := G) (fun p => p ≠ .inr F₀) (A := V) id (h F₀) (fun a => by simp) (fun v _ => ⟨v, rfl⟩)
      (fun a b h => ?_) fun F _ => ?_
    · obtain ⟨F, k1, k2⟩ := other_frame h
      exact ⟨F, fun e => k1 (Sum.inr_injective e), k2⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.1 (by have := F.two_le; omega : 0 < F.1.card)
      exact ⟨a, ha, by simp⟩

/-! ### When is a graph tough? -/

/-- The edges between a set `X` and the rest that are inside one frame all contain one ray `a` of that frame: a triangle
has at most two edges across. -/
theorem pinch (F : Frame G) (X : Set V) : ∃ a ∈ F, ∀ u ∈ X, ∀ w ∉ X, u ∈ F → w ∈ F → u = a ∨ w = a := by
  classical
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by have := F.two_le; omega : 0 < F.1.card)
  have key : ∀ Y : V → Prop, (F.1.filter Y).card ≤ 1 → ∃ a ∈ F, ∀ u ∈ F, Y u → u = a := by
    intro Y hY
    by_cases k : ∃ a ∈ F, Y a
    · obtain ⟨a, ha, hYa⟩ := k
      exact ⟨a, ha, fun u hu hYu => Finset.card_le_one.1 hY u (Finset.mem_filter.2 ⟨hu, hYu⟩) a
        (Finset.mem_filter.2 ⟨ha, hYa⟩)⟩
    · push Not at k
      exact ⟨z, hz, fun u hu hYu => absurd hYu (k u hu)⟩
  have hc : (F.1.filter fun u => u ∈ X).card + (F.1.filter fun u => u ∉ X).card = F.1.card := by
    convert Finset.card_filter_add_card_filter_not (s := F.1) (fun u => u ∈ X)
  have := F.card_le
  by_cases k : (F.1.filter fun u => u ∈ X).card ≤ 1
  · obtain ⟨a, ha, h⟩ := key _ k
    exact ⟨a, ha, fun u hu w _ huF _ => Or.inl (h u huF hu)⟩
  · have hc' : (F.1.filter fun u => u ∉ X).card ≤ 1 := by omega
    obtain ⟨a, ha, h⟩ := key (fun u => u ∉ X) (by convert hc')
    exact ⟨a, ha, fun u _ w hw _ hwF => Or.inr (h w hwF hw)⟩

/-- If the graph falls apart without the edges of `F`, there is a set `X` such that all edges across are inside `F`. -/
theorem frameTough_of {F : Frame G}
    (h : ∀ X : Set V, ∀ x ∈ X, ∀ y ∉ X, (∀ u ∈ X, ∀ w ∉ X, G.Adj u w → u ∈ F ∧ w ∈ F) → False) :
    (G.deleteEdges {e | ∀ v ∈ e, v ∈ F}).Preconnected := by
  intro x y
  by_contra hn
  refine h {z | (G.deleteEdges {e | ∀ v ∈ e, v ∈ F}).Reachable x z} x (.refl _) y hn fun u hu w hw huw => ?_
  by_contra k
  exact hw (hu.trans (Adj.reachable (by rw [deleteEdges_adj]; exact ⟨huw, by simpa using k⟩)))

/-- The hypothesis of the text is enough: connected after deleting any two edges. -/
theorem frameTough_of_two_edges (h : TwoEdges G) : FrameTough G := by
  classical
  intro F
  refine frameTough_of fun X x hx y hy hX => ?_
  obtain ⟨a, ha, hp⟩ := pinch F X
  obtain ⟨b, c, hbc⟩ : ∃ b c, ∀ u ∈ F, u ≠ a → u = b ∨ u = c := by
    have h2 : (F.1.erase a).card ≤ 2 := by
      have := Finset.card_erase_of_mem ha; have := F.card_le; omega
    obtain ⟨b, hb, -⟩ := F.exists_ne a
    by_cases k : ∃ c ∈ F.1.erase a, ∃ d ∈ F.1.erase a, c ≠ d
    · obtain ⟨c, hc, d, hd, hcd⟩ := k
      refine ⟨c, d, fun u hu hua => ?_⟩
      have : F.1.erase a = {c, d} := (Finset.eq_of_subset_of_card_le (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair hcd]; exact h2)).symm
      have hu' : u ∈ F.1.erase a := Finset.mem_erase.2 ⟨hua, hu⟩
      rw [this] at hu'
      simpa using hu'
    · push Not at k
      by_cases l : ∃ c ∈ F.1.erase a, True
      · obtain ⟨c, hc, -⟩ := l
        exact ⟨c, c, fun u hu hua => Or.inl (k u (Finset.mem_erase.2 ⟨hua, hu⟩) c hc)⟩
      · push Not at l
        exact ⟨a, a, fun u hu hua => absurd (Finset.mem_erase.2 ⟨hua, hu⟩) (fun h => l u h)⟩
  obtain ⟨u, hu, w, hw, huw⟩ := exists_leaving (h s(a, b) s(a, c) x y).some hx hy
  rw [deleteEdges_adj] at huw
  obtain ⟨h1, h2⟩ := hX u hu w hw huw.1
  apply huw.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hp u hu w hw h1 h2 with rfl | rfl
  · rcases hbc w h2 huw.1.ne' with rfl | rfl <;> simp
  · rcases hbc u h1 huw.1.ne with rfl | rfl <;> simp [Sym2.eq_swap]

/-- **Weaker connectivity is enough**: no cut point, and every ray has a neighbour outside each of its frames. -/
theorem frameTough_of_noCut (h : NoCut G) (h3 : LeavesFrames G) : FrameTough G := by
  intro F
  refine frameTough_of fun X x hx y hy hX => ?_
  obtain ⟨a, ha, hp⟩ := pinch F X
  obtain ⟨b, hab, hb⟩ := h3 F a ha
  -- two points different from `a`, on different sides
  obtain ⟨x', hx', y', hy', xa, ya⟩ : ∃ x' ∈ X, ∃ y' ∉ X, x' ≠ a ∧ y' ≠ a := by
    by_cases k : a ∈ X
    · refine ⟨b, ?_, y, hy, hab.ne', fun e => hy (e ▸ k)⟩
      by_contra hbX
      exact hb (hX a k b hbX hab).2
    · refine ⟨x, hx, b, ?_, fun e => k (e ▸ hx), hab.ne'⟩
      intro hbX
      exact hb (hX b hbX a k hab.symm).1
  obtain ⟨⟨u, ua⟩, hu, ⟨w, wa⟩, hw, huw⟩ :=
    exists_leaving (A := {z : {w // w ≠ a} | z.1 ∈ X}) (h a ⟨x', xa⟩ ⟨y', ya⟩).some hx' hy'
  obtain ⟨h1, h2⟩ := hX u hu w hw huw
  rcases hp u hu w hw h1 h2 with e | e
  exacts [ua e, wa e]

/-- At least three neighbours everywhere is enough for the second condition. -/
theorem leavesFrames_of_degree [Fintype V] [DecidableRel G.Adj] (h : ∀ v, 3 ≤ G.degree v) : LeavesFrames G := by
  classical
  intro F v hv
  by_contra hn
  push Not at hn
  have h1 : G.neighborFinset v ⊆ F.1.erase v := fun u hu => by
    rw [mem_neighborFinset] at hu
    exact Finset.mem_erase.2 ⟨hu.ne', hn u hu⟩
  have h2 := Finset.card_le_card h1
  rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hv] at h2
  have := F.card_le; have := h v; omega

/-! ### The theorems for graphs -/

/-- **Section 2 and 3 for any graph**: an uncolourable connected graph that stays connected without the edges of any one
frame.  For all bijections on the links that keep the common rays, some simple cycle of frames moves all three axes. -/
theorem exists_frame_cycle (hu : ¬Colourable G) (hc : G.Preconnected) (ht : FrameTough G)
    {σ : Links (frameGraph G) (Fin 3)} (hσ : KeepsRays L σ) :
    ∃ (F : Frame G) (c : (frameGraph G).Walk F F), c.IsCycle ∧ MovesAll (σ.along c) := by
  by_contra hn
  push Not at hn
  obtain ⟨s, hs⟩ := exists_consistent (frameGraph_preconnected hc) (frameGraph_noCut ht) fun F c hc => hn F c hc
  exact hu (colourable_of_consistent hσ hs)

/-- **Section 4 for any graph**: the same in the graph of rays and frames, for all incidence maps. -/
theorem exists_rayFrame_cycle (hu : ¬Colourable G) (hc : G.Preconnected) (ht : FrameTough G) (h2 : NoCut G)
    {m : V → Frame G → Equiv.Perm (Fin 3)} (hm : IsIncidence L m) :
    ∃ (p : V ⊕ Frame G) (c : (rayFrameGraph G).Walk p p), c.IsCycle ∧ MovesAll ((incidence m).along c) := by
  by_contra hn
  push Not at hn
  obtain ⟨s, hs⟩ := exists_consistent (rayFrameGraph_preconnected hc) (rayFrameGraph_noCut ht h2) fun F c hc => hn F c hc
  exact hu (colourable_of_consistent_ray hm hs)

/-- **Section 5 for any graph, the exact criterion.** -/
theorem colourable_iff (L : Slots G) (hc : G.Preconnected) (ht : FrameTough G) (h2 : NoCut G) :
    Colourable G ↔ ∃ m, IsIncidence L m ∧
      ∀ (p : V ⊕ Frame G) (c : (rayFrameGraph G).Walk p p), c.IsCycle → ¬MovesAll ((incidence m).along c) := by
  constructor
  · intro h
    obtain ⟨m, hm, s, hs⟩ := exists_incidence_of_colourable L h
    exact ⟨m, hm, fun p c _ => hs.closed c⟩
  · rintro ⟨m, hm, h⟩
    by_contra hu
    obtain ⟨p, c, h1, h3⟩ := exists_rayFrame_cycle hu hc ht h2 hm
    exact h p c h1 h3

end FrameRings
