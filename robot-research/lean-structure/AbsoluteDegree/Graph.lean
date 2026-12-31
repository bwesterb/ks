import AbsoluteDegree.Statement
import FlatBudget.General

/-! The frame of a base in a graph without a ring of four: plane rays, their mates, interiors, and
the count of right angles between chosen plane rays and interiors (074b, section 1). -/

open Classical TriangleRules
open NoFourfold (NoSquare)

namespace AbsoluteDegree

variable {V : Type} [Fintype V]

variable {G : SimpleGraph V} {e : Fin 3 → V}

theorem third : ∀ a b : Fin 3, ∃ k, k ≠ a ∧ k ≠ b := by decide

theorem mem_plane {c : Fin 3} {v : V} : v ∈ plane G e c ↔ G.Adj (e c) v ∧ ∀ a, v ≠ e a := by
  simp [plane]

theorem mem_interior {v : V} : v ∈ interior G e ↔ (∀ a, v ≠ e a) ∧ ∀ a, ¬G.Adj (e a) v := by
  simp [interior]

theorem beats_or {v w : V} (h : v ≠ w) : Beats G e v w ∨ Beats G e w v := by
  have h1 : idx v ≠ idx w := fun h2 => h ((Fintype.equivFin V).injective (Fin.ext h2))
  unfold Beats; omega

theorem Beats.asymm {v w : V} (h : Beats G e v w) : ¬Beats G e w v := by unfold Beats at *; omega

theorem Beats.le {v w : V} (h : Beats G e v w) : inn G e w ≤ inn G e v := by unfold Beats at h; omega

theorem mate_unique (sq : NoSquare G) {c : Fin 3} {v w w' : V} (hw : w ∈ plane G e c)
    (hw' : w' ∈ plane G e c) (hv : v ∈ plane G e c) (h : G.Adj v w) (h' : G.Adj v w') : w = w' := by
  rw [mem_plane] at hw hw' hv
  rcases sq (e c) w v w' hw.1 h.symm h' hw'.1.symm with h1 | h1
  · exact absurd h1.symm (hv.2 c)
  · exact h1

theorem plane_index (sq : NoSquare G) (he : Frame G e) {a b : Fin 3} {v : V} (h : G.Adj (e a) v)
    (h' : G.Adj (e b) v) (hv : ∀ a, v ≠ e a) : a = b := by
  by_contra hab
  obtain ⟨k, ka, kb⟩ := third a b
  rcases sq v (e a) (e k) (e b) h.symm (he a k ka.symm) (he k b kb) h' with h1 | h1
  · exact hv k h1
  · exact (he a b hab).ne h1

theorem no_cross (sq : NoSquare G) (he : Frame G e) {a b : Fin 3} {v w : V} (hv : v ∈ plane G e a)
    (hw : w ∈ plane G e b) (h : G.Adj v w) : a = b := by
  by_contra hab
  rw [mem_plane] at hv hw
  rcases sq v (e a) (e b) w hv.1.symm (he a b hab) hw.1 h.symm with h1 | h1
  · exact hv.2 b h1
  · exact hw.2 a h1.symm

/-- The neighbours of a plane ray: its axis, its mate, interiors. -/
theorem plane_degree (sq : NoSquare G) (he : Frame G e) {c : Fin 3} {v : V} (hv : v ∈ plane G e c) :
    G.degree v ≤ 1 + ((plane G e c).filter fun w => G.Adj v w).card + inn G e v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : G.neighborFinset v ⊆ ({e c} ∪ (plane G e c).filter fun w => G.Adj v w) ∪
      (interior G e).filter fun y => G.Adj v y := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    by_cases h : ∃ a, w = e a
    · obtain ⟨a, rfl⟩ := h
      have hv' := mem_plane.1 hv
      left; left; rw [plane_index sq he hw.symm hv'.1 hv'.2]
    · push Not at h
      by_cases h2 : ∃ b, G.Adj (e b) w
      · obtain ⟨b, hb⟩ := h2
        have hw2 : w ∈ plane G e b := mem_plane.2 ⟨hb, h⟩
        have := no_cross sq he hv hw2 hw
        subst this
        exact Or.inl (Or.inr ⟨hw2, hw⟩)
      · push Not at h2
        exact Or.inr ⟨mem_interior.2 ⟨h, h2⟩, hw⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  have := Finset.card_union_le {e c} ((plane G e c).filter fun w => G.Adj v w)
  rw [Finset.card_singleton] at this
  unfold inn; omega

theorem mates_le (sq : NoSquare G) {c : Fin 3} {v : V} (hv : v ∈ plane G e c) :
    ((plane G e c).filter fun w => G.Adj v w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact mate_unique sq ha.1 hb.1 hv ha.2 hb.2

/-- A dropped ray has a chosen mate. -/
theorem exists_mate (sq : NoSquare G) {c : Fin 3} {v : V} (hv : v ∈ dropped G e c) :
    ∃ w ∈ chosen G e c, G.Adj v w ∧ Beats G e w v := by
  unfold dropped at hv
  rw [Finset.mem_sdiff] at hv
  have h1 := hv.2
  unfold chosen at h1
  rw [Finset.mem_filter] at h1
  push Not at h1
  obtain ⟨w, hw, hvw, hb⟩ := h1 hv.1
  have hb' : Beats G e w v := (beats_or hvw.ne).resolve_left hb
  refine ⟨w, Finset.mem_filter.2 ⟨hw, fun w' hw' h => ?_⟩, hvw, hb'⟩
  rwa [mate_unique sq hw' hv.1 hw h hvw.symm]

/-- Of two joined rays of a plane exactly one is chosen. -/
theorem chosen_pair {c : Fin 3} {v w : V} (hv : v ∈ chosen G e c) (hw : w ∈ chosen G e c) :
    ¬G.Adj v w := by
  unfold chosen at hv hw
  rw [Finset.mem_filter] at hv hw
  exact fun h => (hv.2 w hw.1 h).asymm (hw.2 v hv.1 h.symm)

theorem chosen_sub {c : Fin 3} : chosen G e c ⊆ plane G e c := Finset.filter_subset _ _

theorem card_plane_eq (c : Fin 3) :
    (chosen G e c).card + (dropped G e c).card = (plane G e c).card := by
  unfold dropped
  rw [Finset.card_sdiff_of_subset chosen_sub]
  have := Finset.card_le_card (chosen_sub (G := G) (e := e) (c := c)); omega

/-- **The lower bound for `F_c`**, with a bound `k v` for the interior neighbours of the mate of each
dropped ray `v`. -/
theorem F_ge (hG : Hyp G) (he : Frame G e) (c : Fin 3) (k : V → ℕ)
    (hk : ∀ v ∈ dropped G e c, ∀ w ∈ chosen G e c, G.Adj v w → k v ≤ inn G e w) :
    2 * (plane G e c).card + ∑ v ∈ dropped G e c, k v ≤ F G e c + 4 * (dropped G e c).card ∧
      (dropped G e c).card ≤ (chosen G e c).card := by
  have hm : ∀ v : V, ∃ w, v ∈ dropped G e c → w ∈ chosen G e c ∧ G.Adj v w := by
    intro v
    by_cases h : v ∈ dropped G e c
    · obtain ⟨w, h1, h2, -⟩ := exists_mate hG.sq h
      exact ⟨w, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose m hm using hm
  have dsub : dropped G e c ⊆ plane G e c := Finset.sdiff_subset
  have inj : Set.InjOn m (dropped G e c : Set V) := by
    intro a ha b hb hab
    have h1 := hm a ha
    have h2 := hm b hb
    rw [← hab] at h2
    exact mate_unique hG.sq (dsub ha) (dsub hb) (chosen_sub h1.1) h1.2.symm h2.2.symm
  have sub : (dropped G e c).image m ⊆ chosen G e c := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact (hm v hv).1
  have cardim := Finset.card_image_of_injOn inj
  have cle := Finset.card_le_card sub
  have cs := Finset.card_sdiff_of_subset sub
  have cp := card_plane_eq (G := G) (e := e) c
  have h1 : F G e c = ∑ v ∈ chosen G e c \ (dropped G e c).image m, inn G e v +
      ∑ v ∈ dropped G e c, inn G e (m v) := by
    unfold F
    rw [← Finset.sum_sdiff sub, Finset.sum_image inj]
  have h2 : ∑ v ∈ dropped G e c, k v ≤ ∑ v ∈ dropped G e c, inn G e (m v) :=
    Finset.sum_le_sum fun v hv => hk v hv _ (hm v hv).1 (hm v hv).2
  have h3 : (chosen G e c \ (dropped G e c).image m).card * 2 ≤
      ∑ v ∈ chosen G e c \ (dropped G e c).image m, inn G e v := by
    rw [← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
    rw [Finset.mem_sdiff] at hv
    have h4 := plane_degree hG.sq he (chosen_sub hv.1)
    have h5 := hG.three v
    have h6 : ((plane G e c).filter fun w => G.Adj v w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw hvw
      have hw' : w ∈ dropped G e c := Finset.mem_sdiff.2 ⟨hw, fun h => chosen_pair hv.1 h hvw⟩
      refine hv.2 (Finset.mem_image.2 ⟨w, hw', ?_⟩)
      exact mate_unique hG.sq (chosen_sub (hm w hw').1) (chosen_sub hv.1) hw (hm w hw').2 hvw.symm
    rw [h6, Finset.card_empty] at h4
    omega
  omega

/-- A chosen mate has at least one interior neighbour, and two if either ray has degree four. -/
theorem mate_inn (hG : Hyp G) (he : Frame G e) {c : Fin 3} {v w : V} (hv : v ∈ dropped G e c)
    (hw : w ∈ chosen G e c) (h : G.Adj v w) :
    1 ≤ inn G e w ∧ (4 ≤ G.degree v ∨ 4 ≤ G.degree w → 2 ≤ inn G e w) := by
  obtain ⟨w', h1, h2, h3⟩ := exists_mate hG.sq hv
  have hvP : v ∈ plane G e c := Finset.sdiff_subset hv
  obtain rfl := mate_unique hG.sq (chosen_sub hw) (chosen_sub h1) hvP h h2
  have a1 := plane_degree hG.sq he hvP
  have a2 := mates_le (e := e) hG.sq hvP
  have b1 := plane_degree hG.sq he (chosen_sub hw)
  have b2 := mates_le (e := e) hG.sq (chosen_sub hw)
  have a3 := hG.three v
  have b3 := hG.three w
  have := h3.le
  omega

theorem card_plane (he : Frame G e) (c : Fin 3) : (plane G e c).card + 2 = G.degree (e c) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have inj : Function.Injective e := fun a b h => by
    by_contra hab; exact (he a b hab).ne h
  have h1 : G.neighborFinset (e c) = plane G e c ∪ (Finset.univ.erase c).image e := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, mem_plane, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h
      by_cases h2 : ∃ a, v = e a
      · obtain ⟨a, rfl⟩ := h2
        exact Or.inr ⟨a, fun h3 => h.ne (by rw [h3]), rfl⟩
      · push Not at h2; exact Or.inl ⟨h, h2⟩
    · rintro (h | ⟨a, ha, rfl⟩)
      · exact h.1
      · exact he c a ha.symm
  rw [h1, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ inj]
  · simp
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv'
    exact (mem_plane.1 hv).2 a rfl

theorem card_all (sq : NoSquare G) (he : Frame G e) :
    3 + ∑ c, (plane G e c).card + (interior G e).card = Fintype.card V := by
  have inj : Function.Injective e := fun a b h => by
    by_contra hab; exact (he a b hab).ne h
  have h1 : (Finset.univ : Finset V) = (Finset.univ.image e ∪ Finset.univ.biUnion (plane G e)) ∪
      interior G e := by
    ext v
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image, true_and,
      Finset.mem_biUnion, mem_plane, mem_interior]
    by_cases h : ∃ a, e a = v
    · exact Or.inl (Or.inl h)
    · push Not at h
      have h' : ∀ a, v ≠ e a := fun a => (h a).symm
      by_cases h2 : ∃ a, G.Adj (e a) v
      · obtain ⟨a, ha⟩ := h2; exact Or.inl (Or.inr ⟨a, ha, h'⟩)
      · push Not at h2; exact Or.inr ⟨h', h2⟩
  rw [← Finset.card_univ, h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ inj, Finset.card_biUnion]
  · simp
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [mem_plane] at hv hv'
    exact hab (plane_index sq he hv.1 hv'.1 hv.2)
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hv'
    exact (mem_plane.1 hc).2 a rfl
  · rw [Finset.disjoint_left]
    intro v hv hv'
    rw [mem_interior] at hv'
    rcases Finset.mem_union.1 hv with h | h
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
      exact hv'.1 a rfl
    · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 h
      exact hv'.2 c (mem_plane.1 hc).1

/-- **Every interior has an interior neighbour.** -/
theorem interior_neighbour (hG : Hyp G) (he : Frame G e) {y : V} (hy : y ∈ interior G e) :
    ∃ w ∈ interior G e, G.Adj y w := by
  obtain ⟨a, b, ya, yb, ab⟩ := hG.tri y
  have hy' := mem_interior.1 hy
  have key : ∀ w, G.Adj y w → w ∉ interior G e → ∃ c, w ∈ plane G e c := by
    intro w hw hn
    have h1 : ∀ c, w ≠ e c := fun c h => hy'.2 c (h ▸ hw.symm)
    rw [mem_interior] at hn
    push Not at hn
    obtain ⟨c, hc⟩ := hn h1
    exact ⟨c, mem_plane.2 ⟨hc, h1⟩⟩
  by_cases ha : a ∈ interior G e
  · exact ⟨a, ha, ya⟩
  by_cases hb : b ∈ interior G e
  · exact ⟨b, hb, yb⟩
  obtain ⟨c, hc⟩ := key a ya ha
  obtain ⟨d, hd⟩ := key b yb hb
  obtain rfl := no_cross hG.sq he hc hd ab
  rw [mem_plane] at hc hd
  rcases hG.sq y a (e c) b ya hc.1.symm hd.1 yb.symm with h | h
  · exact absurd h (hy'.1 c)
  · exact absurd h ab.ne

end AbsoluteDegree
