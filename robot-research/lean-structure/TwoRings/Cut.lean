import TwoRings.Cores
import FrameRings.Main

/-!
# Section 1: deleting the rays on any plane leaves an incidence cycle

The text samples a colouring along the forest with the probabilities `(p·x)²`.  Here the colouring is built point by point, from the last
leaf backwards, and only two properties of the deleted set are used (`IsCut`).
-/

open Classical Finset
open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings

namespace TwoRings

/-- The table of a simple graph: 1 for a link, 0 else. -/
noncomputable def tab {W : Type*} (H : SimpleGraph W) (a b : W) : ℕ := if H.Adj a b then 1 else 0

theorem tab_symm {W : Type*} (H : SimpleGraph W) (a b : W) : tab H a b = tab H b a := by unfold tab; simp only [H.adj_comm]

theorem tab_loop {W : Type*} (H : SimpleGraph W) (a : W) : tab H a a = 0 := by simp [tab]

theorem one_le_tab {W : Type*} {H : SimpleGraph W} {a b : W} : 1 ≤ tab H a b ↔ H.Adj a b := by
  unfold tab; split_ifs with h <;> simp [h]

theorem deg_tab {W : Type*} (H : SimpleGraph W) (X : Finset W) (v : W) : deg (tab H) X v = {u ∈ X | H.Adj v u}.card := by
  unfold deg tab; rw [card_filter]

variable {V : Type} {G : SimpleGraph V}

/-- The set `D` of rays may be deleted: no base lies inside `D`, and a ray outside `D` whose two mates in a base are both in `D` has
all its neighbours in `D`. -/
structure IsCut (G : SimpleGraph V) (D : Set V) : Prop where
  base : ∀ t : Finset V, G.IsNClique 3 t → ∃ v ∈ t, v ∉ D
  alone : ∀ v a b, G.Adj v a → G.Adj v b → G.Adj a b → v ∉ D → a ∈ D → b ∈ D → ∀ w, G.Adj v w → w ∈ D

/-- A ray outside `D` whose two mates in some base are both in `D`. -/
def Alone (G : SimpleGraph V) (D : Set V) (v : V) : Prop := v ∉ D ∧ ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ a ∈ D ∧ b ∈ D

/-- The induction: a set of rays (outside `D`) and frames without a core has a colouring. -/
theorem exists_partial {D : Set V} (hD : IsCut G D) (S : Finset (V ⊕ Frame G)) (hS : NoCore (tab (rayFrameGraph G)) S)
    (hSD : ∀ v, .inl v ∈ S → v ∉ D) : ∃ c : Set V, (∀ v ∈ c, .inl v ∈ S) ∧ (∀ v, .inl v ∈ S → Alone G D v → v ∈ c) ∧
      ∀ F : Frame G, .inr F ∈ S → (∀ v ∈ c, ∀ w ∈ c, v ∈ F → w ∈ F → v = w) ∧
        (G.IsNClique 3 F.1 → (∀ v ∈ F, v ∉ D → .inl v ∈ S) → ∃ v ∈ F, v ∈ c) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨p, hp, hd⟩ := hS.low Subset.rfl hne
    have uniq : ∀ q ∈ S, ∀ q' ∈ S, (rayFrameGraph G).Adj p q → (rayFrameGraph G).Adj p q' → q = q' := by
      intro q hq q' hq' h h'
      by_contra hn
      have := two_le_deg (μ := tab (rayFrameGraph G)) hq hq' hn (one_le_tab.2 h) (one_le_tab.2 h')
      omega
    obtain ⟨c, h1, h2, h3⟩ := ih _ (erase_ssubset hp) (hS.mono (erase_subset _ _)) fun v hv => hSD v (mem_of_mem_erase hv)
    rcases p with v | F₀
    · -- a ray `v` in at most one frame of `S`
      have vc : v ∉ c := fun h => (mem_erase.1 (h1 v h)).1 rfl
      have nD := hSD v hp
      by_cases hadd : ∀ F : Frame G, .inr F ∈ S → v ∈ F → ∀ w ∈ c, w ∉ F
      · refine ⟨insert v c, ?_, ?_, fun F hF => ?_⟩
        · rintro w (rfl | hw)
          exacts [hp, mem_of_mem_erase (h1 w hw)]
        · intro w hw hf
          by_cases e : w = v
          · exact .inl e
          · exact .inr (h2 w (mem_erase.2 ⟨by simpa using e, hw⟩) hf)
        · obtain ⟨h4, h5⟩ := h3 F (mem_erase.2 ⟨by simp, hF⟩)
          refine ⟨?_, fun hc hall => ?_⟩
          · rintro a (rfl | ha) b (rfl | hb) haF hbF
            exacts [rfl, (hadd F hF haF b hb hbF).elim, (hadd F hF hbF a ha haF).elim, h4 a ha b hb haF hbF]
          · by_cases hvF : v ∈ F
            · exact ⟨v, hvF, .inl rfl⟩
            · obtain ⟨w, hw, hwc⟩ := h5 hc fun w hw hwD => mem_erase.2 ⟨by rintro e; exact hvF (Sum.inl_injective e ▸ hw), hall w hw hwD⟩
              exact ⟨w, hw, .inr hwc⟩
      · push Not at hadd
        obtain ⟨F, hF, hvF, w, hwc, hwF⟩ := hadd
        have hvw : v ≠ w := by rintro rfl; exact vc hwc
        refine ⟨c, fun w hw => mem_of_mem_erase (h1 w hw), fun u hu hf => ?_, fun F' hF' => ?_⟩
        · by_cases e : u = v
          · subst e
            obtain ⟨a, b, ha, hb, hab, haD, hbD⟩ := hf.2
            exact (hSD w (mem_of_mem_erase (h1 w hwc)) (hD.alone u a b ha hb hab nD haD hbD w (F.adj hvF hwF hvw))).elim
          · exact h2 u (mem_erase.2 ⟨by simpa using e, hu⟩) hf
        · obtain ⟨h4, h5⟩ := h3 F' (mem_erase.2 ⟨by simp, hF'⟩)
          refine ⟨h4, fun hc hall => ?_⟩
          by_cases hvF' : v ∈ F'
          · have : F = F' := Sum.inr_injective (uniq _ hF _ hF' hvF hvF')
            subst this
            exact ⟨w, hwF, hwc⟩
          · exact h5 hc fun w hw hwD => mem_erase.2 ⟨by rintro e; exact hvF' (Sum.inl_injective e ▸ hw), hall w hw hwD⟩
    · -- a frame with at most one ray in `S`
      refine ⟨c, fun w hw => mem_of_mem_erase (h1 w hw), fun u hu hf => h2 u (mem_erase.2 ⟨by simp, hu⟩) hf, fun F hF => ?_⟩
      by_cases e : F = F₀
      · subst e
        refine ⟨fun v hv w hw hvF hwF => Sum.inl_injective (uniq _ (mem_of_mem_erase (h1 v hv)) _ (mem_of_mem_erase (h1 w hw)) hvF hwF),
          fun hc hall => ?_⟩
        obtain ⟨v, hv, hvD⟩ := hD.base _ hc
        obtain ⟨a, b, ha, hb, hab, e⟩ := tri_mem hc hv
        have inD : ∀ w ∈ F, v ≠ w → w ∈ D := fun w hw hvw => by
          by_contra hwD
          exact hvw (Sum.inl_injective (uniq _ (hall v hv hvD) _ (hall w hw hwD) hv hw))
        have aF : a ∈ F := mem_frame.2 (by rw [e]; simp)
        have bF : b ∈ F := mem_frame.2 (by rw [e]; simp)
        exact ⟨v, hv, h2 v (mem_erase.2 ⟨by simp, hall v hv hvD⟩) ⟨hvD, a, b, ha, hb, hab, inD a aF ha.ne, inD b bF hb.ne⟩⟩
      · obtain ⟨h4, h5⟩ := h3 F (mem_erase.2 ⟨by simpa using e, hF⟩)
        exact ⟨h4, fun hc hall => h5 hc fun w hw hwD => mem_erase.2 ⟨by simp, hall w hw hwD⟩⟩

noncomputable instance [Fintype V] : Fintype (Frame G) := Fintype.ofInjective (fun F => F.1) Subtype.val_injective

/-- **Section 1 for any graph**: an uncolourable finite graph, a set `D` that may be deleted; the graph of rays and frames still has a
core (so a cycle) without the rays of `D`. -/
theorem exists_core_off [Fintype V] (hu : ¬Colourable G) {D : Set V} (hD : IsCut G D) :
    ∃ X, IsCore (tab (rayFrameGraph G)) X ∧ ∀ v ∈ D, .inl v ∉ X := by
  by_contra hn
  push Not at hn
  let S : Finset (V ⊕ Frame G) := {p | ∀ v ∈ D, p ≠ .inl v}
  have mS : ∀ v, .inl v ∈ S ↔ v ∉ D := fun v => by simp only [S, mem_filter, mem_univ, true_and]; aesop
  have mF : ∀ F, .inr F ∈ S := fun F => by simp [S]
  obtain ⟨c, h1, h2, h3⟩ := exists_partial hD S (fun X hX cX => by
    obtain ⟨v, hv, hvX⟩ := hn X cX
    exact (mS v).1 (hX hvX) hv) fun v => (mS v).1
  refine hu ⟨c, fun v hv w hw hvw => ?_, fun t ht => ?_⟩
  · obtain ⟨F, a, b⟩ := exists_frame hvw
    exact hvw.ne ((h3 F (mF F)).1 v hv w hw a b)
  · obtain ⟨v, hv, hc⟩ := (h3 ⟨t, .inl ht⟩ (mF _)).2 ht fun v _ hv => (mS v).2 hv
    exact ⟨v, hv, hc⟩

/-! ### Planes -/

variable {x : V → E}

/-- **The rays on a plane may be deleted.** -/
theorem isCut_plane (hx : IsRays x) {n : E} (hn : n ≠ 0) : IsCut (orthGraph x) {v | ⟪n, x v⟫_ℝ = 0} := by
  refine ⟨fun t ht => ?_, fun v a b va vb ab hv ha hb w vw => ?_⟩
  · obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := is3Clique_iff.1 ht
    by_contra h
    push Not at h
    exact no_four (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero c) hn ab.2 ac.2 bc.2 (h a (by simp)) (h b (by simp)) (h c (by simp))
  · simp only [Set.mem_ofPred_eq] at *
    obtain ⟨r, hr⟩ := third (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero v) ab.2 (by rw [real_inner_comm]; exact va.2)
      (by rw [real_inner_comm]; exact vb.2) ha hb
    rw [hr, real_inner_smul_left, vw.2, mul_zero]

theorem exists_normal (a b : E) : ∃ n : E, n ≠ 0 ∧ ⟪n, a⟫_ℝ = 0 ∧ ⟪n, b⟫_ℝ = 0 := by
  have hlt : Module.finrank ℝ (Submodule.span ℝ (Set.range ![a, b])) < Module.finrank ℝ E := by
    refine lt_of_le_of_lt (finrank_range_le_card (R := ℝ) ![a, b]) ?_
    simp
  have : (Submodule.span ℝ (Set.range ![a, b]))ᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    rw [h, finrank_top] at hlt; exact lt_irrefl _ hlt
  obtain ⟨n, hn, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  rw [Submodule.mem_orthogonal'] at hn
  exact ⟨n, n0, hn _ (Submodule.subset_span ⟨0, rfl⟩), hn _ (Submodule.subset_span ⟨1, rfl⟩)⟩

/-- **No two rays meet all incidence cycles.** -/
theorem exists_core_off_two [Fintype V] (hx : IsRays x) (hu : ¬Colourable (orthGraph x)) (a b : V) :
    ∃ X, IsCore (tab (rayFrameGraph (orthGraph x))) X ∧ .inl a ∉ X ∧ .inl b ∉ X := by
  obtain ⟨n, hn, h1, h2⟩ := exists_normal (x a) (x b)
  obtain ⟨X, cX, h⟩ := exists_core_off hu (isCut_plane hx hn)
  exact ⟨X, cX, h a h1, h b h2⟩

end TwoRings
