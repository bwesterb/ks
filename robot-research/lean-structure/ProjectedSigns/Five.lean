import ProjectedSigns.Order

/-! The order of five untouched bases (057zd, section 1): the statement `FiveOrder`. -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open Classical

namespace ProjectedSigns

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E} {U W : V}

namespace FiveSetting

/-- The number of `i < s` with `i = j` modulo 4. -/
def tab (s : ℕ) (j : ZMod 4) : ℕ := (Finset.univ.filter fun i : Fin s => ((i : ℕ) : ZMod 4) = j).card

theorem wt_card (S : FiveSetting x T p U W) (j : ZMod 4) :
    wt x T p a b U j = {u | Anchor x T p U W u ∧ quadrant p a b (x u) = j}.toFinset.card := by
  unfold wt
  rw [Finset.card_eq_sum_ones, ← Finset.sum_subset (s₁ := {u | Anchor x T p U W u ∧ quadrant p a b (x u) = j}.toFinset)]
  · refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hu
    exact S.mult_one hu.1.1
  · intro u hu
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (S.anchor_iff hu.1.1).1 hu.1, hu.2⟩
  · intro u hu hn
    by_contra m
    have hu' := (Finset.mem_filter.1 hu).2
    have := mem_used.2 m
    exact hn (by simp only [Set.mem_toFinset, Set.mem_ofPred_eq]; exact ⟨(S.anchor_iff this).2 hu'.1, hu'.2⟩)

/-- The counts for `U` and `W` are the sums over the quadrants of one parity. -/
theorem parity (S : FiveSetting x T p U W) (A : Axes p a b) :
    wt x T p a b U (quadrant p a b (x U) + 1) + wt x T p a b U (quadrant p a b (x U) + 3) = meeting x T p U ∧
    wt x T p a b U (quadrant p a b (x U)) + wt x T p a b U (quadrant p a b (x U) + 2) = meeting x T p W := by
  have h1 := two_colours S.rays S.bases S.pole A (Mates.refl S.horU)
  have h2 := two_colours S.rays S.bases S.pole A S.matesUW
  have h3 := (geo_right S.rays S.pole A S.horU (Or.inl S.horW) S.mates).1
  refine ⟨h1, ?_⟩
  rw [← h2]
  show _ = wt x T p a b U (quadrant p a b (x W) + 1) + wt x T p a b U (quadrant p a b (x W) + 3)
  have z : ∀ q : ZMod 4, q + 1 + 1 = q + 2 ∧ q + 1 + 3 = q ∧ q + 3 + 1 = q ∧ q + 3 + 3 = q + 2 := by decide
  obtain ⟨z1, z2, z3, z4⟩ := z (quadrant p a b (x U))
  rcases h3 with e | e <;> rw [e]
  · rw [z1, z2, add_comm]
  · rw [z3, z4]

theorem sum_wt (S : FiveSetting x T p U W) (A : Axes p a b) : ∑ j, wt x T p a b U j = meeting x T p U + meeting x T p W := by
  obtain ⟨h1, h2⟩ := S.parity A
  rw [sum_turned (quadrant p a b (x U)) (wt x T p a b U)]; omega

theorem card_rest (S : FiveSetting x T p U W) :
    {u ∈ usedRays x T p | u ∉ around x p U}.card = 15 - (meeting x T p U + meeting x T p W) := by
  obtain ⟨a, b, A⟩ := exists_axes S.pole
  have h1 := Finset.card_filter_add_card_filter_not (s := usedRays x T p) (fun u => u ∈ around x p U)
  rw [S.card_used] at h1
  have h2 : {u ∈ usedRays x T p | u ∈ around x p U}.card = ∑ j, wt x T p a b U j := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u => quadrant p a b (x u)) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [S.wt_card]
    congr 1; ext u
    simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨(S.anchor_iff h.1.1).2 h.1.2, h.2⟩, fun h => ⟨⟨h.1.1, (S.anchor_iff h.1.1).1 h.1⟩, h.2⟩⟩
  rw [S.sum_wt A] at h2; omega

theorem assemble (S : FiveSetting x T p U W) (A : Axes p a b) (ha : ∀ u ∈ around x p U, angle p a b (x u) = 0) {s : ℕ}
    (h2 : 2 ≤ s) (h5 : s ≤ 5) (hs : meeting x T p U + meeting x T p W = s) (hw : ∀ j, wt x T p a b U j = tab s j)
    {e : Fin (15 - s) → V} (e1 : Function.Injective e) (e2 : ∀ u, (u ∈ usedRays x T p ∧ u ∉ around x p U) ↔ ∃ i, e i = u)
    (e3 : Monotone (fun i => angle p a b (x (e i)))) (e4 : ∀ i, quadrant p a b (x (e i)) = (s : ZMod 4) + (i : ℕ)) :
    FiveOrder x T p U W s a b e := by
  have hx := S.rays; have hp := S.pole
  refine ⟨A, h2, h5, hs, fun u hu => ha u ((S.anchor_iff hu.1).1 hu), fun j => by rw [← S.wt_card]; exact hw j, ?_, e1, fun u => ?_, e3,
    fun i => by rw [e4 i]; push_cast; rfl, fun t ht => ?_⟩
  · have gU : ∀ u, Anchor x T p U W u → Orth x U u → quadrant p a b (x u) = quadrant p a b (x U) + 1 ∨
        quadrant p a b (x u) = quadrant p a b (x U) + 3 := fun u hu o => (geo_right hx hp A S.horU (Or.inr (S.active hu.1)) o).1
    have gW : ∀ u, Anchor x T p U W u → Orth x W u → quadrant p a b (x u) = quadrant p a b (x W) + 1 ∨
        quadrant p a b (x u) = quadrant p a b (x W) + 3 := fun u hu o => (geo_right hx hp A S.horW (Or.inr (S.active hu.1)) o).1
    have gm := (geo_right hx hp A S.horU (Or.inl S.horW) S.mates).1
    have key : ∀ g h : ZMod 4, (h = g + 1 ∨ h = g + 3) → ((g = 0 ∨ g = 2) ∧ (h = 1 ∨ h = 3)) ∨ ((g = 1 ∨ g = 3) ∧ (h = 0 ∨ h = 2)) := by decide
    have z1 : ∀ g q : ZMod 4, (g = 0 ∨ g = 2) → (q = g + 1 ∨ q = g + 3) → ¬(q = 0 ∨ q = 2) := by decide
    have z2 : ∀ g q : ZMod 4, (g = 1 ∨ g = 3) → (q = g + 1 ∨ q = g + 3) → ¬(q = 1 ∨ q = 3) := by decide
    rcases key _ _ gm with ⟨g, h⟩ | ⟨g, h⟩
    · refine ⟨W, U, Or.inr ⟨rfl, rfl⟩, fun u hu => ⟨fun q => ?_, fun q => ?_⟩⟩
      · exact hu.2.resolve_left fun o => z1 _ _ g (gU u hu o) q
      · exact hu.2.resolve_right fun o => z2 _ _ h (gW u hu o) q
    · refine ⟨U, W, Or.inl ⟨rfl, rfl⟩, fun u hu => ⟨fun q => ?_, fun q => ?_⟩⟩
      · exact hu.2.resolve_right fun o => z1 _ _ h (gW u hu o) q
      · exact hu.2.resolve_left fun o => z2 _ _ g (gU u hu o) q
  · rw [← e2 u]
    exact and_congr_right fun h => not_congr (S.anchor_iff h)
  · obtain ⟨j, hj⟩ : ∃ j, ∀ u ∈ t, quadrant p a b (x u) ≠ j := by
      by_contra! c
      have h : (Finset.univ : Finset (ZMod 4)) ⊆ t.image fun u => quadrant p a b (x u) := fun j _ => by
        obtain ⟨u, hu, e⟩ := c j; exact Finset.mem_image.2 ⟨u, hu, e⟩
      have := (Finset.card_le_card h).trans Finset.card_image_le
      rw [(S.bases t (mem_untouched.1 ht).1).2] at this
      exact absurd this (by decide)
    obtain ⟨v, -, -, q0, q1, q2, l1, l2, te⟩ := ordered hx S.bases hp A ht hj
    refine ⟨v, te, ?_, ?_, l1, l2⟩
    · rw [q0, q1]; ring
    · rw [q1, q2]; ring

/-- **The order of five untouched bases.** -/
theorem order (S : FiveSetting x T p U W) : ∃ s a b, ∃ e : Fin (15 - s) → V, FiveOrder x T p U W s a b e := by
  have hx := S.rays; have hT := S.bases; have hp := S.pole
  obtain ⟨A0, z0⟩ := axes_along (hx.ne_zero U) (hx.ne_zero W) S.horU S.horW S.mates
  -- an anchor
  obtain ⟨t, ht⟩ := Finset.card_ne_zero.1 S.posU
  obtain ⟨ht, u, hu, o⟩ := Finset.mem_filter.1 ht
  have hu' : u ∈ usedRays x T p := Finset.mem_biUnion.2 ⟨t, ht, hu⟩
  have au := S.active hu'
  -- axes with the weights in the stated position
  have good : ∀ {a b}, Axes p a b → (∀ u ∈ around x p U, angle p a b (x u) = 0) → ∀ q, ∃ a' b', Axes p a' b' ∧
      (∀ u ∈ around x p U, angle p a' b' (x u) = 0) ∧ (∀ j, wt x T p a' b' U j = wt x T p a b U (j + q)) ∧
      ∀ u, Active x p u → quadrant p a' b' (x u) = quadrant p a b (x u) - q ∧ angle p a' b' (x u) = angle p a b (x u) := by
    intro a b A z q
    obtain ⟨a', b', A', H⟩ := turn_axes hp A q
    refine ⟨a', b', A', fun u hu => ((H _ hu.1.2).2).trans (z u hu), fun j => ?_, fun u hu => H _ hu.2⟩
    unfold wt
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun h => by rw [(H _ h.1.2).1, sub_eq_iff_eq_add]
  have z0' : ∀ u ∈ around x p U, angle p (‖x U‖⁻¹ • x U) (‖x W‖⁻¹ • x W) (x u) = 0 := fun u hu =>
    z0 _ ((S.mem_around hu.1).1 hu)
  obtain ⟨q, hq⟩ := weights_five hx hT hp S.blocks A0 S.five hu'
  have we : ∀ j, weight x T p (‖x U‖⁻¹ • x U) (‖x W‖⁻¹ • x W) u j = wt x T p (‖x U‖⁻¹ • x U) (‖x W‖⁻¹ • x W) U j := by
    intro j; unfold weight wt
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, group_eq_around hx hp S.horU au o w]
  obtain ⟨a, b, A, z, hw, -⟩ := good A0 z0' q
  have w0 := hw 0; have w1 := hw 1; have w2 := hw 2; have w3 := hw 3
  rw [← we, add_comm] at w0 w1 w2 w3
  rw [add_zero] at w0
  rw [← w0, ← w1, ← w2, ← w3] at hq
  clear w0 w1 w2 w3
  have P := S.parity A
  have su := S.sum_wt A
  have pU := S.posU; have pW := S.posW
  have cr := S.card_rest
  have key : ∀ q : ZMod 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  have all : ∀ {f : ZMod 4 → ℕ} {s : ℕ}, f 0 = tab s 0 → f 1 = tab s 1 → f 2 = tab s 2 → f 3 = tab s 3 → ∀ j, f j = tab s j := by
    intro f s h0 h1 h2 h3 j; rcases key j with rfl | rfl | rfl | rfl <;> assumption
  -- the common part: `s` is the sum, the weights are the table
  have main : ∀ s, 2 ≤ s → s ≤ 5 → (∀ j, wt x T p a b U j = tab s j) → ∑ j, tab s j = s → (s = 4 ∨
      ∀ f g : ZMod 4 → ℕ, (∀ j, f j ≤ 4) → (∀ j, g j + tab s j = f j + tab s (j + 1)) → g ((s : ZMod 4) - 1) ≤ 3) →
      ∃ s a b, ∃ e : Fin (15 - s) → V, FiveOrder x T p U W s a b e := by
    intro s h2 h5 ht hsum hs
    have e : meeting x T p U + meeting x T p W = s := by rw [← su, Finset.sum_congr rfl fun j _ => ht j, hsum]
    rw [e] at cr
    obtain ⟨e', q0, f, g, e1, e2, e3, e4, f4, -, g4, gs, st, gq⟩ := S.sweep A z (n := 15 - s) (by omega) cr
    rcases hs with rfl | hs
    · -- `s = 4`: turn so that the first ray lies in quadrant 0
      obtain ⟨a', b', A', z', hw', H⟩ := good A z q0
      refine ⟨4, a', b', e', S.assemble A' z' h2 h5 e (fun j => ?_) e1 e2 (fun i i' h => ?_) fun i => ?_⟩
      · rw [hw', ht]; revert j; generalize q0 = r; revert r; decide
      · have ac := fun i => S.active ((e2 (e' i)).2 ⟨i, rfl⟩).1
        simp only [(H _ (ac _)).2]; exact e3 h
      · rw [(H _ (S.active ((e2 (e' i)).2 ⟨i, rfl⟩).1)).1, e4 i]
        have : ((4 : ℕ) : ZMod 4) = 0 := by decide
        rw [this]; ring
    · have h3 := hs f g f4 fun j => by rw [← ht, ← ht]; exact st j
      have := defect_unique g4 gs gq.le h3
      exact ⟨s, a, b, e', S.assemble A z h2 h5 e ht e1 e2 e3 fun i => by rw [e4 i, sub_left_inj.1 this]⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exfalso
    obtain ⟨P1, P2⟩ := P
    have e4 : (1 : ZMod 4) + 3 = 0 ∧ (2 : ZMod 4) + 3 = 1 ∧ (3 : ZMod 4) + 3 = 2 ∧ (2 : ZMod 4) + 2 = 0 ∧ (3 : ZMod 4) + 2 = 1 ∧
      (3 : ZMod 4) + 1 = 0 ∧ (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧ (1 : ZMod 4) + 2 = 3 := by decide
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := e4
    rcases key (quadrant p a b (x U)) with e | e | e | e <;> rw [e] at P1 P2 <;>
      simp only [zero_add, y1, y2, y3, y4, y5, y6, y7, y8, y9, h0, h1, h2, h3] at P1 P2 <;> omega
  · refine main 2 le_rfl (by norm_num) (all (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)) (h3.trans (by decide)))
      (by decide) (Or.inr fun f g f4 h => ?_)
    have h := h 1
    rw [(by decide : tab 2 1 = 1), (by decide : tab 2 (1 + 1) = 0)] at h
    have := f4 1
    rw [(by decide : (((2 : ℕ) : ZMod 4) - 1) = 1)]; omega
  · refine main 3 (by norm_num) (by norm_num) (all (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)) (h3.trans (by decide)))
      (by decide) (Or.inr fun f g f4 h => ?_)
    have h := h 2
    rw [(by decide : tab 3 2 = 1), (by decide : tab 3 (2 + 1) = 0)] at h
    have := f4 2
    rw [(by decide : (((3 : ℕ) : ZMod 4) - 1) = 2)]; omega
  · exact main 4 (by norm_num) (by norm_num) (all (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)) (h3.trans (by decide)))
      (by decide) (Or.inl rfl)
  · refine main 5 (by norm_num) le_rfl (all (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide)) (h3.trans (by decide)))
      (by decide) (Or.inr fun f g f4 h => ?_)
    have h := h 0
    rw [(by decide : tab 5 0 = 2), (by decide : tab 5 (0 + 1) = 1)] at h
    have := f4 0
    rw [(by decide : (((5 : ℕ) : ZMod 4) - 1) = 0)]; omega

end FiveSetting

end ProjectedSigns
