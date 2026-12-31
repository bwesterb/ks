import TwoCycles.Main
import HalfTurn.Main
import FrameRings.Circles
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The matching given by a pole, and the turning of the rings (060l, introduction and section 1)

`poleOrientation`: the pole rule directs every base cyclically.  `cut_rule`: the matching that keeps the cyclic order is the one of the arc that does
not pass the cut frame.  `two_rings_of_pole`: for every generic pole, two rings that each turn by more than 180 degrees along these arcs.
-/

open scoped InnerProductSpace
open TriangleRules (E orthGraph IsKS)
open SimpleGraph FrameRings BowTies

namespace TwoCycles

/-! ### The pole rule is cyclic -/

theorem poleSign_eq {p a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) :
    poleSign p a b * ⟪c, c⟫_ℝ = ⟪cross a b, c⟫_ℝ * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) := by
  obtain ⟨r, hr⟩ := third ha hb hc ab ac bc (cross_orth_left a b) (cross_orth_right a b)
  rw [poleSign, hr, real_inner_smul_right, real_inner_smul_left]; ring

theorem det_cyclic (a b c : E) : ⟪cross a b, c⟫_ℝ = ⟪cross b c, a⟫_ℝ := by
  simp only [inner_coord, cross]; simp; ring

theorem poleSign_cyclic {p a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) :
    0 < poleSign p a b ↔ 0 < poleSign p b c := by
  have h1 := poleSign_eq (p := p) ha hb hc ab ac bc
  have h2 := poleSign_eq (p := p) hb hc ha bc (sym0 ab) (sym0 ac)
  rw [← det_cyclic a b c, show ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ * ⟪p, a⟫_ℝ = ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ by ring, ← h1] at h2
  have pa := inner_self_pos ha
  have pc := inner_self_pos hc
  rw [← mul_pos_iff_of_pos_right pc, ← h2, mul_pos_iff_of_pos_right pa]

theorem poleSign_anti (p a b : E) : poleSign p b a = -poleSign p a b := by
  simp only [poleSign, inner_coord, cross]; simp; ring

variable {V : Type} {x : V → E} {p : E}

theorem IsPole.ne (hp : IsPole x p) {v w : V} (h : (orthGraph x).Adj v w) : poleSign p (x v) (x w) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (hp.ray v) (hp.ray w)) (hp.axis v w h)

/-- **The pole rule is an orientation in which every base is a directed triangle.** -/
noncomputable def poleOrientation (hx : IsRays x) (hp : IsPole x p) : Orientation (orthGraph x) where
  arrow := poleArrow x p
  one v w _ := by unfold poleArrow; split_ifs <;> simp
  anti v w h := by
    have h0 := hp.ne h
    unfold poleArrow
    rw [poleSign_anti p (x v) (x w)]
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; simp
    · rw [ite_eq_right (by linarith), ite_eq_left h1]
  cyclic u v w h1 h2 h3 := by
    unfold poleArrow
    simp only [poleSign_cyclic (p := p) (hx.ne_zero u) (hx.ne_zero v) (hx.ne_zero w) h1.2 h3.symm.2 h2.2]

/-- Some vector is at a right angle to none of finitely many nonzero vectors. -/
theorem exists_off {ι : Type} [Finite ι] (u : ι → E) (hu : ∀ i, u i ≠ 0) : ∃ w : E, ∀ i, ⟪u i, w⟫_ℝ ≠ 0 :=
  Module.Dual.exists_forall_ne_zero_of_forall_exists (fun i => (innerSL ℝ (u i)).toLinearMap) fun i =>
    ⟨u i, by simpa using hu i⟩

/-- **Generic poles exist.** -/
theorem exists_pole [Finite V] (hx : IsRays x) : ∃ p, IsPole x p := by
  have hc : ∀ e : {e : V × V // (orthGraph x).Adj e.1 e.2}, cross (x e.1.1) (x e.1.2) ≠ 0 := by
    rintro ⟨⟨v, w⟩, h⟩ h0
    have h1 : ⟪cross (x v) (x w), cross (x v) (x w)⟫_ℝ = ⟪x v, x v⟫_ℝ * ⟪x w, x w⟫_ℝ - ⟪x v, x w⟫_ℝ ^ 2 := by
      simp only [inner_coord, cross]; simp; ring
    have h0 : cross (x v) (x w) = 0 := h0
    have h2 : ⟪x v, x w⟫_ℝ = 0 := h.2
    rw [h0, h2] at h1
    have := mul_pos (inner_self_pos (hx.ne_zero v)) (inner_self_pos (hx.ne_zero w))
    simp only [inner_zero_left] at h1
    nlinarith
  obtain ⟨p, hp⟩ := exists_off (Sum.elim x fun e : {e : V × V // (orthGraph x).Adj e.1 e.2} => cross (x e.1.1) (x e.1.2))
    (by rintro (v | e); exacts [hx.ne_zero v, hc e])
  exact ⟨p, fun v => by rw [real_inner_comm]; exact hp (.inl v), fun v w h => by rw [real_inner_comm]; exact hp (.inr ⟨(v, w), h⟩)⟩

/-! ### Axes in the prescribed order -/

/-- Every orientation has numbered axes in its cyclic order. -/
theorem exists_axes_fits (hx : IsRays x) (O : Orientation (orthGraph x)) : ∃ L : Axes x, Fits O L.toSlots := by
  classical
  obtain ⟨L⟩ := exists_axes hx
  obtain ⟨M, hM⟩ := exists_slots O
  have hπ : ∀ F : FrameRings.Frame (orthGraph x), ∃ π : Equiv.Perm (Fin 3), ∀ v ∈ F, π (L.place F v) = M.place F v := by
    intro F
    let f : F.1 ↪ Fin 3 := ⟨fun v => L.place F v, fun v w h => Subtype.ext (L.inj F v v.2 w w.2 h)⟩
    let g : F.1 ↪ Fin 3 := ⟨fun v => M.place F v, fun v w h => Subtype.ext (M.inj F v v.2 w w.2 h)⟩
    let e : Set.range f ≃ Set.range g := (Equiv.ofInjective f f.injective).symm.trans (Equiv.ofInjective g g.injective)
    refine ⟨e.extendSubtype, fun v hv => ?_⟩
    have h1 : L.place F v ∈ Set.range f := ⟨⟨v, hv⟩, rfl⟩
    have h2 := Equiv.extendSubtype_apply_of_mem e (L.place F v) h1
    rw [h2]
    have h3 : (Equiv.ofInjective f f.injective).symm ⟨L.place F v, h1⟩ = ⟨v, hv⟩ := by
      rw [Equiv.symm_apply_eq]; rfl
    show ((Equiv.ofInjective g g.injective) ((Equiv.ofInjective f f.injective).symm ⟨L.place F v, h1⟩) : Fin 3) = _
    rw [h3]; rfl
  choose π hπ using hπ
  refine ⟨⟨⟨fun F v => π F (L.place F v), fun F v hv w hw e => L.inj F v hv w hw ((π F).injective e)⟩, fun F i => L.axis F ((π F)⁻¹ i),
    fun F => (L.isAxes F).comp _, fun F v hv => ?_⟩, fun F v hv w hw hvw => ?_⟩
  · show L.axis F ((π F).symm (π F (L.place F v))) = _
    rw [Equiv.symm_apply_apply]; exact L.on_ray F v hv
  · show π F (L.place F w) - π F (L.place F v) = _
    rw [hπ F v hv, hπ F w hw]; exact hM F v hv w hw hvw

theorem next_ne : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 ∧ i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i := by decide

theorem poleSign_next {f : Fin 3 → E} (hf : IsAxes f) (i : Fin 3) : 0 < poleSign p (f i) (f (i + 1)) ↔ 0 < poleSign p (f (i + 1)) (f (i + 1 + 1)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := next_ne i
  rw [h4]
  exact poleSign_cyclic (hf.ne_zero _) (hf.ne_zero _) (hf.ne_zero _) (hf.orth _ _ h1) (hf.orth _ _ h2) (hf.orth _ _ h3)

theorem poleOrder_of {f : Fin 3 → E} (hf : IsAxes f) {i : Fin 3} (h : 0 < poleSign p (f i) (f (i + 1))) : PoleOrder p f := by
  have h1 := (poleSign_next hf i).1 h
  have h2 := (poleSign_next hf (i + 1)).1 h1
  have : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
  intro j
  rcases this i j with rfl | rfl | rfl <;> assumption

/-- **In all frames the axes are in the cyclic order of the pole**, the third axis of an extra pair included. -/
theorem poleOrder_axis (hx : IsRays x) (hp : IsPole x p) {L : Axes x} (hL : Fits (poleOrientation hx hp) L.toSlots) (F : FrameRings.Frame (orthGraph x)) :
    PoleOrder p (L.axis F) := by
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 (by have := F.two_le; omega : 1 < F.1.card)
  have h1 : (L.place F w - L.place F v : Fin 3) = poleArrow x p v w := hL F v hv w hw hvw
  have h0 := hp.ne (F.adj hv hw hvw)
  unfold poleArrow at h1
  split_ifs at h1 with h2
  · have e : L.place F w = L.place F v + 1 := (by decide : ∀ a b : Fin 3, b - a = 1 → b = a + 1) _ _ h1
    refine poleOrder_of (L.isAxes F) (i := L.place F v) ?_
    rw [← e, L.on_ray F v hv, L.on_ray F w hw]; exact h2
  · have e : L.place F v = L.place F w + 1 := (by decide : ∀ a b : Fin 3, b - a = -1 → a = b + 1) _ _ h1
    refine poleOrder_of (L.isAxes F) (i := L.place F w) ?_
    rw [← e, L.on_ray F v hv, L.on_ray F w hw, poleSign_anti]
    have := lt_of_le_of_ne (not_lt.1 h2) h0
    linarith

/-! ### The cut rule -/

theorem PoleOrder.pos {f : Fin 3 → E} (h : PoleOrder p f) {i j : Fin 3} (hij : i ≠ j) : 0 < poleSign p (f i) (f j) ↔ j = i + 1 := by
  constructor
  · intro h1
    by_contra h2
    have : ∀ i j : Fin 3, i ≠ j → j ≠ i + 1 → i = j + 1 := by decide
    have e := this i j hij h2
    have h3 := h j
    rw [← e, poleSign_anti] at h3
    linarith
  · rintro rfl; exact h i

theorem PoleOrder.ne {f : Fin 3 → E} (h : PoleOrder p f) (i : Fin 3) : ⟪p, f i⟫_ℝ ≠ 0 := by
  intro h0
  have := h i
  rw [poleSign, h0] at this; simp at this

theorem PoleOrder.ne' {f : Fin 3 → E} (h : PoleOrder p f) {i j : Fin 3} (hij : i ≠ j) : poleSign p (f i) (f j) ≠ 0 := by
  have : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
  rcases this i j hij with rfl | rfl
  · exact (h i).ne'
  · rw [poleSign_anti]; exact neg_ne_zero.2 (h j).ne'

theorem poleSign_smul_right (p v a : E) (r : ℝ) : poleSign p v (r • a) = r ^ 2 * poleSign p v a := by
  simp only [poleSign, inner_coord, cross]; simp; ring

theorem poleSign_smul_left (p v a : E) (r : ℝ) : poleSign p (r • v) a = r ^ 2 * poleSign p v a := by
  simp only [poleSign, inner_coord, cross]; simp; ring

theorem pos_congr_right {v a b : E} (h : SameLine a b) : 0 < poleSign p v a ↔ 0 < poleSign p v b := by
  obtain ⟨r, hr, rfl⟩ := h
  rw [poleSign_smul_right, mul_pos_iff_of_pos_left (by positivity)]

theorem pos_congr_left {v v' a : E} (h : SameLine v v') : 0 < poleSign p v a ↔ 0 < poleSign p v' a := by
  obtain ⟨r, hr, rfl⟩ := h
  rw [poleSign_smul_left, mul_pos_iff_of_pos_left (by positivity)]

theorem continuous_cross (v : E) : Continuous fun a : E => cross v a := by
  unfold cross; fun_prop

/-- Two vectors about `v` on the same side of the cut are less than 90 degrees apart. -/
theorem inner_pos_of_side {v u u' : E} (hv : v ≠ 0) (hu : u ≠ 0) (vu : ⟪v, u⟫_ℝ = 0) (vu' : ⟪v, u'⟫_ℝ = 0) (h1 : 0 < ⟪p, u⟫_ℝ) (h2 : 0 < ⟪p, u'⟫_ℝ)
    (h3 : 0 < ⟪p, cross v u⟫_ℝ * ⟪p, cross v u'⟫_ℝ) : 0 < ⟪u, u'⟫_ℝ := by
  have hw : cross v u ≠ 0 := by intro h; rw [h] at h3; simp at h3
  obtain ⟨α, β, rfl⟩ := expand hv hu hw vu (sym0 (cross_orth_left v u)) (sym0 (cross_orth_right v u)) (sym0 vu')
  have e1 : ⟪p, cross v (α • u + β • cross v u)⟫_ℝ = α * ⟪p, cross v u⟫_ℝ + β * (⟪p, v⟫_ℝ * ⟪v, u⟫_ℝ - ⟪v, v⟫_ℝ * ⟪p, u⟫_ℝ) := by
    simp only [inner_coord, cross]; simp; ring
  rw [e1, vu] at h3
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h2 ⊢
  rw [sym0 (cross_orth_right v u), mul_zero, add_zero]
  have pv := inner_self_pos hv
  have pu := inner_self_pos hu
  refine mul_pos ?_ pu
  generalize ⟪p, u⟫_ℝ = P at *
  generalize ⟪p, cross v u⟫_ℝ = Q at *
  generalize ⟪v, v⟫_ℝ = N at *
  have h4 : 0 < α * (P ^ 2 * N + Q ^ 2) := by
    have := mul_pos (mul_pos pv h1) h2
    nlinarith
  exact pos_of_mul_pos_left h4 (by positivity)

/-- An axis of `f` and an axis of `g`, both facing the pole, on the same side of the cut. -/
theorem cut_segment {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) (pf : PoleOrder p f) (pg : PoleOrder p g) {i : Fin 3} (h : SameLine (f i) (g i))
    {j : Fin 3} (hj : i ≠ j) : ∃ u u' : E, SameLine u (f j) ∧ SameLine u' (g j) ∧ AvoidsCut p (f i) (fun t => (1 - t) • u + t • u') ∧
      InnerProductGeometry.angle u u' = turning f g ∧ InnerProductGeometry.angle u u' < Real.pi / 2 := by
  have face : ∀ a : E, ⟪p, a⟫_ℝ ≠ 0 → ∃ u, SameLine u a ∧ 0 < ⟪p, u⟫_ℝ := fun a ha => by
    rcases lt_or_gt_of_ne ha with h1 | h1
    · exact ⟨-a, ⟨-1, by norm_num, by simp⟩, by rw [inner_neg_right]; linarith⟩
    · exact ⟨a, SameLine.refl a, h1⟩
  obtain ⟨u, su, pu⟩ := face (f j) (pf.ne j)
  obtain ⟨u', su', pu'⟩ := face (g j) (pg.ne j)
  have vu : ⟪f i, u⟫_ℝ = 0 := sym0 (su.symm.orth (hf.orth j i hj.symm))
  have vu' : ⟪f i, u'⟫_ℝ = 0 := h.symm.orth (sym0 (su'.symm.orth (hg.orth j i hj.symm)))
  have hu : u ≠ 0 := by rintro rfl; simp at pu
  have hiff : 0 < poleSign p (f i) u ↔ 0 < poleSign p (f i) u' := by
    rw [pos_congr_right su, pos_congr_right su', pos_congr_left (a := g j) h, pf.pos hj, pg.pos hj]
  have n1 : poleSign p (f i) u ≠ 0 := by
    obtain ⟨r, hr, e⟩ := su
    have := pf.ne' hj
    rw [e, poleSign_smul_right] at this
    exact right_ne_zero_of_mul this
  have n2 : poleSign p (f i) u' ≠ 0 := by
    obtain ⟨r, hr, e⟩ := su'
    obtain ⟨r', hr', e'⟩ := h
    have := pg.ne' hj
    rw [e, e', poleSign_smul_right, poleSign_smul_left] at this
    exact right_ne_zero_of_mul (right_ne_zero_of_mul this)
  have hside : 0 < ⟪p, cross (f i) u⟫_ℝ * ⟪p, cross (f i) u'⟫_ℝ := by
    have h1 : 0 < poleSign p (f i) u * poleSign p (f i) u' := by
      rcases lt_or_gt_of_ne n1 with h2 | h2
      · exact mul_pos_of_neg_of_neg h2 (lt_of_le_of_ne (not_lt.1 fun h3 => by linarith [hiff.2 h3]) n2)
      · exact mul_pos h2 (hiff.1 h2)
    have h2 : poleSign p (f i) u * poleSign p (f i) u' = (⟪p, f i⟫_ℝ ^ 2 * (⟪p, u⟫_ℝ * ⟪p, u'⟫_ℝ)) * (⟪p, cross (f i) u⟫_ℝ * ⟪p, cross (f i) u'⟫_ℝ) := by
      unfold poleSign; ring
    rw [h2] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hin := inner_pos_of_side (hf.ne_zero i) hu vu vu' pu pu' hside
  have hang : InnerProductGeometry.angle u u' < Real.pi / 2 := by
    have hu' : u' ≠ 0 := by rintro rfl; simp at pu'
    rw [InnerProductGeometry.angle, Real.arccos_lt_pi_div_two]
    exact div_pos hin (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hu'))
  refine ⟨u, u', su, su', ⟨by fun_prop, fun t _ => ?_, fun t ht => ⟨?_, ?_⟩⟩, ?_, hang⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, vu, vu']; ring
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have a1 : 0 ≤ 1 - t := by linarith [ht.2]
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp [pu.ne']
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg a1 pu.le) (mul_pos h0 pu')).ne'
  · have e : ⟪p, cross (f i) ((1 - t) • u + t • u')⟫_ℝ = (1 - t) * ⟪p, cross (f i) u⟫_ℝ + t * ⟪p, cross (f i) u'⟫_ℝ := by
      simp only [inner_coord, cross]; simp; ring
    show ⟪p, cross (f i) ((1 - t) • u + t • u')⟫_ℝ ≠ 0
    rw [e]
    intro h0
    have a1 : 0 ≤ 1 - t := by linarith [ht.2]
    generalize ⟪p, cross (f i) u⟫_ℝ = Q at *
    generalize ⟪p, cross (f i) u'⟫_ℝ = Q' at *
    have b1 : Q ≠ 0 := left_ne_zero_of_mul hside.ne'
    have b2 : (1 - t) * Q ^ 2 + t * (Q * Q') = 0 := by linear_combination Q * h0
    have b3 := mul_nonneg a1 (sq_nonneg Q)
    have b4 := mul_nonneg ht.1 hside.le
    have b5 : t * (Q * Q') = 0 := by linarith
    have b6 : (1 - t) * Q ^ 2 = 0 := by linarith
    have b7 : t = 0 := (mul_eq_zero.1 b5).resolve_right hside.ne'
    rw [b7] at b6
    exact b1 (by simpa using b6)
  · rw [← turning_eq hf hg hj h, ← lineAngle_congr su hu, lineAngle_comm, ← lineAngle_congr su' (by rintro rfl; simp at pu'), lineAngle_comm,
      lineAngle, InnerProductGeometry.angle_neg_right, min_eq_left (by linarith)]

/-- **The cut rule.**  Two frames with the common axis `f i`, `g i`, both numbered in the order of the pole.  An axis `f j` of the first can be turned about
the common axis into the axis `g k` of the second without passing the cut frame exactly if `j = k`.  So keeping the cyclic order is the same as using
the unique arc that avoids the cut. -/
theorem cut_rule {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) (pf : PoleOrder p f) (pg : PoleOrder p g) {i : Fin 3} (h : SameLine (f i) (g i))
    {j k : Fin 3} (hj : i ≠ j) (hk : i ≠ k) : (∃ a, AvoidsCut p (f i) a ∧ SameLine (a 0) (f j) ∧ SameLine (a 1) (g k)) ↔ j = k := by
  constructor
  · rintro ⟨a, ha, h0, h1⟩
    have hc : ContinuousOn (fun t => poleSign p (f i) (a t)) (Set.Icc 0 1) := by
      unfold poleSign
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const (ContinuousOn.inner (𝕜 := ℝ) continuousOn_const ha.continuous)) (ContinuousOn.inner (𝕜 := ℝ) continuousOn_const ?_)
      exact (continuous_cross _).comp_continuousOn ha.continuous
    have hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, poleSign p (f i) (a t) ≠ 0 := fun t ht => mul_ne_zero (mul_ne_zero (pf.ne i) (ha.uncut t ht).1) (ha.uncut t ht).2
    have hs : 0 < poleSign p (f i) (a 0) ↔ 0 < poleSign p (f i) (a 1) := by
      have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
      have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
      constructor
      · intro h2
        by_contra h3
        obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one hc ⟨not_lt.1 h3, h2.le⟩
        exact hn t ht e
      · intro h2
        by_contra h3
        obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc ⟨not_lt.1 h3, h2.le⟩
        exact hn t ht e
    rw [pos_congr_right h0, pos_congr_right h1, pos_congr_left (a := g k) h, pf.pos hj, pg.pos hk] at hs
    have : ∀ i j k : Fin 3, i ≠ j → i ≠ k → (j = i + 1 ↔ k = i + 1) → j = k := by decide
    exact this i j k hj hk hs
  · rintro rfl
    obtain ⟨u, u', h1, h2, h3, -⟩ := cut_segment hf hg pf pg h hj
    exact ⟨_, h3, by simpa using h1, by simpa using h2⟩

/-! ### The rings of a pole -/

/-- **Two rings for every generic pole.**  `x` a finite Kochen-Specker system, `p` any generic pole, `L` axes numbered in the cyclic order of the pole.
There are two different coherent rings without a common extra frame; every turn of each follows the arc that avoids the cut, it is less than 90
degrees, there are at least five turns, and **each ring turns by more than 180 degrees**. -/
theorem two_rings_of_pole [Finite V] (hx : IsKS x) (hp : IsPole x p) {L : Axes x} (hL : Fits (poleOrientation hx.isRays hp) L.toSlots) :
    ∃ n F v n' F' v', IsCoherentRing L.toSlots n F v ∧ IsCoherentRing L.toSlots n' F' v' ∧ ShareOnlyBases n F n' F' ∧ ¬incidences n F v ⊆ incidences n' F' v' ∧
      Real.pi < L.total n F (fun k => shift L.toSlots (v k) (F k) (F (k + 1))) ∧ Real.pi < L.total n' F' (fun k => shift L.toSlots (v' k) (F' k) (F' (k + 1))) ∧
      5 ≤ n ∧ 5 ≤ n' := by
  obtain ⟨n, F, v, n', F', v', h1, h2, h3, h4⟩ := two_rings ((isKS_iff_not_colourable hx.isRays).1 hx) hL
  exact ⟨n, F, v, n', F', v', h1, h2, h3, h4, HalfTurn.ring_half hx.isRays h1.ring, HalfTurn.ring_half hx.isRays h2.ring,
    (h1.ring.five_of_pivots hx.isRays h1.pivots).1, (h2.ring.five_of_pivots hx.isRays h2.pivots).1⟩

/-- **Every turn of a coherent ring of a pole follows the arc that avoids the cut**: an axis `j` other than the pivot can be turned about the pivot into the
axis `k` of the next frame without passing the cut exactly if `k` is the axis matched to `j`; the arc has the length `L.turn`, less than 90 degrees. -/
theorem shift_is_cut_rule (hx : IsRays x) (hp : IsPole x p) {L : Axes x} (hL : Fits (poleOrientation hx hp) L.toSlots) {v : V}
    {F F' : FrameRings.Frame (orthGraph x)} (hv : v ∈ F) (hv' : v ∈ F') {j : Fin 3} (hj : L.place F v ≠ j) :
    (∀ k, L.place F' v ≠ k → ((∃ a, AvoidsCut p (x v) a ∧ SameLine (a 0) (L.axis F j) ∧ SameLine (a 1) (L.axis F' k)) ↔ k = shift L.toSlots v F F' j)) ∧
    ∃ u u' : E, SameLine u (L.axis F j) ∧ SameLine u' (L.axis F' (shift L.toSlots v F F' j)) ∧ AvoidsCut p (x v) (fun t => (1 - t) • u + t • u') ∧
      InnerProductGeometry.angle u u' = L.turn F F' (shift L.toSlots v F F') ∧ L.turn F F' (shift L.toSlots v F F') < Real.pi / 2 := by
  set β := shift L.toSlots v F F' with hβ
  have hβi : β (L.place F v) = L.place F' v := by
    show L.place F v + (L.place F' v - L.place F v) = _; abel
  have pg : PoleOrder p fun i => L.axis F' (β i) := fun i => by
    have e : β (i + 1) = β i + 1 := by
      show i + 1 + (L.place F' v - L.place F v) = i + (L.place F' v - L.place F v) + 1; abel
    show 0 < poleSign p (L.axis F' (β i)) (L.axis F' (β (i + 1)))
    rw [e]; exact poleOrder_axis hx hp hL F' _
  have hs : SameLine (L.axis F (L.place F v)) (L.axis F' (β (L.place F v))) := by rw [hβi]; exact L.sameLine hv hv'
  have hg := (L.isAxes F').comp β
  have pf := poleOrder_axis hx hp hL F
  constructor
  · intro k hk
    have h1 := cut_rule (k := β⁻¹ k) (L.isAxes F) hg pf pg hs hj (fun e => hk (by rw [← hβi, e, apply_inv]))
    simp only [apply_inv] at h1
    rw [L.on_ray F v hv] at h1
    rw [h1, Equiv.Perm.eq_inv_iff_eq]; exact eq_comm
  · obtain ⟨u, u', h1, h2, h3, h4, h5⟩ := cut_segment (L.isAxes F) hg pf pg hs hj
    rw [L.on_ray F v hv] at h3
    exact ⟨u, u', h1, h2, h3, h4, by rw [h4] at h5; exact h5⟩

/-- All of it exists: every finite Kochen-Specker system has a generic pole and axes in its order. -/
theorem exists_pole_axes [Finite V] (hx : IsRays x) : ∃ (p : E) (hp : IsPole x p) (L : Axes x), Fits (poleOrientation hx hp) L.toSlots :=
  let ⟨p, hp⟩ := exists_pole hx
  let ⟨L, hL⟩ := exists_axes_fits hx (poleOrientation hx hp)
  ⟨p, hp, L, hL⟩

end TwoCycles
