import SixUntouched.Statement
import SixUntouched.Chain
import ProjectedSigns.QuadrantSigns
import ProjectedSigns.Signs

/-! # From rays to places, inner products and the chain -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open ProjectedSigns (br pl Off)
open Classical

namespace SixUntouched

open TwoThreefold (bases mul load free NoSquare)

variable {V : Type} [Fintype V] {z : V → E} {X : V} {a b : E}

/-- The rays, one unit vector on each, as the forms want them: active rays turned towards the pole, axes and horizontals normalised. -/
structure Good (z : V → E) (X : V) (a b : E) : Prop where
  ctx : Ctx z (allBases z) (z X) a b
  normal : Normal z (allBases z) (z X) a b
  unit : ∀ u, ‖z u‖ = 1
  up : ∀ u, 0 ≤ ⟪z X, z u⟫_ℝ
  right : 0 < br (z X) a b
  oriented : ∀ h, Horizontal z (z X) h → quadrant (z X) a b (z h) = (st z (allBases z) (z X) a b (angle (z X) a b (z h)) : ℕ) ∨
    quadrant (z X) a b (z h) = (st z (allBases z) (z X) a b (angle (z X) a b (z h)) + 1 : ℕ)
  first : ∃ h h', Horizontal z (z X) h ∧ Horizontal z (z X) h' ∧ Orth z h h' ∧ (∀ u, u ≠ X → angle (z X) a b (z h) ≤ angle (z X) a b (z u)) ∧
    ∀ k k', Horizontal z (z X) k → Horizontal z (z X) k' → Orth z k k' →
      sz z (allBases z) (z X) a b (angle (z X) a b (z h)) ≤ sz z (allBases z) (z X) a b (angle (z X) a b (z k))

section words
variable (hx : IsRays z)
include hx

omit [Fintype V] in
theorem adj_iff {u w : V} : (orthGraph z).Adj u w ↔ Orth z u w := ⟨fun h => h.2, fun h => ⟨orth_ne hx h, h⟩⟩

omit [Fintype V] in
theorem hor_iff {h : V} : (orthGraph z).Adj X h ↔ Horizontal z (z X) h := adj_iff hx

omit [Fintype V] in
theorem off_pole {u : V} (h : u ≠ X) (r : ℝ) : z u ≠ r • z X := hx.not_parallel X u h.symm r

omit [Fintype V] in
theorem act_iff {u : V} : Act (orthGraph z) X u ↔ QuadrantSwitches.Active z (z X) u := by
  unfold Act CommonMate.Act
  rw [adj_iff hx]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, off_pole hx h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun e => h2 1 (by rw [e, one_smul]), h1⟩

theorem free_eq : free (orthGraph z) X = untouched z (allBases z) (z X) := by
  ext t
  unfold free untouched
  simp only [Finset.mem_filter]
  refine and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun _ => not_congr ?_)
  exact adj_iff hx

theorem occ_eq (u : V) : occ (orthGraph z) X u = mult z (allBases z) (z X) u := by
  unfold occ mult; rw [free_eq hx]

theorem sum_act (P : V → Prop) [DecidablePred P] : ∑ u with Act (orthGraph z) X u ∧ P u, occ (orthGraph z) X u = ∑ u with P u, mult z (allBases z) (z X) u := by
  simp only [occ_eq hx]
  refine Finset.sum_subset_zero_on_sdiff (fun w hw => ?_) (fun w hw => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2.2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
    exact mult_active' hx (allBases_bases z) fun h => h2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (act_iff hx).2 h, (Finset.mem_filter.1 h1).2⟩)

theorem start_eq (v : V) : start (orthGraph z) X (fun u => angle (z X) a b (z u)) v = st z (allBases z) (z X) a b (angle (z X) a b (z v)) := by
  unfold start st; exact sum_act hx fun u => angle (z X) a b (z u) < angle (z X) a b (z v)

theorem size_eq (v : V) : size (orthGraph z) X (fun u => angle (z X) a b (z u)) v = sz z (allBases z) (z X) a b (angle (z X) a b (z v)) := by
  unfold size sz; exact sum_act hx fun u => angle (z X) a b (z u) = angle (z X) a b (z v)

end words

/-- A base misses a quadrant. -/
theorem triple_order (C : Ctx z (allBases z) (z X) a b) {t : Finset V} (ht : t ∈ untouched z (allBases z) (z X)) :
    ∃ u v w, t = {u, v, w} ∧ angle (z X) a b (z u) < angle (z X) a b (z v) ∧ angle (z X) a b (z v) < angle (z X) a b (z w) ∧
      quadrant (z X) a b (z v) = quadrant (z X) a b (z u) + 1 ∧ quadrant (z X) a b (z w) = quadrant (z X) a b (z v) + 1 := by
  have hc : (t.image fun u => quadrant (z X) a b (z u)).card < Fintype.card (ZMod 4) :=
    lt_of_le_of_lt Finset.card_image_le (by rw [(C.bases t (mem_untouched.1 ht).1).2]; decide)
  obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := t.image fun u => quadrant (z X) a b (z u)) (t := Finset.univ) hc
  obtain ⟨e, -, -, q0, q1, q2, a1, a2, rfl⟩ := ordered C.rays C.bases C.pole C.axes ht (j := j) fun u hu h => hj.2 (Finset.mem_image.2 ⟨u, hu, h⟩)
  exact ⟨e 0, e 1, e 2, rfl, a1, a2, by rw [q0, q1]; ring_nf, by rw [q1, q2]; ring_nf⟩

theorem places (H : Good z X a b) : Places (orthGraph z) X (fun u => quadrant (z X) a b (z u)) (fun u => angle (z X) a b (z u)) := by
  have C := H.ctx
  have hx := C.rays
  have offX : ∀ {h}, Horizontal z (z X) h → ∀ r : ℝ, z h ≠ r • z X := fun hh => Horizontal.off hx C.pole hh
  refine ⟨fun h u hh hu => ?_, fun h h' hh hh' => ?_, fun h h' hh hh' e => ?_, fun u w hu hw e n => ?_, fun v _ j => ?_, fun h hh => ?_, ?_, fun t ht => ?_⟩
  · rw [hor_iff hx] at hh; rw [act_iff hx] at hu; rw [adj_iff hx]
    exact ⟨fun o => ⟨(geo_right hx C.pole C.axes hh (Or.inr hu) o).2.symm, (geo_right hx C.pole C.axes hh (Or.inr hu) o).1⟩,
      fun k => foot_of hx C.pole C.axes hh hu.2 k.1 k.2⟩
  · rw [hor_iff hx] at hh hh'; rw [adj_iff hx]
    exact ⟨fun o => ⟨(geo_right hx C.pole C.axes hh (Or.inl hh') o).2.symm, (geo_right hx C.pole C.axes hh (Or.inl hh') o).1⟩,
      fun k => foot_of hx C.pole C.axes hh (offX hh') k.1 k.2⟩
  · rw [hor_iff hx] at hh hh'; rw [adj_iff hx]
    exact (mates_of_angle hx C.pole C.axes hh hh' e).2.2
  · rw [act_iff hx] at hu hw
    obtain ⟨-, -, h | ⟨h, h', m, o, -⟩⟩ := same_group C hu hw e
    · exact h
    · exact absurd ((adj_iff hx).2 o) (n h ((hor_iff hx).2 m.1))
  · have k := numbered_level hx C.bases C.pole C.blocks C.five C.axes H.normal (angle (z X) a b (z v)) j
    rw [size_eq hx, start_eq hx]
    refine Eq.trans ?_ k
    simp only [and_assoc]
    exact sum_act hx fun u => angle (z X) a b (z u) = angle (z X) a b (z v) ∧ quadrant (z X) a b (z u) = j
  · rw [start_eq hx]; exact H.oriented h ((hor_iff hx).1 hh)
  · obtain ⟨h, h', k1, k2, k3, k4, k5⟩ := H.first
    refine ⟨h, h', (hor_iff hx).2 k1, (hor_iff hx).2 k2, (adj_iff hx).2 k3, k4, fun k k' h1 h2 h3 => ?_⟩
    rw [size_eq hx, size_eq hx]
    exact k5 k k' ((hor_iff hx).1 h1) ((hor_iff hx).1 h2) ((adj_iff hx).1 h3)
  · rw [free_eq hx] at ht; exact triple_order C ht

/-! ### Signs -/

theorem mul_sign {r s : ℝ} (h : 0 < s) : SignType.sign (r * s) = SignType.sign r := by rw [sign_mul, sign_pos h, mul_one]

theorem four (i j : ZMod 4) : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 := by revert i j; decide

omit [Fintype V] in
theorem sign_order (hp : z X ≠ 0) (A : Axes (z X) a b) (o : 0 < br (z X) a b) {u w : V} (su : side (z X) (z u) = 1) (sw : side (z X) (z w) = 1)
    (nu : ∀ r : ℝ, z u ≠ r • z X) (nw : ∀ r : ℝ, z w ≠ r • z X) :
    turnSign (fun u => quadrant (z X) a b (z u)) (fun u => angle (z X) a b (z u)) u w = SignType.sign (br (z X) (z u) (z w)) ∧
    flatSign (fun u => quadrant (z X) a b (z u)) (fun u => angle (z X) a b (z u)) u w = SignType.sign (pl (z X) (z u) (z w)) := by
  have n1 := A.plane hp nu
  have n2 := A.plane hp nw
  have pp : 0 < ⟪z X, z X⟫_ℝ := real_inner_self_pos.2 hp
  have q1 : ∀ {v}, side (z X) (z v) = 1 → quadrant (z X) a b (z v) = quad ⟪z v, a⟫_ℝ ⟪z v, b⟫_ℝ := fun h => by unfold quadrant; rw [h, one_mul, one_mul]
  have r1 : ∀ {v}, side (z X) (z v) = 1 → angle (z X) a b (z v) = residue ⟪z v, a⟫_ℝ ⟪z v, b⟫_ℝ := fun h => by unfold QuadrantSwitches.angle; rw [h, one_mul, one_mul]
  unfold turnSign flatSign
  simp only [q1 su, q1 sw, r1 su, r1 sw]
  rw [ProjectedSigns.br_axes hp A, ProjectedSigns.pl_axes hp A, mul_sign o, mul_comm ⟪z X, z X⟫_ℝ, mul_sign pp]
  obtain ⟨c0, c1, c2⟩ := ProjectedSigns.plane_signs n1 n2
  obtain ⟨-, d1, -⟩ := ProjectedSigns.plane_signs n2 n1
  generalize quad ⟪z u, a⟫_ℝ ⟪z u, b⟫_ℝ = i at *
  generalize quad ⟪z w, a⟫_ℝ ⟪z w, b⟫_ℝ = j at *
  rcases four i j with h | h | h | h
  · obtain ⟨e1, e2⟩ := c0 h
    simp only [h, ite_true]
    exact ⟨e1.symm, (sign_pos e2).symm⟩
  · obtain ⟨e1, e2⟩ := c1 h
    have k0 : ¬j = i := by rw [h]; clear * -; revert i; decide
    simp only [ite_eq_right k0, ite_eq_left h]
    exact ⟨(sign_pos e1).symm, e2.symm⟩
  · obtain ⟨e1, e2⟩ := c2 h
    have k0 : ¬j = i := by rw [h]; clear * -; revert i; decide
    have k1 : ¬j = i + 1 := by rw [h]; clear * -; revert i; decide
    simp only [ite_eq_right k0, ite_eq_right k1, ite_eq_left h]
    exact ⟨e1.symm, (sign_neg e2).symm⟩
  · obtain ⟨e1, e2⟩ := d1 h
    have k0 : ¬j = i := by rw [h]; clear * -; revert j; decide
    have k1 : ¬j = i + 1 := by rw [h]; clear * -; revert j; decide
    have k2 : ¬j = i + 2 := by rw [h]; clear * -; revert j; decide
    simp only [ite_eq_right k0, ite_eq_right k1, ite_eq_right k2]
    constructor
    · rw [sign_neg (by linarith)]
    · rw [← e2]; congr 1; ring

omit [Fintype V] in
theorem unit_axes {p a b : E} (p1 : ‖p‖ = 1) (a1 : ‖a‖ = 1) (b1 : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) (ap : ⟪a, p⟫_ℝ = 0) (bp : ⟪b, p⟫_ℝ = 0) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, a⟫_ℝ * ⟪w, a⟫_ℝ + ⟪u, b⟫_ℝ * ⟪w, b⟫_ℝ + ⟪u, p⟫_ℝ * ⟪w, p⟫_ℝ := by
  have h0 : p ≠ 0 := by rintro rfl; rw [norm_zero] at p1; exact zero_ne_one p1
  have := Axes.inner h0 (⟨a1, b1, ab, by rwa [real_inner_comm], by rwa [real_inner_comm]⟩ : Axes p a b) u w
  rw [this, p1, inv_one, one_pow, one_mul, real_inner_comm p u, real_inner_comm p w]

omit [Fintype V] in
/-- A third unit vector. -/
theorem third_unit {a b : E} (a1 : ‖a‖ = 1) (b1 : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) : ∃ p : E, ‖p‖ = 1 ∧ ⟪a, p⟫_ℝ = 0 ∧ ⟪b, p⟫_ℝ = 0 := by
  have a0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at a1; exact zero_ne_one a1
  have b0 : b ≠ 0 := by rintro rfl; rw [norm_zero] at b1; exact zero_ne_one b1
  have n : BowTies.cross a b ≠ 0 := ProjectedSigns.cross_ne a0 fun r e => b0 (by
    rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, a1] at ab
    have : r = 0 := by linarith
    rw [e, this, zero_smul])
  have o1 : ⟪a, BowTies.cross a b⟫_ℝ = 0 := by
    have := ProjectedSigns.br_self (p := a) (a := a)
    rw [real_inner_comm]
    simp [BowTies.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have o2 : ⟪b, BowTies.cross a b⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simp [BowTies.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  refine ⟨‖BowTies.cross a b‖⁻¹ • BowTies.cross a b, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 n)]
  · rw [real_inner_smul_right, o1, mul_zero]
  · rw [real_inner_smul_right, o2, mul_zero]

theorem dots (H : Good z X a b) : Dots (orthGraph z) X (fun u => quadrant (z X) a b (z u)) (fun u => angle (z X) a b (z u)) (fun u w => ⟪z u, z w⟫_ℝ) := by
  have C := H.ctx
  have hx := C.rays
  have sq : ∀ u, ⟪z u, z u⟫_ℝ = 1 := fun u => by rw [real_inner_self_eq_norm_sq, H.unit, one_pow]
  have s1 : ∀ u, side (z X) (z u) = 1 := fun u => ite_eq_right (not_lt.2 (H.up u))
  have pos : ∀ {u}, Act (orthGraph z) X u → 0 < ⟪z X, z u⟫_ℝ := fun h => lt_of_le_of_ne (H.up _) (Ne.symm ((act_iff hx).1 h).1)
  have sg : ∀ {u w}, u ≠ X → w ≠ X → _ := fun {u w} hu hw => sign_order C.pole C.axes H.right (s1 u) (s1 w) (off_pole hx hu) (off_pole hx hw)
  have nX : ∀ {i a}, Act (orthGraph z) X i → (orthGraph z).Adj i a → a ≠ X := fun hi h e => hi.2 (e ▸ h.symm)
  have off : ∀ {u w}, u ≠ w → Off (z u) (z w) := fun h r => hx.not_parallel _ _ h r
  refine ⟨fun u w => real_inner_comm _ _, sq, fun u w n => ⟨fun h => ⟨n, h⟩, fun h => h.2⟩, fun u v w h1 h2 h3 y => ?_, fun u v h y => ?_, fun u i j v h1 h2 h3 => ?_,
    fun u w hu hw h => ?_, fun h u hh hu => ?_, fun u i j v hi hj h1 h2 h3 => ?_, fun i u v w hi h1 h2 h3 n => ?_⟩
  · have := unit_axes (H.unit w) (H.unit u) (H.unit v) h1.2 h2.2 h3.2 (z y) (z y)
    rw [sq] at this; linarith
  · obtain ⟨p, p1, p2, p3⟩ := third_unit (H.unit u) (H.unit v) h.2
    have := unit_axes p1 (H.unit u) (H.unit v) h.2 p2 p3 (z y) (z y)
    rw [sq] at this; nlinarith [mul_self_nonneg ⟪z y, p⟫_ℝ]
  · obtain ⟨p, p1, p2, p3⟩ := third_unit (H.unit i) (H.unit j) h2.2
    have e := unit_axes p1 (H.unit i) (H.unit j) h2.2 p2 p3
    have e1 := e (z u) (z v)
    have e2 := e (z u) (z u)
    have e3 := e (z v) (z v)
    have o1 : ⟪z u, z i⟫_ℝ = 0 := h1.2
    have o2 : ⟪z v, z j⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3.2
    rw [o1, o2] at e1
    rw [sq, o1] at e2
    rw [sq, o2] at e3
    rw [e1, real_inner_comm (z v) (z i), show 1 - ⟪z u, z j⟫_ℝ ^ 2 = ⟪z u, p⟫_ℝ ^ 2 by linarith, show 1 - ⟪z v, z i⟫_ℝ ^ 2 = ⟪z v, p⟫_ℝ ^ 2 by linarith]
    ring
  · rw [(sg hu.1 hw.1).2] at h
    refine ProjectedSigns.initial_active (pos hu) (pos hw) ?_
    by_contra n; exact h (sign_neg (not_le.1 n))
  · rw [(sg (fun e => hh.ne e.symm) hu).2]
    exact ProjectedSigns.initial_horizontal C.pole ((hor_iff hx).1 hh) _
  · rw [(sg (nX hi h1.symm) hj.1).1, (sg hi.1 (nX hj h3)).1]
    exact ProjectedSigns.walk_sign (pos hi) (pos hj) h1.2 h2.2 h3.2
  · have k := ProjectedSigns.neighbours_ne (pos hi).ne' (hx.ne_zero u) (off n) h1.2 h2.2
    refine ⟨_, _, ?_, ?_, fun y => ProjectedSigns.three_coefficients (hx.ne_zero i) h1.2 h2.2 h3.2 k (z y)⟩
    · rw [(sg (nX hi h3) (nX hi h2)).1, (sg (nX hi h1) (nX hi h2)).1, div_eq_mul_inv, mul_sign (by positivity), sign_mul]
    · rw [(sg (nX hi h1) (nX hi h3)).1, (sg (nX hi h1) (nX hi h2)).1, div_eq_mul_inv, mul_sign (by positivity), sign_mul]

theorem chain (H : Good z X a b) : Chain (orthGraph z) X (fun u => quadrant (z X) a b (z u)) (fun u => angle (z X) a b (z u)) := by
  have C := H.ctx
  have hx := C.rays
  intro u v _ _ ne mu mv nx S hS uS vS
  -- active rays in the two groups
  have rep : ∀ u, Moves (orthGraph z) X (fun u => angle (z X) a b (z u)) u → ∃ u', QuadrantSwitches.Active z (z X) u' ∧ angle (z X) a b (z u') = angle (z X) a b (z u) := by
    intro u m
    by_contra n
    push Not at n
    refine m ?_
    rw [size_eq hx]
    unfold sz
    rw [Finset.sum_eq_zero fun w hw => mult_active' hx C.bases fun h => n w h (Finset.mem_filter.1 hw).2]; rfl
  have mm : ∀ u, Moves (orthGraph z) X (fun u => angle (z X) a b (z u)) u ↔ sz z (allBases z) (z X) a b (angle (z X) a b (z u)) % 4 ≠ 0 := fun u => by
    unfold Moves; rw [size_eq hx]
  obtain ⟨u', hu, eu⟩ := rep u mu
  obtain ⟨v', hv, ev⟩ := rep v mv
  rw [mm] at mu mv
  obtain ⟨y, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := chain_rays C H.normal hu hv (by rwa [eu, ev]) (by rwa [eu]) (by rwa [ev]) (fun w hw m => by
    rw [eu, ev]; exact nx w ((act_iff hx).2 hw).1 ((mm w).2 m)) S hS (hS _ _ eu.symm uS) fun h => vS (hS _ _ ev h)
  rw [eu, ev] at h7
  rw [eu] at h6
  rw [eu, ev] at h8
  refine ⟨y, w, (act_iff hx).2 h1, (act_iff hx).2 h2, (adj_iff hx).2 h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · rw [start_eq hx, size_eq hx]; exact h9
  · rw [start_eq hx]; exact h10

end SixUntouched
