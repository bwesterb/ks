import Widening.Plane

/-! # Widening all the sectors at once (064s, sections 1, 2 and the test of section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases

namespace Widening

/-- **The closed arc of rays from `P` to `Q`**: the multiples of the combinations `s P + t Q` with `s, t ≥ 0`.  For `⟪P, Q⟫ > 0` its width is below a right angle. -/
def Arc (P Q x : E) : Prop := ∃ c s t : ℝ, c ≠ 0 ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 < s + t ∧ x = c • (s • P + t • Q)

/-- **The arc widened to a right angle about its midpoint** (see `wide_iff`), as a condition on the vectors of the plane. -/
def Wide (P Q x : E) : Prop := ⟪P, Q⟫_ℝ * ⟪x, x⟫_ℝ ≤ 2 * (⟪x, P⟫_ℝ * ⟪x, Q⟫_ℝ)

/-- The projection onto the plane `A⊥`. -/
noncomputable def proj (A x : E) : E := x - ⟪A, x⟫_ℝ • A

/-- The inner product of two vectors of a plane with orthonormal basis `h, w`. -/
theorem plane_eq {A h w : E} (F : IsFrame A h w) {x : E} (hx : ⟪A, x⟫_ℝ = 0) : x = ⟪x, h⟫_ℝ • h + ⟪x, w⟫_ℝ • w := by
  have := F.repr x
  rw [sy hx, zero_smul, zero_add] at this; exact this

theorem plane_ip {A h w : E} (F : IsFrame A h w) {x y : E} (hx : ⟪A, x⟫_ℝ = 0) : ⟪x, y⟫_ℝ = ⟪x, h⟫_ℝ * ⟪y, h⟫_ℝ + ⟪x, w⟫_ℝ * ⟪y, w⟫_ℝ := by
  nth_rw 1 [plane_eq F hx]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm y h, real_inner_comm y w]

/-- **What `Wide` means**: for unit vectors `P, Q` with `⟪P, Q⟫ > 0`, the angle between the ray of `x` and the bisector `P + Q` is at most 45 degrees. -/
theorem wide_iff {A P Q x : E} (nA : ‖A‖ = 1) (nP : ‖P‖ = 1) (nQ : ‖Q‖ = 1) (AP : ⟪A, P⟫_ℝ = 0) (AQ : ⟪A, Q⟫_ℝ = 0) (Ax : ⟪A, x⟫_ℝ = 0) (pos : 0 < ⟪P, Q⟫_ℝ) :
    Wide P Q x ↔ ⟪x, x⟫_ℝ * ⟪P + Q, P + Q⟫_ℝ ≤ 2 * ⟪x, P + Q⟫_ℝ ^ 2 := by
  have F := frame_cr nA nP AP
  generalize cr A P = w at F
  have PP := inner_self_one nP; have QQ := inner_self_one nQ
  have e1 := plane_ip F (y := x) Ax
  have e2 := plane_ip F (y := Q) Ax
  have e3 := plane_ip F (y := Q) AQ
  have e4 := plane_ip F (y := Q) AP
  rw [PP, one_mul, F.2.2.2.2.2, zero_mul, add_zero] at e4
  unfold Wide
  simp only [inner_add_left, inner_add_right, real_inner_comm P Q, PP, QQ]
  rw [QQ] at e3
  rw [← real_inner_comm Q P] at *
  generalize ⟪x, x⟫_ℝ = X at *
  generalize ⟪x, Q⟫_ℝ = b at *
  generalize ⟪x, P⟫_ℝ = a at *
  generalize ⟪x, w⟫_ℝ = a' at *
  generalize ⟪Q, w⟫_ℝ = q at *
  have key : a ^ 2 + b ^ 2 = X * (1 - ⟪P, Q⟫_ℝ ^ 2) + 2 * a * b * ⟪P, Q⟫_ℝ := by
    rw [e1, e2, e4]; linear_combination (-(a' * a')) * e3
  generalize ⟪P, Q⟫_ℝ = c at *
  constructor
  · intro h; nlinarith
  · intro h
    have : 0 ≤ (1 + c) * (2 * (a * b) - c * X) := by nlinarith
    linarith [(mul_nonneg_iff_of_pos_left (by linarith : 0 < 1 + c)).1 this]

theorem Arc.comm {P Q x : E} (h : Arc P Q x) : Arc Q P x := by
  obtain ⟨c, s, t, c0, s0, t0, st, e⟩ := h
  exact ⟨c, t, s, c0, t0, s0, by linarith, by rw [e, add_comm]⟩

theorem Wide.comm {P Q x : E} (h : Wide P Q x) : Wide Q P x := by
  unfold Wide at *; rw [real_inner_comm P Q, mul_comm ⟪x, Q⟫_ℝ]; exact h

/-- The ends of an arc around `h` are on the same side of the plane `h⊥`, and so are all its vectors. -/
theorem same_side {P Q h : E} (P0 : P ≠ 0) (Q0 : Q ≠ 0) (pos : 0 < ⟪P, Q⟫_ℝ) (H : Arc P Q h) : 0 < ⟪P, h⟫_ℝ * ⟪Q, h⟫_ℝ := by
  obtain ⟨c, s, t, c0, s0, t0, st, e⟩ := H
  have PP : 0 < ⟪P, P⟫_ℝ := real_inner_self_pos.2 P0
  have QQ : 0 < ⟪Q, Q⟫_ℝ := real_inner_self_pos.2 Q0
  have sum : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < s * x + t * y := fun {x y} hx hy => by
    rcases s0.eq_or_lt with r | r
    · rw [← r] at st ⊢; have := mul_pos (by linarith : 0 < t) hy; linarith
    · have := mul_pos r hx; have := mul_nonneg t0 hy.le; linarith
  have a : ⟪P, h⟫_ℝ = c * (s * ⟪P, P⟫_ℝ + t * ⟪P, Q⟫_ℝ) := by rw [e]; simp only [real_inner_smul_right, inner_add_right]
  have b : ⟪Q, h⟫_ℝ = c * (s * ⟪P, Q⟫_ℝ + t * ⟪Q, Q⟫_ℝ) := by rw [e]; simp only [real_inner_smul_right, inner_add_right]; rw [real_inner_comm P Q]
  rw [a, b]
  have := mul_pos (sum PP pos) (sum pos QQ)
  have c2 : 0 < c * c := mul_self_pos.2 c0
  nlinarith [mul_pos c2 this]

/-- **An arc around `h` in slopes**: the slopes `-u ≤ 0 ≤ v` of its ends, `u v < 1`. -/
theorem in_slopes {A h w P Q : E} (F : IsFrame A h w) (P0 : P ≠ 0) (Q0 : Q ≠ 0) (AP : ⟪A, P⟫_ℝ = 0) (AQ : ⟪A, Q⟫_ℝ = 0) (pos : 0 < ⟪P, Q⟫_ℝ) (H : Arc P Q h) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u * v < 1 ∧ (∀ x, ⟪A, x⟫_ℝ = 0 → Wide P Q x → 0 ≤ (1 + u * v) * (⟪x, h⟫_ℝ ^ 2 - ⟪x, w⟫_ℝ ^ 2) + 2 * (v - u) * (⟪x, h⟫_ℝ * ⟪x, w⟫_ℝ)) ∧
      (∀ x, Arc P Q x → -u * ⟪x, h⟫_ℝ ^ 2 ≤ ⟪x, h⟫_ℝ * ⟪x, w⟫_ℝ ∧ ⟪x, h⟫_ℝ * ⟪x, w⟫_ℝ ≤ v * ⟪x, h⟫_ℝ ^ 2) ∧ Arc P Q (h + v • w) ∧ Arc P Q (h + (-u) • w) := by
  -- it is enough to treat one order of the ends
  have main : ∀ {P Q : E}, P ≠ 0 → Q ≠ 0 → ⟪A, P⟫_ℝ = 0 → ⟪A, Q⟫_ℝ = 0 → 0 < ⟪P, Q⟫_ℝ → Arc P Q h → ⟪Q, w⟫_ℝ / ⟪Q, h⟫_ℝ ≤ ⟪P, w⟫_ℝ / ⟪P, h⟫_ℝ →
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u * v < 1 ∧ (∀ x, ⟪A, x⟫_ℝ = 0 → Wide P Q x → 0 ≤ (1 + u * v) * (⟪x, h⟫_ℝ ^ 2 - ⟪x, w⟫_ℝ ^ 2) + 2 * (v - u) * (⟪x, h⟫_ℝ * ⟪x, w⟫_ℝ)) ∧
      (∀ x, Arc P Q x → -u * ⟪x, h⟫_ℝ ^ 2 ≤ ⟪x, h⟫_ℝ * ⟪x, w⟫_ℝ ∧ ⟪x, h⟫_ℝ * ⟪x, w⟫_ℝ ≤ v * ⟪x, h⟫_ℝ ^ 2) ∧ Arc P Q (h + v • w) ∧ Arc P Q (h + (-u) • w) := by
    intro P Q P0 Q0 AP AQ pos H le
    have sd := same_side P0 Q0 pos H
    have p0 : ⟪P, h⟫_ℝ ≠ 0 := left_ne_zero_of_mul sd.ne'
    have q0 : ⟪Q, h⟫_ℝ ≠ 0 := right_ne_zero_of_mul sd.ne'
    obtain ⟨α, hα⟩ : ∃ α, α = ⟪P, w⟫_ℝ / ⟪P, h⟫_ℝ := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = ⟪Q, w⟫_ℝ / ⟪Q, h⟫_ℝ := ⟨_, rfl⟩
    rw [← hα, ← hβ] at le
    have pw : ⟪P, w⟫_ℝ = ⟪P, h⟫_ℝ * α := by rw [hα, mul_div_cancel₀ _ p0]
    have qw : ⟪Q, w⟫_ℝ = ⟪Q, h⟫_ℝ * β := by rw [hβ, mul_div_cancel₀ _ q0]
    have eP := plane_eq F AP; have eQ := plane_eq F AQ
    have PQ := plane_ip F (y := Q) AP
    have hh := inner_self_one F.2.1
    have hw := F.2.2.2.2.2
    have wip : ∀ x, ⟪A, x⟫_ℝ = 0 → ⟪x, P⟫_ℝ = ⟪P, h⟫_ℝ * (⟪x, h⟫_ℝ + α * ⟪x, w⟫_ℝ) ∧ ⟪x, Q⟫_ℝ = ⟪Q, h⟫_ℝ * (⟪x, h⟫_ℝ + β * ⟪x, w⟫_ℝ) := fun x hx =>
      ⟨by rw [plane_ip F hx, pw]; ring, by rw [plane_ip F hx, qw]; ring⟩
    rw [pw, qw] at PQ
    generalize ⟪P, h⟫_ℝ = a at *; generalize ⟪Q, h⟫_ℝ = b at *
    rw [pw] at eP; rw [qw] at eQ
    have one : 0 < 1 + α * β := by
      rw [PQ] at pos
      have : 0 < a * b * (1 + α * β) := by linarith
      exact (pos_iff_pos_of_mul_pos this).1 sd
    -- `h` lies between the ends
    obtain ⟨c, s, t, c0, s0, t0, st, e⟩ := H
    have e1 := congrArg (fun z => ⟪z, h⟫_ℝ) e
    have e2 := congrArg (fun z => ⟪z, w⟫_ℝ) e
    rw [eP, eQ] at e1 e2
    simp only [real_inner_smul_left, inner_add_left, hh, hw, sy hw, inner_self_one F.2.2.1] at e1 e2
    have ma : 0 ≤ c * s * a ∨ 0 ≤ c * t * b := by
      by_contra k; push Not at k; linarith
    have m2 : 0 ≤ (c * s * a) * (c * t * b) := by
      have : (c * s * a) * (c * t * b) = (c * c) * (s * t) * (a * b) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (mul_self_nonneg c) (mul_nonneg s0 t0)) sd.le
    have mm : (c * s * a) + (c * t * b) = 1 := by linarith
    have m0 : (c * s * a) * α + (c * t * b) * β = 0 := by linarith
    generalize c * s * a = m at *; generalize c * t * b = n at *
    have mn : 0 ≤ m ∧ 0 ≤ n := by constructor <;> by_contra k <;> push Not at k <;> nlinarith
    have α0 : 0 ≤ α := by by_contra k; push Not at k; nlinarith [mn.1, mn.2]
    have β0 : β ≤ 0 := by by_contra k; push Not at k; nlinarith [mn.1, mn.2]
    refine ⟨-β, α, by linarith, α0, by linarith, fun x hx hW => ?_, fun x hx => ?_, ⟨a⁻¹, 1, 0, inv_ne_zero p0, zero_le_one, le_rfl, by norm_num, ?_⟩, ⟨b⁻¹, 0, 1, inv_ne_zero q0, le_rfl, zero_le_one, by norm_num, ?_⟩⟩
    · unfold Wide at hW
      rw [(wip x hx).1, (wip x hx).2, PQ, plane_ip F hx] at hW
      have : 0 ≤ a * b * ((1 + -β * α) * (⟪x, h⟫_ℝ ^ 2 - ⟪x, w⟫_ℝ ^ 2) + 2 * (α - -β) * (⟪x, h⟫_ℝ * ⟪x, w⟫_ℝ)) := by linarith
      exact (mul_nonneg_iff_of_pos_left sd).1 this
    · obtain ⟨c', s', t', c0', s0', t0', st', e'⟩ := hx
      have f1 := congrArg (fun z => ⟪z, h⟫_ℝ) e'
      have f2 := congrArg (fun z => ⟪z, w⟫_ℝ) e'
      rw [eP, eQ] at f1 f2
      simp only [real_inner_smul_left, inner_add_left, hh, hw, sy hw, inner_self_one F.2.2.1] at f1 f2
      have k1 : 0 ≤ (c' * c') * ((s' * t') * (a * b) + (t' * b) * (t' * b)) * (α - β) := mul_nonneg (mul_nonneg (mul_self_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg s0' t0') sd.le) (mul_self_nonneg _))) (by linarith)
      have k2 : 0 ≤ (c' * c') * ((s' * t') * (a * b) + (s' * a) * (s' * a)) * (α - β) := mul_nonneg (mul_nonneg (mul_self_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg s0' t0') sd.le) (mul_self_nonneg _))) (by linarith)
      rw [f1, f2]
      constructor
      · linarith
      · linarith
    · rw [one_smul, zero_smul, add_zero]
      nth_rw 1 [eP]
      rw [smul_add, smul_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ p0, one_smul, one_mul]
    · rw [one_smul, zero_smul, zero_add]
      nth_rw 1 [eQ]
      rw [smul_add, smul_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ q0, one_smul, one_mul, neg_neg]
  rcases le_total (⟪Q, w⟫_ℝ / ⟪Q, h⟫_ℝ) (⟪P, w⟫_ℝ / ⟪P, h⟫_ℝ) with l | l
  · exact main P0 Q0 AP AQ pos H l
  · obtain ⟨u, v, a1, a2, a3, a4, a5, a6, a7⟩ := main Q0 P0 AQ AP (by rw [real_inner_comm]; exact pos) H.comm l
    exact ⟨u, v, a1, a2, a3, fun x hx hW => a4 x hx hW.comm, fun x hx => a5 x hx.comm, a6.comm, a7.comm⟩

/-- **The widened arcs of two planes contain no right angle.** -/
theorem two_planes {A B P Q P' Q' x y : E} (nA : ‖A‖ = 1) (nB : ‖B‖ = 1) (AB : ⟪A, B⟫_ℝ ≠ 0) (ne : A ≠ B ∧ A ≠ -B)
    (P0 : P ≠ 0) (Q0 : Q ≠ 0) (AP : ⟪A, P⟫_ℝ = 0) (AQ : ⟪A, Q⟫_ℝ = 0) (pos : 0 < ⟪P, Q⟫_ℝ)
    (P0' : P' ≠ 0) (Q0' : Q' ≠ 0) (BP : ⟪B, P'⟫_ℝ = 0) (BQ : ⟪B, Q'⟫_ℝ = 0) (pos' : 0 < ⟪P', Q'⟫_ℝ)
    (h1 : ∀ h, h ≠ 0 → ⟪A, h⟫_ℝ = 0 → ⟪B, h⟫_ℝ = 0 → Arc P Q h ∧ Arc P' Q' h)
    (h2 : ∀ z, Arc P Q z → Arc P' Q' (proj B z)) (h3 : ∀ z, Arc P' Q' z → Arc P Q (proj A z))
    (Ax : ⟪A, x⟫_ℝ = 0) (By : ⟪B, y⟫_ℝ = 0) (x0 : x ≠ 0) (y0 : y ≠ 0) (hx : Wide P Q x) (hy : Wide P' Q' y) : ⟪x, y⟫_ℝ ≠ 0 := by
  have AA := inner_self_one nA; have BB := inner_self_one nB
  -- the common perpendicular and a frame for each plane
  obtain ⟨g, hg⟩ : ∃ g, g = B - ⟪A, B⟫_ℝ • A := ⟨_, rfl⟩
  have Ag : ⟪A, g⟫_ℝ = 0 := by rw [hg, inner_sub_right, real_inner_smul_right, AA]; ring
  have gg : ⟪g, g⟫_ℝ = 1 - ⟪A, B⟫_ℝ ^ 2 := by
    rw [hg]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, AA, BB, real_inner_comm A B]; ring
  have g0 : g ≠ 0 := fun h => by
    rw [h, inner_zero_left] at gg
    have e : B = ⟪A, B⟫_ℝ • A := by rw [h] at hg; exact (sub_eq_zero.1 hg.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : ⟪A, B⟫_ℝ ^ 2 = 1 ^ 2) with k | k
    · rw [k, one_smul] at e; exact ne.1 e.symm
    · rw [k, neg_one_smul] at e; exact ne.2 (by rw [e, neg_neg])
  have F0 := frame_cr nA (norm_nz g0) (perp_nz Ag)
  have Bh : ⟪B, cr A (nz g)⟫_ℝ = 0 := by
    have e : B = g + ⟪A, B⟫_ℝ • A := by rw [hg]; abel
    have e2 : ⟪g, cr A (nz g)⟫_ℝ = 0 := by
      have := F0.2.2.2.2.2; unfold nz at this ⊢; rw [real_inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 g0))
    rw [e, inner_add_left, real_inner_smul_left, e2, F0.2.2.2.2.1]; ring
  generalize cr A (nz g) = h at *
  obtain ⟨-, ng, nh, -, Ah, gh⟩ := F0
  have hh := inner_self_one nh
  have FA := frame_cr nA nh Ah
  have FB := frame_cr nB nh Bh
  have ww : ⟪cr A h, cr B h⟫_ℝ = ⟪A, B⟫_ℝ := by
    have l : ∀ a b k : E, ⟪cr a k, cr b k⟫_ℝ = ⟪a, b⟫_ℝ * ⟪k, k⟫_ℝ - ⟪a, k⟫_ℝ * ⟪b, k⟫_ℝ := fun a b k => by
      simp only [inner_eq]; simp [cr]; ring
    rw [l, hh, Ah]; ring
  generalize cr A h = w at *
  generalize cr B h = w₀ at *
  -- choose the sign of the second direction
  obtain ⟨w', FB, p0⟩ : ∃ w', IsFrame B h w' ∧ 0 < ⟪w, w'⟫_ℝ := by
    rcases lt_or_gt_of_ne AB with k | k
    · obtain ⟨n1, n2, n3, o1, o2, o3⟩ := FB
      exact ⟨-w₀, ⟨n1, n2, by rw [norm_neg]; exact n3, o1, by rw [inner_neg_right, o2, neg_zero], by rw [inner_neg_right, o3, neg_zero]⟩, by rw [inner_neg_right, ww]; linarith⟩
    · exact ⟨w₀, FB, by rw [ww]; exact k⟩
  have hw := FA.2.2.2.2.2; have hw' := FB.2.2.2.2.2
  have p1 : ⟪w, w'⟫_ℝ < 1 := by
    have le : ⟪w, w'⟫_ℝ ≤ 1 := by have := real_inner_le_norm w w'; rwa [FA.2.2.1, FB.2.2.1, mul_one] at this
    refine lt_of_le_of_ne le fun e => ?_
    have e := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) FA.2.2.1 FB.2.2.1).1 e
    -- then the planes are equal
    have r := FA.repr B
    rw [Bh, zero_smul, add_zero, e, FB.2.2.2.2.1, zero_smul, add_zero] at r
    have n := congrArg norm r
    rw [norm_smul, nA, nB, mul_one, Real.norm_eq_abs] at n
    rcases (abs_eq zero_le_one).1 n.symm with k | k
    · rw [k, one_smul] at r; exact ne.1 r.symm
    · rw [k, neg_one_smul] at r; exact ne.2 (by rw [r, neg_neg])
  have h0 : h ≠ 0 := fun k => by rw [k, norm_zero] at nh; exact zero_ne_one nh
  obtain ⟨H1, H2⟩ := h1 h h0 Ah Bh
  obtain ⟨u, v, u0, v0, uv, W1, S1, E1, E2⟩ := in_slopes FA P0 Q0 AP AQ pos H1
  obtain ⟨U, V, U0, V0, UV, W2, S2, E3, E4⟩ := in_slopes FB P0' Q0' BP BQ pos' H2
  have hx := W1 x Ax hx; have hy := W2 y By hy
  have xy := plane_ip FA (y := y) Ax
  have yw : ⟪y, w⟫_ℝ = ⟪w, w'⟫_ℝ * ⟪y, w'⟫_ℝ := by rw [plane_ip FB (y := w) By, sy hw]; ring
  rw [yw] at xy
  -- the inclusions in slopes
  have pr1 : ∀ k : ℝ, ⟪proj B (h + k • w), h⟫_ℝ = 1 ∧ ⟪proj B (h + k • w), w'⟫_ℝ = ⟪w, w'⟫_ℝ * k := fun k => by
    unfold proj
    constructor
    · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hh, sy hw, Bh]; ring
    · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hw', FB.2.2.2.2.1]; ring
  have pr2 : ∀ k : ℝ, ⟪proj A (h + k • w'), h⟫_ℝ = 1 ∧ ⟪proj A (h + k • w'), w⟫_ℝ = ⟪w, w'⟫_ℝ * k := fun k => by
    unfold proj
    constructor
    · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hh, sy hw', Ah]; ring
    · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hw, FA.2.2.2.2.1, real_inner_comm w w']; ring
  have i1 := (S2 _ (h2 _ E1)).2; have i2 := (S2 _ (h2 _ E2)).1; have i3 := (S1 _ (h3 _ E3)).2; have i4 := (S1 _ (h3 _ E4)).1
  rw [(pr1 _).1, (pr1 _).2] at i1 i2; rw [(pr2 _).1, (pr2 _).2] at i3 i4
  generalize ⟪w, w'⟫_ℝ = p at *
  have x1 : ⟪x, h⟫_ℝ ≠ 0 := fun k => by
    rw [k] at hx
    have : ⟪x, w⟫_ℝ = 0 := by
      by_contra z; have := mul_pos (by positivity : 0 < 1 + u * v) (by positivity : 0 < ⟪x, w⟫_ℝ ^ 2); linarith
    exact x0 (by rw [plane_eq FA Ax, k, this]; simp)
  have y1 : ⟪y, h⟫_ℝ ≠ 0 := fun k => by
    rw [k] at hy
    have : ⟪y, w'⟫_ℝ = 0 := by
      by_contra z; have := mul_pos (by positivity : 0 < 1 + U * V) (by positivity : 0 < ⟪y, w'⟫_ℝ ^ 2); linarith
    exact y0 (by rw [plane_eq FB By, k, this]; simp)
  rw [xy]
  generalize ⟪x, h⟫_ℝ = a at *; generalize ⟪x, w⟫_ℝ = b at *; generalize ⟪y, h⟫_ℝ = a' at *; generalize ⟪y, w'⟫_ℝ = b' at *
  obtain ⟨t, rfl⟩ : ∃ t, b = a * t := ⟨b / a, by field_simp⟩
  obtain ⟨r, rfl⟩ : ∃ r, b' = a' * r := ⟨b' / a', by field_simp⟩
  have ht : 0 ≤ (1 + u * v) * (1 - t ^ 2) + 2 * (v - u) * t := by
    refine (mul_nonneg_iff_of_pos_left (by positivity : 0 < a ^ 2)).1 ?_; linarith
  have hr : 0 ≤ (1 + U * V) * (1 - r ^ 2) + 2 * (V - U) * r := by
    refine (mul_nonneg_iff_of_pos_left (by positivity : 0 < a' ^ 2)).1 ?_; linarith
  rw [show a * a' + a * t * (p * (a' * r)) = a * a' * (1 + p * (t * r)) by ring]
  refine mul_ne_zero (mul_ne_zero x1 y1) ?_
  rcases lt_trichotomy t 0 with k | k | k
  · have := slopes_pos (u := v) (v := u) (U := V) (V := U) (t := -t) (r := -r) p0 p1 v0 u0 (by linarith) V0 U0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rwa [neg_mul_neg] at this
  · rw [k]; norm_num
  · exact slopes_pos p0 p1 u0 v0 uv U0 V0 (by linarith) (by linarith) k ht hr

/-- The half-open right-angle interval in coordinates along the bisector. -/
def Half (a b : ℝ) : Prop := |b| < |a| ∨ (b = a ∧ a ≠ 0)

theorem half_ne {a b a' b' : ℝ} (h : Half a b) (h' : Half a' b') : a * a' + b * b' ≠ 0 := by
  intro e
  have e : |a| * |a'| = |b| * |b'| := by rw [← abs_mul, ← abs_mul, show a * a' = -(b * b') by linarith, abs_neg]
  rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
  · have := mul_lt_mul'' h h' (abs_nonneg _) (abs_nonneg _); linarith
  · have := mul_lt_mul_of_pos_right h (abs_pos.2 h'); linarith
  · have := mul_lt_mul_of_pos_left h' (abs_pos.2 h); linarith
  · rename_i e'; exact mul_ne_zero h h' (by linarith)

/-- It meets every perpendicular pair of the plane. -/
theorem half_meets {a b a' b' : ℝ} (n : a ^ 2 + b ^ 2 = 1) (n' : a' ^ 2 + b' ^ 2 = 1) (o : a * a' + b * b' = 0) : Half a b ∨ Half a' b' := by
  have e1 : a' ^ 2 = b ^ 2 := by linear_combination (a * a' - b * b') * o + b ^ 2 * n' - a' ^ 2 * n
  have e2 : b' ^ 2 = a ^ 2 := by linarith
  rcases lt_trichotomy |b| |a| with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases abs_eq_abs.1 h with h | h
    · refine Or.inl (Or.inr ⟨h, fun z => ?_⟩); rw [h, z] at n; norm_num at n
    · have a0 : a ≠ 0 := fun z => by rw [h, z] at n; norm_num at n
      have : a' = b' := by
        refine mul_left_cancel₀ a0 ?_; rw [h] at o; linarith
      refine Or.inr (Or.inr ⟨this.symm, fun z => ?_⟩)
      rw [← this, z] at n'; norm_num at n'
  · refine Or.inr (Or.inl ?_)
    rw [← sq_lt_sq] at h ⊢; linarith

/-- **The widening theorem of 064s.**  Centres `A i`, pairwise neither perpendicular nor equal; `S` prescribed rays.  In each plane `A i ⊥` an arc with unit end vectors `P i`, `Q i`, of width below a right angle,
that contains the common perpendiculars with the other centres and the projections of `S`, and every arc is projected into every other one.  Then from any number of bases at the centres (`k` the centre,
`a x false`, `a x true` the two other slots) one can select a slot each, in the arc widened to a right angle, so that no two selected rays are perpendicular and none is perpendicular to a ray of `S`. -/
theorem widening {ι : Type} {A P Q : ι → E} {S : Set E} (nA : ∀ i, ‖A i‖ = 1) (AA : ∀ i j, i ≠ j → ⟪A i, A j⟫_ℝ ≠ 0 ∧ A i ≠ A j ∧ A i ≠ -A j)
    (nP : ∀ i, ‖P i‖ = 1) (nQ : ∀ i, ‖Q i‖ = 1) (AP : ∀ i, ⟪A i, P i⟫_ℝ = 0) (AQ : ∀ i, ⟪A i, Q i⟫_ℝ = 0) (narrow : ∀ i, 0 < ⟪P i, Q i⟫_ℝ)
    (common : ∀ i j, i ≠ j → ∀ h, h ≠ 0 → ⟪A i, h⟫_ℝ = 0 → ⟪A j, h⟫_ℝ = 0 → Arc (P i) (Q i) h) (pre : ∀ i, ∀ X ∈ S, Arc (P i) (Q i) (proj (A i) X))
    (into : ∀ i j, i ≠ j → ∀ x, Arc (P i) (Q i) x → Arc (P j) (Q j) (proj (A j) x))
    {K : Type} (k : K → ι) {a : K → Bool → E} (na : ∀ x b, ‖a x b‖ = 1) (Aa : ∀ x b, ⟪A (k x), a x b⟫_ℝ = 0) (aa : ∀ x, ⟪a x false, a x true⟫_ℝ = 0) :
    ∃ s : K → Bool, (∀ x, Wide (P (k x)) (Q (k x)) (a x (s x))) ∧ (∀ x y, ⟪a x (s x), a y (s y)⟫_ℝ ≠ 0) ∧ ∀ X ∈ S, ∀ x, ⟪X, a x (s x)⟫_ℝ ≠ 0 := by
  have unit0 : ∀ {v : E}, ‖v‖ = 1 → v ≠ 0 := fun h e => by rw [e, norm_zero] at h; exact zero_ne_one h
  -- the bisectors
  have bis : ∀ i, ∃ m n : E, IsFrame (A i) m n ∧ ∀ x, ⟪A i, x⟫_ℝ = 0 → (Wide (P i) (Q i) x ↔ |⟪x, n⟫_ℝ| ≤ |⟪x, m⟫_ℝ|) := by
    intro i
    have M0 : P i + Q i ≠ 0 := fun h => by
      have := narrow i; rw [eq_neg_of_add_eq_zero_right h, inner_neg_right, inner_self_one (nP i)] at this; norm_num at this
    have AM : ⟪A i, P i + Q i⟫_ℝ = 0 := by rw [inner_add_right, AP, AQ, add_zero]
    have F := frame_cr (nA i) (norm_nz M0) (perp_nz AM)
    refine ⟨_, _, F, fun x hx => ?_⟩
    rw [wide_iff (nA i) (nP i) (nQ i) (AP i) (AQ i) hx (narrow i), ← sq_le_sq, plane_ip F hx]
    have l0 := norm_ne_zero_iff.2 M0
    have e : ⟪x, P i + Q i⟫_ℝ = ‖P i + Q i‖ * ⟪x, nz (P i + Q i)⟫_ℝ := by unfold nz; rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ l0, one_mul]
    rw [e, real_inner_self_eq_norm_sq]
    have l2 : 0 < ‖P i + Q i‖ ^ 2 := by positivity
    generalize ‖P i + Q i‖ = l at *
    constructor
    · intro h
      refine le_of_mul_le_mul_left ?_ l2; linarith
    · intro h
      have := mul_le_mul_of_nonneg_left h l2.le; linarith
  choose m n F hW using bis
  have ch : ∀ x, ∃ b, Half ⟪a x b, m (k x)⟫_ℝ ⟪a x b, n (k x)⟫_ℝ := by
    intro x
    have q := fun b b' => plane_ip (F (k x)) (y := a x b') (Aa x b)
    have h := half_meets (a := ⟪a x false, m (k x)⟫_ℝ) (b := ⟪a x false, n (k x)⟫_ℝ) (a' := ⟪a x true, m (k x)⟫_ℝ) (b' := ⟪a x true, n (k x)⟫_ℝ) (by have := q false false; rw [inner_self_one (na x false)] at this; linarith) (by have := q true true; rw [inner_self_one (na x true)] at this; linarith) (by have := q false true; rw [aa x] at this; exact this.symm)
    rcases h with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  choose s hs using ch
  have wd : ∀ x, Wide (P (k x)) (Q (k x)) (a x (s x)) := fun x => (hW _ _ (Aa x _)).2 (by
    rcases hs x with h | h
    exacts [h.le, by rw [h.1]])
  refine ⟨s, wd, fun x y => ?_, fun X hX x => ?_⟩
  · by_cases e : k x = k y
    · rw [plane_ip (F (k x)) (Aa x _)]
      have h := hs y; rw [← e] at h
      exact half_ne (hs x) h
    · obtain ⟨c1, c2⟩ := AA _ _ e
      exact two_planes (nA _) (nA _) c1 c2 (unit0 (nP _)) (unit0 (nQ _)) (AP _) (AQ _) (narrow _) (unit0 (nP _)) (unit0 (nQ _)) (AP _) (AQ _) (narrow _)
        (fun h h0 h1 h2 => ⟨common _ _ e h h0 h1 h2, common _ _ (Ne.symm e) h h0 h2 h1⟩) (into _ _ e) (into _ _ (Ne.symm e)) (Aa x _) (Aa y _) (unit0 (na _ _)) (unit0 (na _ _)) (wd x) (wd y)
  · obtain ⟨c, p, q, c0, p0, q0, pq, e⟩ := pre (k x) X hX
    have h := wd x
    unfold Wide at h
    rw [inner_self_one (na _ _), mul_one] at h
    have pr : ⟪X, a x (s x)⟫_ℝ = c * (p * ⟪a x (s x), P (k x)⟫_ℝ + q * ⟪a x (s x), Q (k x)⟫_ℝ) := by
      have : ⟪proj (A (k x)) X, a x (s x)⟫_ℝ = ⟪X, a x (s x)⟫_ℝ := by unfold proj; rw [inner_sub_left, real_inner_smul_left, Aa, mul_zero, sub_zero]
      rw [← this, e, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (a x (s x)) (P _), real_inner_comm (a x (s x)) (Q _)]
    rw [pr]
    have po := narrow (k x)
    generalize ⟪a x (s x), P (k x)⟫_ℝ = y at *; generalize ⟪a x (s x), Q (k x)⟫_ℝ = y' at *
    have yy : 0 < y * y' := by linarith
    refine mul_ne_zero c0 fun z => ?_
    have z' : p * y ^ 2 + q * (y * y') = 0 := by linear_combination y * z
    have y0 : 0 < y ^ 2 := by have := left_ne_zero_of_mul yy.ne'; positivity
    have a1 := mul_nonneg p0 y0.le; have a2 := mul_nonneg q0 yy.le
    have b1 : p = 0 := (mul_eq_zero.1 (by linarith : p * y ^ 2 = 0)).resolve_right y0.ne'
    have b2 : q = 0 := (mul_eq_zero.1 (by linarith : q * (y * y') = 0)).resolve_right yy.ne'
    linarith

/-- **The ends suffice** (end of section 3): an arc is projected into another one if its two ends are, when both arcs contain a common perpendicular `h` of the centres. -/
theorem ends_suffice {B P Q P' Q' h : E} (P0 : P ≠ 0) (Q0 : Q ≠ 0) (pos : 0 < ⟪P, Q⟫_ℝ) (P0' : P' ≠ 0) (Q0' : Q' ≠ 0) (pos' : 0 < ⟪P', Q'⟫_ℝ) (Bh : ⟪B, h⟫_ℝ = 0)
    (h1 : Arc P Q h) (h2 : Arc P' Q' h) (eP : Arc P' Q' (proj B P)) (eQ : Arc P' Q' (proj B Q)) {x : E} (hx : Arc P Q x) : Arc P' Q' (proj B x) := by
  have s1 := same_side P0 Q0 pos h1
  have s2 := same_side P0' Q0' pos' h2
  obtain ⟨c, s, t, c0, s0, t0, st, rfl⟩ := hx
  obtain ⟨c₁, s₁, t₁, c0₁, s0₁, t0₁, st₁, e₁⟩ := eP
  obtain ⟨c₂, s₂, t₂, c0₂, s0₂, t0₂, st₂, e₂⟩ := eQ
  have ph : ∀ v, ⟪proj B v, h⟫_ℝ = ⟪v, h⟫_ℝ := fun v => by unfold proj; rw [inner_sub_left, real_inner_smul_left, Bh, mul_zero, sub_zero]
  have q1 := ph P; have q2 := ph Q
  rw [e₁] at q1; rw [e₂] at q2
  simp only [real_inner_smul_left, inner_add_left] at q1 q2
  -- the two factors have the same sign
  have cc : 0 < c₁ * c₂ := by
    have sq : ∀ {s t x y : ℝ}, 0 ≤ s → 0 ≤ t → 0 < s + t → 0 < x * y → 0 < (s * x + t * y) * x := fun {s t x y} hs ht hst h => by
      have x0 := left_ne_zero_of_mul h.ne'
      have : 0 < x * x := mul_self_pos.2 x0
      rcases hs.eq_or_lt with r | r
      · rw [← r] at hst ⊢; have := mul_pos (by linarith : 0 < t) h; linarith
      · have := mul_pos r this; have := mul_nonneg ht h.le; linarith
    have a1 := sq s0₁ t0₁ st₁ s2; have a2 := sq s0₂ t0₂ st₂ s2
    rw [← q1, ← q2] at s1
    have := mul_pos a1 a2
    generalize ⟪P', h⟫_ℝ = X at *; generalize ⟪Q', h⟫_ℝ = Y at *
    have x2 : 0 < X * X := mul_self_pos.2 (left_ne_zero_of_mul s2.ne')
    have t1 : 0 < (s₁ * X + t₁ * Y) * (s₂ * X + t₂ * Y) := by
      have : 0 < (X * X) * ((s₁ * X + t₁ * Y) * (s₂ * X + t₂ * Y)) := by linarith
      exact (mul_pos_iff_of_pos_left x2).1 this
    have : 0 < (c₁ * c₂) * ((s₁ * X + t₁ * Y) * (s₂ * X + t₂ * Y)) := by linarith
    exact (mul_pos_iff_of_pos_right t1).1 this
  have r0 : 0 < c₂ / c₁ := by rw [div_eq_mul_inv]; have := mul_pos cc (by positivity : 0 < (c₁⁻¹) ^ 2); rwa [show c₁ * c₂ * (c₁⁻¹) ^ 2 = c₂ * c₁⁻¹ by field_simp] at this
  refine ⟨c * c₁, s * s₁ + t * (c₂ / c₁) * s₂, s * t₁ + t * (c₂ / c₁) * t₂, mul_ne_zero c0 c0₁, by positivity, by positivity, ?_, ?_⟩
  · have : 0 < s * (s₁ + t₁) + t * ((c₂ / c₁) * (s₂ + t₂)) := by
      rcases s0.eq_or_lt with r | r
      · rw [← r] at st ⊢; have := mul_pos (by linarith : 0 < t) (mul_pos r0 st₂); linarith
      · have := mul_pos r st₁; have := mul_nonneg t0 (mul_pos r0 st₂).le; linarith
    linarith
  · have lin : proj B (c • (s • P + t • Q)) = c • (s • proj B P + t • proj B Q) := by
      unfold proj; simp only [inner_add_right, real_inner_smul_right]; module
    rw [lin, e₁, e₂]
    have : c₂ = c₁ * (c₂ / c₁) := by field_simp
    nth_rw 1 [this]; module

end Widening
