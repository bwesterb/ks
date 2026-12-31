import ThreeForced.Table

/-!
# 055d, section 2: the geometry of three winners in the frame of the deleted base

`cross_ge`: two rays that may win at one direction have inner product at least `-1/3` when both point to it.
`coord_pos`: the sign rule for one coordinate.  `sector_shared`, `sector_private`: one third of the octant, for a given winner.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace ThreeForced

open TriangleRules (E)
open StarBases Polygon CapRule Mates PatternRule
open Independent (ht an)

variable {a b c p y u v : E}

theorem inner_frame (h : Frame a b c) (p q : E) :
    ⟪p, q⟫_ℝ = ⟪p, a⟫_ℝ * ⟪q, a⟫_ℝ + ⟪p, b⟫_ℝ * ⟪q, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪q, c⟫_ℝ :=
  norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p q

/-- **Resolving along and across `p`.** -/
theorem cross_ge (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (pu : Up u p) (pv : Up v p) : -(1 / 3) ≤ ⟪u, v⟫_ℝ := by
  have p0 : p ≠ 0 := by rintro rfl; simpa using pu.pos
  have n0 := norm_pos_iff.2 p0
  set n := ‖p‖
  have a0 := pu.pos
  have b0 := pv.pos
  have a1 := pu.third
  have b1 := pv.third
  set α := ⟪p, u⟫_ℝ with hα
  set β := ⟪p, v⟫_ℝ with hβ
  -- Cauchy for the parts across `p`
  have cs := real_inner_mul_inner_self_le (n ^ 2 • u - α • p) (n ^ 2 • v - β • p)
  have uu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have vv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have pp : ⟪p, p⟫_ℝ = n ^ 2 := real_inner_self_eq_norm_sq p
  have up : ⟪u, p⟫_ℝ = α := real_inner_comm _ _
  have vp : ⟪v, p⟫_ℝ = β := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, uu, vv, pp, up, vp, ← hα, ← hβ,
    RCLike.conj_to_real] at cs
  set g := ⟪u, v⟫_ℝ
  have n2 : 0 < n ^ 2 := by positivity
  have cs2 : (n ^ 2 * g - α * β) ^ 2 ≤ (n ^ 2 - α ^ 2) * (n ^ 2 - β ^ 2) := by
    have : (n ^ 2) ^ 2 * (n ^ 2 * g - α * β) ^ 2 ≤ (n ^ 2) ^ 2 * ((n ^ 2 - α ^ 2) * (n ^ 2 - β ^ 2)) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  by_contra hn
  push Not at hn
  have ab : n ^ 2 ≤ 3 * (α * β) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul a1 b1 n2.le (by positivity)
    nlinarith
  have k1 : (n ^ 2 - α ^ 2) * (n ^ 2 - β ^ 2) ≤ (n ^ 2 - α * β) ^ 2 := by nlinarith [mul_nonneg n2.le (sq_nonneg (α - β))]
  have k2 : α * β ≤ n ^ 2 := by
    have h1 := abs_real_inner_le_norm p u
    have h2 := abs_real_inner_le_norm p v
    rw [hu, mul_one, abs_of_pos a0] at h1
    rw [hv, mul_one, abs_of_pos b0] at h2
    nlinarith
  have k3 : |n ^ 2 * g - α * β| ≤ n ^ 2 - α * β := abs_le_of_sq_le_sq (cs2.trans k1) (by linarith)
  have k4 := (abs_le.1 k3).1
  nlinarith

theorem Up.neg_iff : Up (-y) (-p) ↔ Up y p :=
  ⟨fun h => ⟨by simpa using h.pos, by simpa using h.third⟩, fun h => ⟨by simpa using h.pos, by simpa using h.third⟩⟩

theorem slopes_false {n s t β γ Q R : ℝ} (n2 : 0 < n ^ 2) (s0 : 0 < s) (t0 : 0 < t) (hs : s = 1 - β ^ 2) (ht : t = 1 - γ ^ 2)
    (hbg : 1 / 3 < β * γ) (r1 : n ^ 2 ≤ 3 * s * Q ^ 2) (r2 : n ^ 2 ≤ 3 * t * R ^ 2) (h : Q ^ 2 + R ^ 2 ≤ n ^ 2) : False := by
  have st0 : 0 < s * t := by positivity
  have e1 : (s + t) * n ^ 2 ≤ 3 * (s * t) * n ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left r1 t0.le
    have h2 := mul_le_mul_of_nonneg_left r2 s0.le
    have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * (s * t) by positivity)
    linarith
  have e2 : s + t ≤ 3 * (s * t) := le_of_mul_le_mul_right e1 n2
  have e3 : 4 ≤ 9 * (s * t) := by
    have h1 : (s + t) ^ 2 ≤ (3 * (s * t)) ^ 2 := pow_le_pow_left₀ (by positivity) e2 2
    have h2 : 4 * (s * t) ≤ 9 * (s * t) * (s * t) := by linarith [sq_nonneg (s - t)]
    exact le_of_mul_le_mul_right h2 st0
  have e4 : s * t ≤ (1 - β * γ) ^ 2 := by
    have : (1 - β * γ) ^ 2 - s * t = (β - γ) ^ 2 := by rw [hs, ht]; ring
    linarith [sq_nonneg (β - γ)]
  have hle : β * γ ≤ 1 := by
    have : 2 * (β * γ) ≤ β ^ 2 + γ ^ 2 := by linarith [sq_nonneg (β - γ)]
    linarith
  have e5 : (1 - β * γ) ^ 2 < (2 / 3) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  norm_num at e5
  linarith

/-- **The sign rule**: the first coordinate of a direction where `u ⟂ b` and `v ⟂ c` may win is positive. -/
theorem coord_pos (h : Frame a b c) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ub : ⟪u, b⟫_ℝ = 0) (vc : ⟪v, c⟫_ℝ = 0) (ua : 0 < ⟪u, a⟫_ℝ)
    (uc : 0 < ⟪u, c⟫_ℝ) (va : 0 < ⟪v, a⟫_ℝ) (vb : 0 < ⟪v, b⟫_ℝ) (huv : 1 / 3 < ⟪u, v⟫_ℝ) (pu : Up u p) (pv : Up v p) : 0 < ⟪p, a⟫_ℝ := by
  have p0 : p ≠ 0 := by rintro rfl; simpa using pu.pos
  have n0 := norm_pos_iff.2 p0
  have a0 := pu.pos
  have b0 := pv.pos
  have a1 := pu.third
  have b1 := pv.third
  have nn := h.norm_sq p
  have nu := h.norm_sq u
  have nv := h.norm_sq v
  rw [inner_frame h p u, ub] at a0 a1
  rw [inner_frame h p v, vc] at b0 b1
  rw [inner_frame h u v, ub, vc] at huv
  rw [hu, ub] at nu
  rw [hv, vc] at nv
  by_contra hn
  push Not at hn
  set P := ⟪p, a⟫_ℝ
  set R := ⟪p, b⟫_ℝ
  set Q := ⟪p, c⟫_ℝ
  set β := ⟪u, a⟫_ℝ
  set β' := ⟪u, c⟫_ℝ
  set γ := ⟪v, a⟫_ℝ
  set γ' := ⟪v, b⟫_ℝ
  set n := ‖p‖
  have n2 : 0 < n ^ 2 := by positivity
  have q1 : P * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn ua.le
  have q2 : P * γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn va.le
  have r1 : n ^ 2 ≤ 3 * β' ^ 2 * Q ^ 2 := by
    have : (P * β + R * 0 + Q * β') ^ 2 ≤ (Q * β') ^ 2 := pow_le_pow_left₀ a0.le (by linarith) 2
    nlinarith
  have r2 : n ^ 2 ≤ 3 * γ' ^ 2 * R ^ 2 := by
    have : (P * γ + R * γ' + Q * 0) ^ 2 ≤ (R * γ') ^ 2 := pow_le_pow_left₀ b0.le (by linarith) 2
    nlinarith
  have s0 : 0 < β' ^ 2 := by positivity
  have t0 : 0 < γ' ^ 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = β' ^ 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = γ' ^ 2 := ⟨_, rfl⟩
  rw [← hs] at s0 r1
  rw [← ht] at t0 r2
  have h3 : Q ^ 2 + R ^ 2 ≤ n ^ 2 := by linarith [sq_nonneg P]
  have hs' : s = 1 - β ^ 2 := by rw [hs]; linarith
  have ht' : t = 1 - γ ^ 2 := by rw [ht]; linarith
  exact slopes_false n2 s0 t0 hs' ht' (by linarith) r1 r2 h3

/-- A unit vector at a right angle to `a` with positive coordinates. -/
theorem exists_angle (h : Frame a b c) (hy : ‖y‖ = 1) (ya : ⟪y, a⟫_ℝ = 0) (yb : 0 < ⟪y, b⟫_ℝ) (yc : 0 < ⟪y, c⟫_ℝ) :
    ∃ φ, 0 ≤ φ ∧ φ ≤ Real.pi / 2 ∧ y = at' b c φ := by
  have n := h.norm_sq y
  rw [hy, ya] at n
  have h1 : ⟪y, b⟫_ℝ ≤ 1 := by nlinarith
  refine ⟨Real.arccos ⟪y, b⟫_ℝ, Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 yb.le, ?_⟩
  have hs : Real.sin (Real.arccos ⟪y, b⟫_ℝ) = ⟪y, c⟫_ℝ := by
    rw [Real.sin_arccos, show 1 - ⟪y, b⟫_ℝ ^ 2 = ⟪y, c⟫_ℝ ^ 2 by linarith, Real.sqrt_sq yc.le]
  rw [at', Real.cos_arccos (by linarith) h1, hs]
  refine ext_inner_left ℝ fun q => ?_
  rw [inner_frame h q y, ya, inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- **One third, shared winner.** -/
theorem sector_shared (h : Frame a b c) (hy : ‖y‖ = 1) (ya : ⟪y, a⟫_ℝ = 0) (yb : 0 < ⟪y, b⟫_ℝ) (yc : 0 < ⟪y, c⟫_ℝ) {A : Set E}
    (hA : ∀ p ∈ A, Third a b c p ∧ Up y p) : 2 * 10 ^ 7 * dir.real A ≤ 260000 := by
  obtain ⟨φ, f0, f1, rfl⟩ := exists_angle h hy ya yb yc
  exact third_shared h f0 f1 hA

/-- **One third, private winner** with the mates `m`, `n`. -/
theorem sector_private {m n : E} (h : Frame a b c) (hy : ‖y‖ = 1) (ya : ⟪y, a⟫_ℝ = 0) (yb : 0 < ⟪y, b⟫_ℝ) (yc : 0 < ⟪y, c⟫_ℝ)
    (hm : Frame y m n) {A : Set E} (hA : ∀ p ∈ A, Third a b c p ∧ Up y p ∧ ⟪p, m⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2 ∧ ⟪p, n⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2) :
    2 * 10 ^ 7 * dir.real A ≤ 180000 := by
  obtain ⟨φ, f0, f1, rfl⟩ := exists_angle h hy ya yb yc
  have T := h.turn φ
  -- the case that the first pair of coordinates is the larger one
  have core : ∀ A1 B1 : ℝ, |B1| ≤ |A1| → A1 ^ 2 + B1 ^ 2 = 1 → (∀ p ∈ A, Third a b c p ∧ Up (at' b c φ) p ∧
      (A1 * ⟪p, a⟫_ℝ + B1 * ⟪p, at' b c (φ + Real.pi / 2)⟫_ℝ) ^ 2 ≤ ⟪p, at' b c φ⟫_ℝ ^ 2 ∧
      (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, at' b c (φ + Real.pi / 2)⟫_ℝ) ^ 2 ≤ ⟪p, at' b c φ⟫_ℝ ^ 2) → 2 * 10 ^ 7 * dir.real A ≤ 180000 := by
    intro A1 B1 hle hsq H
    obtain ⟨s, hs, hsab⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |A1| * |B1| * s = A1 * B1 := by
      rcases le_total 0 (A1 * B1) with h0 | h0
      · exact ⟨1, Or.inl rfl, by rw [← abs_mul, abs_of_nonneg h0, mul_one]⟩
      · exact ⟨-1, Or.inr rfl, by rw [← abs_mul, abs_of_nonpos h0]; ring⟩
    have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine third_private h f0 f1 (abs_nonneg A1) (abs_nonneg B1) hle (by rw [sq_abs, sq_abs]; exact hsq) hs fun p hp => ?_
    obtain ⟨h3, hu, w1, w2⟩ := H p hp
    have C := h3.coord h
    have np := C.np
    have c0 := (up_cos C hu).1
    refine ⟨h3, hu, ?_⟩
    rw [inner_y' C φ, inner_y C φ, C.ha] at w1 w2
    have ss : Real.sin (s * (an b c p - φ)) = s * Real.sin (an b c p - φ) := by
      rcases hs with rfl | rfl
      · simp
      · rw [neg_one_mul, Real.sin_neg]; ring
    have cc : Real.cos (s * (an b c p - φ)) = Real.cos (an b c p - φ) := by
      rcases hs with rfl | rfl
      · simp
      · rw [neg_one_mul, Real.cos_neg]
    rw [ss, cc]
    set t := ht a p
    set ρ := √(1 - t ^ 2)
    set S := Real.sin (an b c p - φ)
    set K := Real.cos (an b c p - φ)
    have K0 : 0 ≤ ρ * K := mul_nonneg C.ρ0.le c0.le
    have n2 : 0 < ‖p‖ ^ 2 := by positivity
    have v1 : (A1 * t + B1 * (ρ * S)) ^ 2 ≤ (ρ * K) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ n2
      calc ‖p‖ ^ 2 * (A1 * t + B1 * (ρ * S)) ^ 2 = (A1 * (‖p‖ * t) + B1 * (‖p‖ * (ρ * S))) ^ 2 := by ring
        _ ≤ _ := w1
        _ = _ := by ring
    have v2 : (-B1 * t + A1 * (ρ * S)) ^ 2 ≤ (ρ * K) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ n2
      calc ‖p‖ ^ 2 * (-B1 * t + A1 * (ρ * S)) ^ 2 = (-B1 * (‖p‖ * t) + A1 * (‖p‖ * (ρ * S))) ^ 2 := by ring
        _ ≤ _ := w2
        _ = _ := by ring
    have a2 := sq_abs A1
    have b2 := sq_abs B1
    constructor
    · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ K0)
      calc (|A1| * t + |B1| * (ρ * (s * S))) ^ 2 = |A1| ^ 2 * t ^ 2 + |B1| ^ 2 * s ^ 2 * (ρ * S) ^ 2 + 2 * (|A1| * |B1| * s) * t * (ρ * S) := by ring
        _ = (A1 * t + B1 * (ρ * S)) ^ 2 := by rw [a2, b2, s2, hsab]; ring
        _ ≤ _ := v1
    · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ K0)
      calc (|B1| * t - |A1| * (ρ * (s * S))) ^ 2 = |B1| ^ 2 * t ^ 2 + |A1| ^ 2 * s ^ 2 * (ρ * S) ^ 2 - 2 * (|A1| * |B1| * s) * t * (ρ * S) := by ring
        _ = (-B1 * t + A1 * (ρ * S)) ^ 2 := by rw [a2, b2, s2, hsab]; ring
        _ ≤ _ := v2
  -- the coordinates of the mates
  have my : ⟪m, at' b c φ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hm.ab
  have ny : ⟪n, at' b c φ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hm.ac
  have m1 := T.norm_sq m
  have n1 := T.norm_sq n
  have mn := inner_frame T m n
  rw [hm.nb, my] at m1
  rw [hm.nc, ny] at n1
  rw [hm.bc, my, ny] at mn
  have pm := fun p => inner_frame T p m
  have pn := fun p => inner_frame T p n
  simp only [my] at pm
  simp only [ny] at pn
  set A1 := ⟪m, a⟫_ℝ
  set B1 := ⟪m, at' b c (φ + Real.pi / 2)⟫_ℝ
  set A2 := ⟪n, a⟫_ℝ
  set B2 := ⟪n, at' b c (φ + Real.pi / 2)⟫_ℝ
  obtain ⟨g, hg⟩ : ∃ g, g = A1 * B2 - B1 * A2 := ⟨_, rfl⟩
  have g2 : g ^ 2 = 1 := by
    have : g ^ 2 = (A1 ^ 2 + B1 ^ 2) * (A2 ^ 2 + B2 ^ 2) - (A1 * A2 + B1 * B2) ^ 2 := by rw [hg]; ring
    rw [this]; nlinarith
  have ea : A2 = -B1 * g := by
    have : A2 * (A1 ^ 2 + B1 ^ 2) = A1 * (A1 * A2 + B1 * B2) - B1 * g := by rw [hg]; ring
    rw [show A1 ^ 2 + B1 ^ 2 = 1 by linarith, show A1 * A2 + B1 * B2 = 0 by linarith] at this; linarith
  have eb : B2 = A1 * g := by
    have : B2 * (A1 ^ 2 + B1 ^ 2) = B1 * (A1 * A2 + B1 * B2) + A1 * g := by rw [hg]; ring
    rw [show A1 ^ 2 + B1 ^ 2 = 1 by linarith, show A1 * A2 + B1 * B2 = 0 by linarith] at this; linarith
  have H : ∀ p ∈ A, Third a b c p ∧ Up (at' b c φ) p ∧
      (A1 * ⟪p, a⟫_ℝ + B1 * ⟪p, at' b c (φ + Real.pi / 2)⟫_ℝ) ^ 2 ≤ ⟪p, at' b c φ⟫_ℝ ^ 2 ∧
      (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, at' b c (φ + Real.pi / 2)⟫_ℝ) ^ 2 ≤ ⟪p, at' b c φ⟫_ℝ ^ 2 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hA p hp
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [pm] at h3
      refine le_trans (le_of_eq ?_) h3; ring
    · rw [pn, ea, eb] at h4
      refine le_trans (le_of_eq ?_) h4
      calc _ = (-B1 * ⟪p, a⟫_ℝ + A1 * ⟪p, at' b c (φ + Real.pi / 2)⟫_ℝ) ^ 2 * g ^ 2 := by rw [g2, mul_one]
        _ = _ := by ring
  rcases le_total |B1| |A1| with hle | hle
  · exact core A1 B1 hle (by linarith) H
  · refine core (-B1) A1 (by rwa [abs_neg]) (by rw [neg_sq]; linarith) fun p hp => ?_
    obtain ⟨h1, h2, h3, h4⟩ := H p hp
    exact ⟨h1, h2, h4, le_trans (le_of_eq (by ring)) h3⟩

end ThreeForced
