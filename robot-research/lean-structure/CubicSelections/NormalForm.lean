import CubicSelections.SpecialRay

/-!
# The classification (067g, sections 3 and 4; 067e)

`EdgeForm C u α β c d`: on frames, `C` is `α X³ + β Y³ + 3 c Y² Z + d Z³` (equation (2) of 067g) in the
orthonormal basis `u`, whose first two axes are special.  The ratio `d / c` decides: `1` and `2` give a special
triangle, between `1` and `2` there are four weights; otherwise there is a star, or another edge has its ratio
in `[1, 2)`.  No graph theory is used.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics

namespace CubicSelections

variable {C : E → E → E → ℝ} {u : OrthonormalBasis (Fin 3) ℝ E} {α β c d : ℝ}

/-- The normal form of a cubic at two perpendicular special rays. -/
def EdgeForm (C : E → E → E → ℝ) (u : OrthonormalBasis (Fin 3) ℝ E) (α β c d : ℝ) : Prop :=
  ∀ x y z, IsFrame x y z → C x y z = α * (⟪u 0, x⟫_ℝ * ⟪u 0, y⟫_ℝ * ⟪u 0, z⟫_ℝ) + β * (⟪u 1, x⟫_ℝ * ⟪u 1, y⟫_ℝ * ⟪u 1, z⟫_ℝ)
    + c * (⟪u 1, x⟫_ℝ * ⟪u 1, y⟫_ℝ * ⟪u 2, z⟫_ℝ + ⟪u 1, x⟫_ℝ * ⟪u 2, y⟫_ℝ * ⟪u 1, z⟫_ℝ + ⟪u 2, x⟫_ℝ * ⟪u 1, y⟫_ℝ * ⟪u 1, z⟫_ℝ)
    + d * (⟪u 2, x⟫_ℝ * ⟪u 2, y⟫_ℝ * ⟪u 2, z⟫_ℝ)

/-- Equation (2) of 067g. -/
theorem edge_form (hC : IsCubic C) (hh : IsHarmonic C) (h0 : Special C (u 0)) (h1 : Special C (u 1)) :
    ∃ α β c d, EdgeForm C u α β c d := by
  obtain ⟨r0, r1, r2⟩ := rot_apply u
  obtain ⟨a1, a2⟩ := (special_iff hC u).1 h0
  have b := (special_iff hC (rot u)).1 (by rwa [r0])
  rw [r0, r1, r2] at b
  have t0 := hh.trace hC u (u 0)
  have t1 := hh.trace hC u (u 1)
  have t2 := hh.trace hC u (u 2)
  have k : ∀ i j, C (u j) (u j) (u i) = C (u i) (u j) (u j) := fun i j => by rw [hC.swap', hC.swap]
  have p1 : ∀ i j, C (u j) (u i) (u j) = C (u i) (u j) (u j) := fun i j => hC.swap _ _ _
  rw [k 0 1, k 0 2] at t0
  rw [k 1 0, k 1 2] at t1
  rw [k 2 0, k 2 1] at t2
  set A := C (u 0) (u 0) (u 0)
  set B := C (u 1) (u 1) (u 1)
  set P := C (u 2) (u 0) (u 0)
  set Q := C (u 2) (u 1) (u 1)
  have e1 : C (u 0) (u 1) (u 1) = -A / 2 := by linarith
  have e2 : C (u 0) (u 2) (u 2) = -A / 2 := by linarith
  have e3 : C (u 1) (u 0) (u 0) = -B / 2 := by linarith [b.2]
  have e4 : C (u 1) (u 2) (u 2) = -B / 2 := by linarith [b.2]
  have e5 : C (u 2) (u 2) (u 2) = -(P + Q) := by linarith
  refine ⟨5 / 2 * A, 5 / 2 * B, Q - P, -4 * P - Q, fun x y z f => ?_⟩
  have xy := f.ab
  have xz := f.ac
  have yz := f.bc
  rw [ip3 u] at xy xz yz
  conv_lhs => rw [exp3 u x, exp3 u y, exp3 u z]
  simp only [hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3]
  rw [k 0 1, k 0 2, k 1 0, k 1 2, k 2 0, k 2 1, p1 0 1, p1 0 2, p1 1 0, p1 1 2, p1 2 0, p1 2 1,
    hC.swap' (u 0) (u 2) (u 1), hC.swap (u 1) (u 0) (u 2), hC.swap' (u 1) (u 2) (u 0),
    hC.swap (u 1) (u 0) (u 2), hC.swap (u 2) (u 0) (u 1), hC.swap' (u 0) (u 2) (u 1),
    hC.swap' (u 2) (u 1) (u 0), hC.swap (u 2) (u 0) (u 1), hC.swap' (u 0) (u 2) (u 1), a1, e1, e2, e3, e4, e5]
  linear_combination
    (-A / 2 * ⟪u 0, z⟫_ℝ - B / 2 * ⟪u 1, z⟫_ℝ + P * ⟪u 2, z⟫_ℝ) * xy
    + (-A / 2 * ⟪u 0, y⟫_ℝ - B / 2 * ⟪u 1, y⟫_ℝ + P * ⟪u 2, y⟫_ℝ) * xz
    + (-A / 2 * ⟪u 0, x⟫_ℝ - B / 2 * ⟪u 1, x⟫_ℝ + P * ⟪u 2, x⟫_ℝ) * yz

/-- Exchange of the two special axes. -/
theorem EdgeForm.swap (h : EdgeForm C u α β c d) : ∃ w, EdgeForm C w β α (-c) (d - 3 * c) := by
  refine ⟨u.reindex (Equiv.swap 0 1), fun x y z f => ?_⟩
  have e0 : u.reindex (Equiv.swap 0 1) 0 = u 1 := by simp
  have e1 : u.reindex (Equiv.swap 0 1) 1 = u 0 := by simp
  have e2 : u.reindex (Equiv.swap 0 1) 2 = u 2 := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have xy := f.ab
  have xz := f.ac
  have yz := f.bc
  rw [ip3 u] at xy xz yz
  rw [h x y z f, e0, e1, e2]
  linear_combination (c * ⟪u 2, z⟫_ℝ) * xy + (c * ⟪u 2, y⟫_ℝ) * xz + (c * ⟪u 2, x⟫_ℝ) * yz

/-- Rotation in the plane of the axes `i, 2`; `k` is the third axis. -/
theorem rotated (u : OrthonormalBasis (Fin 3) ℝ E) {s t : ℝ} (st : s ^ 2 + t ^ 2 = 1) :
    (∃ w : OrthonormalBasis (Fin 3) ℝ E, w 0 = u 0 ∧ w 1 = s • u 1 + t • u 2 ∧ w 2 = s • u 2 + (-t) • u 1) ∧
    ∃ w : OrthonormalBasis (Fin 3) ℝ E, w 0 = s • u 0 + t • u 2 ∧ w 1 = u 1 ∧ w 2 = s • u 2 + (-t) • u 0 := by
  have n01 := onb_ne u (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne u (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne u (show (1 : Fin 3) ≠ 2 by decide)
  have n10 := onb_ne u (show (1 : Fin 3) ≠ 0 by decide)
  have n20 := onb_ne u (show (2 : Fin 3) ≠ 0 by decide)
  have n21 := onb_ne u (show (2 : Fin 3) ≠ 1 by decide)
  have o := onb_self u
  constructor <;> apply triples_onb <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, n01, n02, n12, n10, n20, n21, o, conj_trivial] <;>
    first | ring1 | linear_combination st

/-- A direction from its slope. -/
theorem of_slope (r : ℝ) : ∃ s : ℝ, 0 < s ∧ s ^ 2 + (r * s) ^ 2 = 1 := by
  have h : 0 < 1 + r ^ 2 := by positivity
  refine ⟨(√(1 + r ^ 2))⁻¹, inv_pos.2 (Real.sqrt_pos.2 h), ?_⟩
  have := Real.sq_sqrt h.le
  have n := (Real.sqrt_pos.2 h).ne'
  field_simp
  linarith

theorem diag_of_zero (h : EdgeForm C u α β 0 d) : Diagonal C u ![α, β, d] := by
  intro x y z f
  rw [h x y z f, Fin.sum_univ_three]
  simp

/-- `d = c`: two more special rays, perpendicular to each other. -/
theorem diag_of_eq (hc : c ≠ 0) (h : EdgeForm C u α β c c) : ∃ w k, Diagonal C w k := by
  -- the slope
  obtain ⟨r, hr⟩ : ∃ r : ℝ, c * r ^ 2 + β * r - c = 0 := by
    have D : 0 ≤ β ^ 2 + 4 * c ^ 2 := by positivity
    refine ⟨(-β + √(β ^ 2 + 4 * c ^ 2)) / (2 * c), ?_⟩
    have := Real.sq_sqrt D
    generalize √(β ^ 2 + 4 * c ^ 2) = R at *
    field_simp
    linear_combination this
  obtain ⟨s, -, st⟩ := of_slope r
  obtain ⟨⟨w, w0, w1, w2⟩, -⟩ := rotated u st
  set t := r * s with ht
  have q : β * s * t - c * s ^ 2 + c * t ^ 2 = 0 := by rw [ht]; linear_combination s ^ 2 * hr
  refine ⟨w, ![α, β * s ^ 3 + 3 * c * s ^ 2 * t + c * t ^ 3, -β * t ^ 3 + 3 * c * t ^ 2 * s + c * s ^ 3], fun x y z f => ?_⟩
  have c0 : ∀ x, ⟪u 0, x⟫_ℝ = ⟪w 0, x⟫_ℝ := fun x => by rw [w0]
  have c1 : ∀ x, ⟪u 1, x⟫_ℝ = s * ⟪w 1, x⟫_ℝ - t * ⟪w 2, x⟫_ℝ := fun x => by
    rw [w1, w2, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; linear_combination -(⟪u 1, x⟫_ℝ) * st
  have c2 : ∀ x, ⟪u 2, x⟫_ℝ = t * ⟪w 1, x⟫_ℝ + s * ⟪w 2, x⟫_ℝ := fun x => by
    rw [w1, w2, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; linear_combination -(⟪u 2, x⟫_ℝ) * st
  rw [h x y z f, Fin.sum_univ_three]
  simp only [c0, c1, c2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize ⟪w 1, x⟫_ℝ = X1
  generalize ⟪w 1, y⟫_ℝ = Y1
  generalize ⟪w 1, z⟫_ℝ = Z1
  generalize ⟪w 2, x⟫_ℝ = X2
  generalize ⟪w 2, y⟫_ℝ = Y2
  generalize ⟪w 2, z⟫_ℝ = Z2
  linear_combination (-s * (X1 * Y1 * Z2 + X1 * Y2 * Z1 + X2 * Y1 * Z1) + t * (X1 * Y2 * Z2 + X2 * Y1 * Z2 + X2 * Y2 * Z1)) * q

/-- `d / c < 1` and three special rays perpendicular to the second axis: one of them gives a ratio in `[1, 2)`. -/
theorem EdgeForm.turn (h : EdgeForm C u α β c d) (h1 : 0 < c * (c - d)) (h2 : 0 ≤ α ^ 2 - 4 * (c * (c - d))) :
    ∃ w α' c' d', EdgeForm C w α' β c' d' ∧ 0 ≤ c' * (d' - c') ∧ 0 < c' * (2 * c' - d') := by
  have hc : c ≠ 0 := left_ne_zero_of_mul h1.ne'
  -- the root of smaller size
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, c * r ^ 2 - α * r + (c - d) = 0 ∧ c ^ 2 * r ^ 2 ≤ c * (c - d) := by
    set D := √(α ^ 2 - 4 * (c * (c - d))) with hD
    have D2 : D ^ 2 = α ^ 2 - 4 * (c * (c - d)) := Real.sq_sqrt h2
    have r1 : c * ((α + D) / (2 * c)) ^ 2 - α * ((α + D) / (2 * c)) + (c - d) = 0 := by
      field_simp; linear_combination D2
    have r2 : c * ((α - D) / (2 * c)) ^ 2 - α * ((α - D) / (2 * c)) + (c - d) = 0 := by
      field_simp; linear_combination D2
    by_cases l : c ^ 2 * ((α + D) / (2 * c)) ^ 2 ≤ c * (c - d)
    · exact ⟨_, r1, l⟩
    refine ⟨_, r2, ?_⟩
    by_contra l'
    push Not at l l'
    have e1 : c ^ 2 * ((α + D) / (2 * c)) ^ 2 = (α + D) ^ 2 / 4 := by field_simp; ring
    have e2 : c ^ 2 * ((α - D) / (2 * c)) ^ 2 = (α - D) ^ 2 / 4 := by field_simp; ring
    rw [e1] at l
    rw [e2] at l'
    have := mul_lt_mul'' l l' h1.le h1.le
    have e : (α + D) ^ 2 / 4 * ((α - D) ^ 2 / 4) = (c * (c - d)) * (c * (c - d)) := by
      have : (α + D) * (α - D) = 4 * (c * (c - d)) := by linear_combination -D2
      calc _ = ((α + D) * (α - D)) ^ 2 / 16 := by ring
        _ = _ := by rw [this]; ring
    linarith
  obtain ⟨s, s0, st⟩ := of_slope r
  obtain ⟨-, w, w0, w1, w2⟩ := rotated u st
  set t := r * s with ht
  have q : α * s * t = c * t ^ 2 - (d - c) * s ^ 2 := by rw [ht]; linear_combination -(s ^ 2) * hr
  set l := -α * s ^ 2 * t + d * t ^ 2 * s with hl
  have c0 : ∀ x, ⟪u 0, x⟫_ℝ = s * ⟪w 0, x⟫_ℝ - t * ⟪w 2, x⟫_ℝ := fun x => by
    rw [w0, w2, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; linear_combination -(⟪u 0, x⟫_ℝ) * st
  have c1 : ∀ x, ⟪u 1, x⟫_ℝ = ⟪w 1, x⟫_ℝ := fun x => by rw [w1]
  have c2 : ∀ x, ⟪u 2, x⟫_ℝ = t * ⟪w 0, x⟫_ℝ + s * ⟪w 2, x⟫_ℝ := fun x => by
    rw [w0, w2, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; linear_combination -(⟪u 2, x⟫_ℝ) * st
  have k1 : c * s - l = s * (2 * c - d) := by rw [hl]; linear_combination s * q + s * (c - d) * st
  have k2 : s * (-α * t ^ 3 + d * s ^ 3 - 3 * l) = 2 * s ^ 2 * (2 * c - d) - c := by
    rw [hl]
    linear_combination (3 * s ^ 2 - t ^ 2) * q + (2 * s ^ 2 * (2 * c - d) - c * (s ^ 2 + t ^ 2 + 1)) * st
  have pos : 0 < c * (2 * c - d) := by have := pow_pos (abs_pos.2 hc) 2; rw [sq_abs] at this; linarith
  refine ⟨w, α * s ^ 3 + d * t ^ 3 - 3 * (c * t), c * s - l, -α * t ^ 3 + d * s ^ 3 - 3 * l, fun x y z f => ?_, ?_, ?_⟩
  · have xy := f.ab
    have xz := f.ac
    have yz := f.bc
    rw [ip3 w] at xy xz yz
    rw [h x y z f]
    simp only [c0, c1, c2]
    generalize ⟪w 0, x⟫_ℝ = X0 at *
    generalize ⟪w 0, y⟫_ℝ = Y0 at *
    generalize ⟪w 0, z⟫_ℝ = Z0 at *
    generalize ⟪w 1, x⟫_ℝ = X1 at *
    generalize ⟪w 1, y⟫_ℝ = Y1 at *
    generalize ⟪w 1, z⟫_ℝ = Z1 at *
    generalize ⟪w 2, x⟫_ℝ = X2 at *
    generalize ⟪w 2, y⟫_ℝ = Y2 at *
    generalize ⟪w 2, z⟫_ℝ = Z2 at *
    rw [hl]
    linear_combination (c * t * Z0 + l * Z2) * xy + (c * t * Y0 + l * Y2) * xz + (c * t * X0 + l * X2) * yz
      + (t * (X0 * Y2 * Z2 + X2 * Y0 * Z2 + X2 * Y2 * Z0)) * q + (c * t * (X0 * Y2 * Z2 + X2 * Y0 * Z2 + X2 * Y2 * Z0)) * st
  · have e : (c * s - l) * (-α * t ^ 3 + d * s ^ 3 - 3 * l - (c * s - l)) = (2 * c - d) * (s ^ 2 * (c - d) - c * t ^ 2) := by
      rw [k1]; linear_combination (2 * c - d) * k2 + (2 * c - d) * c * st
    rw [e]
    have g : 0 ≤ c * (s ^ 2 * (c - d) - c * t ^ 2) := by
      have : c * (s ^ 2 * (c - d) - c * t ^ 2) = s ^ 2 * (c * (c - d) - c ^ 2 * r ^ 2) := by rw [ht]; ring
      rw [this]; exact mul_nonneg (sq_nonneg s) (by linarith)
    have : 0 ≤ c ^ 2 * ((2 * c - d) * (s ^ 2 * (c - d) - c * t ^ 2)) := by
      have := mul_nonneg pos.le g
      linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
  · have e : (c * s - l) * (2 * (c * s - l) - (-α * t ^ 3 + d * s ^ 3 - 3 * l)) = c * (2 * c - d) := by
      rw [k1]; linear_combination -(2 * c - d) * k2
    rw [e]; exact pos

/-- Two weights with given moments. -/
theorem moments (M : ℝ) {S : ℝ} (hS : 0 < S) : ∃ a b p q : ℝ, 0 < p ∧ 0 < q ∧ a * b = -S ∧ S * (p + q) = 1 ∧
    p * a + q * b = 0 ∧ p * a ^ 2 + q * b ^ 2 = 1 ∧ p * a ^ 3 + q * b ^ 3 = M := by
  set D := √(M ^ 2 + 4 * S) with hD
  have D2 : D ^ 2 = M ^ 2 + 4 * S := Real.sq_sqrt (by positivity)
  have D0 : 0 < D := Real.sqrt_pos.2 (by positivity)
  have a0 : 0 < (M + D) / 2 := by
    by_contra hn
    nlinarith
  have b0 : 0 < (D - M) / 2 := by
    by_contra hn
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = (M + D) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (D - M) / 2 := ⟨_, rfl⟩
  rw [← ha] at a0
  rw [← hb] at b0
  have eD : D = a + b := by linarith
  have eM : M = a - b := by linarith
  have eS : S = a * b := by rw [ha, hb]; linear_combination -(1 / 4 : ℝ) * D2
  have ab : 0 < a + b := by linarith
  refine ⟨a, -b, (a * (a + b))⁻¹, (b * (a + b))⁻¹, by positivity, by positivity, by rw [eS]; ring, ?_, ?_, ?_, ?_⟩
  all_goals first | rw [eS] | rw [eM] | skip
  all_goals field_simp
  all_goals ring

/-- **067g, section 4**: the star. -/
theorem star_of (h : EdgeForm C u α β c d) (h1 : 0 < c * (c - d)) (h2 : α ^ 2 - 4 * (c * (c - d)) < 0) :
    ∃ p e τ A, Star C p e τ A := by
  obtain ⟨k, hk⟩ : ∃ k, k = √(c * (c - d)) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; exact Real.sqrt_pos.2 h1
  have k2 : k ^ 2 = c * (c - d) := by rw [hk]; exact Real.sq_sqrt h1.le
  have hc : c ≠ 0 := left_ne_zero_of_mul h1.ne'
  obtain ⟨g, hg⟩ : ∃ g, g = c / k := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = k / c := ⟨_, rfl⟩
  have gi : g * i = 1 := by rw [hg, hi]; field_simp
  have ec : c = k * g := by rw [hg]; field_simp
  have ed : d = k * (g - i) := by rw [hg, hi]; field_simp; linear_combination k2
  obtain ⟨a, b, p, q, p0, q0, ab, m0, m1, m2, m3⟩ := moments (β / k) (show 0 < 1 + g ^ 2 by positivity)
  have eb : β = k * (p * a ^ 3 + q * b ^ 3) := by rw [m3]; field_simp
  have n01 := onb_ne u (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne u (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne u (show (1 : Fin 3) ≠ 2 by decide)
  have n10 := onb_ne u (show (1 : Fin 3) ≠ 0 by decide)
  have n20 := onb_ne u (show (2 : Fin 3) ≠ 0 by decide)
  have n21 := onb_ne u (show (2 : Fin 3) ≠ 1 by decide)
  have o := onb_self u
  have g0 : g ≠ 0 := left_ne_zero_of_mul (by rw [gi]; exact one_ne_zero)
  have w : g ^ 2 * (p + q) * i = g * (p + q) := by linear_combination (g * (p + q)) * gi
  have w2 : g ^ 2 * (p + q) * i ^ 2 = p + q := by linear_combination ((p + q) * (g * i + 1)) * gi
  have w3 : g ^ 2 * (p + q) * i ^ 3 = (p + q) * i := by linear_combination ((p + q) * i * (g * i + 1)) * gi
  refine ⟨![g ^ 2 * (p + q), p, q], ![(-i) • u 2, a • u 1 + g • u 2, b • u 1 + g • u 2], u 0, α / k, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, o 0,
    k, k0.ne', ?_⟩
  · intro j
    have : 0 < g ^ 2 * (p + q) := by positivity
    fin_cases j <;> simpa
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination m0
  · rw [abs_div, abs_of_pos k0, div_lt_iff₀ k0]
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    linarith
  · intro x
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left, inner_smul_left,
      conj_trivial]
    linear_combination -(⟪u 2, x⟫_ℝ) * w + ⟪u 1, x⟫_ℝ * m1
  · intro x y
    rw [ip3 u x y]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left, inner_smul_left,
      conj_trivial]
    linear_combination (⟪u 2, x⟫_ℝ * ⟪u 2, y⟫_ℝ) * w2 + (⟪u 1, x⟫_ℝ * ⟪u 1, y⟫_ℝ) * m2 + (⟪u 2, x⟫_ℝ * ⟪u 2, y⟫_ℝ) * m0
      + g * (⟪u 1, x⟫_ℝ * ⟪u 2, y⟫_ℝ + ⟪u 2, x⟫_ℝ * ⟪u 1, y⟫_ℝ) * m1
  · intro j l jl
    fin_cases j <;> fin_cases l <;> first
      | exact absurd rfl jl
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, n12, n21, o, conj_trivial]
         first | linear_combination -gi | linear_combination ab)
  · intro j
    fin_cases j <;> simp [inner_add_left, inner_smul_left, n10, n20]
  · intro x y z f
    rw [h x y z f, eb, ec, ed]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left, inner_smul_left,
      conj_trivial]
    have ea : α = k * (α / k) := by field_simp
    generalize α / k = A at *
    rw [ea]
    generalize ⟪u 1, x⟫_ℝ = X1 at *
    generalize ⟪u 1, y⟫_ℝ = Y1 at *
    generalize ⟪u 1, z⟫_ℝ = Z1 at *
    generalize ⟪u 2, x⟫_ℝ = X2 at *
    generalize ⟪u 2, y⟫_ℝ = Y2 at *
    generalize ⟪u 2, z⟫_ℝ = Z2 at *
    have e3 : g ^ 3 * (p + q) - (p + q) * i = g - i := by linear_combination (g - i) * m0 + ((p + q) * g) * gi
    linear_combination k * (X2 * Y2 * Z2) * w3 - k * (X2 * Y2 * Z2) * e3 - k * g * (X1 * Y1 * Z2 + X1 * Y2 * Z1 + X2 * Y1 * Z1) * m2
      - k * g ^ 2 * (X1 * Y2 * Z2 + X2 * Y1 * Z2 + X2 * Y2 * Z1) * m1

/-- **067e**: four weights. -/
theorem four_of (h : EdgeForm C u α β c d) (h1 : 0 < c * (d - c)) (h2 : 0 < c * (2 * c - d)) :
    ∃ p e, FourPoints C p e := by
  have hc : c ≠ 0 := left_ne_zero_of_mul h1.ne'
  have nd : 2 * c - d ≠ 0 := right_ne_zero_of_mul h2.ne'
  have rp : 0 < (d - c) / (2 * c - d) := by
    have : (d - c) / (2 * c - d) = (c * (d - c)) / (c * (2 * c - d)) := by field_simp
    rw [this]; exact div_pos h1 h2
  obtain ⟨g, hg⟩ : ∃ g, g = √((d - c) / (2 * c - d)) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact Real.sqrt_pos.2 rp
  have g2 : g ^ 2 * (2 * c - d) = d - c := by rw [hg, Real.sq_sqrt rp.le]; exact div_mul_cancel₀ _ nd
  obtain ⟨i, hi⟩ : ∃ i, i = g⁻¹ := ⟨_, rfl⟩
  have i0 : 0 < i := by rw [hi]; positivity
  have gi : g * i = 1 := by rw [hi]; field_simp
  obtain ⟨k, hk⟩ : ∃ k, k = -c / (g + i) := ⟨_, rfl⟩
  have k0 : k ≠ 0 := by rw [hk]; exact div_ne_zero (neg_ne_zero.2 hc) (by positivity)
  have ec : c = -k * (g + i) := by rw [hk]; field_simp
  have ed : d = -k * (2 * g + i) := by
    have : g * (d + k * (2 * g + i)) = 0 := by
      have e1 : g * c = -k * (g ^ 2 + 1) := by rw [ec]; linear_combination -k * gi
      have e2 : (g ^ 2 + 1) * d = (2 * g ^ 2 + 1) * c := by linear_combination -g2
      have e3 : (g ^ 2 + 1) * (g * d + k * (2 * g ^ 2 + 1)) = 0 := by linear_combination g * e2 + (2 * g ^ 2 + 1) * e1
      have := (mul_eq_zero.1 e3).resolve_left (by positivity)
      linear_combination this + k * gi
    linarith [(mul_eq_zero.1 this).resolve_left g0.ne']
  obtain ⟨a, b, p, q, p0, q0, ab, m0, m1, m2, m3⟩ := moments (α / k) (show 0 < 1 + g ^ 2 by positivity)
  obtain ⟨a', b', p', q', p0', q0', ab', m0', m1', m2', m3'⟩ := moments (β / k) (show 0 < 1 + i ^ 2 by positivity)
  have ea : α = k * (p * a ^ 3 + q * b ^ 3) := by rw [m3]; field_simp
  have eb : β = k * (p' * a' ^ 3 + q' * b' ^ 3) := by rw [m3']; field_simp
  -- the two total weights
  obtain ⟨s, hs⟩ : ∃ s, s = p + q := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = p' + q' := ⟨_, rfl⟩
  rw [← hs] at m0
  rw [← hs'] at m0'
  have w1 : s' = g ^ 2 * s := by
    have e : (1 + g ^ 2) * s' = g ^ 2 := by linear_combination g ^ 2 * m0' - s' * (g * i + 1) * gi
    have : (1 + g ^ 2) * (s' - g ^ 2 * s) = 0 := by linear_combination e - g ^ 2 * m0
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have w2 : s' * i = g * s := by rw [w1]; linear_combination g * s * gi
  have w3 : s' * i ^ 2 = s := by linear_combination i * w2 + s * gi
  refine ⟨![p, q, p', q'], ![a • u 0 + g • u 2, b • u 0 + g • u 2, a' • u 1 + (-i) • u 2, b' • u 1 + (-i) • u 2], ⟨?_, ?_⟩, ?_, ?_, k, k0, ?_⟩
  · intro j
    fin_cases j <;> simpa
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination m0 + w1 - hs - hs'
  · intro x
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left, inner_smul_left,
      conj_trivial]
    linear_combination ⟪u 0, x⟫_ℝ * m1 + ⟪u 1, x⟫_ℝ * m1' - ⟪u 2, x⟫_ℝ * w2 - ⟪u 2, x⟫_ℝ * g * hs + ⟪u 2, x⟫_ℝ * i * hs'
  · intro x y
    rw [ip3 u x y]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left, inner_smul_left,
      conj_trivial]
    linear_combination (⟪u 0, x⟫_ℝ * ⟪u 0, y⟫_ℝ) * m2 + (⟪u 1, x⟫_ℝ * ⟪u 1, y⟫_ℝ) * m2'
      + g * (⟪u 0, x⟫_ℝ * ⟪u 2, y⟫_ℝ + ⟪u 2, x⟫_ℝ * ⟪u 0, y⟫_ℝ) * m1 - i * (⟪u 1, x⟫_ℝ * ⟪u 2, y⟫_ℝ + ⟪u 2, x⟫_ℝ * ⟪u 1, y⟫_ℝ) * m1'
      + (⟪u 2, x⟫_ℝ * ⟪u 2, y⟫_ℝ) * (m0 + w3 - g ^ 2 * hs - i ^ 2 * hs')
  · intro x y z f
    have xy := f.ab
    have xz := f.ac
    have yz := f.bc
    rw [ip3 u] at xy xz yz
    rw [h x y z f, ea, eb, ec, ed]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left, inner_smul_left,
      conj_trivial]
    generalize ⟪u 0, x⟫_ℝ = X0 at *
    generalize ⟪u 0, y⟫_ℝ = Y0 at *
    generalize ⟪u 0, z⟫_ℝ = Z0 at *
    generalize ⟪u 1, x⟫_ℝ = X1 at *
    generalize ⟪u 1, y⟫_ℝ = Y1 at *
    generalize ⟪u 1, z⟫_ℝ = Z1 at *
    generalize ⟪u 2, x⟫_ℝ = X2 at *
    generalize ⟪u 2, y⟫_ℝ = Y2 at *
    generalize ⟪u 2, z⟫_ℝ = Z2 at *
    have e3 : g ^ 3 * s - s' * i ^ 3 = g - i := by linear_combination (g - i) * m0 + (s * g) * gi - i * w3
    linear_combination -(k * g) * (Z2 * xy + Y2 * xz + X2 * yz)
      - k * g * (X0 * Y0 * Z2 + X0 * Y2 * Z0 + X2 * Y0 * Z0) * m2 + k * i * (X1 * Y1 * Z2 + X1 * Y2 * Z1 + X2 * Y1 * Z1) * m2'
      - k * g ^ 2 * (X0 * Y2 * Z2 + X2 * Y0 * Z2 + X2 * Y2 * Z0) * m1 - k * i ^ 2 * (X1 * Y2 * Z2 + X2 * Y1 * Z2 + X2 * Y2 * Z1) * m1'
      - k * (X2 * Y2 * Z2) * (e3 - g ^ 3 * hs + i ^ 3 * hs')

/-- **The classification**: every harmonic cubic is diagonal on frames, or has four weights, or is a star. -/
theorem classification (hC : IsCubic C) (hh : IsHarmonic C) :
    (∃ u c, Diagonal C u c) ∨ (∃ p e, FourPoints C p e) ∨ ∃ p e τ A, Star C p e τ A := by
  obtain ⟨u, s0, s1⟩ := exists_edge hC
  obtain ⟨α, β, c, d, h⟩ := edge_form hC hh s0 s1
  have mid : ∀ {u α β c d}, EdgeForm C u α β c d → 0 ≤ c * (d - c) → 0 < c * (2 * c - d) →
      (∃ u c, Diagonal C u c) ∨ (∃ p e, FourPoints C p e) ∨ ∃ p e τ A, Star C p e τ A := by
    intro u α β c d h h1 h2
    rcases h1.eq_or_lt with q | q
    · have hc : c ≠ 0 := left_ne_zero_of_mul h2.ne'
      have : d = c := by linarith [(mul_eq_zero.1 q.symm).resolve_left hc]
      subst this
      exact Or.inl (diag_of_eq hc h)
    · exact Or.inr (Or.inl (four_of h q h2))
  have low : ∀ {u α β c d}, EdgeForm C u α β c d → 0 < c * (c - d) →
      (∃ u c, Diagonal C u c) ∨ (∃ p e, FourPoints C p e) ∨ ∃ p e τ A, Star C p e τ A := by
    intro u α β c d h h1
    rcases lt_or_ge (α ^ 2 - 4 * (c * (c - d))) 0 with q | q
    · exact Or.inr (Or.inr (star_of h h1 q))
    · obtain ⟨w, α', c', d', h', k1, k2⟩ := h.turn h1 q
      exact mid h' k1 k2
  by_cases hc : c = 0
  · subst hc; exact Or.inl ⟨u, _, diag_of_zero h⟩
  have c2 : 0 < c ^ 2 := by positivity
  rcases lt_or_ge 0 (c * (c - d)) with q | q
  · exact low h q
  rcases lt_or_ge 0 (c * (2 * c - d)) with q' | q'
  · exact mid h (by linarith) q'
  obtain ⟨w, h'⟩ := h.swap
  rcases q'.eq_or_lt with k | k
  · have : d = 2 * c := by linarith [(mul_eq_zero.1 k).resolve_left hc]
    subst this
    exact mid h' (by nlinarith) (by nlinarith)
  · exact low h' (by linarith)

end CubicSelections
