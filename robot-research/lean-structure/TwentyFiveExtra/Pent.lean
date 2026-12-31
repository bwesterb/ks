import TwentyFiveExtra.Cone
import PatternRule.Pairs

/-!
# Five rays in a ring of right angles: coordinates and the bound (4)

`x : Fin 5 → E` unit vectors, neighbours orthogonal, those at distance two with a positive inner product.  `Pent c x` says that in suitable axes everything
is a polynomial in five positive numbers `c i` (`c i` = the sine of the angle between `x (i-1)` and `x (i+1)`).
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace TwentyFiveExtra

open TriangleRules (E)
open Polygon (Frame)

/-! ### Coordinates -/

lemma inn (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma nsq (u : E) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by rw [← real_inner_self_eq_norm_sq, inn]; ring

lemma unit_iff (u : E) : ‖u‖ = 1 ↔ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
  rw [← nsq]; constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [norm_nonneg u]

/-- The determinant. -/
def tri (u v w : E) : ℝ := u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Any unit vector is the first of an orthonormal triple, and determinants with it are determinants in the plane of the two others. -/
lemma frame_e {e : E} (he : ‖e‖ = 1) : ∃ f₁ f₂ : E, Frame e f₁ f₂ ∧ ∀ u v : E, ⟪u, f₁⟫_ℝ * ⟪v, f₂⟫_ℝ - ⟪u, f₂⟫_ℝ * ⟪v, f₁⟫_ℝ = -tri e u v := by
  rw [unit_iff] at he
  have ex : ∃ f : E, ‖f‖ = 1 ∧ ⟪e, f⟫_ℝ = 0 := by
    by_cases h : e 0 ^ 2 + e 1 ^ 2 = 0
    · refine ⟨!₂[1, 0, 0], ?_, ?_⟩
      · rw [unit_iff]; simp
      · have : e 0 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
        rw [inn]; simp [this]
    · have h' : 0 < e 0 ^ 2 + e 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
      have s2 := Real.sq_sqrt h'.le
      have s0 := Real.sqrt_pos.2 h'
      refine ⟨!₂[-e 1 / √(e 0 ^ 2 + e 1 ^ 2), e 0 / √(e 0 ^ 2 + e 1 ^ 2), 0], ?_, ?_⟩
      · rw [unit_iff]; simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [div_pow, div_pow, s2]; field_simp; ring
      · rw [inn]; simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp; ring
  obtain ⟨f, hf, hef⟩ := ex
  have hf' := (unit_iff f).1 hf
  rw [inn] at hef
  let g : E := !₂[-(e 1 * f 2 - e 2 * f 1), -(e 2 * f 0 - e 0 * f 2), -(e 0 * f 1 - e 1 * f 0)]
  have g0 : g 0 = -(e 1 * f 2 - e 2 * f 1) := rfl
  have g1 : g 1 = -(e 2 * f 0 - e 0 * f 2) := rfl
  have g2 : g 2 = -(e 0 * f 1 - e 1 * f 0) := rfl
  refine ⟨f, g, ⟨(unit_iff e).2 he, hf, ?_, by rw [inn]; exact hef, ?_, ?_⟩, fun u v => ?_⟩
  · rw [unit_iff, g0, g1, g2]
    linear_combination (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) * he + hf' - (e 0 * f 0 + e 1 * f 1 + e 2 * f 2) * hef
  · rw [inn, g0, g1, g2]; ring
  · rw [inn, g0, g1, g2]; ring
  · simp only [inn, g0, g1, g2, tri]
    linear_combination (-(e 0 * (u 1 * v 2 - u 2 * v 1) - e 1 * (u 0 * v 2 - u 2 * v 0) + e 2 * (u 0 * v 1 - u 1 * v 0))) * hf' +
      (f 0 * (u 1 * v 2 - u 2 * v 1) - f 1 * (u 0 * v 2 - u 2 * v 0) + f 2 * (u 0 * v 1 - u 1 * v 0)) * hef

/-- The shape of the ring in axes `x 0`, `x 1` and their normal. -/
structure Pent (c : Fin 5 → ℝ) (x : Fin 5 → E) : Prop where
  pos : ∀ i, 0 < c i
  rel : ∀ i, c i ^ 2 + (c (i + 2) * c (i + 3)) ^ 2 = 1
  x0 : x 0 0 = 1 ∧ x 0 1 = 0 ∧ x 0 2 = 0
  x1 : x 1 0 = 0 ∧ x 1 1 = 1 ∧ x 1 2 = 0
  x2 : x 2 0 = c 3 * c 4 ∧ x 2 1 = 0 ∧ x 2 2 = c 1
  x3 : x 3 0 = c 1 * c 2 ∧ x 3 1 = c 0 * c 4 ∧ x 3 2 = -(c 2 * c 3 * c 4)
  x4 : x 4 0 = 0 ∧ x 4 1 = c 2 * c 3 ∧ x 4 2 = c 0

/-- `m i = c (i-1) c i c (i+1)`. -/
def mm (c : Fin 5 → ℝ) (i : Fin 5) : ℝ := c (i - 1) * c i * c (i + 1)

section
variable {c : Fin 5 → ℝ} {x : Fin 5 → E}

/-- The ten determinants. -/
lemma Pent.det (P : Pent c x) :
    tri (x 0) (x 1) (x 2) = c 1 ∧ tri (x 0) (x 1) (x 3) = -mm c 3 ∧ tri (x 0) (x 1) (x 4) = c 0 ∧ tri (x 0) (x 2) (x 3) = -mm c 0 ∧
    tri (x 0) (x 2) (x 4) = -mm c 2 ∧ tri (x 0) (x 3) (x 4) = c 4 ∧ tri (x 1) (x 2) (x 3) = c 2 ∧ tri (x 1) (x 2) (x 4) = -mm c 4 ∧
    tri (x 1) (x 3) (x 4) = -mm c 1 ∧ tri (x 2) (x 3) (x 4) = c 3 := by
  obtain ⟨-, R, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨e0, e1, e2⟩⟩ := P
  have r0 : c 0 ^ 2 + (c 2 * c 3) ^ 2 = 1 := R 0
  have r1 : c 1 ^ 2 + (c 3 * c 4) ^ 2 = 1 := R 1
  have r2 : c 2 ^ 2 + (c 4 * c 0) ^ 2 = 1 := R 2
  have r3 : c 3 ^ 2 + (c 0 * c 1) ^ 2 = 1 := R 3
  have r4 : c 4 ^ 2 + (c 1 * c 2) ^ 2 = 1 := R 4
  have m0 : mm c 0 = c 4 * c 0 * c 1 := rfl
  have m1 : mm c 1 = c 0 * c 1 * c 2 := rfl
  have m2 : mm c 2 = c 1 * c 2 * c 3 := rfl
  have m3 : mm c 3 = c 2 * c 3 * c 4 := rfl
  have m4 : mm c 4 = c 3 * c 4 * c 0 := rfl
  simp only [tri, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2, e0, e1, e2, m0, m1, m2, m3, m4]
  refine ⟨by ring, by ring, by ring, by ring, by ring, ?_, ?_, by ring, by ring, ?_⟩
  · linear_combination c 4 * r0
  · linear_combination c 2 * r1
  · linear_combination c 3 * c 4 ^ 2 * r0 + c 3 * r4

lemma Pent.inner (P : Pent c x) : ⟪x 0, x 2⟫_ℝ = c 3 * c 4 ∧ ⟪x 1, x 3⟫_ℝ = c 4 * c 0 ∧ ⟪x 2, x 4⟫_ℝ = c 0 * c 1 ∧ ⟪x 3, x 0⟫_ℝ = c 1 * c 2 ∧ ⟪x 4, x 1⟫_ℝ = c 2 * c 3 ∧
    ⟪x 0, x 1⟫_ℝ = 0 ∧ ⟪x 1, x 2⟫_ℝ = 0 ∧ ⟪x 2, x 3⟫_ℝ = 0 ∧ ⟪x 3, x 4⟫_ℝ = 0 ∧ ⟪x 4, x 0⟫_ℝ = 0 ∧ ∀ i, ‖x i‖ = 1 := by
  obtain ⟨-, R, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨e0, e1, e2⟩⟩ := P
  have r0 : c 0 ^ 2 + (c 2 * c 3) ^ 2 = 1 := R 0
  have r1 : c 1 ^ 2 + (c 3 * c 4) ^ 2 = 1 := R 1
  have r2 : c 2 ^ 2 + (c 4 * c 0) ^ 2 = 1 := R 2
  have r3 : c 3 ^ 2 + (c 0 * c 1) ^ 2 = 1 := R 3
  have r4 : c 4 ^ 2 + (c 1 * c 2) ^ 2 = 1 := R 4
  simp only [inn, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2, e0, e1, e2]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, fun i => ?_⟩
  rw [unit_iff]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2, e0, e1, e2]
  · ring
  · ring
  · linear_combination r1
  · linear_combination r2 + c 2 ^ 2 * r1
  · linear_combination r0
end

set_option maxHeartbeats 1000000 in
/-- The shape exists: axes along `x 0`, `x 1`. -/
theorem exists_pent {x : Fin 5 → E} (hu : ∀ i, ‖x i‖ = 1) (ho : ∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) (hp : ∀ i, 0 < ⟪x i, x (i + 2)⟫_ℝ) :
    ∃ (L : E ≃ₗᵢ[ℝ] E) (c : Fin 5 → ℝ), Pent c fun i => L (x i) := by
  -- the axes
  obtain ⟨n, F⟩ : ∃ n : E, Frame (x 0) (x 1) n ∧ 0 < ⟪x 2, n⟫_ℝ := by
    obtain ⟨f, g, F, H⟩ := frame_e (hu 0)
    have a0 := (unit_iff _).1 (hu 0)
    have a1 := (unit_iff _).1 (hu 1)
    have h01 := ho 0
    rw [zero_add, inn] at h01
    let n : E := !₂[x 0 1 * x 1 2 - x 0 2 * x 1 1, x 0 2 * x 1 0 - x 0 0 * x 1 2, x 0 0 * x 1 1 - x 0 1 * x 1 0]
    have n0 : n 0 = x 0 1 * x 1 2 - x 0 2 * x 1 1 := rfl
    have n1 : n 1 = x 0 2 * x 1 0 - x 0 0 * x 1 2 := rfl
    have n2 : n 2 = x 0 0 * x 1 1 - x 0 1 * x 1 0 := rfl
    have Fn : Frame (x 0) (x 1) n := ⟨hu 0, hu 1, by
        rw [unit_iff, n0, n1, n2]
        linear_combination (x 1 0 ^ 2 + x 1 1 ^ 2 + x 1 2 ^ 2) * a0 + a1 - (x 0 0 * x 1 0 + x 0 1 * x 1 1 + x 0 2 * x 1 2) * h01,
      by rw [inn]; exact h01, by rw [inn, n0, n1, n2]; ring, by rw [inn, n0, n1, n2]; ring⟩
    have ne : ⟪x 2, n⟫_ℝ ≠ 0 := fun h0 => by
      -- then `x 2 = x 0`, but `x 3` is orthogonal to `x 2` and not to `x 0`
      obtain ⟨B, b0, b1, b2⟩ := BowtieWings.exists_basis Fn
      have e := B.sum_inner_mul_inner (x 2) (x 3)
      have i12 : ⟪x 1, x 2⟫_ℝ = 0 := ho 1
      have i23 : ⟪x 2, x 3⟫_ℝ = 0 := ho 2
      rw [Fin.sum_univ_three, b0, b1, b2, h0, real_inner_comm (x 1) (x 2), i12, i23, real_inner_comm (x 0) (x 2)] at e
      have p1 := hp 0
      have p2 := hp 3
      rw [show (3 : Fin 5) + 2 = 0 from rfl, real_inner_comm] at p2
      rw [zero_add] at p1
      have := mul_pos p1 p2
      nlinarith
    rcases lt_or_gt_of_ne ne with h | h
    · refine ⟨-n, ⟨hu 0, hu 1, by rw [norm_neg]; exact Fn.nc, Fn.ab, by rw [inner_neg_right, Fn.ac, neg_zero], by rw [inner_neg_right, Fn.bc, neg_zero]⟩, ?_⟩
      rw [inner_neg_right]; linarith
    · exact ⟨n, Fn, h⟩
  obtain ⟨F, z2⟩ := F
  obtain ⟨B, b0, b1, b2⟩ := BowtieWings.exists_basis F
  have co : ∀ (p : E) (i : Fin 3), B.repr p i = ⟪p, B i⟫_ℝ := fun p i => by rw [B.repr_apply_apply, real_inner_comm]
  have i01 : ⟪x 0, x 1⟫_ℝ = 0 := ho 0
  have i12 : ⟪x 1, x 2⟫_ℝ = 0 := ho 1
  have i23 : ⟪x 2, x 3⟫_ℝ = 0 := ho 2
  have i34 : ⟪x 3, x 4⟫_ℝ = 0 := ho 3
  have i40 : ⟪x 4, x 0⟫_ℝ = 0 := ho 4
  have p02 : 0 < ⟪x 2, x 0⟫_ℝ := by rw [real_inner_comm]; exact hp 0
  have p13 : 0 < ⟪x 3, x 1⟫_ℝ := by rw [real_inner_comm]; exact hp 1
  have p30 : 0 < ⟪x 3, x 0⟫_ℝ := hp 3
  have p41 : 0 < ⟪x 4, x 1⟫_ℝ := hp 4
  have par := fun u v : E => B.sum_inner_mul_inner u v
  simp only [Fin.sum_univ_three, b0, b1, b2] at par
  have q : ∀ u v : E, ⟪u, x 0⟫_ℝ * ⟪v, x 0⟫_ℝ + ⟪u, x 1⟫_ℝ * ⟪v, x 1⟫_ℝ + ⟪u, n⟫_ℝ * ⟪v, n⟫_ℝ = ⟪u, v⟫_ℝ := fun u v => by
    rw [← par u v, real_inner_comm v (x 0), real_inner_comm v (x 1), real_inner_comm v n]
  have q23 := q (x 2) (x 3)
  have q34 := q (x 3) (x 4)
  have q22 := q (x 2) (x 2)
  have q33 := q (x 3) (x 3)
  have q44 := q (x 4) (x 4)
  rw [real_inner_self_eq_norm_sq, hu, one_pow] at q22 q33 q44
  rw [real_inner_comm (x 1) (x 2), i12] at q23 q22
  rw [i40] at q34 q44
  rw [i23] at q23
  rw [i34] at q34
  generalize hy1 : ⟪x 2, x 0⟫_ℝ = β at *
  generalize hz2 : ⟪x 2, n⟫_ℝ = β' at *
  generalize h30 : ⟪x 3, x 0⟫_ℝ = u at *
  generalize h31 : ⟪x 3, x 1⟫_ℝ = v at *
  generalize h3n : ⟪x 3, n⟫_ℝ = w at *
  generalize h41 : ⟪x 4, x 1⟫_ℝ = α at *
  generalize h4n : ⟪x 4, n⟫_ℝ = α' at *
  have w0 : w < 0 := by nlinarith [mul_pos p02 p30]
  have a0 : 0 < α' := by nlinarith [mul_pos p13 p41]
  have dd : 0 < 1 - α' ^ 2 * β' ^ 2 := by nlinarith [mul_pos p02 p02, mul_pos p41 p41, mul_pos (mul_pos p02 p02) (mul_pos a0 a0)]
  set δ := √(1 - α' ^ 2 * β' ^ 2) with hδ
  have d0 : 0 < δ := Real.sqrt_pos.2 dd
  have d2 : δ ^ 2 = 1 - α' ^ 2 * β' ^ 2 := Real.sq_sqrt dd.le
  -- the height of `x 3`
  have hw : w * δ = -(α * β) := by
    have h1 : (w * δ) ^ 2 = (α * β) ^ 2 := by
      have e1 : u * β = -(β' * w) := by linarith
      have e2 : v * α = -(w * α') := by linarith
      have e3 : (u * β) ^ 2 * α ^ 2 + (v * α) ^ 2 * β ^ 2 + w ^ 2 * α ^ 2 * β ^ 2 = α ^ 2 * β ^ 2 := by linear_combination α ^ 2 * β ^ 2 * q33
      rw [e1, e2] at e3
      rw [mul_pow, d2]
      linear_combination e3 - w ^ 2 * q44 - w ^ 2 * (α ^ 2 + α' ^ 2) * q22
    have h2 : (w * δ - α * β) * (w * δ + α * β) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h | h
    · linarith [mul_pos p41 p02, mul_neg_of_neg_of_pos w0 d0]
    · linarith
  have eu : u = β' * (α / δ) := by
    rw [← mul_div_assoc, eq_div_iff d0.ne']
    have : β * (u * δ) = β * (β' * α) := by linear_combination δ * q23 - β' * hw
    exact mul_left_cancel₀ p02.ne' this
  have ev : v = α' * (β / δ) := by
    rw [← mul_div_assoc, eq_div_iff d0.ne']
    have : α * (v * δ) = α * (α' * β) := by linear_combination δ * q34 - α' * hw
    exact mul_left_cancel₀ p41.ne' this
  have cx : ∀ (i : Fin 5) (j : Fin 3), (B.repr (x i)) j = ⟪x i, B j⟫_ℝ := fun i j => co _ _
  have x00 : ⟪x 0, x 0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have x11 : ⟪x 1, x 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have x10 : ⟪x 1, x 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact i01
  have x21 : ⟪x 2, x 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact i12
  refine ⟨B.repr, ![α', β', α / δ, δ, β / δ], ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · fin_cases i
    exacts [a0, z2, div_pos p41 d0, d0, div_pos p02 d0]
  · have c23 : α / δ * δ = α := by field_simp
    have c34 : δ * (β / δ) = β := by field_simp
    fin_cases i
    · show α' ^ 2 + (α / δ * δ) ^ 2 = 1; rw [c23]; linarith
    · show β' ^ 2 + (δ * (β / δ)) ^ 2 = 1; rw [c34]; linarith
    · show (α / δ) ^ 2 + (β / δ * α') ^ 2 = 1
      rw [div_pow, div_mul_eq_mul_div, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), d2]
      linear_combination q44 + α' ^ 2 * q22
    · show δ ^ 2 + (α' * β') ^ 2 = 1; rw [d2]; ring
    · show (β / δ) ^ 2 + (β' * (α / δ)) ^ 2 = 1
      rw [div_pow, ← mul_div_assoc, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), d2]
      linear_combination q22 + β' ^ 2 * q44
  · simp only [cx, b0, b1, b2]; exact ⟨x00, i01, F.ac⟩
  · simp only [cx, b0, b1, b2]; exact ⟨x10, x11, F.bc⟩
  · simp only [cx, b0, b1, b2]; refine ⟨?_, x21, hz2⟩
    rw [hy1]; show β = δ * (β / δ); field_simp
  · simp only [cx, b0, b1, b2]; refine ⟨h30.trans eu, h31.trans ev, h3n.trans ?_⟩
    show w = -(α / δ * δ * (β / δ)); rw [eq_neg_iff_add_eq_zero]; field_simp; linarith
  · simp only [cx, b0, b1, b2]; refine ⟨i40, h41.trans ?_, h4n⟩
    show α = α / δ * δ; field_simp

end TwentyFiveExtra
