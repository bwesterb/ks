import TwoTerminals.Statement
import SevenApart.Pairs

/-!
# The hand proofs of 027f: vectors

All vectors are unit vectors.  `through`: expansion of a product in a base, formula (1) of the text.  `caseTwo`: two bases, `1/3`.
`caseA`, `caseB`, `caseC`: the three cases for three bases.  `caseD`, `caseE`: the two cases for four bases.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenApart (expand third_bound)

namespace TwoTerminals

theorem one_of {a : E} (h : ‖a‖ = 1) : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h]; norm_num

/-- Three pairwise orthogonal unit vectors. -/
structure Base (a b c : E) : Prop where
  a1 : ‖a‖ = 1
  b1 : ‖b‖ = 1
  c1 : ‖c‖ = 1
  ab : ⟪a, b⟫_ℝ = 0
  ac : ⟪a, c⟫_ℝ = 0
  bc : ⟪b, c⟫_ℝ = 0

theorem Base.inner {a b c : E} (B : Base a b c) (u w : E) :
    ⟪u, w⟫_ℝ = ⟪u, a⟫_ℝ * ⟪w, a⟫_ℝ + ⟪u, b⟫_ℝ * ⟪w, b⟫_ℝ + ⟪u, c⟫_ℝ * ⟪w, c⟫_ℝ := by
  conv_lhs => rw [expand B.a1 B.b1 B.c1 B.ab B.ac B.bc w]
  simp only [inner_add_right, real_inner_smul_right]; ring

/-- Formula (1): `u` rules out `a`, `w` rules out `b`: `u·w = (u·c)(w·c)`. -/
theorem through {a b c u w : E} (B : Base a b c) (hu : ⟪u, a⟫_ℝ = 0) (hw : ⟪w, b⟫_ℝ = 0) :
    ⟪u, w⟫_ℝ = ⟪u, c⟫_ℝ * ⟪w, c⟫_ℝ := by
  rw [B.inner u w, hu, hw]; ring

/-- The planar vector of `z` for the pole `x`: `z = (x·z)(x + planar)`. -/
noncomputable def pl (x z : E) : E := (⟪x, z⟫_ℝ)⁻¹ • z - x

theorem pl_pole {x z : E} (hx : ‖x‖ = 1) (h : ⟪x, z⟫_ℝ ≠ 0) : ⟪x, pl x z⟫_ℝ = 0 := by
  unfold pl; rw [inner_sub_right, real_inner_smul_right, one_of hx, inv_mul_cancel₀ h, sub_self]

theorem pl_spec {x z : E} (h : ⟪x, z⟫_ℝ ≠ 0) : z = ⟪x, z⟫_ℝ • (x + pl x z) := by
  unfold pl; rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- Products in terms of planar vectors. -/
theorem pl_inner {x z w : E} (hx : ‖x‖ = 1) (hz : ⟪x, z⟫_ℝ ≠ 0) (hw : ⟪x, w⟫_ℝ ≠ 0) :
    ⟪z, w⟫_ℝ = ⟪x, z⟫_ℝ * ⟪x, w⟫_ℝ * (1 + ⟪pl x z, pl x w⟫_ℝ) := by
  have h1 := pl_pole hx hz
  have h2 := pl_pole hx hw
  conv_lhs => rw [pl_spec hz, pl_spec hw]
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, inner_add_right, one_of hx, h2,
    real_inner_comm x (pl x z), h1]
  ring

theorem pl_sq {x z : E} (hx : ‖x‖ = 1) (hz1 : ‖z‖ = 1) (hz : ⟪x, z⟫_ℝ ≠ 0) : ⟪x, z⟫_ℝ ^ 2 * (1 + ⟪pl x z, pl x z⟫_ℝ) = 1 := by
  have := pl_inner hx hz hz
  rw [one_of hz1] at this; linarith

/-- `x·y = (x·z)(y·z)`: the planar vector of `z` is a projection of that of `y`. -/
theorem pl_proj {x y z : E} (hx : ‖x‖ = 1) (hz1 : ‖z‖ = 1) (hy : ⟪x, y⟫_ℝ ≠ 0) (h : ⟪x, y⟫_ℝ = ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ) :
    ⟪pl x y, pl x z⟫_ℝ = ⟪pl x z, pl x z⟫_ℝ := by
  have hz : ⟪x, z⟫_ℝ ≠ 0 := fun h0 => hy (by rw [h, h0, zero_mul])
  have h1 := pl_sq hx hz1 hz
  have h2 := pl_inner hx hy hz
  rw [h2] at h
  have h3 : ⟪x, y⟫_ℝ * 1 = ⟪x, y⟫_ℝ * (⟪x, z⟫_ℝ ^ 2 * (1 + ⟪pl x y, pl x z⟫_ℝ)) := by linear_combination h
  have h4 := mul_left_cancel₀ hy h3
  have h5 : ⟪x, z⟫_ℝ ^ 2 * (1 + ⟪pl x y, pl x z⟫_ℝ) = ⟪x, z⟫_ℝ ^ 2 * (1 + ⟪pl x z, pl x z⟫_ℝ) := by rw [h1, ← h4]
  linarith [mul_left_cancel₀ (pow_ne_zero 2 hz) h5]

/-- A projection lies on the circle with diameter `Y`. -/
theorem circle {Y Z : E} (h : ⟪Y, Z⟫_ℝ = ⟪Z, Z⟫_ℝ) : ‖(2 : ℝ) • Z - Y‖ = ‖Y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm Y Z]
  rw [h]; ring

/-- A base blocked by the pole `x` and by `z`, `w`: `(Z·e)(W·e) = -1` for a unit vector `e`. -/
theorem blocked_pole {x z w a b c : E} (hx : ‖x‖ = 1) (B : Base a b c) (ha : ⟪x, a⟫_ℝ = 0) (hb : ⟪z, b⟫_ℝ = 0) (hc : ⟪w, c⟫_ℝ = 0)
    (hz : ⟪x, z⟫_ℝ ≠ 0) (hw : ⟪x, w⟫_ℝ ≠ 0) : ∃ e : E, ‖e‖ = 1 ∧ ⟪pl x z, e⟫_ℝ * ⟪pl x w, e⟫_ℝ = -1 := by
  set β := ⟪x, b⟫_ℝ with hβ
  set γ := ⟪x, c⟫_ℝ with hγ
  have s1 : β ^ 2 + γ ^ 2 = 1 := by have := B.inner x x; rw [one_of hx, ha] at this; linarith
  -- products with the base
  have zb : ⟪pl x z, b⟫_ℝ = -β := by unfold pl; rw [inner_sub_left, real_inner_smul_left, hb]; ring
  have wc : ⟪pl x w, c⟫_ℝ = -γ := by unfold pl; rw [inner_sub_left, real_inner_smul_left, hc]; ring
  have zx : β * ⟪pl x z, b⟫_ℝ + γ * ⟪pl x z, c⟫_ℝ = 0 := by
    have := B.inner x (pl x z); rw [pl_pole hx hz, ha] at this; linarith
  have wx : β * ⟪pl x w, b⟫_ℝ + γ * ⟪pl x w, c⟫_ℝ = 0 := by
    have := B.inner x (pl x w); rw [pl_pole hx hw, ha] at this; linarith
  rw [zb] at zx; rw [wc] at wx
  have b0 : β ≠ 0 := by
    intro h; rw [h] at zx wx s1
    have : γ * γ = 0 := by linarith
    nlinarith
  have g0 : γ ≠ 0 := by
    intro h; rw [h] at zx wx s1
    have : β * β = 0 := by linarith
    nlinarith
  refine ⟨β • c - γ • b, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, one_of B.b1, one_of B.c1, B.bc,
      real_inner_comm b c]
    linarith
  · simp only [inner_sub_right, real_inner_smul_right]
    rw [zb, wc]
    have e1 : γ * ⟪pl x z, c⟫_ℝ = β * β := by linarith
    have e2 : β * ⟪pl x w, b⟫_ℝ = γ * γ := by linarith
    have : (β * γ) * ((β * ⟪pl x z, c⟫_ℝ - γ * -β) * (β * -γ - γ * ⟪pl x w, b⟫_ℝ)) = (β * γ) * -1 := by
      have k1 : γ * (β * ⟪pl x z, c⟫_ℝ - γ * -β) = β := by linear_combination β * e1 + β * s1
      have k2 : β * (β * -γ - γ * ⟪pl x w, b⟫_ℝ) = -γ := by linear_combination -γ * e2 - γ * s1
      linear_combination (β * (β * -γ - γ * ⟪pl x w, b⟫_ℝ)) * k1 + β * k2
    exact mul_left_cancel₀ (mul_ne_zero b0 g0) this

/-- **Two bases** (`01-012`): Clifton's bound. -/
theorem caseTwo {x y a b z a' b' c' : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (B : Base a b z) (B' : Base a' b' c')
    (h1 : ⟪x, a⟫_ℝ = 0) (h2 : ⟪y, b⟫_ℝ = 0) (h3 : ⟪x, a'⟫_ℝ = 0) (h4 : ⟪y, b'⟫_ℝ = 0) (h5 : ⟪z, c'⟫_ℝ = 0) : |⟪x, y⟫_ℝ| ≤ 1 / 3 :=
  third_bound hx hy B.c1 B'.c1 h5 (through B h1 h2) (through B' h3 h4)

/-- **Three bases, first case** (`01-01-023`): `5 (x·y)² ≤ 1`. -/
theorem caseA {x y a₁ b₁ z a₂ b₂ w a b c : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (B₁ : Base a₁ b₁ z) (B₂ : Base a₂ b₂ w) (B : Base a b c)
    (h1 : ⟪x, a₁⟫_ℝ = 0) (h2 : ⟪y, b₁⟫_ℝ = 0) (h3 : ⟪x, a₂⟫_ℝ = 0) (h4 : ⟪y, b₂⟫_ℝ = 0) (h5 : ⟪x, a⟫_ℝ = 0) (h6 : ⟪z, b⟫_ℝ = 0)
    (h7 : ⟪w, c⟫_ℝ = 0) : 5 * ⟪x, y⟫_ℝ ^ 2 ≤ 1 := by
  by_cases h0 : ⟪x, y⟫_ℝ = 0
  · rw [h0]; norm_num
  have e1 := through B₁ h1 h2
  have e2 := through B₂ h3 h4
  have z0 : ⟪x, z⟫_ℝ ≠ 0 := fun h => h0 (by rw [e1, h, zero_mul])
  have w0 : ⟪x, w⟫_ℝ ≠ 0 := fun h => h0 (by rw [e2, h, zero_mul])
  obtain ⟨e, he, hp⟩ := blocked_pole hx B h5 h6 h7 z0 w0
  have c1 := circle (pl_proj hx B₁.c1 h0 e1)
  have c2 := circle (pl_proj hx B₂.c1 h0 e2)
  set Y := pl x y
  set Z := pl x z
  set W := pl x w
  have d1 : (2 : ℝ) * (⟪Z, e⟫_ℝ - ⟪W, e⟫_ℝ) = ⟪(2 : ℝ) • Z - Y, e⟫_ℝ - ⟪(2 : ℝ) • W - Y, e⟫_ℝ := by
    simp only [inner_sub_left, real_inner_smul_left]; ring
  have i1 := abs_le.1 (abs_real_inner_le_norm ((2 : ℝ) • Z - Y) e)
  have i2 := abs_le.1 (abs_real_inner_le_norm ((2 : ℝ) • W - Y) e)
  rw [c1, he, mul_one] at i1
  rw [c2, he, mul_one] at i2
  have q1 : 4 ≤ (⟪Z, e⟫_ℝ - ⟪W, e⟫_ℝ) ^ 2 := by nlinarith [sq_nonneg (⟪Z, e⟫_ℝ + ⟪W, e⟫_ℝ)]
  have q2 : (⟪Z, e⟫_ℝ - ⟪W, e⟫_ℝ) ^ 2 ≤ ‖Y‖ ^ 2 := by
    rw [← sq_abs (⟪Z, e⟫_ℝ - ⟪W, e⟫_ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2
  have q3 := pl_sq hx hy h0
  rw [real_inner_self_eq_norm_sq] at q3
  nlinarith [sq_nonneg ⟪x, y⟫_ℝ]

/-- **Three bases, second case** (`01-02-023`): `|x·y| ≤ 1/3`. -/
theorem caseB {x y a₁ b₁ z a₂ b₂ w a b c : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (B₁ : Base a₁ b₁ z) (B₂ : Base a₂ b₂ w) (B : Base a b c)
    (h1 : ⟪x, a₁⟫_ℝ = 0) (h2 : ⟪y, b₁⟫_ℝ = 0) (h3 : ⟪x, a₂⟫_ℝ = 0) (h4 : ⟪z, b₂⟫_ℝ = 0) (h5 : ⟪x, a⟫_ℝ = 0) (h6 : ⟪z, b⟫_ℝ = 0)
    (h7 : ⟪w, c⟫_ℝ = 0) : |⟪x, y⟫_ℝ| ≤ 1 / 3 := by
  have k := caseTwo hx B₁.c1 B₂ B h3 h4 h5 h6 h7
  have l : |⟪y, z⟫_ℝ| ≤ 1 := by have := abs_real_inner_le_norm y z; rwa [hy, B₁.c1, mul_one] at this
  rw [through B₁ h1 h2, abs_mul]
  nlinarith [abs_nonneg ⟪x, z⟫_ℝ, abs_nonneg ⟪y, z⟫_ℝ]

/-- `2 (Y·e)(W·e) ≥ Y·W - |Y||W|` for a unit vector `e`. -/
theorem prod_ge (Y W e : E) (he : ‖e‖ = 1) : ⟪Y, W⟫_ℝ - ‖Y‖ * ‖W‖ ≤ 2 * (⟪Y, e⟫_ℝ * ⟪W, e⟫_ℝ) := by
  rcases (mul_nonneg (norm_nonneg Y) (norm_nonneg W)).eq_or_lt with h | h
  · have : Y = 0 ∨ W = 0 := by
      rcases mul_eq_zero.1 h.symm with h | h
      · exact Or.inl (norm_eq_zero.1 h)
      · exact Or.inr (norm_eq_zero.1 h)
    rcases this with rfl | rfl <;> simp
  have h1 := sq_nonneg (‖W‖ * ⟪Y, e⟫_ℝ + ‖Y‖ * ⟪W, e⟫_ℝ)
  have h2 : (‖W‖ * ⟪Y, e⟫_ℝ - ‖Y‖ * ⟪W, e⟫_ℝ) ^ 2 ≤ 2 * (‖Y‖ * ‖W‖) * (‖Y‖ * ‖W‖ - ⟪Y, W⟫_ℝ) := by
    have e1 : ‖W‖ * ⟪Y, e⟫_ℝ - ‖Y‖ * ⟪W, e⟫_ℝ = ⟪‖W‖ • Y - ‖Y‖ • W, e⟫_ℝ := by
      simp only [inner_sub_left, real_inner_smul_left]
    have e2 : ‖‖W‖ • Y - ‖Y‖ • W‖ ^ 2 = 2 * (‖Y‖ * ‖W‖) * (‖Y‖ * ‖W‖ - ⟪Y, W⟫_ℝ) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm Y W]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    rw [e1, ← e2, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have := abs_real_inner_le_norm (‖W‖ • Y - ‖Y‖ • W) e
    rwa [he, mul_one] at this
  have h3 : (‖Y‖ * ‖W‖) * (⟪Y, W⟫_ℝ - ‖Y‖ * ‖W‖) ≤ (‖Y‖ * ‖W‖) * (2 * (⟪Y, e⟫_ℝ * ⟪W, e⟫_ℝ)) := by nlinarith
  exact le_of_mul_le_mul_left h3 h

/-- **Three bases, third case** (`01-02-123`): `|x·y| ≤ 3/7`. -/
theorem caseC {x y a₁ b₁ z a₂ b₂ w a b c : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (B₁ : Base a₁ b₁ z) (B₂ : Base a₂ b₂ w) (B : Base a b c)
    (h1 : ⟪x, a₁⟫_ℝ = 0) (h2 : ⟪y, b₁⟫_ℝ = 0) (h3 : ⟪x, a₂⟫_ℝ = 0) (h4 : ⟪z, b₂⟫_ℝ = 0) (h5 : ⟪y, a⟫_ℝ = 0) (h6 : ⟪z, b⟫_ℝ = 0)
    (h7 : ⟪w, c⟫_ℝ = 0) : |⟪x, y⟫_ℝ| ≤ 3 / 7 := by
  by_cases h0 : ⟪x, y⟫_ℝ = 0
  · rw [h0]; norm_num
  have e1 := through B₁ h1 h2
  have e2 := through B₂ h3 h4
  have z1 := B₁.c1
  have x0 : ⟪z, x⟫_ℝ ≠ 0 := fun h => h0 (by rw [e1, real_inner_comm z x, h, zero_mul])
  have y0 : ⟪z, y⟫_ℝ ≠ 0 := fun h => h0 (by rw [e1, real_inner_comm z y, h, mul_zero])
  have w0 : ⟪z, w⟫_ℝ ≠ 0 := fun h => x0 (by rw [real_inner_comm, e2, h, mul_zero])
  have B' : Base b a c := ⟨B.b1, B.a1, B.c1, by rw [real_inner_comm]; exact B.ab, B.bc, B.ac⟩
  obtain ⟨e, he, hp⟩ := blocked_pole z1 B' h6 h5 h7 y0 w0
  have c1 := circle (pl_proj z1 B₂.c1 x0 (by rw [real_inner_comm, e2]; ring))
  have xy := pl_inner z1 x0 y0
  have q := prod_ge (pl z y) (pl z w) e he
  have sx := pl_sq z1 hx x0
  have sy := pl_sq z1 hy y0
  rw [real_inner_self_eq_norm_sq] at sx sy
  have o : ⟪pl z x, pl z y⟫_ℝ = 0 := by
    rw [e1, real_inner_comm z x, real_inner_comm z y] at xy
    have : ⟪z, x⟫_ℝ * ⟪z, y⟫_ℝ * ⟪pl z x, pl z y⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero x0 y0)
  set X := pl z x
  set Y := pl z y
  set W := pl z w
  -- `|W| ≤ |X|` and `|Y·W| ≤ |X||Y|/2`
  have w1 : ‖W‖ ≤ ‖X‖ := by
    have : ‖(2 : ℝ) • W‖ ≤ ‖(2 : ℝ) • W - X‖ + ‖X‖ := by simpa using norm_add_le ((2 : ℝ) • W - X) X
    rw [c1, norm_smul] at this
    norm_num at this; linarith
  have w2 : -(‖Y‖ * ‖X‖) ≤ 2 * ⟪Y, W⟫_ℝ := by
    have k := (abs_le.1 (abs_real_inner_le_norm Y ((2 : ℝ) • W - X))).1
    rw [c1, inner_sub_right, real_inner_smul_right, real_inner_comm X Y, o] at k
    linarith
  rw [hp] at q
  have w3 : ‖Y‖ * ‖W‖ ≤ ‖Y‖ * ‖X‖ := mul_le_mul_of_nonneg_left w1 (norm_nonneg _)
  have big : 4 / 3 ≤ ‖X‖ * ‖Y‖ := by nlinarith
  rw [e1, real_inner_comm z x, real_inner_comm z y]
  set σ := ⟪z, x⟫_ℝ
  set τ := ⟪z, y⟫_ℝ
  have fin : (σ * τ) ^ 2 * (1 + ‖X‖ * ‖Y‖) ^ 2 ≤ 1 := by
    have : (σ * τ) ^ 2 * ((1 + ‖X‖ ^ 2) * (1 + ‖Y‖ ^ 2)) = 1 := by
      calc _ = (σ ^ 2 * (1 + ‖X‖ ^ 2)) * (τ ^ 2 * (1 + ‖Y‖ ^ 2)) := by ring
        _ = 1 := by rw [sx, sy]; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]) (sq_nonneg _)
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have : (7 / 3) ^ 2 ≤ (1 + ‖X‖ * ‖Y‖) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith [sq_nonneg (σ * τ)]

end TwoTerminals
