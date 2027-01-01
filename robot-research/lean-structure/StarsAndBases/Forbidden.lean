import StarsAndBases.Slots

/-! # A forbidden slot (091j, sections 1 and 4) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles

namespace StarsAndBases

variable {X U V f g : E}

/-- **Individually forbidden** (the inequality `h² ≤ -p u v` that follows from `h² = -pᵐ u v`), for a unit vector `g` that is not at a right angle to `X`. -/
def Bad (X U V g : E) : Prop := Forb ⟪U, V⟫_ℝ ⟪X, g⟫_ℝ ⟪U, g⟫_ℝ ⟪V, g⟫_ℝ

theorem bad_of (S : Setup X U V f) (ng : ‖g‖ = 1) (h0 : ⟪X, g⟫_ℝ ≠ 0) (h : ⟪X, g⟫_ℝ ^ 2 ≤ -(⟪U, V⟫_ℝ * (⟪U, g⟫_ℝ * ⟪V, g⟫_ℝ))) : Bad X U V g := by
  refine ⟨h0, ?_, h⟩
  have := plane_inner S.nX S.nU S.nV S.XU S.XV g g
  rw [inner_self_one ng] at this; linarith

/-- **A base has at most one forbidden slot**: the component along `U - V` is above 1/2. -/
theorem one_bad (S : Setup X U V f) {g g' : E} (ng : ‖g‖ = 1) (ng' : ‖g'‖ = 1) (o : ⟪g, g'⟫_ℝ = 0) (b : Bad X U V g) (b' : Bad X U V g') : False := by
  have UU := inner_self_one S.nU; have VV := inner_self_one S.nV
  have half : ∀ {g : E}, Bad X U V g → (1 - ⟪U, V⟫_ℝ) < ⟪U - V, g⟫_ℝ ^ 2 := by
    intro g b
    have p0 := S.p0; have p1 := S.p1
    have r := b.rel; have l := b.le; have uv := b.uv p0
    rw [inner_sub_left]
    have hh : 0 < ⟪X, g⟫_ℝ ^ 2 := by have := abs_pos.2 b.h0; rw [← sq_abs]; positivity
    generalize ⟪U, V⟫_ℝ = p at *; generalize ⟪X, g⟫_ℝ = h at *; generalize ⟪U, g⟫_ℝ = u at *; generalize ⟪V, g⟫_ℝ = v at *
    have pp : 0 < p := by
      rcases p0.eq_or_lt with rfl | h
      · nlinarith
      · exact h
    have e1 : (1 + p) * (u - v) ^ 2 + (1 - p) * (u + v) ^ 2 = 2 * (1 - p ^ 2) * (1 - h ^ 2) := by linear_combination 2 * r
    -- `(1-p)(u+v)² + 2(1-p²)h² < (1+p)(u-v)²`
    have q1 : 0 < u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u + v)]
    have e2 : (1 - p) * (u + v) ^ 2 + 2 * (1 - p ^ 2) * h ^ 2 < (1 + p) * (u - v) ^ 2 := by
      have : (1 - p ^ 2) * h ^ 2 ≤ 1 * (-(p * (u * v))) := mul_le_mul (by nlinarith) l hh.le zero_le_one
      nlinarith [mul_pos pp q1]
    have : (1 + p) * (1 - p) < (1 + p) * (u - v) ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have n0 : ⟪U - V, U - V⟫_ℝ = 2 * (1 - ⟪U, V⟫_ℝ) := by
    simp only [inner_sub_left, inner_sub_right, UU, VV, real_inner_comm U V]; ring
  have bs := SevenApart.bessel_two (v := U - V) ng ng' o
  rw [← real_inner_self_eq_norm_sq, n0] at bs
  linarith [half b, half b']

/-- The six vectors have squared norm at most 3 and product 1 with `X`. -/
theorem Setup.norms (S : Setup X U V f) (i : Fin 6) : ⟪gen X U V f i, gen X U V f i⟫_ℝ ≤ 3 := by
  have := (S.low 0 i).2
  have R := S.rel; have R' := R.symm
  have s2 := R.s2; have t2 := R'.s2; have ff := S.ff
  have p2 : ⟪U, V⟫_ℝ ^ 2 ≤ 1 := by nlinarith [S.p0, S.p1]
  have ps : ⟪U, V⟫_ℝ ^ 2 * ⟪U, f⟫_ℝ ^ 2 ≤ 1 * ⟪U, f⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right p2 (sq_nonneg _)
  have pt : ⟪U, V⟫_ℝ ^ 2 * ⟪V, f⟫_ℝ ^ 2 ≤ 1 * ⟪V, f⟫_ℝ ^ 2 := mul_le_mul_of_nonneg_right p2 (sq_nonneg _)
  rw [S.table i i]
  fin_cases i
  · change (1 : ℝ) ≤ 3; norm_num
  · exact ff
  · change 1 + ⟪U, f⟫_ℝ ^ 2 ≤ 3; linarith
  · change 1 + ⟪V, f⟫_ℝ ^ 2 ≤ 3; linarith
  · change 1 + ⟪U, V⟫_ℝ ^ 2 * ⟪U, f⟫_ℝ ^ 2 ≤ 3; linarith
  · change 1 + ⟪U, V⟫_ℝ ^ 2 * ⟪V, f⟫_ℝ ^ 2 ≤ 3; linarith

theorem Setup.Xgen (S : Setup X U V f) (i : Fin 6) : ⟪X, gen X U V f i⟫_ℝ = 1 := by
  have := S.table 0 i
  rw [show gen X U V f 0 = X from rfl] at this
  rw [this]; fin_cases i <;> rfl

theorem cs (ng : ‖g‖ = 1) (y : E) : ⟪g, y⟫_ℝ ^ 2 ≤ ⟪y, y⟫_ℝ := by
  have := abs_real_inner_le_norm g y
  rw [ng, one_mul] at this
  rw [real_inner_self_eq_norm_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- The projection of `X` and of one of the six vectors to the plane at a right angle to `g`. -/
theorem Setup.with_X (S : Setup X U V f) (ng : ‖g‖ = 1) (b : Bad X U V g) (i : Fin 6) : ⟪X, g⟫_ℝ * ⟪g, gen X U V f i⟫_ℝ < 1 := by
  have h9 := b.h9 S.p0 S.p1
  have k := (cs ng (gen X U V f i)).trans (S.norms i)
  have : (⟪X, g⟫_ℝ * ⟪g, gen X U V f i⟫_ℝ) ^ 2 ≤ 0.6 ^ 2 := by
    rw [mul_pow]; exact (mul_le_mul h9 k (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have := (abs_le.1 (abs_le_of_sq_le_sq this (by norm_num))).2
  norm_num at this; linarith

/-- **Section 4**: the projections of the six vectors to the plane at a right angle to a forbidden unit vector `g` have positive products. -/
theorem Setup.proj_pos (S : Setup X U V f) (ng : ‖g‖ = 1) (b : Bad X U V g) (i j : Fin 6) : ⟪g, gen X U V f i⟫_ℝ * ⟪g, gen X U V f j⟫_ℝ < ⟪gen X U V f i, gen X U V f j⟫_ℝ := by
  have p0 := S.p0; have p1 := S.p1
  have gg := inner_self_one ng; have XX := inner_self_one S.nX; have UU := inner_self_one S.nU; have VV := inner_self_one S.nV
  have uv := b.uv p0
  have h9 := b.h9 p0 p1
  by_cases st : 0 ≤ ⟪U, f⟫_ℝ * ⟪V, f⟫_ℝ
  · -- the vector `m = |v| U + |u| V`
    obtain ⟨α, β, α0, β0, ab⟩ : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α * ⟪U, g⟫_ℝ + β * ⟪V, g⟫_ℝ = 0 := by
      rcases mul_neg_iff.1 uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨-⟪V, g⟫_ℝ, ⟪U, g⟫_ℝ, by linarith, h1, by ring⟩
      · exact ⟨⟪V, g⟫_ℝ, -⟪U, g⟫_ℝ, h2, by linarith, by ring⟩
    obtain ⟨m, hm⟩ : ∃ m, m = α • U + β • V := ⟨_, rfl⟩
    have my : ∀ y, ⟪m, y⟫_ℝ = α * ⟪U, y⟫_ℝ + β * ⟪V, y⟫_ℝ := fun y => by rw [hm, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have mg : ⟪m, g⟫_ℝ = 0 := by rw [my]; exact ab
    have mX : ⟪m, X⟫_ℝ = 0 := by rw [my, sy S.XU, sy S.XV]; ring
    have m0 : m ≠ 0 := fun e => by
      have := my U
      rw [e, inner_zero_left, UU, real_inner_comm U V] at this
      have := mul_nonneg β0.le p0; linarith
    obtain ⟨k, hk⟩ : ∃ k, k = X - ⟪X, g⟫_ℝ • g := ⟨_, rfl⟩
    have ky : ∀ y, ⟪k, y⟫_ℝ = ⟪X, y⟫_ℝ - ⟪X, g⟫_ℝ * ⟪g, y⟫_ℝ := fun y => by rw [hk, inner_sub_left, real_inner_smul_left]
    have kpos : ∀ i, 0 < ⟪k, gen X U V f i⟫_ℝ := fun i => by rw [ky, S.Xgen]; linarith [S.with_X ng b i]
    have k0 : k ≠ 0 := fun e => by have := kpos 0; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
    have gk : ⟪g, k⟫_ℝ = 0 := by rw [real_inner_comm, ky, gg]; ring
    have km : ⟪k, m⟫_ℝ = 0 := by rw [ky, sy mX, sy mg]; ring
    have F : IsFrame g (nz k) (nz m) := ⟨ng, norm_nz k0, norm_nz m0, perp_nz gk, perp_nz (sy mg), inner_nz_zero km⟩
    have e := F.inner (gen X U V f i) (gen X U V f j)
    rw [real_inner_comm g, real_inner_comm g, real_inner_comm (nz k), real_inner_comm (nz k), real_inner_comm (nz m), real_inner_comm (nz m)] at e
    have kp : 0 < ⟪nz k, gen X U V f i⟫_ℝ * ⟪nz k, gen X U V f j⟫_ℝ := by
      have a := inv_pos.2 (norm_pos_iff.2 k0)
      rw [nz, real_inner_smul_left, real_inner_smul_left]
      exact mul_pos (mul_pos a (kpos i)) (mul_pos a (kpos j))
    have mgen : ∀ i, (∃ c : ℝ, 0 ≤ c ∧ ⟪m, gen X U V f i⟫_ℝ = c * ⟪U, f⟫_ℝ) ∨ (∃ c : ℝ, 0 ≤ c ∧ ⟪m, gen X U V f i⟫_ℝ = c * ⟪V, f⟫_ℝ) ∨
        ⟪m, gen X U V f i⟫_ℝ = α * ⟪U, f⟫_ℝ + β * ⟪V, f⟫_ℝ := by
      have mU : ⟪m, U⟫_ℝ = α + β * ⟪U, V⟫_ℝ := by rw [my, UU, real_inner_comm U V, mul_one]
      have mV : ⟪m, V⟫_ℝ = α * ⟪U, V⟫_ℝ + β := by rw [my, VV, mul_one]
      have n1 := mul_nonneg β0.le p0; have n2 := mul_nonneg α0.le p0
      intro i; fin_cases i
      · exact Or.inl ⟨0, le_rfl, by rw [zero_mul]; exact mX⟩
      · exact Or.inr (Or.inr (my f))
      · refine Or.inl ⟨α + β * ⟪U, V⟫_ℝ, by linarith, ?_⟩
        change ⟪m, X + ⟪U, f⟫_ℝ • U⟫_ℝ = _; rw [inner_add_right, mX, real_inner_smul_right, mU]; ring
      · refine Or.inr (Or.inl ⟨α * ⟪U, V⟫_ℝ + β, by linarith, ?_⟩)
        change ⟪m, X + ⟪V, f⟫_ℝ • V⟫_ℝ = _; rw [inner_add_right, mX, real_inner_smul_right, mV]; ring
      · refine Or.inl ⟨⟪U, V⟫_ℝ * (α * ⟪U, V⟫_ℝ + β), mul_nonneg p0 (by linarith), ?_⟩
        change ⟪m, X + (⟪U, V⟫_ℝ * ⟪U, f⟫_ℝ) • V⟫_ℝ = _; rw [inner_add_right, mX, real_inner_smul_right, mV]; ring
      · refine Or.inr (Or.inl ⟨⟪U, V⟫_ℝ * (α + β * ⟪U, V⟫_ℝ), mul_nonneg p0 (by linarith), ?_⟩)
        change ⟪m, X + (⟪U, V⟫_ℝ * ⟪V, f⟫_ℝ) • U⟫_ℝ = _; rw [inner_add_right, mX, real_inner_smul_right, mU]; ring
    have sg : (∀ i, 0 ≤ ⟪m, gen X U V f i⟫_ℝ) ∨ ∀ i, ⟪m, gen X U V f i⟫_ℝ ≤ 0 := by
      rcases mul_nonneg_iff.1 st with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; intro i
        rcases mgen i with ⟨c, c0, e⟩ | ⟨c, c0, e⟩ | e <;> rw [e]
        · exact mul_nonneg c0 h1
        · exact mul_nonneg c0 h2
        · exact add_nonneg (mul_nonneg α0.le h1) (mul_nonneg β0.le h2)
      · right; intro i
        rcases mgen i with ⟨c, c0, e⟩ | ⟨c, c0, e⟩ | e <;> rw [e]
        · exact mul_nonpos_of_nonneg_of_nonpos c0 h1
        · exact mul_nonpos_of_nonneg_of_nonpos c0 h2
        · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos α0.le h1) (mul_nonpos_of_nonneg_of_nonpos β0.le h2)
    have mp : 0 ≤ ⟪nz m, gen X U V f i⟫_ℝ * ⟪nz m, gen X U V f j⟫_ℝ := by
      have a := (inv_pos.2 (norm_pos_iff.2 m0)).le
      rw [nz, real_inner_smul_left, real_inner_smul_left]
      have : 0 ≤ ⟪m, gen X U V f i⟫_ℝ * ⟪m, gen X U V f j⟫_ℝ := by
        rcases sg with h | h
        · exact mul_nonneg (h i) (h j)
        · exact mul_nonneg_of_nonpos_of_nonpos (h i) (h j)
      have := mul_nonneg (mul_nonneg a a) this
      linarith
    linarith
  · -- opposite signs
    rw [not_le] at st
    have self : ∀ i, ⟪g, gen X U V f i⟫_ℝ * ⟪g, gen X U V f i⟫_ℝ < ⟪gen X U V f i, gen X U V f i⟫_ℝ := by
      intro i
      have hq := S.with_X ng b i
      have q0 : gen X U V f i - ⟪g, gen X U V f i⟫_ℝ • g ≠ 0 := fun e => by
        have := congrArg (fun w => ⟪X, w⟫_ℝ) e
        simp only [inner_sub_right, real_inner_smul_right, S.Xgen, inner_zero_right] at this
        linarith
      have := real_inner_self_pos.2 q0
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, gg, real_inner_comm g (gen X U V f i)] at this
      linarith
    have R := S.rel; have R' := R.symm
    have J := R.J
    have sum : ⟪U, f⟫_ℝ ^ 2 + ⟪V, f⟫_ℝ ^ 2 ≤ 2 * (1 + ⟪U, V⟫_ℝ * (⟪U, f⟫_ℝ * ⟪V, f⟫_ℝ)) := by nlinarith [R.sum]
    have s2 := R.s2; have t2 := R'.s2; have ff := S.ff
    have w := b.w p0 p1
    have L2 : (⟪g, f⟫_ℝ - ⟪X, g⟫_ℝ) ^ 2 ≤ 2 := by
      have k := cs (g := g) ng (f - X)
      simp only [inner_sub_left, inner_sub_right, XX, S.Xf, real_inner_comm X f, real_inner_comm X g] at k
      linarith
    have L1 := plane_inner S.nX S.nU S.nV S.XU S.XV g f
    rw [S.Xf, mul_one] at L1
    have tab : ∀ i, ⟪g, gen X U V f i⟫_ℝ = ![⟪X, g⟫_ℝ, ⟪X, g⟫_ℝ + (⟪g, f⟫_ℝ - ⟪X, g⟫_ℝ), ⟪X, g⟫_ℝ + ⟪U, f⟫_ℝ * ⟪U, g⟫_ℝ, ⟪X, g⟫_ℝ + ⟪V, f⟫_ℝ * ⟪V, g⟫_ℝ,
        ⟪X, g⟫_ℝ + ⟪U, V⟫_ℝ * ⟪U, f⟫_ℝ * ⟪V, g⟫_ℝ, ⟪X, g⟫_ℝ + ⟪U, V⟫_ℝ * ⟪V, f⟫_ℝ * ⟪U, g⟫_ℝ] i := by
      intro i
      rw [real_inner_comm]
      fin_cases i
      · rfl
      · change ⟪f, g⟫_ℝ = ⟪X, g⟫_ℝ + (⟪g, f⟫_ℝ - ⟪X, g⟫_ℝ); rw [real_inner_comm f g]; ring
      · change ⟪X + ⟪U, f⟫_ℝ • U, g⟫_ℝ = ⟪X, g⟫_ℝ + ⟪U, f⟫_ℝ * ⟪U, g⟫_ℝ; rw [inner_add_left, real_inner_smul_left]
      · change ⟪X + ⟪V, f⟫_ℝ • V, g⟫_ℝ = ⟪X, g⟫_ℝ + ⟪V, f⟫_ℝ * ⟪V, g⟫_ℝ; rw [inner_add_left, real_inner_smul_left]
      · change ⟪X + (⟪U, V⟫_ℝ * ⟪U, f⟫_ℝ) • V, g⟫_ℝ = ⟪X, g⟫_ℝ + ⟪U, V⟫_ℝ * ⟪U, f⟫_ℝ * ⟪V, g⟫_ℝ; rw [inner_add_left, real_inner_smul_left]
      · change ⟪X + (⟪U, V⟫_ℝ * ⟪V, f⟫_ℝ) • U, g⟫_ℝ = ⟪X, g⟫_ℝ + ⟪U, V⟫_ℝ * ⟪V, f⟫_ℝ * ⟪U, g⟫_ℝ; rw [inner_add_left, real_inner_smul_left]
    have gf3 : (⟪X, g⟫_ℝ + (⟪g, f⟫_ℝ - ⟪X, g⟫_ℝ)) ^ 2 ≤ 3 := by
      have := (cs ng f).trans ff
      rwa [show ⟪X, g⟫_ℝ + (⟪g, f⟫_ℝ - ⟪X, g⟫_ℝ) = ⟪g, f⟫_ℝ by ring]
    -- it is enough to treat `i < j`
    have main : ∀ i j : Fin 6, i < j → ⟪g, gen X U V f i⟫_ℝ * ⟪g, gen X U V f j⟫_ℝ < ⟪gen X U V f i, gen X U V f j⟫_ℝ := by
      intro i j ij
      have x0 : i = 0 → ⟪g, gen X U V f i⟫_ℝ * ⟪g, gen X U V f j⟫_ℝ < ⟪gen X U V f i, gen X U V f j⟫_ℝ := by
        rintro rfl
        have := S.with_X ng b j
        rw [show gen X U V f 0 = X from rfl, S.Xgen, real_inner_comm X g]; exact this
      rw [tab, tab, S.table] at *
      have b' : Forb ⟪U, V⟫_ℝ ⟪X, g⟫_ℝ ⟪U, g⟫_ℝ ⟪V, g⟫_ℝ := b
      clear tab self
      generalize ⟪U, V⟫_ℝ = p at *; generalize ⟪U, f⟫_ℝ = s at *; generalize ⟪V, f⟫_ℝ = t at *; generalize ⟪f, f⟫_ℝ = z at *
      generalize ⟪X, g⟫_ℝ = h at *; generalize ⟪U, g⟫_ℝ = u at *; generalize ⟪V, g⟫_ℝ = v at *; generalize ⟪g, f⟫_ℝ = φ at *
      have pp := R.pp
      have u1 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v, sq_nonneg h]
      have v1 : v ^ 2 ≤ 1 := by nlinarith [sq_nonneg u, sq_nonneg h]
      have p2 : p ^ 2 ≤ 1 := by linarith
      have s2' : s ^ 2 ≤ 2 := by linarith
      have t2' : t ^ 2 ≤ 2 := by linarith
      have l1 : (s * u) ^ 2 ≤ 2 := by rw [mul_pow]; exact (mul_le_mul s2' u1 (sq_nonneg _) two_pos.le).trans (by norm_num)
      have l2 : (t * v) ^ 2 ≤ 2 := by rw [mul_pow]; exact (mul_le_mul t2' v1 (sq_nonneg _) two_pos.le).trans (by norm_num)
      have l3 : (p * s * v) ^ 2 ≤ 2 := by
        rw [mul_pow, mul_pow, mul_assoc]; exact (mul_le_mul p2 (mul_le_mul s2' v1 (sq_nonneg _) two_pos.le) (by positivity) zero_le_one).trans (by norm_num)
      have l4 : (p * t * u) ^ 2 ≤ 2 := by
        rw [mul_pow, mul_pow, mul_assoc]; exact (mul_le_mul p2 (mul_le_mul t2' u1 (sq_nonneg _) two_pos.le) (by positivity) zero_le_one).trans (by norm_num)
      have su_sv : s * u * (s * v) ≤ 0 := by have := mul_nonneg (sq_nonneg s) (neg_nonneg.2 uv.le); linarith
      have tv_tu : t * v * (t * u) ≤ 0 := by have := mul_nonneg (sq_nonneg t) (neg_nonneg.2 uv.le); linarith
      have su_tu : s * u * (t * u) ≤ 0 := by have := mul_nonneg (sq_nonneg u) (neg_nonneg.2 st.le); linarith
      have tv_sv : t * v * (s * v) ≤ 0 := by have := mul_nonneg (sq_nonneg v) (neg_nonneg.2 st.le); linarith
      have sv_tu : 0 ≤ s * v * (t * u) := by have := mul_nonneg_of_nonpos_of_nonpos st.le uv.le; linarith
      have f_sv : (φ - h) * (p * s * v) ≤ 0 := by
        have : (1 - p ^ 2) * ((φ - h) * (s * v)) ≤ 0 := by
          have : (1 - p ^ 2) * ((φ - h) * (s * v)) = s * u * (s * v) + t * v * (s * v) - p * ((s * v) ^ 2 + s * v * (t * u)) := by linear_combination -(s * v) * L1
          rw [this]; have := mul_nonneg p0 (add_nonneg (sq_nonneg (s * v)) sv_tu); linarith
        have := nonpos_of_mul_nonpos_right this pp
        have := mul_nonpos_of_nonneg_of_nonpos p0 this; linarith
      have f_tu : (φ - h) * (p * t * u) ≤ 0 := by
        have : (1 - p ^ 2) * ((φ - h) * (t * u)) ≤ 0 := by
          have : (1 - p ^ 2) * ((φ - h) * (t * u)) = s * u * (t * u) + t * v * (t * u) - p * ((t * u) ^ 2 + s * v * (t * u)) := by linear_combination -(t * u) * L1
          rw [this]; have := mul_nonneg p0 (add_nonneg (sq_nonneg (t * u)) sv_tu); linarith
        have := nonpos_of_mul_nonpos_right this pp
        have := mul_nonpos_of_nonneg_of_nonpos p0 this; linarith
      have n1 : 0 ≤ p ^ 2 * s ^ 2 := by positivity
      have n2 : 0 ≤ p ^ 2 * t ^ 2 := by positivity
      fin_cases i <;> fin_cases j <;> first
        | exact absurd ij (by decide)
        | exact x0 rfl
        | skip
      · change (h + (φ - h)) * (h + s * u) < 1 + s ^ 2; exact b'.near p0 p1 gf3
      · change (h + (φ - h)) * (h + t * v) < 1 + t ^ 2; exact b'.symm.near p0 p1 gf3
      · change (h + (φ - h)) * (h + p * s * v) < 1 + p * (s * t); exact opposite h9 L2 l3 f_sv J
      · change (h + (φ - h)) * (h + p * t * u) < 1 + p * (s * t); exact opposite h9 L2 l4 f_tu J
      · change (h + s * u) * (h + t * v) < 1 + p * (s * t); exact b'.cauchy p0 p1 J sum
      · change (h + s * u) * (h + p * s * v) < 1 + p ^ 2 * s ^ 2
        exact opposite h9 l1 l3 (by have := mul_nonpos_of_nonneg_of_nonpos p0 su_sv; linarith) (by linarith)
      · change (h + s * u) * (h + p * t * u) < 1 + p * (s * t)
        exact opposite h9 l1 l4 (by have := mul_nonpos_of_nonneg_of_nonpos p0 su_tu; linarith) J
      · change (h + t * v) * (h + p * s * v) < 1 + p * (s * t)
        exact opposite h9 l2 l3 (by have := mul_nonpos_of_nonneg_of_nonpos p0 tv_sv; linarith) J
      · change (h + t * v) * (h + p * t * u) < 1 + p ^ 2 * t ^ 2
        exact opposite h9 l2 l4 (by have := mul_nonpos_of_nonneg_of_nonpos p0 tv_tu; linarith) (by linarith)
      · change (h + p * s * v) * (h + p * t * u) < 1 + p ^ 3 * (s * t)
        have k := b'.symm.cauchy p0 p1 (σ := p * s) (τ := p * t) J (by
          have : p ^ 2 * (s ^ 2 + t ^ 2) ≤ 1 * (s ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_right p2 (by positivity)
          rw [mul_pow, mul_pow]; linarith)
        have : p * (s * t) ≤ p ^ 3 * (s * t) := by
          have : 0 ≤ p * (1 - p ^ 2) * -(s * t) := mul_nonneg (mul_nonneg p0 pp.le) (by linarith)
          linarith
        linarith
    rcases lt_trichotomy i j with h | rfl | h
    · exact main i j h
    · exact self i
    · rw [mul_comm, real_inner_comm (gen X U V f j) (gen X U V f i)]; exact main j i h

/-- Two contacts opposite a forbidden slot are impossible. -/
theorem Setup.no_two (S : Setup X U V f) (b : Bad X U V g) {a c : E} (F : IsFrame g a c) {y w : E} (hy : Seg X U V f y) (hw : Seg X U V f w) (o1 : ⟪y, a⟫_ℝ = 0) (o2 : ⟪w, c⟫_ℝ = 0) : False := by
  obtain ⟨i, q, q0, q1, rfl⟩ := hy
  obtain ⟨j, r, r0, r1, rfl⟩ := hw
  have e := F.inner ((1 - q) • X + q • gen X U V f i) ((1 - r) • X + r • gen X U V f j)
  rw [o1, o2, real_inner_comm g, real_inner_comm g ((1 - r) • X + r • gen X U V f j)] at e
  have P := S.proj_pos F.1 b
  have p1 := P 0 0; have p2 := P 0 j; have p3 := P i 0; have p4 := P i j
  rw [show gen X U V f 0 = X from rfl] at p1 p2 p3
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at e
  have z : (1 - q) * (1 - r) * (⟪X, X⟫_ℝ - ⟪g, X⟫_ℝ * ⟪g, X⟫_ℝ) + (1 - q) * r * (⟪X, gen X U V f j⟫_ℝ - ⟪g, X⟫_ℝ * ⟪g, gen X U V f j⟫_ℝ) +
      q * (1 - r) * (⟪gen X U V f i, X⟫_ℝ - ⟪g, gen X U V f i⟫_ℝ * ⟪g, X⟫_ℝ) + q * r * (⟪gen X U V f i, gen X U V f j⟫_ℝ - ⟪g, gen X U V f i⟫_ℝ * ⟪g, gen X U V f j⟫_ℝ) = 0 := by
    linear_combination e
  have q1' := sub_nonneg.2 q1; have r1' := sub_nonneg.2 r1
  have z1 := mul_nonneg (mul_nonneg q1' r1') (sub_pos.2 p1).le
  have z2 := mul_nonneg (mul_nonneg q1' r0) (sub_pos.2 p2).le
  have z3 := mul_nonneg (mul_nonneg q0 r1') (sub_pos.2 p3).le
  have z4 := mul_nonneg (mul_nonneg q0 r0) (sub_pos.2 p4).le
  have w1 := (mul_eq_zero.1 (by linarith : (1 - q) * (1 - r) * (⟪X, X⟫_ℝ - ⟪g, X⟫_ℝ * ⟪g, X⟫_ℝ) = 0)).resolve_right (sub_pos.2 p1).ne'
  have w2 := (mul_eq_zero.1 (by linarith : (1 - q) * r * (⟪X, gen X U V f j⟫_ℝ - ⟪g, X⟫_ℝ * ⟪g, gen X U V f j⟫_ℝ) = 0)).resolve_right (sub_pos.2 p2).ne'
  have w3 := (mul_eq_zero.1 (by linarith : q * (1 - r) * (⟪gen X U V f i, X⟫_ℝ - ⟪g, gen X U V f i⟫_ℝ * ⟪g, X⟫_ℝ) = 0)).resolve_right (sub_pos.2 p3).ne'
  have w4 := (mul_eq_zero.1 (by linarith : q * r * (⟪gen X U V f i, gen X U V f j⟫_ℝ - ⟪g, gen X U V f i⟫_ℝ * ⟪g, gen X U V f j⟫_ℝ) = 0)).resolve_right (sub_pos.2 p4).ne'
  linarith

/-- **A full base keeps a slot**: not individually forbidden and at no right angle to a forced ray. -/
theorem Setup.slot (S : Setup X U V f) {G : Fin 3 → E} (hG : Orthonormal ℝ G) : ∃ i, ¬Bad X U V (G i) ∧ ∀ y, Seg X U V f y → ⟪y, G i⟫_ℝ ≠ 0 := by
  by_contra n
  push Not at n
  by_cases h : ∃ i, Bad X U V (G i)
  · obtain ⟨i, hi⟩ := h
    have nb : ∀ j, i ≠ j → ¬Bad X U V (G j) := fun j ij b => one_bad S (hG.1 i) (hG.1 j) (hG.2 ij) hi b
    obtain ⟨k, hk, -⟩ := third_index i (i + 1) ((by decide : ∀ i : Fin 3, i ≠ i + 1) i)
    obtain ⟨l, hl, kl⟩ := third_index i k hk
    obtain ⟨y, y1, y2⟩ := n k (nb k hk)
    obtain ⟨w, w1, w2⟩ := n l (nb l hl)
    exact S.no_two hi ⟨hG.1 i, hG.1 k, hG.1 l, hG.2 hk, hG.2 hl, hG.2 kl⟩ y1 w1 y2 w2
  · choose y y1 y2 using fun i => n i (not_exists.1 h i)
    exact S.no_three hG y1 y2

end StarsAndBases
