import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The inequalities of 091j, sections 3 and 4, for numbers

`p = U·V`, `s = U·f`, `t = V·f`, `Z = ‖f - X‖² ≤ 2` (with `X·f = 1`); `h, u, v` are the products of a unit vector `g` with `X, U, V`. -/

namespace StarsAndBases

/-- The normalised product of two vectors with squared norms `A`, `B` and inner product `c` is at least `κ`. -/
def Low (κ A B c : ℝ) : Prop := 0 < c ∧ κ ^ 2 * (A * B) ≤ c ^ 2

theorem Low.symm {κ A B c : ℝ} (h : Low κ A B c) : Low κ B A c := by rw [Low, mul_comm B A]; exact h

/-- The relation of `p, s, t, Z`. -/
structure Rel (p s t Z : ℝ) : Prop where
  p0 : 0 ≤ p
  p1 : p < 1
  rel : s ^ 2 + t ^ 2 - 2 * p * (s * t) = (1 - p ^ 2) * Z
  Z2 : Z ≤ 2

variable {p s t Z : ℝ}

theorem Rel.symm (R : Rel p s t Z) : Rel p t s Z := ⟨R.p0, R.p1, by rw [← R.rel]; ring, R.Z2⟩

theorem Rel.pp (R : Rel p s t Z) : 0 < 1 - p ^ 2 := by nlinarith [R.p0, R.p1]

theorem Rel.s2 (R : Rel p s t Z) : s ^ 2 ≤ Z := by
  have : (1 - p ^ 2) * s ^ 2 ≤ (1 - p ^ 2) * Z := by rw [← R.rel]; nlinarith [sq_nonneg (t - p * s)]
  exact le_of_mul_le_mul_left this R.pp

theorem Rel.sum (R : Rel p s t Z) : s ^ 2 + t ^ 2 ≤ 2 * (1 - p ^ 2) + 2 * p * (s * t) := by
  have := mul_le_mul_of_nonneg_left R.Z2 R.pp.le; linarith [R.rel]

theorem Rel.q (R : Rel p s t Z) : p - 1 ≤ s * t := by
  have h := R.sum
  have : 0 ≤ (1 + p) * (1 - p + s * t) := by nlinarith [sq_nonneg (s + t)]
  have := nonneg_of_mul_nonneg_right this (by linarith [R.p0]); linarith

/-- `J = 1 + pst ≥ 3/4`. -/
theorem Rel.J (R : Rel p s t Z) : 3 / 4 ≤ 1 + p * (s * t) := by
  have := mul_le_mul_of_nonneg_left R.q R.p0
  nlinarith [sq_nonneg (p - 1 / 2)]

theorem low_X {B : ℝ} (B0 : 0 ≤ B) (B3 : B ≤ 3) : Low 0.577 1 B 1 := ⟨one_pos, by norm_num; linarith⟩

theorem Rel.fa (R : Rel p s t Z) : Low 0.577 (1 + Z) (1 + s ^ 2) (1 + s ^ 2) := by
  refine ⟨by positivity, ?_⟩
  have a := R.Z2
  have b := R.s2
  have : 0.577 ^ 2 * (1 + Z) ≤ 1 + s ^ 2 := by norm_num; nlinarith [sq_nonneg s]
  calc 0.577 ^ 2 * ((1 + Z) * (1 + s ^ 2)) = 0.577 ^ 2 * (1 + Z) * (1 + s ^ 2) := by ring
    _ ≤ (1 + s ^ 2) * (1 + s ^ 2) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

theorem Rel.aa' (R : Rel p s t Z) : Low 0.577 (1 + s ^ 2) (1 + p ^ 2 * s ^ 2) (1 + p * s ^ 2 * p) := by
  refine ⟨by nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg s)], ?_⟩
  have b := R.s2.trans R.Z2
  have r : 0 ≤ p ^ 2 * s ^ 2 := by positivity
  have : 0.577 ^ 2 * (1 + s ^ 2) ≤ 1 + p ^ 2 * s ^ 2 := by norm_num; linarith
  calc 0.577 ^ 2 * ((1 + s ^ 2) * (1 + p ^ 2 * s ^ 2)) = 0.577 ^ 2 * (1 + s ^ 2) * (1 + p ^ 2 * s ^ 2) := by ring
    _ ≤ (1 + p ^ 2 * s ^ 2) * (1 + p ^ 2 * s ^ 2) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

/-- With `r = p|s|`, `d = t - ps`: `|d| ≤ √2 - r` and `1 + pst ≥ 1 + r² - r|d|`. -/
theorem Rel.rd (R : Rel p s t Z) : 0 ≤ p * |s| ∧ |t - p * s| ≤ √2 - p * |s| ∧ 1 + (p * |s|) ^ 2 - p * |s| * |t - p * s| ≤ 1 + p * (s * t) := by
  have o2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have o0 : 0 < √2 := Real.sqrt_pos.2 two_pos
  generalize √2 = o at *
  have s2 := R.s2.trans R.Z2
  have a0 := abs_nonneg s
  have as : |s| ^ 2 = s ^ 2 := sq_abs s
  have so : |s| ≤ o := by rw [← abs_of_pos o0]; exact sq_le_sq.1 (by rw [o2]; exact s2)
  have r0 : 0 ≤ p * |s| := mul_nonneg R.p0 a0
  have ro : p * |s| ≤ o := (mul_le_of_le_one_left a0 R.p1.le).trans so
  refine ⟨r0, ?_, ?_⟩
  · rw [← abs_of_nonneg (sub_nonneg.2 ro)]
    refine sq_le_sq.1 ?_
    have e : (t - p * s) ^ 2 = (1 - p ^ 2) * (Z - s ^ 2) := by linear_combination R.rel
    have : (1 - p ^ 2) * (Z - s ^ 2) ≤ (1 - p ^ 2) * (2 - s ^ 2) := mul_le_mul_of_nonneg_left (by linarith [R.Z2]) R.pp.le
    have sqn : 0 ≤ (o * p - |s|) ^ 2 := sq_nonneg _
    nlinarith
  · have : -(p * |s| * |t - p * s|) ≤ p * s * (t - p * s) := by
      have := neg_abs_le (p * s * (t - p * s))
      rwa [abs_mul, abs_mul, abs_of_nonneg R.p0] at this
    have e : (p * |s|) ^ 2 = p ^ 2 * s ^ 2 := by rw [mul_pow, as]
    linarith

theorem sqrt2_bounds : 1.41421 < √2 ∧ √2 < 1.41422 := ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem Rel.fa' (R : Rel p s t Z) : Low 0.4 (1 + Z) (1 + p ^ 2 * s ^ 2) (1 + p * (s * t)) := by
  obtain ⟨r0, d, e⟩ := R.rd
  obtain ⟨o1, o3⟩ := sqrt2_bounds
  have rr : p ^ 2 * s ^ 2 = (p * |s|) ^ 2 := by rw [mul_pow, sq_abs]
  rw [rr]
  generalize p * |s| = r at *; generalize |t - p * s| = δ at *; generalize √2 = o at *
  have k : 0.6929 * (1 + r ^ 2 / 2) ≤ 1 + p * (s * t) := by
    have := mul_le_mul_of_nonneg_left d r0
    norm_num at o1 o3 ⊢
    nlinarith [sq_nonneg (r - 0.4276), mul_nonneg r0 (sub_nonneg.2 o3.le)]
  have k0 : 0 < 0.6929 * (1 + r ^ 2 / 2) := by positivity
  refine ⟨k0.trans_le k, ?_⟩
  have sq : (0.6929 * (1 + r ^ 2 / 2)) ^ 2 ≤ (1 + p * (s * t)) ^ 2 := pow_le_pow_left₀ k0.le k 2
  have : 0.4 ^ 2 * ((1 + Z) * (1 + r ^ 2)) ≤ 0.4 ^ 2 * (3 * (1 + r ^ 2)) := by
    have := mul_le_mul_of_nonneg_right (by linarith [R.Z2] : 1 + Z ≤ 3) (by positivity : 0 ≤ 1 + r ^ 2)
    norm_num; linarith
  refine this.trans (le_trans ?_ sq)
  norm_num; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]

theorem Rel.ba' (R : Rel p s t Z) : Low 0.525 (1 + t ^ 2) (1 + p ^ 2 * s ^ 2) (1 + p * (s * t)) := by
  obtain ⟨r0, d, e⟩ := R.rd
  obtain ⟨o1, o3⟩ := sqrt2_bounds
  have id : (1 + t ^ 2) * (1 + p ^ 2 * s ^ 2) = (1 + p * (s * t)) ^ 2 + |t - p * s| ^ 2 := by rw [sq_abs]; ring
  unfold Low
  rw [id]
  have δ0 := abs_nonneg (t - p * s)
  generalize p * |s| = r at *; generalize |t - p * s| = δ at *; generalize √2 = o at *
  have k : 0.625 * δ ≤ 1 + p * (s * t) := by
    have := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ r + 0.625)
    norm_num at o1 o3 this ⊢
    nlinarith [sq_nonneg (r - 0.1973), mul_nonneg r0 (sub_nonneg.2 o3.le)]
  refine ⟨by linarith [R.J], ?_⟩
  have : (0.625 * δ) ^ 2 ≤ (1 + p * (s * t)) ^ 2 := pow_le_pow_left₀ (by positivity) k 2
  norm_num at this ⊢; nlinarith

/-- The product of two norms by their mean square. -/
theorem low_mean {κ A B c : ℝ} (κ0 : 0 ≤ κ) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (c0 : 0 < c) (h : κ * ((A + B) / 2) ≤ c) : Low κ A B c := by
  refine ⟨c0, le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A - B)]) (sq_nonneg κ)

theorem Rel.ab (R : Rel p s t Z) : Low 0.45 (1 + s ^ 2) (1 + t ^ 2) (1 + p * (s * t)) := by
  refine low_mean (by norm_num) (by positivity) (by positivity) (by linarith [R.J]) ?_
  have a := R.sum
  have b := mul_le_mul_of_nonneg_left R.q R.p0
  norm_num; nlinarith [sq_nonneg (p - 0.275)]

theorem Rel.a'b' (R : Rel p s t Z) : Low 0.75 (1 + p ^ 2 * s ^ 2) (1 + p ^ 2 * t ^ 2) (1 + p ^ 3 * (s * t)) := by
  have p0 := R.p0; have p1 := R.p1
  have b := mul_le_mul_of_nonneg_left R.q (pow_nonneg p0 3)
  have a := mul_le_mul_of_nonneg_left R.sum (sq_nonneg p)
  have c1 : p ^ 3 * (1 - p) ≤ 1 / 8 := by nlinarith [sq_nonneg (p ^ 2 - 1 / 2 * p), sq_nonneg (p - 3 / 4), sq_nonneg (p * (p - 3 / 4)), mul_nonneg p0 (sub_nonneg.2 p1.le), sq_nonneg (p ^ 2 - 9 / 16)]
  have c2 : p ^ 2 * (1 - p ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (p ^ 2 - 1 / 2)]
  refine low_mean (by norm_num) (by positivity) (by positivity) (by nlinarith) ?_
  norm_num; nlinarith

/-! ### A forbidden slot -/

/-- `h, u, v` of a unit vector that is individually forbidden. -/
structure Forb (p h u v : ℝ) : Prop where
  h0 : h ≠ 0
  rel : u ^ 2 + v ^ 2 - 2 * p * (u * v) = (1 - p ^ 2) * (1 - h ^ 2)
  le : h ^ 2 ≤ -(p * (u * v))

variable {h u v : ℝ}

theorem Forb.symm (F : Forb p h u v) : Forb p h v u := ⟨F.h0, by rw [← F.rel]; ring, by rw [mul_comm v u]; exact F.le⟩

theorem Forb.uv (F : Forb p h u v) (p0 : 0 ≤ p) : u * v < 0 := by
  have := F.le; have := pow_pos (abs_pos.2 F.h0) 2; rw [sq_abs] at this
  by_contra n
  have := mul_nonneg p0 (not_lt.1 n); linarith

/-- (3), first part. -/
theorem Forb.w (F : Forb p h u v) (p0 : 0 ≤ p) (p1 : p < 1) : u ^ 2 + v ^ 2 + 3 * h ^ 2 ≤ 1 := by
  have a := F.rel; have b := F.le
  have : 0 ≤ p ^ 2 * (1 - h ^ 2) := by
    have c : 0 ≤ (1 - p ^ 2) * (1 - h ^ 2) := by rw [← a]; nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
    exact mul_nonneg (sq_nonneg p) (nonneg_of_mul_nonneg_right c (by nlinarith))
  nlinarith

/-- (3), second part. -/
theorem Forb.u2 (F : Forb p h u v) (p0 : 0 ≤ p) (p1 : p < 1) : u ^ 2 ≤ 1 - 5 * h ^ 2 := by
  have a := F.rel; have b := F.le
  have w := F.w p0 p1
  have c : p ^ 2 * u ^ 2 ≤ p ^ 2 * (1 - h ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg v, sq_nonneg h]) (sq_nonneg p)
  nlinarith [sq_nonneg (v + p * u)]

theorem Forb.h9 (F : Forb p h u v) (p0 : 0 ≤ p) (p1 : p < 1) : h ^ 2 ≤ 1 / 9 := by
  have a := F.rel; have b := F.le
  have w := F.w p0 p1
  have hh : 0 ≤ 1 - h ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg h]
  have c : (u - v) ^ 2 ≤ 2 * (1 - p) * (1 - h ^ 2) := by
    have : (1 + p) * (u - v) ^ 2 ≤ (1 + p) * (2 * (1 - p) * (1 - h ^ 2)) := by nlinarith [mul_nonneg (sub_nonneg.2 p1.le) (sq_nonneg (u + v))]
    exact le_of_mul_le_mul_left this (by linarith)
  have d : h ^ 2 ≤ p * ((1 - p) * (1 - h ^ 2)) / 2 := by nlinarith [mul_le_mul_of_nonneg_left c p0, mul_nonneg p0 (sq_nonneg (u + v))]
  have e : p * (1 - p) * (1 - h ^ 2) ≤ 1 / 4 * (1 - h ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p - 1 / 2)]) hh
  linarith

/-- Two products of opposite signs. -/
theorem opposite {L L' c : ℝ} (h9 : h ^ 2 ≤ 1 / 9) (l : L ^ 2 ≤ 2) (l' : L' ^ 2 ≤ 2) (o : L * L' ≤ 0) (c0 : 3 / 4 ≤ c) : (h + L) * (h + L') < c := by
  have k : (L + L') ^ 2 ≤ 2 := by
    have main : ∀ {a b : ℝ}, a ^ 2 ≤ b ^ 2 → b ^ 2 ≤ 2 → a * b ≤ 0 → (a + b) ^ 2 ≤ 2 := by
      intro a b ab b2 o
      have : a ^ 2 ≤ -(a * b) := by
        have h1 := sq_le_sq.1 ab
        rw [← sq_abs, sq, ← abs_of_nonpos o, abs_mul]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      nlinarith
    rcases le_total (L ^ 2) (L' ^ 2) with q | q
    · exact main q l' o
    · rw [add_comm]; exact main q l (by rw [mul_comm]; exact o)
  have m : (h * (L + L')) ^ 2 ≤ 0.48 ^ 2 := by
    rw [mul_pow]; refine (mul_le_mul h9 k (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have := (abs_le.1 (abs_le_of_sq_le_sq m (by norm_num))).2
  norm_num at this
  nlinarith

theorem Forb.near (F : Forb p h u v) (p0 : 0 ≤ p) (p1 : p < 1) {x : ℝ} (x3 : x ^ 2 ≤ 3) : x * (h + s * u) < 1 + s ^ 2 := by
  have a := F.u2 p0 p1
  nlinarith [sq_nonneg (x - 15 / 2 * h), sq_nonneg (s - x * u / 2), mul_nonneg (sub_nonneg.2 x3) (sq_nonneg u)]

theorem Forb.cauchy (F : Forb p h u v) (p0 : 0 ≤ p) (p1 : p < 1) {J σ τ : ℝ} (J0 : 3 / 4 ≤ J) (S : σ ^ 2 + τ ^ 2 ≤ 2 * J) : (h + σ * u) * (h + τ * v) < J := by
  have w := F.w p0 p1
  have a1 : (h + σ * u) * (h + τ * v) ≤ (3 * h ^ 2 + (u ^ 2 + v ^ 2)) * (1 / 3 + (σ ^ 2 + τ ^ 2) / 4) := by
    nlinarith [sq_nonneg (u - 3 / 2 * (h * σ)), sq_nonneg (v - 3 / 2 * (h * τ)), sq_nonneg (σ * u - τ * v), sq_nonneg (σ * v - τ * u)]
  have a2 : (3 * h ^ 2 + (u ^ 2 + v ^ 2)) * (1 / 3 + (σ ^ 2 + τ ^ 2) / 4) ≤ 1 * (1 / 3 + (σ ^ 2 + τ ^ 2) / 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

end StarsAndBases
