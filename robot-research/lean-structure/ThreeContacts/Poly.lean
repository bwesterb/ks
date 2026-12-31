import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The eliminant

After a choice of axes the two pieces are `(0,0,1), (1,0,A), (a,b,γ)` and `(0,0,1), (1,0,B), (d,e,δ)`.
With `(c,u)` and `(y,s)` on the unit circle the remaining two contacts are the linear equations
`A y - u s = -B c` and `(γ d + e v) y + (γ e - d v) s = -δ w`, `v = a u - b c`, `w = a c + b u`.
`H`, `N`, `M` are the determinant and Cramer's numerators, made homogeneous with `x`.
The eliminant is `N² + M² - H²`.  Here: it is a polynomial of degree at most 8 in `z = c + i u`, and not 0.
-/

open Polynomial

namespace ThreeContacts

/-- The eight constants. -/
structure Data (R : Type*) where
  (A B a b γ d e δ : R)

section defs
variable {R : Type*} [CommRing R] (p : Data R) (x c u : R)

def Data.H : R := p.A * (p.γ * p.e * x - p.d * (p.a * u - p.b * c)) * x +
  u * (p.γ * p.d * x + p.e * (p.a * u - p.b * c))
def Data.N : R := -(p.B * c * (p.γ * p.e * x - p.d * (p.a * u - p.b * c))) -
  u * (p.δ * (p.a * c + p.b * u))
def Data.M : R := -(p.A * x * (p.δ * (p.a * c + p.b * u))) +
  p.B * c * (p.γ * p.d * x + p.e * (p.a * u - p.b * c))

theorem row1 : p.A * x * p.N x c u - u * p.M x c u = -(p.B * c * p.H x c u) := by
  simp only [Data.H, Data.N, Data.M]; ring

theorem row2 : (p.γ * p.d * x + p.e * (p.a * u - p.b * c)) * p.N x c u +
    (p.γ * p.e * x - p.d * (p.a * u - p.b * c)) * p.M x c u =
      -(p.δ * (p.a * c + p.b * u) * p.H x c u) := by
  simp only [Data.H, Data.N, Data.M]; ring

/-- If the eliminant is 0, a square is a square times this quadratic form. -/
theorem square (hx : c ^ 2 + u ^ 2 = x ^ 2)
    (h : p.N x c u ^ 2 + p.M x c u ^ 2 - p.H x c u ^ 2 = 0) :
    (u * p.N x c u + p.A * x * p.M x c u) ^ 2 =
      p.H x c u ^ 2 * ((1 + p.A ^ 2) * x ^ 2 - (1 + p.B ^ 2) * c ^ 2) := by
  have := row1 p x c u
  linear_combination (p.A ^ 2 * x ^ 2 + u ^ 2) * h + p.H x c u ^ 2 * hx -
    (p.A * x * p.N x c u - u * p.M x c u - p.B * c * p.H x c u) * this

/-- Equal angles, `B = ε A`, `ε² = 1`, `k² = 1 + A²`: the second contact on one component. -/
theorem component [IsDomain R] {k ε : R} (hx : c ^ 2 + u ^ 2 = x ^ 2) (hk : k ^ 2 = 1 + p.A ^ 2)
    (hε : ε ^ 2 = 1) (hB : p.B = ε * p.A) (hH : p.H x c u ≠ 0) (hq : k * x + ε * c ≠ 0)
    (h : u * p.N x c u + p.A * x * p.M x c u = k * u * p.H x c u) :
    (p.γ * p.d * x + p.e * (p.a * u - p.b * c)) * (x - k * ε * c) +
      (p.γ * p.e * x - p.d * (p.a * u - p.b * c)) * (u * p.A) +
      p.δ * (p.a * c + p.b * u) * (k * x - ε * c) = 0 := by
  have r1 := row1 p x c u
  have r2 := row2 p x c u
  rw [hB] at r1
  set N := p.N x c u
  set M := p.M x c u
  set H := p.H x c u
  have e1 : (k * x - ε * c) * (k * x + ε * c) = p.A ^ 2 * x ^ 2 + u ^ 2 := by
    linear_combination x ^ 2 * hk - c ^ 2 * hε - hx
  have eN : (p.A ^ 2 * x ^ 2 + u ^ 2) * N = H * ((k * x + ε * c) * (x - k * ε * c)) := by
    linear_combination p.A * x * r1 + u * h + k * H * hx + ε * x * c * H * hk + k * c ^ 2 * H * hε
  have eM : (p.A ^ 2 * x ^ 2 + u ^ 2) * M = H * ((k * x + ε * c) * (u * p.A)) := by
    linear_combination p.A * x * h - u * r1
  refine (mul_eq_zero.1 (?_ : (H * (k * x + ε * c)) * _ = 0)).resolve_left (mul_ne_zero hH hq)
  linear_combination (p.A ^ 2 * x ^ 2 + u ^ 2) * r2 -
    (p.γ * p.d * x + p.e * (p.a * u - p.b * c)) * eN -
    (p.γ * p.e * x - p.d * (p.a * u - p.b * c)) * eM + H * p.δ * (p.a * c + p.b * u) * e1

end defs

/-- `z c` and `z u` for `z = c + i u` on the circle. -/
noncomputable def cc : ℂ[X] := C (1 / 2) * (X ^ 2 + 1)
noncomputable def uu : ℂ[X] := C (-Complex.I / 2) * (X ^ 2 - 1)

theorem circle : cc ^ 2 + uu ^ 2 = (X : ℂ[X]) ^ 2 := by
  have h1 : (C (1 / 2) : ℂ[X]) ^ 2 = C (1 / 4) := by rw [← C_pow]; norm_num
  have h2 : (C (-Complex.I / 2) : ℂ[X]) ^ 2 = -C (1 / 4) := by
    rw [← C_pow, div_pow, neg_sq, Complex.I_sq, ← C_neg]; norm_num
  have h3 : (4 : ℂ[X]) * C (1 / 4) = 1 := by
    rw [show (4 : ℂ[X]) = C 4 from rfl, ← C_mul]; norm_num
  rw [cc, uu, mul_pow, mul_pow, h1, h2]
  linear_combination X ^ 2 * h3

@[simp] theorem eval_cc (z : ℂ) : cc.eval z = (z ^ 2 + 1) / 2 := by simp [cc]; ring
@[simp] theorem eval_uu (z : ℂ) : uu.eval z = -Complex.I * (z ^ 2 - 1) / 2 := by simp [uu]; ring

/-- The five products `x², xc, xu, c², uc` are linearly independent. -/
theorem extract {p q r s t : ℂ}
    (h : C p * X ^ 2 + C q * (X * cc) + C r * (X * uu) + C s * cc ^ 2 + C t * (uu * cc) = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  have ev : ∀ z : ℂ, p * z ^ 2 + q * (z * ((z ^ 2 + 1) / 2)) + r * (z * (-Complex.I * (z ^ 2 - 1) / 2))
      + s * ((z ^ 2 + 1) / 2) ^ 2 + t * (-Complex.I * (z ^ 2 - 1) / 2 * ((z ^ 2 + 1) / 2)) = 0 :=
    fun z => by simpa using congrArg (eval z) h
  have i2 := Complex.I_sq
  have h1 := ev 1
  have h2 := ev (-1)
  have h3 := ev Complex.I
  have h4 := ev (-Complex.I)
  have h5 := ev 2
  norm_num [i2] at h1 h2 h3 h4
  have q0 : q = 0 := by linear_combination (h1 - h2) / 2
  have h3' : -p - r = 0 := by linear_combination h3
  have h4' : -p + r = 0 := by linear_combination h4
  have p0 : p = 0 := by linear_combination -(h3' + h4') / 2
  have r0 : r = 0 := by linear_combination (h4' - h3') / 2
  have s0 : s = 0 := by linear_combination h1 - p0 - q0
  subst q0 p0 r0 s0
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have : t * Complex.I = 0 := by linear_combination (-4 / 15) * h5
  exact (mul_eq_zero.1 this).resolve_right Complex.I_ne_zero

/-- The constants as constant polynomials. -/
noncomputable def Data.poly (p : Data ℂ) : Data ℂ[X] :=
  ⟨C p.A, C p.B, C p.a, C p.b, C p.γ, C p.d, C p.e, C p.δ⟩

/-- What is known about the constants: no two of `(0,0,1), (1,0,A), (a,b,γ)` are parallel, nor two of
`(0,0,1), (1,0,B), (d,e,δ)`, and the first two rays of the first piece are not orthogonal. -/
structure Data.Good (p : Data ℂ) : Prop where
  A0 : p.A ≠ 0
  A1 : 1 + p.A ^ 2 ≠ 0
  B1 : 1 + p.B ^ 2 ≠ 0
  ab : ¬(p.a = 0 ∧ p.b = 0)
  de : ¬(p.d = 0 ∧ p.e = 0)
  a12 : ¬(p.b = 0 ∧ p.γ = p.A * p.a)
  b12 : ¬(p.e = 0 ∧ p.δ = p.B * p.d)

variable {p : Data ℂ}

theorem H_ne (hp : p.Good) : p.poly.H X cc uu ≠ 0 := fun h => by
  have key : C (p.A * p.γ * p.e + p.a * p.e) * X ^ 2 + C (p.A * p.d * p.b) * (X * cc) +
      C (p.γ * p.d - p.A * p.a * p.d) * (X * uu) + C (-(p.a * p.e)) * cc ^ 2 +
      C (-(p.b * p.e)) * (uu * cc) = 0 := by
    rw [← h]
    simp only [Data.H, Data.poly, C_add, C_mul, C_sub, C_neg]
    linear_combination -(C p.a * C p.e) * circle
  obtain ⟨-, h2, h3, h4, h5⟩ := extract key
  have e0 : p.e = 0 := by
    by_contra e0
    exact hp.ab ⟨by simpa [e0] using h4, by simpa [e0] using h5⟩
  have d0 : p.d ≠ 0 := fun d0 => hp.de ⟨d0, e0⟩
  refine hp.a12 ⟨by simpa [d0, hp.A0] using h2, ?_⟩
  exact mul_right_cancel₀ d0 (by linear_combination h3)

/-- Equal angles: the second contact is not an identity on a component. -/
theorem equal_case (hp : p.Good) {k ε : ℂ} (hk : k ^ 2 = 1 + p.A ^ 2) (hε : ε ^ 2 = 1)
    (hB : p.B = ε * p.A)
    (h : uu * p.poly.N X cc uu + C p.A * X * p.poly.M X cc uu = C k * uu * p.poly.H X cc uu) :
    False := by
  have k0 : k ≠ 0 := by rintro rfl; exact hp.A1 (by rw [← hk]; ring)
  have ε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have hq : C k * X + C ε * cc ≠ 0 := fun e => by
    have := congrArg (eval 0) e
    simp [ε0] at this
  have := component p.poly X cc uu (k := C k) (ε := C ε) circle
    (by simp only [Data.poly]; rw [← C_pow, hk]; simp) (by rw [← C_pow, hε]; simp)
    (by simp only [Data.poly]; rw [hB, C_mul]) (H_ne hp) hq h
  have key : C (p.γ * p.d - p.A * p.a * p.d) * X ^ 2 +
      C (-(k * ε * p.γ * p.d) - p.b * p.e + k * p.δ * p.a) * (X * cc) +
      C (p.a * p.e + p.A * p.γ * p.e + k * p.δ * p.b) * (X * uu) +
      C (k * ε * p.b * p.e - ε * p.δ * p.a + p.A * p.a * p.d) * cc ^ 2 +
      C (-(k * ε * p.a * p.e) + p.A * p.d * p.b - ε * p.δ * p.b) * (uu * cc) = 0 := by
    rw [← this]
    simp only [Data.poly, C_add, C_mul, C_sub, C_neg]
    linear_combination (C p.A * C p.a * C p.d) * circle
  obtain ⟨h1, h2, h3, h4, h5⟩ := extract key
  have h1' : p.d * (p.γ - p.A * p.a) = 0 := by linear_combination h1
  have be : p.A ^ 2 * (p.b * p.e) = 0 := by
    linear_combination (-p.b * p.e) * hk + k * ε * h4 + h2 + k * ε * h1 +
      (-k ^ 2 * p.b * p.e + k * p.δ * p.a) * hε
  have be' : p.b * p.e = 0 := (mul_eq_zero.1 be).resolve_left (pow_ne_zero 2 hp.A0)
  rcases mul_eq_zero.1 h1' with d0 | hγ
  · have e0 : p.e ≠ 0 := fun e0 => hp.de ⟨d0, e0⟩
    have b0 : p.b = 0 := (mul_eq_zero.1 be').resolve_right e0
    have a0 : p.a ≠ 0 := fun a0 => hp.ab ⟨a0, b0⟩
    rw [b0, d0] at h5
    simp [k0, ε0, a0, e0] at h5
  · have hγ' : p.γ = p.A * p.a := by linear_combination hγ
    have b0 : p.b ≠ 0 := fun b0 => hp.a12 ⟨b0, hγ'⟩
    have e0 : p.e = 0 := (mul_eq_zero.1 be').resolve_left b0
    rw [e0] at h5
    have : p.b * (p.A * p.d - ε * p.δ) = 0 := by linear_combination h5
    have := (mul_eq_zero.1 this).resolve_left b0
    refine hp.b12 ⟨e0, ?_⟩
    rw [hB]
    linear_combination -ε * this - p.δ * hε

/-- The quadratic form is no square if the angles differ. -/
theorem not_square {k l : ℂ} (k0 : k ≠ 0) (l0 : l ≠ 0) (kl : k ≠ l) (T : ℂ[X]) :
    C k * X ^ 2 - C l * cc ^ 2 ≠ T ^ 2 := fun h => by
  have hT : T.degree ≠ 0 := fun h0 => by
    obtain ⟨t, rfl⟩ : ∃ t, T = C t := ⟨_, eq_C_of_degree_eq_zero h0⟩
    have e : ∀ z : ℂ, k * z ^ 2 - l * ((z ^ 2 + 1) / 2) ^ 2 = t ^ 2 := fun z => by
      simpa using congrArg (eval z) h
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    exact l0 (by linear_combination -(e2 - 4 * e1 + 3 * e0) / 3)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root T hT
  have hz : T.eval z = 0 := hz
  have h0 : k * z ^ 2 - l * ((z ^ 2 + 1) / 2) ^ 2 = 0 := by
    have := congrArg (eval z) h; simpa [hz] using this
  have h1 : 2 * k * z - l * ((z ^ 2 + 1) * z) = 0 := by
    have := congrArg (fun q => eval z (derivative q)) h
    simp [hz, cc, derivative_pow] at this
    linear_combination this
  have z0 : z ≠ 0 := by rintro rfl; simp [l0] at h0
  have h2 : 2 * k - l * (z ^ 2 + 1) = 0 := mul_right_cancel₀ z0 (by linear_combination h1)
  -- `4 k z² = l (z²+1)²` and `2k = l (z²+1)`: `2 z² = z² + 1`
  have h3 : (l * (z ^ 2 + 1)) * (z ^ 2 - 1) = 0 := by linear_combination 4 * h0 - 2 * z ^ 2 * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact k0 (by linear_combination (h2 + h4) / 2)
  · exact kl (by linear_combination (h2 + l * h4) / 2)

/-- **The eliminant is not 0.** -/
theorem elim_ne (hp : p.Good) :
    p.poly.N X cc uu ^ 2 + p.poly.M X cc uu ^ 2 - p.poly.H X cc uu ^ 2 ≠ 0 := fun h => by
  have sq := square p.poly X cc uu circle h
  have hH := H_ne hp
  by_cases hAB : p.A ^ 2 = p.B ^ 2
  · obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (1 + p.A ^ 2) (n := 2) (by norm_num)
    obtain ⟨ε, hε, hB⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ p.B = ε * p.A := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hAB with e | e
      · exact ⟨1, by norm_num, by rw [e]; ring⟩
      · exact ⟨-1, by norm_num, by rw [e]; ring⟩
    have hC : (C k : ℂ[X]) ^ 2 = 1 + C p.A ^ 2 := by rw [← C_pow, hk]; simp
    have hC2 : (C p.B : ℂ[X]) ^ 2 = C p.A ^ 2 := by rw [← C_pow, ← hAB]; simp
    have : (uu * p.poly.N X cc uu + C p.A * X * p.poly.M X cc uu) ^ 2 =
        (C k * uu * p.poly.H X cc uu) ^ 2 := by
      rw [show C p.A = p.poly.A from rfl, sq]
      simp only [show p.poly.A = C p.A from rfl, show p.poly.B = C p.B from rfl]
      linear_combination -(p.poly.H X cc uu ^ 2 * cc ^ 2) * hC2 -
        (p.poly.H X cc uu ^ 2 * uu ^ 2) * hC - (p.poly.H X cc uu ^ 2 * (1 + C p.A ^ 2)) * circle
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e | e
    · exact equal_case hp hk hε hB e
    · exact equal_case hp (k := -k) (by rw [neg_sq, hk]) hε hB (by rw [e, C_neg]; ring)
  · obtain ⟨T, hT⟩ : p.poly.H X cc uu ∣ uu * p.poly.N X cc uu + p.poly.A * X * p.poly.M X cc uu :=
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 ⟨_, sq⟩
    rw [hT, mul_pow] at sq
    have := mul_left_cancel₀ (pow_ne_zero 2 hH) sq
    refine not_square (k := 1 + p.A ^ 2) (l := 1 + p.B ^ 2) hp.A1 hp.B1 (fun e => hAB (by linear_combination e))
      T ?_
    rw [this]; simp [Data.poly]

theorem elim_degree : (p.poly.N X cc uu ^ 2 + p.poly.M X cc uu ^ 2 -
    p.poly.H X cc uu ^ 2).natDegree ≤ 8 := by
  have hc : cc.natDegree ≤ 2 := by unfold cc; compute_degree
  have hu : uu.natDegree ≤ 2 := by unfold uu; compute_degree
  have hv : (C p.a * uu - C p.b * cc).natDegree ≤ 2 := by compute_degree; simp [hc, hu]
  have hw : (C p.a * cc + C p.b * uu).natDegree ≤ 2 := by compute_degree; simp [hc, hu]
  have hH : (p.poly.H X cc uu).natDegree ≤ 4 := by
    simp only [Data.H, Data.poly]; compute_degree; all_goals first | omega | simp [hc, hu, hv, hw]
  have hN : (p.poly.N X cc uu).natDegree ≤ 4 := by
    simp only [Data.N, Data.poly]; compute_degree; all_goals first | omega | simp [hc, hu, hv, hw]
  have hM : (p.poly.M X cc uu).natDegree ≤ 4 := by
    simp only [Data.M, Data.poly]; compute_degree; all_goals first | omega | simp [hc, hu, hv, hw]
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  all_goals refine natDegree_pow_le.trans ?_; omega

end ThreeContacts
