import LinkedWings.Space

/-! # The polynomial identities of 072i in coordinates

The parameter is chosen such that the first ray is `U = (s, t, 0)` in an orthonormal frame, so `U·U = s² + t²`, with the root `(1 : i)`.
A linear form is `s f + t g` with `f g : Fin 3 → ℝ`; its value at that root is `cv f g`. -/

open Complex

namespace LinkedWings

/-- The vector `s f + t g` vanishes only for `s = t = 0`. -/
def Ind (f g : Fin 3 → ℝ) : Prop := ∀ s t : ℝ, (∀ i, s * f i + t * g i = 0) → s = 0 ∧ t = 0

/-- The value at the parameter `(1 : i)`. -/
def cv (f g : Fin 3 → ℝ) (i : Fin 3) : ℂ := f i + g i * I

theorem cv_zero {f g : Fin 3 → ℝ} {i : Fin 3} : cv f g i = 0 ↔ f i = 0 ∧ g i = 0 := by
  simp [cv, Complex.ext_iff]

theorem Ind.cv_ne {f g : Fin 3 → ℝ} (h : Ind f g) (hz : ∀ i, cv f g i = 0) : False :=
  one_ne_zero (h 1 0 fun i => by rw [(cv_zero.1 (hz i)).1]; ring).1

/-- `s f + t g` is not a multiple of one fixed vector for all parameters. -/
theorem Ind.not_fixed {f g : Fin 3 → ℝ} (h : Ind f g) (k : Fin 3) (c : Fin 3 → ℝ) (hf : ∀ i, f i = f k * c i) (hg : ∀ i, g i = g k * c i) :
    False := by
  obtain ⟨h1, h2⟩ := h (g k) (-f k) fun i => by rw [hf i, hg i]; ring
  exact one_ne_zero (h 1 0 fun i => by rw [hf i, show f k = 0 by linarith]; ring).1

/-- A real polynomial that vanishes at all real numbers vanishes at `i`. -/
theorem at_I (p : Polynomial ℝ) (h : ∀ t : ℝ, p.eval t = 0) : Polynomial.aeval I p = 0 := by
  rw [Polynomial.funext (p := p) (q := 0) (by simpa using h), map_zero]

open Polynomial in
/-- A right angle for all parameters. -/
theorem lift2 {f g f' g' : Fin 3 → ℝ}
    (h : ∀ t, (f 0 + t * g 0) * (f' 0 + t * g' 0) + (f 1 + t * g 1) * (f' 1 + t * g' 1) + (f 2 + t * g 2) * (f' 2 + t * g' 2) = 0) :
    cv f g 0 * cv f' g' 0 + cv f g 1 * cv f' g' 1 + cv f g 2 * cv f' g' 2 = 0 := by
  have := at_I ((C (f 0) + X * C (g 0)) * (C (f' 0) + X * C (g' 0)) + (C (f 1) + X * C (g 1)) * (C (f' 1) + X * C (g' 1)) +
    (C (f 2) + X * C (g 2)) * (C (f' 2) + X * C (g' 2))) (fun t => by simp; linear_combination h t)
  simp only [map_add, map_mul, aeval_C, aeval_X, coe_algebraMap] at this
  rw [← this]; simp only [cv]; ring

open Polynomial in
/-- The common normals of `U,V` and of `P,Q` at a right angle for all parameters. -/
theorem lift4 {v v' p p' q q' : Fin 3 → ℝ}
    (h : ∀ t, ((p 0 + t * p' 0) + t * (p 1 + t * p' 1)) * ((v 0 + t * v' 0) * (q 0 + t * q' 0) + (v 1 + t * v' 1) * (q 1 + t * q' 1) +
      (v 2 + t * v' 2) * (q 2 + t * q' 2)) - ((q 0 + t * q' 0) + t * (q 1 + t * q' 1)) * ((v 0 + t * v' 0) * (p 0 + t * p' 0) +
      (v 1 + t * v' 1) * (p 1 + t * p' 1) + (v 2 + t * v' 2) * (p 2 + t * p' 2)) = 0) :
    (cv p p' 0 + I * cv p p' 1) * (cv v v' 0 * cv q q' 0 + cv v v' 1 * cv q q' 1 + cv v v' 2 * cv q q' 2) -
      (cv q q' 0 + I * cv q q' 1) * (cv v v' 0 * cv p p' 0 + cv v v' 1 * cv p p' 1 + cv v v' 2 * cv p p' 2) = 0 := by
  have := at_I (((C (p 0) + X * C (p' 0)) + X * (C (p 1) + X * C (p' 1))) * ((C (v 0) + X * C (v' 0)) * (C (q 0) + X * C (q' 0)) +
      (C (v 1) + X * C (v' 1)) * (C (q 1) + X * C (q' 1)) + (C (v 2) + X * C (v' 2)) * (C (q 2) + X * C (q' 2))) -
      ((C (q 0) + X * C (q' 0)) + X * (C (q 1) + X * C (q' 1))) * ((C (v 0) + X * C (v' 0)) * (C (p 0) + X * C (p' 0)) +
      (C (v 1) + X * C (v' 1)) * (C (p 1) + X * C (p' 1)) + (C (v 2) + X * C (v' 2)) * (C (p 2) + X * C (p' 2))))
    (fun t => by simp; linear_combination h t)
  simp only [map_add, map_sub, map_mul, aeval_C, aeval_X, coe_algebraMap] at this
  rw [← this]; simp only [cv]; ring

/-- `V` at a right angle to `U = (s,t,0)`: `V = (-c t, c s, l)`. -/
theorem wing {v v' : Fin 3 → ℝ} (h : ∀ t, (v 0 + t * v' 0) + t * (v 1 + t * v' 1) = 0) : v 0 = 0 ∧ v' 1 = 0 ∧ v 1 = -v' 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h (-1)
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `P` at a right angle to the mate `(-t,s,0)` of `U`: `P = (k s, k t, g)`, and `k ≠ 0`. -/
theorem tip {p p' : Fin 3 → ℝ} (hi : Ind p p') (h : ∀ t, -t * (p 0 + t * p' 0) + (p 1 + t * p' 1) = 0) :
    p 1 = 0 ∧ p' 0 = 0 ∧ p' 1 = p 0 ∧ p 0 ≠ 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h (-1)
  have a : p 1 = 0 := by linarith
  have c : p' 0 = 0 := by linarith
  have d : p' 1 = p 0 := by linarith
  refine ⟨a, c, d, fun e => hi.not_fixed 2 ![0, 0, 1] (fun i => ?_) fun i => ?_⟩ <;> fin_cases i <;> simp [a, c, d, e]

/-- **072i, section 2**: if `det(U,V,Z)` vanishes for all parameters, `U·Z` is a constant multiple of `s² + t²`. -/
theorem one_basis_poly {v v' z z' : Fin 3 → ℝ} (hi : Ind v v') (hV : ∀ t, (v 0 + t * v' 0) + t * (v 1 + t * v' 1) = 0)
    (hd : ∀ s t, t * (s * v 2 + t * v' 2) * (s * z 0 + t * z' 0) - s * (s * v 2 + t * v' 2) * (s * z 1 + t * z' 1) +
      (s * (s * v 1 + t * v' 1) - t * (s * v 0 + t * v' 0)) * (s * z 2 + t * z' 2) = 0) :
    (v 2 = 0 ∧ v' 2 = 0) ∨ ∃ k, ∀ s t, s * (s * z 0 + t * z' 0) + t * (s * z 1 + t * z' 1) = k * (s ^ 2 + t ^ 2) := by
  obtain ⟨a, c, e⟩ := wing hV
  by_cases h : v 2 = 0 ∧ v' 2 = 0
  · exact Or.inl h
  right
  have d1 := hd 1 0; have d2 := hd 0 1; have d3 := hd 1 1; have d4 := hd 1 (-1)
  simp only [a, c, e] at d1 d2 d3 d4
  have pos : v 2 ^ 2 + v' 2 ^ 2 ≠ 0 := fun h0 => h ⟨by nlinarith [sq_nonneg (v 2), sq_nonneg (v' 2)], by nlinarith [sq_nonneg (v 2), sq_nonneg (v' 2)]⟩
  have k1 : v 2 * (z 1 + z' 0) + v' 2 * (z 0 - z' 1) = 0 := by linear_combination (d3 + d4) / 2 - 2 * d1
  have k2 : v 2 * (z 0 - z' 1) - v' 2 * (z 1 + z' 0) = 0 := by linear_combination (d3 - d4) / 2 - 2 * d2
  have A : z 1 + z' 0 = 0 := by
    have : (v 2 ^ 2 + v' 2 ^ 2) * (z 1 + z' 0) = 0 := by linear_combination v 2 * k1 - v' 2 * k2
    exact (mul_eq_zero.1 this).resolve_left pos
  have B : z 0 - z' 1 = 0 := by
    have : (v 2 ^ 2 + v' 2 ^ 2) * (z 0 - z' 1) = 0 := by linear_combination v' 2 * k1 + v 2 * k2
    exact (mul_eq_zero.1 this).resolve_left pos
  exact ⟨z 0, fun s t => by linear_combination s * t * A - t ^ 2 * B⟩

/-- `cv` of a wing and of a tip. -/
theorem cv_wing {v v' : Fin 3 → ℝ} (h : v 0 = 0 ∧ v' 1 = 0 ∧ v 1 = -v' 0) : cv v v' 0 = v' 0 * I ∧ cv v v' 1 = -v' 0 := by
  simp [cv, h.1, h.2.1, h.2.2]

theorem cv_tip {p p' : Fin 3 → ℝ} (h : p 1 = 0 ∧ p' 0 = 0 ∧ p' 1 = p 0 ∧ p 0 ≠ 0) : cv p p' 0 = p 0 ∧ cv p p' 1 = p 0 * I := by
  simp [cv, h.1, h.2.1, h.2.2.1]

/-- **072i, section 3, first contact**: `P` at a right angle to the mate of `U`. -/
theorem two_bases_poly₁ {v v' p p' q q' : Fin 3 → ℝ} (ip : Ind p p') (hV : ∀ t, (v 0 + t * v' 0) + t * (v 1 + t * v' 1) = 0)
    (hP : ∀ t, -t * (p 0 + t * p' 0) + (p 1 + t * p' 1) = 0)
    (hPQ : cv p p' 0 * cv q q' 0 + cv p p' 1 * cv q q' 1 + cv p p' 2 * cv q q' 2 = 0)
    (hXY : (cv p p' 0 + I * cv p p' 1) * (cv v v' 0 * cv q q' 0 + cv v v' 1 * cv q q' 1 + cv v v' 2 * cv q q' 2) -
      (cv q q' 0 + I * cv q q' 1) * (cv v v' 0 * cv p p' 0 + cv v v' 1 * cv p p' 1 + cv v v' 2 * cv p p' 2) = 0) :
    (v 2 = 0 ∧ v' 2 = 0) ∨ (p 2 = 0 ∧ p' 2 = 0) ∨ (q 2 = 0 ∧ q' 2 = 0) := by
  obtain ⟨v0, v1⟩ := cv_wing (wing hV)
  obtain ⟨p0, p1⟩ := cv_tip (tip ip hP)
  simp only [← cv_zero]
  rw [v0, v1, p0, p1] at hXY
  rw [p0, p1] at hPQ
  have : cv v v' 2 * (cv p p' 2 * (cv p p' 2 * cv q q' 2)) = 0 := by
    linear_combination (p 0 : ℂ) * hXY + cv p p' 2 * cv v v' 2 * hPQ - (p 0 ^ 2 * (v' 0 * I * cv q q' 0 - v' 0 * cv q q' 1 + cv v v' 2 * cv q q' 2)) * I_sq
  simp only [mul_eq_zero] at this
  tauto

/-- **072i, section 3, second contact**: the mate `R` of `P` (both at a right angle to `h`) at a right angle to the mate of `U`. -/
theorem two_bases_poly₂ {v v' p p' q q' r r' h : Fin 3 → ℝ} (ip : Ind p p') (iq : Ind q q') (ir : Ind r r') (h0 : ∃ i, h i ≠ 0)
    (hV : ∀ t, (v 0 + t * v' 0) + t * (v 1 + t * v' 1) = 0) (hR : ∀ t, -t * (r 0 + t * r' 0) + (r 1 + t * r' 1) = 0)
    (hPQ : cv p p' 0 * cv q q' 0 + cv p p' 1 * cv q q' 1 + cv p p' 2 * cv q q' 2 = 0)
    (hPR : cv p p' 0 * cv r r' 0 + cv p p' 1 * cv r r' 1 + cv p p' 2 * cv r r' 2 = 0)
    (hP : h 0 * cv p p' 0 + h 1 * cv p p' 1 + h 2 * cv p p' 2 = 0) (hRh : h 0 * cv r r' 0 + h 1 * cv r r' 1 + h 2 * cv r r' 2 = 0)
    (hXY : (cv p p' 0 + I * cv p p' 1) * (cv v v' 0 * cv q q' 0 + cv v v' 1 * cv q q' 1 + cv v v' 2 * cv q q' 2) -
      (cv q q' 0 + I * cv q q' 1) * (cv v v' 0 * cv p p' 0 + cv v v' 1 * cv p p' 1 + cv v v' 2 * cv p p' 2) = 0) :
    (v 2 = 0 ∧ v' 2 = 0) ∨ (r 2 = 0 ∧ r' 2 = 0) ∨ (p 2 = 0 ∧ p' 2 = 0) := by
  obtain ⟨v0, v1⟩ := cv_wing (wing hV)
  have T := tip ir hR
  obtain ⟨r0, r1⟩ := cv_tip T
  have k0 : (r 0 : ℂ) ≠ 0 := by exact_mod_cast T.2.2.2
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  have l0 : cv v v' 2 ≠ 0 := fun h => c1 (cv_zero.1 h).1 (cv_zero.1 h).2
  have g0 : cv r r' 2 ≠ 0 := fun h => c2 (cv_zero.1 h).1 (cv_zero.1 h).2
  have p20 : cv p p' 2 ≠ 0 := fun h => c3 (cv_zero.1 h).1 (cv_zero.1 h).2
  rw [v0, v1] at hXY
  -- `Q` is at a right angle to `R` as well
  have hRQ : cv r r' 0 * cv q q' 0 + cv r r' 1 * cv q q' 1 + cv r r' 2 * cv q q' 2 = 0 := by
    have : cv v v' 2 * (cv p p' 2 * (cv r r' 0 * cv q q' 0 + cv r r' 1 * cv q q' 1 + cv r r' 2 * cv q q' 2)) = 0 := by
      rw [r0, r1] at hPR ⊢
      linear_combination (-(r 0 : ℂ)) * hXY + cv v v' 2 * cv q q' 2 * hPR +
        r 0 * v' 0 * (cv p p' 1 * cv q q' 0 - cv p p' 0 * cv q q' 1) * I_sq
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left l0)).resolve_left p20
  have N : cv r r' 0 * cv r r' 0 + cv r r' 1 * cv r r' 1 + cv r r' 2 * cv r r' 2 = cv r r' 2 ^ 2 := by
    rw [r0, r1]; linear_combination (r 0 : ℂ) ^ 2 * I_sq
  -- the common normal of `P` and `R` is a multiple of `h`, and `Q` as well
  obtain ⟨Cx, C1, C2⟩ : ∃ C : Fin 3 → ℂ, C 0 = cv p p' 1 * cv r r' 2 - cv p p' 2 * cv r r' 1 ∧
      C 1 = cv p p' 2 * cv r r' 0 - cv p p' 0 * cv r r' 2 ∧ C 2 = cv p p' 0 * cv r r' 1 - cv p p' 1 * cv r r' 0 :=
    ⟨![_, _, _], rfl, rfl, rfl⟩
  obtain ⟨C2, C3⟩ := C2
  have hC : ∀ i j, (h i : ℂ) * Cx j = h j * Cx i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, C1, C2, C3]
    · linear_combination cv p p' 2 * hRh - cv r r' 2 * hP
    · linear_combination cv r r' 1 * hP - cv p p' 1 * hRh
    · linear_combination cv r r' 2 * hP - cv p p' 2 * hRh
    · linear_combination cv p p' 0 * hRh - cv r r' 0 * hP
    · linear_combination cv p p' 1 * hRh - cv r r' 1 * hP
    · linear_combination cv r r' 0 * hP - cv p p' 0 * hRh
  have qC : ∀ i j, cv q q' i * Cx j = cv q q' j * Cx i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, C1, C2, C3]
    · linear_combination cv p p' 2 * hRQ - cv r r' 2 * hPQ
    · linear_combination cv r r' 1 * hPQ - cv p p' 1 * hRQ
    · linear_combination cv r r' 2 * hPQ - cv p p' 2 * hRQ
    · linear_combination cv p p' 0 * hRQ - cv r r' 0 * hPQ
    · linear_combination cv p p' 1 * hRQ - cv r r' 1 * hPQ
    · linear_combination cv r r' 0 * hPQ - cv p p' 0 * hRQ
  obtain ⟨m, hm⟩ : ∃ m, Cx m ≠ 0 := by
    by_contra hc
    push Not at hc
    have := hc 0; have := hc 1
    have e : cv p p' 2 * cv r r' 2 ^ 2 = 0 := by
      rw [← N]; linear_combination cv r r' 2 * hPR + cv r r' 1 * C1 - cv r r' 0 * C2 - cv r r' 1 * hc 0 + cv r r' 0 * hc 1
    exact mul_ne_zero p20 (pow_ne_zero _ g0) e
  obtain ⟨k, hk⟩ := h0
  have hk' : (h k : ℂ) ≠ 0 := by exact_mod_cast hk
  have key : ∀ i, cv q q' i * h k = cv q q' k * h i := fun i => by
    refine mul_right_cancel₀ (pow_ne_zero 2 hm) ?_
    linear_combination h k * Cx m * qC i m + cv q q' m * Cx i * hC k m - h i * Cx m * qC k m - cv q q' m * Cx k * hC i m
  have re : ∀ i, q i * h k = q k * h i ∧ q' i * h k = q' k * h i := fun i => by
    have := key i
    simpa [cv, Complex.ext_iff] using this
  refine iq.not_fixed k (fun i => h i / h k) (fun i => ?_) fun i => ?_
  · have := (re i).1; field_simp; linarith
  · have := (re i).2; field_simp; linarith

end LinkedWings
