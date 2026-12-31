import QuarticPencil.Pencil
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# The octic on the isotropic conic (P31, section 3)

For a complex number `s = σ + i τ` the vector `m(s) = (2s, 1 - s², i (1 + s²))` (coordinates in the
orthonormal basis `U`) has `m·m = 0`.  Its real and imaginary parts are `stereoA U σ τ` and `stereoB U σ τ`:
two vectors at right angles of the same length `1 + σ² + τ²`.  `q(m(s)) = re4 + i im4` of these two vectors
is a polynomial of degree at most 8 in `s`, `octic Q U` (`octic_eval`).  The coefficients and the 66
equalities that sort a word of basis vectors are written by gen_five.py and gen_octic.py.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics (IsFrame exp3 ip3 onb_self onb_ne)
open QuarticMaximum Polynomial

namespace QuarticPencil

variable {Q : E → E → E → E → ℝ}

/-- The real part of `m(s) = (2s, 1 - s², i (1 + s²))`, `s = σ + i τ`. -/
noncomputable def stereoA (U : OrthonormalBasis (Fin 3) ℝ E) (σ τ : ℝ) : E :=
  (2 * σ) • U 0 + (1 - σ ^ 2 + τ ^ 2) • U 1 + (-(2 * σ * τ)) • U 2

/-- The imaginary part of `m(s)`. -/
noncomputable def stereoB (U : OrthonormalBasis (Fin 3) ℝ E) (σ τ : ℝ) : E :=
  (2 * τ) • U 0 + (-(2 * σ * τ)) • U 1 + (1 + σ ^ 2 - τ ^ 2) • U 2

/-- The coefficients of `q(m(s))` as a polynomial in `s`. -/
noncomputable def octicCoeff (Q : E → E → E → E → ℝ) (U : OrthonormalBasis (Fin 3) ℝ E) : Fin 9 → ℂ :=
  ![⟨(1) * Q (U 1) (U 1) (U 1) (U 1) + (-6) * Q (U 1) (U 1) (U 2) (U 2) + (1) * Q (U 2) (U 2) (U 2) (U 2),
      (4) * Q (U 1) (U 1) (U 1) (U 2) + (-4) * Q (U 1) (U 2) (U 2) (U 2)⟩,
    ⟨(8) * Q (U 0) (U 1) (U 1) (U 1) + (-24) * Q (U 0) (U 1) (U 2) (U 2),
      (24) * Q (U 0) (U 1) (U 1) (U 2) + (-8) * Q (U 0) (U 2) (U 2) (U 2)⟩,
    ⟨(24) * Q (U 0) (U 0) (U 1) (U 1) + (-24) * Q (U 0) (U 0) (U 2) (U 2) + (-4) * Q (U 1) (U 1) (U 1) (U 1) + (4) * Q (U 2) (U 2) (U 2) (U 2),
      (48) * Q (U 0) (U 0) (U 1) (U 2) + (-8) * Q (U 1) (U 1) (U 1) (U 2) + (-8) * Q (U 1) (U 2) (U 2) (U 2)⟩,
    ⟨(32) * Q (U 0) (U 0) (U 0) (U 1) + (-24) * Q (U 0) (U 1) (U 1) (U 1) + (-24) * Q (U 0) (U 1) (U 2) (U 2),
      (32) * Q (U 0) (U 0) (U 0) (U 2) + (-24) * Q (U 0) (U 1) (U 1) (U 2) + (-24) * Q (U 0) (U 2) (U 2) (U 2)⟩,
    ⟨(16) * Q (U 0) (U 0) (U 0) (U 0) + (-48) * Q (U 0) (U 0) (U 1) (U 1) + (-48) * Q (U 0) (U 0) (U 2) (U 2) + (6) * Q (U 1) (U 1) (U 1) (U 1) + (12) * Q (U 1) (U 1) (U 2) (U 2) + (6) * Q (U 2) (U 2) (U 2) (U 2),
      0⟩,
    ⟨(-32) * Q (U 0) (U 0) (U 0) (U 1) + (24) * Q (U 0) (U 1) (U 1) (U 1) + (24) * Q (U 0) (U 1) (U 2) (U 2),
      (32) * Q (U 0) (U 0) (U 0) (U 2) + (-24) * Q (U 0) (U 1) (U 1) (U 2) + (-24) * Q (U 0) (U 2) (U 2) (U 2)⟩,
    ⟨(24) * Q (U 0) (U 0) (U 1) (U 1) + (-24) * Q (U 0) (U 0) (U 2) (U 2) + (-4) * Q (U 1) (U 1) (U 1) (U 1) + (4) * Q (U 2) (U 2) (U 2) (U 2),
      (-48) * Q (U 0) (U 0) (U 1) (U 2) + (8) * Q (U 1) (U 1) (U 1) (U 2) + (8) * Q (U 1) (U 2) (U 2) (U 2)⟩,
    ⟨(-8) * Q (U 0) (U 1) (U 1) (U 1) + (24) * Q (U 0) (U 1) (U 2) (U 2),
      (24) * Q (U 0) (U 1) (U 1) (U 2) + (-8) * Q (U 0) (U 2) (U 2) (U 2)⟩,
    ⟨(1) * Q (U 1) (U 1) (U 1) (U 1) + (-6) * Q (U 1) (U 1) (U 2) (U 2) + (1) * Q (U 2) (U 2) (U 2) (U 2),
      (-4) * Q (U 1) (U 1) (U 1) (U 2) + (4) * Q (U 1) (U 2) (U 2) (U 2)⟩]

/-- `q(m(s))` as a polynomial in `s`. -/
noncomputable def octic (Q : E → E → E → E → ℝ) (U : OrthonormalBasis (Fin 3) ℝ E) : ℂ[X] :=
  C (octicCoeff Q U 0) + C (octicCoeff Q U 1) * X + C (octicCoeff Q U 2) * X ^ 2 + C (octicCoeff Q U 3) * X ^ 3 + C (octicCoeff Q U 4) * X ^ 4 + C (octicCoeff Q U 5) * X ^ 5 + C (octicCoeff Q U 6) * X ^ 6 + C (octicCoeff Q U 7) * X ^ 7 + C (octicCoeff Q U 8) * X ^ 8

theorem octic_degree (Q : E → E → E → E → ℝ) (U : OrthonormalBasis (Fin 3) ℝ E) : (octic Q U).natDegree ≤ 8 := by
  unfold octic; compute_degree

theorem octic_coeff {U : OrthonormalBasis (Fin 3) ℝ E} (h : octic Q U = 0) (k : Fin 9) : octicCoeff Q U k = 0 := by
  have c : ∀ n : ℕ, (octic Q U).coeff n = 0 := fun n => by rw [h]; simp
  fin_cases k
  · simpa [octic, coeff_C, coeff_X] using c 0
  · simpa [octic, coeff_C, coeff_X] using c 1
  · simpa [octic, coeff_C, coeff_X] using c 2
  · simpa [octic, coeff_C, coeff_X] using c 3
  · simpa [octic, coeff_C, coeff_X] using c 4
  · simpa [octic, coeff_C, coeff_X] using c 5
  · simpa [octic, coeff_C, coeff_X] using c 6
  · simpa [octic, coeff_C, coeff_X] using c 7
  · simpa [octic, coeff_C, coeff_X] using c 8

/-- A quartic in the coordinates of an orthonormal basis. -/
theorem expand4 (hQ : IsQuartic Q) (U : OrthonormalBasis (Fin 3) ℝ E) (x y z w : E) :
    Q x y z w = ∑ i, ∑ j, ∑ k, ∑ l,
      ⟪U i, x⟫_ℝ * ⟪U j, y⟫_ℝ * ⟪U k, z⟫_ℝ * ⟪U l, w⟫_ℝ * Q (U i) (U j) (U k) (U l) := by
  have e : Q x y z w = Q (⟪U 0, x⟫_ℝ • U 0 + ⟪U 1, x⟫_ℝ • U 1 + ⟪U 2, x⟫_ℝ • U 2)
      (⟪U 0, y⟫_ℝ • U 0 + ⟪U 1, y⟫_ℝ • U 1 + ⟪U 2, y⟫_ℝ • U 2) (⟪U 0, z⟫_ℝ • U 0 + ⟪U 1, z⟫_ℝ • U 1 + ⟪U 2, z⟫_ℝ • U 2)
      (⟪U 0, w⟫_ℝ • U 0 + ⟪U 1, w⟫_ℝ • U 1 + ⟪U 2, w⟫_ℝ • U 2) := by
    rw [← exp3 U x, ← exp3 U y, ← exp3 U z, ← exp3 U w]
  rw [e]
  simp only [hQ.add, hQ.add2, hQ.add3, hQ.add4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4, Fin.sum_univ_three]
  ring

theorem stereo_coords (U : OrthonormalBasis (Fin 3) ℝ E) (σ τ : ℝ) :
    (⟪U 0, stereoA U σ τ⟫_ℝ = 2 * σ ∧ ⟪U 1, stereoA U σ τ⟫_ℝ = 1 - σ ^ 2 + τ ^ 2 ∧ ⟪U 2, stereoA U σ τ⟫_ℝ = -(2 * σ * τ)) ∧
      ⟪U 0, stereoB U σ τ⟫_ℝ = 2 * τ ∧ ⟪U 1, stereoB U σ τ⟫_ℝ = -(2 * σ * τ) ∧ ⟪U 2, stereoB U σ τ⟫_ℝ = 1 + σ ^ 2 - τ ^ 2 := by
  have n01 := onb_ne U (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne U (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne U (show (1 : Fin 3) ≠ 2 by decide)
  have n10 := onb_ne U (show (1 : Fin 3) ≠ 0 by decide)
  have n20 := onb_ne U (show (2 : Fin 3) ≠ 0 by decide)
  have n21 := onb_ne U (show (2 : Fin 3) ≠ 1 by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [stereoA, stereoB, inner_add_right, inner_smul_right, onb_self, n01, n02, n12, n10, n20, n21] <;> ring

/-- The two vectors are at right angles and have the same length. -/
theorem stereo_inner (U : OrthonormalBasis (Fin 3) ℝ E) (σ τ : ℝ) :
    ⟪stereoA U σ τ, stereoB U σ τ⟫_ℝ = 0 ∧ ⟪stereoA U σ τ, stereoA U σ τ⟫_ℝ = (1 + σ ^ 2 + τ ^ 2) ^ 2 ∧
      ⟪stereoB U σ τ, stereoB U σ τ⟫_ℝ = (1 + σ ^ 2 + τ ^ 2) ^ 2 := by
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := stereo_coords U σ τ
  refine ⟨?_, ?_, ?_⟩
  · rw [ip3 U, a0, a1, a2, b0, b1, b2]; ring
  · rw [ip3 U, a0, a1, a2]; ring
  · rw [ip3 U, b0, b1, b2]; ring

/-- **The octic**: `q(m(s)) = re4 + i im4` is the value of the polynomial at `s = σ + i τ`. -/
theorem octic_eval (hQ : IsQuartic Q) (U : OrthonormalBasis (Fin 3) ℝ E) (σ τ : ℝ) :
    (octic Q U).eval (⟨σ, τ⟩ : ℂ) =
      ⟨re4 Q (stereoA U σ τ) (stereoB U σ τ), im4 Q (stereoA U σ τ) (stereoB U σ τ)⟩ := by
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := stereo_coords U σ τ
  have s0010 : Q (U 0) (U 0) (U 1) (U 0) = Q (U 0) (U 0) (U 0) (U 1) :=
    hQ.swap34 (U 0) (U 0) (U 1) (U 0)
  have s0020 : Q (U 0) (U 0) (U 2) (U 0) = Q (U 0) (U 0) (U 0) (U 2) :=
    hQ.swap34 (U 0) (U 0) (U 2) (U 0)
  have s0021 : Q (U 0) (U 0) (U 2) (U 1) = Q (U 0) (U 0) (U 1) (U 2) :=
    hQ.swap34 (U 0) (U 0) (U 2) (U 1)
  have s0100 : Q (U 0) (U 1) (U 0) (U 0) = Q (U 0) (U 0) (U 0) (U 1) :=
    (hQ.swap23 (U 0) (U 1) (U 0) (U 0)).trans (hQ.swap34 (U 0) (U 0) (U 1) (U 0))
  have s0101 : Q (U 0) (U 1) (U 0) (U 1) = Q (U 0) (U 0) (U 1) (U 1) :=
    hQ.swap23 (U 0) (U 1) (U 0) (U 1)
  have s0102 : Q (U 0) (U 1) (U 0) (U 2) = Q (U 0) (U 0) (U 1) (U 2) :=
    hQ.swap23 (U 0) (U 1) (U 0) (U 2)
  have s0110 : Q (U 0) (U 1) (U 1) (U 0) = Q (U 0) (U 0) (U 1) (U 1) :=
    (hQ.swap34 (U 0) (U 1) (U 1) (U 0)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 1))
  have s0120 : Q (U 0) (U 1) (U 2) (U 0) = Q (U 0) (U 0) (U 1) (U 2) :=
    (hQ.swap34 (U 0) (U 1) (U 2) (U 0)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 2))
  have s0121 : Q (U 0) (U 1) (U 2) (U 1) = Q (U 0) (U 1) (U 1) (U 2) :=
    hQ.swap34 (U 0) (U 1) (U 2) (U 1)
  have s0200 : Q (U 0) (U 2) (U 0) (U 0) = Q (U 0) (U 0) (U 0) (U 2) :=
    (hQ.swap23 (U 0) (U 2) (U 0) (U 0)).trans (hQ.swap34 (U 0) (U 0) (U 2) (U 0))
  have s0201 : Q (U 0) (U 2) (U 0) (U 1) = Q (U 0) (U 0) (U 1) (U 2) :=
    (hQ.swap23 (U 0) (U 2) (U 0) (U 1)).trans (hQ.swap34 (U 0) (U 0) (U 2) (U 1))
  have s0202 : Q (U 0) (U 2) (U 0) (U 2) = Q (U 0) (U 0) (U 2) (U 2) :=
    hQ.swap23 (U 0) (U 2) (U 0) (U 2)
  have s0210 : Q (U 0) (U 2) (U 1) (U 0) = Q (U 0) (U 0) (U 1) (U 2) :=
    (hQ.swap23 (U 0) (U 2) (U 1) (U 0)).trans ((hQ.swap34 (U 0) (U 1) (U 2) (U 0)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 2)))
  have s0211 : Q (U 0) (U 2) (U 1) (U 1) = Q (U 0) (U 1) (U 1) (U 2) :=
    (hQ.swap23 (U 0) (U 2) (U 1) (U 1)).trans (hQ.swap34 (U 0) (U 1) (U 2) (U 1))
  have s0212 : Q (U 0) (U 2) (U 1) (U 2) = Q (U 0) (U 1) (U 2) (U 2) :=
    hQ.swap23 (U 0) (U 2) (U 1) (U 2)
  have s0220 : Q (U 0) (U 2) (U 2) (U 0) = Q (U 0) (U 0) (U 2) (U 2) :=
    (hQ.swap34 (U 0) (U 2) (U 2) (U 0)).trans (hQ.swap23 (U 0) (U 2) (U 0) (U 2))
  have s0221 : Q (U 0) (U 2) (U 2) (U 1) = Q (U 0) (U 1) (U 2) (U 2) :=
    (hQ.swap34 (U 0) (U 2) (U 2) (U 1)).trans (hQ.swap23 (U 0) (U 2) (U 1) (U 2))
  have s1000 : Q (U 1) (U 0) (U 0) (U 0) = Q (U 0) (U 0) (U 0) (U 1) :=
    (hQ.swap12 (U 1) (U 0) (U 0) (U 0)).trans ((hQ.swap23 (U 0) (U 1) (U 0) (U 0)).trans (hQ.swap34 (U 0) (U 0) (U 1) (U 0)))
  have s1001 : Q (U 1) (U 0) (U 0) (U 1) = Q (U 0) (U 0) (U 1) (U 1) :=
    (hQ.swap12 (U 1) (U 0) (U 0) (U 1)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 1))
  have s1002 : Q (U 1) (U 0) (U 0) (U 2) = Q (U 0) (U 0) (U 1) (U 2) :=
    (hQ.swap12 (U 1) (U 0) (U 0) (U 2)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 2))
  have s1010 : Q (U 1) (U 0) (U 1) (U 0) = Q (U 0) (U 0) (U 1) (U 1) :=
    (hQ.swap12 (U 1) (U 0) (U 1) (U 0)).trans ((hQ.swap34 (U 0) (U 1) (U 1) (U 0)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 1)))
  have s1011 : Q (U 1) (U 0) (U 1) (U 1) = Q (U 0) (U 1) (U 1) (U 1) :=
    hQ.swap12 (U 1) (U 0) (U 1) (U 1)
  have s1012 : Q (U 1) (U 0) (U 1) (U 2) = Q (U 0) (U 1) (U 1) (U 2) :=
    hQ.swap12 (U 1) (U 0) (U 1) (U 2)
  have s1020 : Q (U 1) (U 0) (U 2) (U 0) = Q (U 0) (U 0) (U 1) (U 2) :=
    (hQ.swap12 (U 1) (U 0) (U 2) (U 0)).trans ((hQ.swap34 (U 0) (U 1) (U 2) (U 0)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 2)))
  have s1021 : Q (U 1) (U 0) (U 2) (U 1) = Q (U 0) (U 1) (U 1) (U 2) :=
    (hQ.swap12 (U 1) (U 0) (U 2) (U 1)).trans (hQ.swap34 (U 0) (U 1) (U 2) (U 1))
  have s1022 : Q (U 1) (U 0) (U 2) (U 2) = Q (U 0) (U 1) (U 2) (U 2) :=
    hQ.swap12 (U 1) (U 0) (U 2) (U 2)
  have s1100 : Q (U 1) (U 1) (U 0) (U 0) = Q (U 0) (U 0) (U 1) (U 1) :=
    (hQ.swap23 (U 1) (U 1) (U 0) (U 0)).trans ((hQ.swap12 (U 1) (U 0) (U 1) (U 0)).trans ((hQ.swap34 (U 0) (U 1) (U 1) (U 0)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 1))))
  have s1101 : Q (U 1) (U 1) (U 0) (U 1) = Q (U 0) (U 1) (U 1) (U 1) :=
    (hQ.swap23 (U 1) (U 1) (U 0) (U 1)).trans (hQ.swap12 (U 1) (U 0) (U 1) (U 1))
  have s1102 : Q (U 1) (U 1) (U 0) (U 2) = Q (U 0) (U 1) (U 1) (U 2) :=
    (hQ.swap23 (U 1) (U 1) (U 0) (U 2)).trans (hQ.swap12 (U 1) (U 0) (U 1) (U 2))
  have s1110 : Q (U 1) (U 1) (U 1) (U 0) = Q (U 0) (U 1) (U 1) (U 1) :=
    (hQ.swap34 (U 1) (U 1) (U 1) (U 0)).trans ((hQ.swap23 (U 1) (U 1) (U 0) (U 1)).trans (hQ.swap12 (U 1) (U 0) (U 1) (U 1)))
  have s1120 : Q (U 1) (U 1) (U 2) (U 0) = Q (U 0) (U 1) (U 1) (U 2) :=
    (hQ.swap34 (U 1) (U 1) (U 2) (U 0)).trans ((hQ.swap23 (U 1) (U 1) (U 0) (U 2)).trans (hQ.swap12 (U 1) (U 0) (U 1) (U 2)))
  have s1121 : Q (U 1) (U 1) (U 2) (U 1) = Q (U 1) (U 1) (U 1) (U 2) :=
    hQ.swap34 (U 1) (U 1) (U 2) (U 1)
  have s1200 : Q (U 1) (U 2) (U 0) (U 0) = Q (U 0) (U 0) (U 1) (U 2) :=
    (hQ.swap23 (U 1) (U 2) (U 0) (U 0)).trans ((hQ.swap12 (U 1) (U 0) (U 2) (U 0)).trans ((hQ.swap34 (U 0) (U 1) (U 2) (U 0)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 2))))
  have s1201 : Q (U 1) (U 2) (U 0) (U 1) = Q (U 0) (U 1) (U 1) (U 2) :=
    (hQ.swap23 (U 1) (U 2) (U 0) (U 1)).trans ((hQ.swap12 (U 1) (U 0) (U 2) (U 1)).trans (hQ.swap34 (U 0) (U 1) (U 2) (U 1)))
  have s1202 : Q (U 1) (U 2) (U 0) (U 2) = Q (U 0) (U 1) (U 2) (U 2) :=
    (hQ.swap23 (U 1) (U 2) (U 0) (U 2)).trans (hQ.swap12 (U 1) (U 0) (U 2) (U 2))
  have s1210 : Q (U 1) (U 2) (U 1) (U 0) = Q (U 0) (U 1) (U 1) (U 2) :=
    (hQ.swap23 (U 1) (U 2) (U 1) (U 0)).trans ((hQ.swap34 (U 1) (U 1) (U 2) (U 0)).trans ((hQ.swap23 (U 1) (U 1) (U 0) (U 2)).trans (hQ.swap12 (U 1) (U 0) (U 1) (U 2))))
  have s1211 : Q (U 1) (U 2) (U 1) (U 1) = Q (U 1) (U 1) (U 1) (U 2) :=
    (hQ.swap23 (U 1) (U 2) (U 1) (U 1)).trans (hQ.swap34 (U 1) (U 1) (U 2) (U 1))
  have s1212 : Q (U 1) (U 2) (U 1) (U 2) = Q (U 1) (U 1) (U 2) (U 2) :=
    hQ.swap23 (U 1) (U 2) (U 1) (U 2)
  have s1220 : Q (U 1) (U 2) (U 2) (U 0) = Q (U 0) (U 1) (U 2) (U 2) :=
    (hQ.swap34 (U 1) (U 2) (U 2) (U 0)).trans ((hQ.swap23 (U 1) (U 2) (U 0) (U 2)).trans (hQ.swap12 (U 1) (U 0) (U 2) (U 2)))
  have s1221 : Q (U 1) (U 2) (U 2) (U 1) = Q (U 1) (U 1) (U 2) (U 2) :=
    (hQ.swap34 (U 1) (U 2) (U 2) (U 1)).trans (hQ.swap23 (U 1) (U 2) (U 1) (U 2))
  have s2000 : Q (U 2) (U 0) (U 0) (U 0) = Q (U 0) (U 0) (U 0) (U 2) :=
    (hQ.swap12 (U 2) (U 0) (U 0) (U 0)).trans ((hQ.swap23 (U 0) (U 2) (U 0) (U 0)).trans (hQ.swap34 (U 0) (U 0) (U 2) (U 0)))
  have s2001 : Q (U 2) (U 0) (U 0) (U 1) = Q (U 0) (U 0) (U 1) (U 2) :=
    (hQ.swap12 (U 2) (U 0) (U 0) (U 1)).trans ((hQ.swap23 (U 0) (U 2) (U 0) (U 1)).trans (hQ.swap34 (U 0) (U 0) (U 2) (U 1)))
  have s2002 : Q (U 2) (U 0) (U 0) (U 2) = Q (U 0) (U 0) (U 2) (U 2) :=
    (hQ.swap12 (U 2) (U 0) (U 0) (U 2)).trans (hQ.swap23 (U 0) (U 2) (U 0) (U 2))
  have s2010 : Q (U 2) (U 0) (U 1) (U 0) = Q (U 0) (U 0) (U 1) (U 2) :=
    (hQ.swap12 (U 2) (U 0) (U 1) (U 0)).trans ((hQ.swap23 (U 0) (U 2) (U 1) (U 0)).trans ((hQ.swap34 (U 0) (U 1) (U 2) (U 0)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 2))))
  have s2011 : Q (U 2) (U 0) (U 1) (U 1) = Q (U 0) (U 1) (U 1) (U 2) :=
    (hQ.swap12 (U 2) (U 0) (U 1) (U 1)).trans ((hQ.swap23 (U 0) (U 2) (U 1) (U 1)).trans (hQ.swap34 (U 0) (U 1) (U 2) (U 1)))
  have s2012 : Q (U 2) (U 0) (U 1) (U 2) = Q (U 0) (U 1) (U 2) (U 2) :=
    (hQ.swap12 (U 2) (U 0) (U 1) (U 2)).trans (hQ.swap23 (U 0) (U 2) (U 1) (U 2))
  have s2020 : Q (U 2) (U 0) (U 2) (U 0) = Q (U 0) (U 0) (U 2) (U 2) :=
    (hQ.swap12 (U 2) (U 0) (U 2) (U 0)).trans ((hQ.swap34 (U 0) (U 2) (U 2) (U 0)).trans (hQ.swap23 (U 0) (U 2) (U 0) (U 2)))
  have s2021 : Q (U 2) (U 0) (U 2) (U 1) = Q (U 0) (U 1) (U 2) (U 2) :=
    (hQ.swap12 (U 2) (U 0) (U 2) (U 1)).trans ((hQ.swap34 (U 0) (U 2) (U 2) (U 1)).trans (hQ.swap23 (U 0) (U 2) (U 1) (U 2)))
  have s2022 : Q (U 2) (U 0) (U 2) (U 2) = Q (U 0) (U 2) (U 2) (U 2) :=
    hQ.swap12 (U 2) (U 0) (U 2) (U 2)
  have s2100 : Q (U 2) (U 1) (U 0) (U 0) = Q (U 0) (U 0) (U 1) (U 2) :=
    (hQ.swap12 (U 2) (U 1) (U 0) (U 0)).trans ((hQ.swap23 (U 1) (U 2) (U 0) (U 0)).trans ((hQ.swap12 (U 1) (U 0) (U 2) (U 0)).trans ((hQ.swap34 (U 0) (U 1) (U 2) (U 0)).trans (hQ.swap23 (U 0) (U 1) (U 0) (U 2)))))
  have s2101 : Q (U 2) (U 1) (U 0) (U 1) = Q (U 0) (U 1) (U 1) (U 2) :=
    (hQ.swap12 (U 2) (U 1) (U 0) (U 1)).trans ((hQ.swap23 (U 1) (U 2) (U 0) (U 1)).trans ((hQ.swap12 (U 1) (U 0) (U 2) (U 1)).trans (hQ.swap34 (U 0) (U 1) (U 2) (U 1))))
  have s2102 : Q (U 2) (U 1) (U 0) (U 2) = Q (U 0) (U 1) (U 2) (U 2) :=
    (hQ.swap12 (U 2) (U 1) (U 0) (U 2)).trans ((hQ.swap23 (U 1) (U 2) (U 0) (U 2)).trans (hQ.swap12 (U 1) (U 0) (U 2) (U 2)))
  have s2110 : Q (U 2) (U 1) (U 1) (U 0) = Q (U 0) (U 1) (U 1) (U 2) :=
    (hQ.swap12 (U 2) (U 1) (U 1) (U 0)).trans ((hQ.swap23 (U 1) (U 2) (U 1) (U 0)).trans ((hQ.swap34 (U 1) (U 1) (U 2) (U 0)).trans ((hQ.swap23 (U 1) (U 1) (U 0) (U 2)).trans (hQ.swap12 (U 1) (U 0) (U 1) (U 2)))))
  have s2111 : Q (U 2) (U 1) (U 1) (U 1) = Q (U 1) (U 1) (U 1) (U 2) :=
    (hQ.swap12 (U 2) (U 1) (U 1) (U 1)).trans ((hQ.swap23 (U 1) (U 2) (U 1) (U 1)).trans (hQ.swap34 (U 1) (U 1) (U 2) (U 1)))
  have s2112 : Q (U 2) (U 1) (U 1) (U 2) = Q (U 1) (U 1) (U 2) (U 2) :=
    (hQ.swap12 (U 2) (U 1) (U 1) (U 2)).trans (hQ.swap23 (U 1) (U 2) (U 1) (U 2))
  have s2120 : Q (U 2) (U 1) (U 2) (U 0) = Q (U 0) (U 1) (U 2) (U 2) :=
    (hQ.swap12 (U 2) (U 1) (U 2) (U 0)).trans ((hQ.swap34 (U 1) (U 2) (U 2) (U 0)).trans ((hQ.swap23 (U 1) (U 2) (U 0) (U 2)).trans (hQ.swap12 (U 1) (U 0) (U 2) (U 2))))
  have s2121 : Q (U 2) (U 1) (U 2) (U 1) = Q (U 1) (U 1) (U 2) (U 2) :=
    (hQ.swap12 (U 2) (U 1) (U 2) (U 1)).trans ((hQ.swap34 (U 1) (U 2) (U 2) (U 1)).trans (hQ.swap23 (U 1) (U 2) (U 1) (U 2)))
  have s2122 : Q (U 2) (U 1) (U 2) (U 2) = Q (U 1) (U 2) (U 2) (U 2) :=
    hQ.swap12 (U 2) (U 1) (U 2) (U 2)
  have s2200 : Q (U 2) (U 2) (U 0) (U 0) = Q (U 0) (U 0) (U 2) (U 2) :=
    (hQ.swap23 (U 2) (U 2) (U 0) (U 0)).trans ((hQ.swap12 (U 2) (U 0) (U 2) (U 0)).trans ((hQ.swap34 (U 0) (U 2) (U 2) (U 0)).trans (hQ.swap23 (U 0) (U 2) (U 0) (U 2))))
  have s2201 : Q (U 2) (U 2) (U 0) (U 1) = Q (U 0) (U 1) (U 2) (U 2) :=
    (hQ.swap23 (U 2) (U 2) (U 0) (U 1)).trans ((hQ.swap12 (U 2) (U 0) (U 2) (U 1)).trans ((hQ.swap34 (U 0) (U 2) (U 2) (U 1)).trans (hQ.swap23 (U 0) (U 2) (U 1) (U 2))))
  have s2202 : Q (U 2) (U 2) (U 0) (U 2) = Q (U 0) (U 2) (U 2) (U 2) :=
    (hQ.swap23 (U 2) (U 2) (U 0) (U 2)).trans (hQ.swap12 (U 2) (U 0) (U 2) (U 2))
  have s2210 : Q (U 2) (U 2) (U 1) (U 0) = Q (U 0) (U 1) (U 2) (U 2) :=
    (hQ.swap23 (U 2) (U 2) (U 1) (U 0)).trans ((hQ.swap12 (U 2) (U 1) (U 2) (U 0)).trans ((hQ.swap34 (U 1) (U 2) (U 2) (U 0)).trans ((hQ.swap23 (U 1) (U 2) (U 0) (U 2)).trans (hQ.swap12 (U 1) (U 0) (U 2) (U 2)))))
  have s2211 : Q (U 2) (U 2) (U 1) (U 1) = Q (U 1) (U 1) (U 2) (U 2) :=
    (hQ.swap23 (U 2) (U 2) (U 1) (U 1)).trans ((hQ.swap12 (U 2) (U 1) (U 2) (U 1)).trans ((hQ.swap34 (U 1) (U 2) (U 2) (U 1)).trans (hQ.swap23 (U 1) (U 2) (U 1) (U 2))))
  have s2212 : Q (U 2) (U 2) (U 1) (U 2) = Q (U 1) (U 2) (U 2) (U 2) :=
    (hQ.swap23 (U 2) (U 2) (U 1) (U 2)).trans (hQ.swap12 (U 2) (U 1) (U 2) (U 2))
  have s2220 : Q (U 2) (U 2) (U 2) (U 0) = Q (U 0) (U 2) (U 2) (U 2) :=
    (hQ.swap34 (U 2) (U 2) (U 2) (U 0)).trans ((hQ.swap23 (U 2) (U 2) (U 0) (U 2)).trans (hQ.swap12 (U 2) (U 0) (U 2) (U 2)))
  have s2221 : Q (U 2) (U 2) (U 2) (U 1) = Q (U 1) (U 2) (U 2) (U 2) :=
    (hQ.swap34 (U 2) (U 2) (U 2) (U 1)).trans ((hQ.swap23 (U 2) (U 2) (U 1) (U 2)).trans (hQ.swap12 (U 2) (U 1) (U 2) (U 2)))
  simp only [octic, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  apply Complex.ext
  · simp only [re4]
    rw [expand4 hQ U (stereoA U σ τ) (stereoA U σ τ) (stereoA U σ τ) (stereoA U σ τ),
      expand4 hQ U (stereoA U σ τ) (stereoA U σ τ) (stereoB U σ τ) (stereoB U σ τ),
      expand4 hQ U (stereoB U σ τ) (stereoB U σ τ) (stereoB U σ τ) (stereoB U σ τ)]
    simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2, s0010, s0020, s0021, s0100, s0101, s0102, s0110, s0120, s0121, s0200, s0201, s0202, s0210, s0211, s0212, s0220, s0221, s1000, s1001, s1002, s1010, s1011, s1012, s1020, s1021, s1022, s1100, s1101, s1102, s1110, s1120, s1121, s1200, s1201, s1202, s1210, s1211, s1212, s1220, s1221, s2000, s2001, s2002, s2010, s2011, s2012, s2020, s2021, s2022, s2100, s2101, s2102, s2110, s2111, s2112, s2120, s2121, s2122, s2200, s2201, s2202, s2210, s2211, s2212, s2220, s2221]
    simp [octicCoeff, pow_succ]
    ring
  · simp only [im4]
    rw [expand4 hQ U (stereoA U σ τ) (stereoA U σ τ) (stereoA U σ τ) (stereoB U σ τ),
      expand4 hQ U (stereoA U σ τ) (stereoB U σ τ) (stereoB U σ τ) (stereoB U σ τ)]
    simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2, s0010, s0020, s0021, s0100, s0101, s0102, s0110, s0120, s0121, s0200, s0201, s0202, s0210, s0211, s0212, s0220, s0221, s1000, s1001, s1002, s1010, s1011, s1012, s1020, s1021, s1022, s1100, s1101, s1102, s1110, s1120, s1121, s1200, s1201, s1202, s1210, s1211, s1212, s1220, s1221, s2000, s2001, s2002, s2010, s2011, s2012, s2020, s2021, s2022, s2100, s2101, s2102, s2110, s2111, s2112, s2120, s2121, s2122, s2200, s2201, s2202, s2210, s2211, s2212, s2220, s2221]
    simp [octicCoeff, pow_succ]
    ring

end QuarticPencil
