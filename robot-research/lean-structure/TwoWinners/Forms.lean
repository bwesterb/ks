import TwoWinners.Poly

/-!
# The polynomials of the angular theorem

Written once for any `R` with addition, multiplication and constants `k a b = a + b √2`; used for `R = ℝ`
(`kR`) and for expressions (`Ex.c`), where the checker works.  `s = tan ((θ - π/4)/2)`,
`t = tan ((φ - π/4)/2)`.
-/

namespace TwoWinners

noncomputable def kR (a b : ℤ) : ℝ := a + b * √2

instance : Add Ex := ⟨Ex.add⟩
instance : Mul Ex := ⟨Ex.mul⟩

section
variable {R : Type} [Add R] [Mul R] (k : ℤ → ℤ → R)

/-- `340 p`, with `p` the cubic below the loss. -/
def fP (s t : R) : R :=
  k (-4760) 3400 + k 14800 (-10400) * (s + t) + k (-85) 0 * (t * t) + k 187 0 * (s * t) + k (-425) 0 * (s * s) +
    k 136 0 * (t * (t * t)) + k 238 0 * (s * (t * t)) + k (-1037) 0 * (s * (s * t)) + k (-408) 0 * (s * (s * s))

/-- `1 + 2 s - s²`; `sin θ = E s / (√2 (1 + s²))`. -/
def fE (s : R) : R := k 1 0 + k 2 0 * s + k (-1) 0 * (s * s)
/-- `1 - 2 s - s²`; `cos θ = C s / (√2 (1 + s²))`. -/
def fC (s : R) : R := k 1 0 + k (-2) 0 * s + k (-1) 0 * (s * s)
def fS (s : R) : R := k 1 0 + s * s
/-- `2 m - 2 u s + (1 + 2 u²) s²`: the squared length of `(1 - u s, 1 - u s, u + s)`, plus `m`. -/
def fY (s : R) : R := k 10 (-4) + k 2 (-2) * s + k 7 (-4) * (s * s)
def fU (s : R) : R := k (-1) 1 + s

/-- The first corner, times `2 (1 + s²) (1 + t²)`. -/
def x1 (s t : R) : R := k 0 1 * (fE k s * fS k t) + fC k s * fE k t
def y1 (s t : R) : R := k 0 1 * (fE k t * fS k s) + fE k s * fC k t
def z1 (s t : R) : R := k 2 0 * (fS k s * fS k t) + k (-1) 0 * (fC k s * fC k t)
/-- The second corner. -/
def x2 (s t : R) : R := fE k s * fE k t + k 0 (-1) * (fC k s * fS k t)
def y2 (s t : R) : R := k 0 1 * (fE k t * fS k s) + k (-1) 0 * (fC k s * fC k t)
def z2 (s t : R) : R := k 2 0 * (fS k s * fS k t) + k (-1) 0 * (fE k s * fC k t)

/-- `|v|² + m y²` for `v = (x, y, z)`. -/
def fQ (x y z : R) : R := x * x + y * y + z * z + k 5 (-2) * (y * y)

/-- Is the first corner in the region? -/
def fA (s t : R) : R :=
  k 0 1 * (fE k s * fS k t) + k 0 1 * (fC k s * fS k t) + k 0 (-1) * (fC k t * fS k s) +
    k (-1) 0 * (fE k s * fE k t) + fC k s * fE k t

/-- `m³ = 245 - 166 √2`. -/
def fN1 (s t : R) : R :=
  k 5440 0 * (k 245 (-166) * (y1 k s t * (fU k s * fU k t))) +
    k (-1) 0 * (fP k s t * (fY k s * (fY k t * fQ k (x1 k s t) (y1 k s t) (z1 k s t))))

def fN2 (s t : R) : R :=
  k 1360 0 * (k 2 (-1) * (k 245 (-166) * (y2 k s t * (y2 k s t + k (-1) 0 * x2 k s t)))) +
    k (-1) 0 * ((s + k (-1) 0 * t) * (fP k s t * (fY k s * (fY k t * fQ k (x2 k s t) (y2 k s t) (z2 k s t)))))

end

/-! ### The value of the expressions -/

theorem v_add (p q : Ex) (x y : ℝ) : (p + q).val x y = p.val x y + q.val x y := rfl
theorem v_mul (p q : Ex) (x y : ℝ) : (p * q).val x y = p.val x y * q.val x y := rfl
theorem v_c (a b : ℤ) (x y : ℝ) : (Ex.c a b).val x y = kR a b := rfl

theorem v_fP (s t : Ex) (x y : ℝ) : (fP Ex.c s t).val x y = fP kR (s.val x y) (t.val x y) := by
  simp only [fP, v_add, v_mul, v_c]
theorem v_fA (s t : Ex) (x y : ℝ) : (fA Ex.c s t).val x y = fA kR (s.val x y) (t.val x y) := by
  simp only [fA, fE, fC, fS, v_add, v_mul, v_c]
theorem v_fN1 (s t : Ex) (x y : ℝ) : (fN1 Ex.c s t).val x y = fN1 kR (s.val x y) (t.val x y) := by
  simp only [fN1, fP, fE, fC, fS, fY, fU, x1, y1, z1, fQ, v_add, v_mul, v_c]
theorem v_fN2 (s t : Ex) (x y : ℝ) : (fN2 Ex.c s t).val x y = fN2 kR (s.val x y) (t.val x y) := by
  simp only [fN2, fP, fE, fC, fS, fY, fU, x2, y2, z2, fQ, v_add, v_mul, v_c]

end TwoWinners
