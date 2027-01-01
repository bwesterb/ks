import RestoredHoles.Statement

/-! # From the explicit integral to the chance of the restoration event (math-model 062d, sections 1, 3, 7)

`RestoredHoles.RestTable.chance` assumes a lower bound for the chance of the event `Evt` itself.  Here it is derived from the integral of section 7: what remains assumed is a lower
bound for an explicit integral over an explicit region of three numbers. -/

open TriangleRules FrameCover HoleLimits RestoredHoles MeasureTheory

namespace RestorationChance

/-- **The coordinates of section 7**: `v = (1 - pu)/q`, `R = √(1 + p² + q²)`, `W = √(1 + u² + v²)`, `D = (u + v)(qu - pv) + p - q + u - v`. -/
noncomputable def vv (p q u : ℝ) : ℝ := (1 - p * u) / q
noncomputable def RR (p q : ℝ) : ℝ := √(1 + p ^ 2 + q ^ 2)
noncomputable def WW (p q u : ℝ) : ℝ := √(1 + u ^ 2 + vv p q u ^ 2)
noncomputable def DD (p q u : ℝ) : ℝ := (u + vv p q u) * (q * u - p * vv p q u) + p - q + u - vv p q u

/-- **The region of section 7** for the gaps `a` at `x` and `b` at `y`, with `u₀ = (1 - q)/p`, `v₁ = (1 - p)/q`. -/
structure Region (a b p q u : ℝ) : Prop where
  p0 : 0 < p
  pq : p < q
  q1 : q < 1
  v0 : 0 < vv p q u
  vu : vv p q u < u
  u1 : u < 1
  lose : u + vv p q u < p + q
  arcA : (u - (1 - q) / p) * RR p q / (q * (1 + u * ((1 - q) / p) + vv p q u)) < Real.tan a
  arcB : (1 - u) * RR p q / (q * (1 + u + vv p q u * ((1 - p) / q))) < Real.tan (Real.pi / 18)
  D0 : 0 < DD p q u
  low : (p + q - u - vv p q u) * WW p q u / DD p q u < Real.tan b
  high : Real.tan b < (1 - p) * WW p q u / (q * (1 - u) + vv p q u * (1 + p))

/-- **The density of section 7**, including the factor 1/4 of section 3: `3/(π² q R² W²)`. -/
noncomputable def density (p q u : ℝ) : ℝ := 3 / (Real.pi ^ 2 * q * RR p q ^ 2 * WW p q u ^ 2)

/-- **The integral of section 7.** -/
noncomputable def integral (a b : ℝ) : ENNReal :=
  ∫⁻ w : ℝ × ℝ × ℝ in {w | Region a b w.1 w.2.1 w.2.2}, ENNReal.ofReal (density w.1 w.2.1 w.2.2)

/-- **What `restore_leaf.cpp` computes (hypothesis)**: `F a b` is a lower bound for the integral. -/
def Lower (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b, Real.pi / 18 ≤ a → a ≤ Real.pi / 3 → 0 < b → b < Real.pi / 3 → ENNReal.ofReal (F a b) ≤ integral a b

/-- **The goal**: the field `chance` of `RestoredHoles.RestTable`. -/
def Chance (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ μ : Measure (Fin 3 → E), Uniform μ → ∀ a b, Real.pi / 18 ≤ a → a ≤ Real.pi / 3 → 0 < b → b < Real.pi / 3 →
    ENNReal.ofReal (F a b) ≤ μ (Evt (ax 0) (ax 1) (ax 2) a b)

end RestorationChance
