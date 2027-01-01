import UnequalIntervals.Frame

/-! # Coordinates for the types with the word `R(A,B,D)` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes UnequalIntervals

namespace ReturnTypes

/-- **The coordinates.**  `A = (1,0,0)`, `B = (1,b,0)`, `C = (1,p,q)`, `D = (1,0,d)`, `E = (1,e,f)`, and the axes of the missed base. -/
def Fr (b p q d e f a : ℝ) : Prop := 0 < b ∧ a ≠ 0 ∧ 1 + a ^ 2 + b * p = a * b * q ∧ ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (t₀ : Finset Y) (z : Fin 5 → Y) (ax : Fin 3 → Y), Five y F t₀ single z ax ∧
  y (z 0) = !₂[1, 0, 0] ∧ y (z 1) = !₂[1, b, 0] ∧ y (z 2) = !₂[1, p, q] ∧ y (z 3) = !₂[1, 0, d] ∧ y (z 4) = !₂[1, e, f] ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[0, a, 1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[b, -1, a]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[1 + a ^ 2, b, -(a * b)]

/-- Every five of a type with `R(A,B,D)` has these coordinates; the other words keep their meaning. -/
theorem front {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax) (rA : R x (z 0) (z 1) (z 3)) :
    ∃ (y : V → E) (b p q d e f a : ℝ), (∀ u v w, R y u v w ↔ R x u v w) ∧ Five y F t₀ single z ax ∧ 0 < b ∧ 0 < d ∧ a ≠ 0 ∧ 1 + a ^ 2 + b * p = a * b * q ∧
      y (z 0) = !₂[1, 0, 0] ∧ y (z 1) = !₂[1, b, 0] ∧ y (z 2) = !₂[1, p, q] ∧ y (z 3) = !₂[1, 0, d] ∧ y (z 4) = !₂[1, e, f] ∧
      (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • !₂[0, a, 1]) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • !₂[b, -1, a]) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[1 + a ^ 2, b, -(a * b)] := by
  obtain ⟨y, l, b, d, s, hb, hd, y0, y1, y3, one, -⟩ := normal k.sys.rays (k.non 0 1 (by decide)) (k.non 0 3 (by decide)) (k.inj 0 1 (by decide)) (k.inj 0 3 (by decide)) rA
  have c0 := one _ (k.non 0 2 (by decide))
  have e0 := one _ (k.non 0 4 (by decide))
  have k' := k.same s
  have y2 : y (z 2) = !₂[1, y (z 2) 1, y (z 2) 2] := by conv_lhs => rw [StarFilling.eta (y (z 2)), c0]
  have y4 : y (z 4) = !₂[1, y (z 4) 1, y (z 4) 2] := by conv_lhs => rw [StarFilling.eta (y (z 4)), e0]
  generalize y (z 2) 1 = p at y2; generalize y (z 2) 2 = q at y2; generalize y (z 4) 1 = e at y4; generalize y (z 4) 2 = f at y4
  have hx := k'.sys.rays
  have A0 := (k'.block 0 0).2 rfl
  have B1 := (k'.block 1 1).2 rfl
  have C2 := (k'.block 2 2).2 rfl
  have B0 : ⟪y (z 1), y (ax 0)⟫_ℝ ≠ 0 := fun h => by have := (k'.block 1 0).1 h; revert this; decide
  have p01 := k'.perp 0 1 (by decide); have p02 := k'.perp 0 2 (by decide); have p12 := k'.perp 1 2 (by decide)
  have n0 := hx.ne_zero (ax 0); have n1 := hx.ne_zero (ax 1); have n2 := hx.ne_zero (ax 2)
  rw [StarFilling.eta (y (ax 0))] at A0 B0 p01 p02 n0; rw [StarFilling.eta (y (ax 1))] at B1 p01 p12 n1; rw [StarFilling.eta (y (ax 2))] at C2 p02 p12 n2
  have E0 := StarFilling.eta (y (ax 0)); have E1 := StarFilling.eta (y (ax 1)); have E2 := StarFilling.eta (y (ax 2))
  generalize y (ax 0) 0 = f0 at *; generalize y (ax 0) 1 = f1 at *; generalize y (ax 0) 2 = f2 at *
  generalize y (ax 1) 0 = g0 at *; generalize y (ax 1) 1 = g1 at *; generalize y (ax 1) 2 = g2 at *
  generalize y (ax 2) 0 = h0 at *; generalize y (ax 2) 1 = h1 at *; generalize y (ax 2) 2 = h2 at *
  rw [y0, ip3] at A0; rw [y1, ip3] at B0 B1; rw [y2, ip3] at C2; rw [ip3] at p01 p02 p12
  have f00 : f0 = 0 := by linarith
  subst f00
  have f1n : f1 ≠ 0 := fun h => B0 (by rw [h]; ring)
  have g00 : g0 = -b * g1 := by linarith
  have f2n : f2 ≠ 0 := by
    rintro rfl
    have g10 : g1 = 0 := (mul_eq_zero.1 (by linarith : f1 * g1 = 0)).resolve_left f1n
    have h10 : h1 = 0 := (mul_eq_zero.1 (by linarith : f1 * h1 = 0)).resolve_left f1n
    rw [g10, mul_zero] at g00
    have g2n : g2 ≠ 0 := fun h => n1 (by rw [g00, g10, h]; ext i; fin_cases i <;> rfl)
    rw [g00, g10, h10] at p12
    have h20 : h2 = 0 := (mul_eq_zero.1 (by linarith : g2 * h2 = 0)).resolve_left g2n
    rw [h10, h20] at C2 n2
    exact n2 (by rw [show h0 = 0 by linarith]; ext i; fin_cases i <;> rfl)
  obtain ⟨a, ha⟩ : ∃ a, a = f1 / f2 := ⟨_, rfl⟩
  have fa : f1 = f2 * a := by rw [ha]; field_simp
  have a0 : a ≠ 0 := fun h => f1n (by rw [fa, h, mul_zero])
  rw [fa] at p01 p02
  have g20 : g2 = -a * g1 := mul_left_cancel₀ f2n (by linarith)
  have h20 : h2 = -a * h1 := mul_left_cancel₀ f2n (by linarith)
  have g1n : g1 ≠ 0 := fun h => n1 (by rw [g00, g20, h]; ext i; fin_cases i <;> simp)
  have h00 : b * h0 = (1 + a ^ 2) * h1 := by
    refine mul_left_cancel₀ g1n ?_; rw [g00, g20, h20] at p12; linarith
  have h1n : h1 ≠ 0 := fun h => by
    rw [h, mul_zero] at h00
    have := (mul_eq_zero.1 h00).resolve_left hb.ne'
    exact n2 (by rw [this, h20, h]; ext i; fin_cases i <;> simp)
  refine ⟨y, b, p, q, d, e, f, a, fun u v w => s.R, k', hb, hd, a0, ?_, y0, y1, y2, y3, y4, ⟨f2, f2n, ?_⟩, ⟨-g1, neg_ne_zero.2 g1n, ?_⟩, ⟨h1 / b, div_ne_zero h1n hb.ne', ?_⟩⟩
  · refine mul_left_cancel₀ h1n ?_; rw [h20] at C2; linear_combination b * C2 - h00
  · rw [E0, fa, smv]; exact v3 (by ring) (by ring) (by ring)
  · rw [E1, g00, g20, smv]; exact v3 (by ring) (by ring) (by ring)
  · rw [E2, h20, smv]; exact v3 (by field_simp; linarith) (by field_simp) (by field_simp)

end ReturnTypes
