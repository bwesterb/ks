import FiveUntouched.Statement
import TriangleRules.Rules
import TwoStarsOut.Orbit
import Ring.Plane

/-!
# The plane seen from a ray

Every ray other than `v` is `(b, 1)` (slope `b`, a nonzero vector of the plane) or `(b, 0)` (horizontal,
direction `b`).
-/

open scoped InnerProductSpace
open Classical TriangleRules Ring

namespace FiveUntouched

/-- A system without a colouring, seen from the ray `o`: the ray `u` is spanned by `(p u, z u)`, `z u = 1`
(slope) or `z u = 0` (horizontal). -/
structure Flat (V : Type) where
  o : V
  p : V → P2
  z : V → ℝ
  zo : z o = 1
  po : p o = 0
  z01 : ∀ u, z u = 0 ∨ z u = 1
  dist : ∀ u w, u ≠ w → ∀ r : ℝ, ¬(p w = r • p u ∧ z w = r * z u)
  ne0 : ∀ u, ¬(p u = 0 ∧ z u = 0)
  uncol : ∀ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → pd (p u) (p w) + z u * z w ≠ 0) →
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ pd (p u) (p v) + z u * z v = 0 ∧ pd (p u) (p w) + z u * z w = 0 ∧
      pd (p v) (p w) + z v * z w = 0 ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c

theorem hat_unit {V : Type} {x : V → E} (hx : IsKS x) (v : V) : ⟪hat x v, hat x v⟫_ℝ = 1 := by
  have h : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero v)
  rw [hat, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

open TwoStarsOut in
theorem expand {n a y : E} (hn : ⟪n, n⟫_ℝ = 1) (ha : ⟪a, a⟫_ℝ = 1) (na : ⟪n, a⟫_ℝ = 0) :
    y = ⟪y, a⟫_ℝ • a + ⟪y, BowTies.cross n a⟫_ℝ • BowTies.cross n a + ⟪y, n⟫_ℝ • n := by
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have an : ⟪a, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact na
  obtain ⟨s, hs⟩ := plane (v := n) (z := a) (x := y - ⟪y, a⟫_ℝ • a - ⟪y, n⟫_ℝ • n) hn na
    (by simp only [inner_sub_right, real_inner_smul_right, na, hn, real_inner_comm y n]; ring) a0
    (by simp only [inner_sub_left, real_inner_smul_left, na, ha]; ring)
  have hy : y = ⟪y, a⟫_ℝ • a + s • BowTies.cross n a + ⟪y, n⟫_ℝ • n := by rw [← hs]; module
  have : ⟪y, BowTies.cross n a⟫_ℝ = s := by
    rw [hy]
    simp only [inner_add_left, real_inner_smul_left, cross_right, cross_left, cross_cross_inner, hn, ha, na,
      an]
    ring
  rw [this]; exact hy

/-- The rays of `x` in the plane seen from `v`. -/
theorem exists_flat {V : Type} {x : V → E} (hx : IsKS x) (v : V) :
    ∃ (F : Flat V) (a : E) (r : V → ℝ), F.o = v ∧ ⟪hat x v, a⟫_ℝ = 0 ∧ ⟪a, a⟫_ℝ = 1 ∧ (∀ u, r u ≠ 0) ∧
      (∀ u, x u = r u • ((F.p u).1 • a + (F.p u).2 • BowTies.cross (hat x v) a + F.z u • hat x v)) ∧
      ∀ u w, ⟪x u, x w⟫_ℝ = 0 ↔ pd (F.p u) (F.p w) + F.z u * F.z w = 0 := by
  have hn := hat_unit hx v
  set n := hat x v with hndef
  have xv : x v = ‖x v‖ • n := by
    rw [hndef, hat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx.ne_zero v)), one_smul]
  have nv0 : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero v)
  obtain ⟨a', a0', ha'⟩ := exists_orth n
  obtain ⟨a, na, ha⟩ : ∃ a : E, ⟪n, a⟫_ℝ = 0 ∧ ⟪a, a⟫_ℝ = 1 := by
    have h : ‖a'‖ ≠ 0 := norm_ne_zero_iff.2 a0'
    refine ⟨‖a'‖⁻¹ • a', by rw [real_inner_smul_right, ha', mul_zero], ?_⟩
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have an : ⟪a, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact na
  set b := BowTies.cross n a with hb
  have nb : ⟪n, b⟫_ℝ = 0 := TwoStarsOut.cross_left n a
  have bn : ⟪b, n⟫_ℝ = 0 := by rw [real_inner_comm]; exact nb
  have ab : ⟪a, b⟫_ℝ = 0 := TwoStarsOut.cross_right n a
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [hb, TwoStarsOut.cross_cross_inner, hn, ha, na]; ring
  let r : V → ℝ := fun u => if ⟪x u, n⟫_ℝ = 0 then 1 else ⟪x u, n⟫_ℝ
  let z : V → ℝ := fun u => if ⟪x u, n⟫_ℝ = 0 then 0 else 1
  let p : V → P2 := fun u => ((r u)⁻¹ * ⟪x u, a⟫_ℝ, (r u)⁻¹ * ⟪x u, b⟫_ℝ)
  have r0 : ∀ u, r u ≠ 0 := fun u => by
    show (if ⟪x u, n⟫_ℝ = 0 then (1 : ℝ) else ⟪x u, n⟫_ℝ) ≠ 0
    split_ifs with h
    · exact one_ne_zero
    · exact h
  have rz : ∀ u, r u * z u = ⟪x u, n⟫_ℝ := fun u => by
    show (if ⟪x u, n⟫_ℝ = 0 then (1 : ℝ) else ⟪x u, n⟫_ℝ) * (if ⟪x u, n⟫_ℝ = 0 then (0 : ℝ) else 1) = _
    split_ifs with h
    · rw [h, mul_zero]
    · rw [mul_one]
  have hexp : ∀ u, x u = r u • ((p u).1 • a + (p u).2 • b + z u • n) := fun u => by
    have h := expand (y := x u) hn ha na
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, rz, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (r0 u), one_mul, one_mul]
    exact h
  have hin : ∀ u w, ⟪x u, x w⟫_ℝ = r u * r w * (pd (p u) (p w) + z u * z w) := fun u w => by
    rw [hexp u, hexp w]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hn, ha, bb, na,
      an, nb, bn, ab, ba, pd]
    ring
  have hor : ∀ u w, ⟪x u, x w⟫_ℝ = 0 ↔ pd (p u) (p w) + z u * z w = 0 := fun u w => by
    rw [hin, mul_eq_zero, or_iff_right (mul_ne_zero (r0 u) (r0 w))]
  have vn : ⟪x v, n⟫_ℝ ≠ 0 := by rw [xv, real_inner_smul_left, hn, mul_one]; exact nv0
  refine ⟨⟨v, p, z, ite_eq_right vn, ?_, ?_, ?_, ?_, ?_⟩, a, r, rfl, na, ha, r0, hexp, hor⟩
  · show ((r v)⁻¹ * ⟪x v, a⟫_ℝ, (r v)⁻¹ * ⟪x v, b⟫_ℝ) = (0, 0)
    rw [xv, real_inner_smul_left, real_inner_smul_left, na, nb]; simp
  · intro u
    show (if ⟪x u, n⟫_ℝ = 0 then (0 : ℝ) else 1) = 0 ∨ (if ⟪x u, n⟫_ℝ = 0 then (0 : ℝ) else 1) = 1
    split_ifs <;> simp
  · rintro u w huw s ⟨h1, h2⟩
    refine hx.not_parallel u w huw (r w * s * (r u)⁻¹) ?_
    rw [hexp u, smul_smul, inv_mul_cancel_right₀ (r0 u), hexp w, h1, h2]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    module
  · rintro u ⟨h1, h2⟩
    refine hx.ne_zero u ?_
    rw [hexp u, h1, h2]; simp
  · intro c hc
    obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7⟩ := hx.uncolourable c
      fun u hu w hw huw h => hc u hu w hw huw ((hor u w).1 h)
    exact ⟨u, v, w, h1, h2, h3, (hor _ _).1 h4, (hor _ _).1 h5, (hor _ _).1 h6, h7⟩

end FiveUntouched
