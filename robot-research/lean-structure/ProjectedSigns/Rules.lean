import ProjectedSigns.Statement
import BowTies.Space
import Mathlib.Tactic

/-! The sign rules of 056ap and 057zd, section 3, for the true directions (no perturbation). -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies

namespace ProjectedSigns

variable {p a b c d i j t s z : E}

/-! ### The bracket and the planar product -/

theorem br_coord (p a b : E) : br p a b = p 0 * (a 1 * b 2 - a 2 * b 1) + p 1 * (a 2 * b 0 - a 0 * b 2)
    + p 2 * (a 0 * b 1 - a 1 * b 0) := by
  rw [br, inner_coord]; simp [cross]

theorem br_anti (p a b : E) : br p b a = -br p a b := by rw [br_coord, br_coord]; ring
theorem br_self (p a : E) : br p a a = 0 := by rw [br_coord]; ring
theorem pl_symm (p a b : E) : pl p b a = pl p a b := by unfold pl; rw [real_inner_comm a b]; ring

theorem br_add_left (p a b c : E) : br p (a + b) c = br p a c + br p b c := by
  simp only [br_coord, PiLp.add_apply]; ring
theorem br_smul_left (p a c : E) (r : ℝ) : br p (r • a) c = r * br p a c := by
  simp only [br_coord, PiLp.smul_apply, smul_eq_mul]; ring
theorem br_add_right (p a b c : E) : br p a (b + c) = br p a b + br p a c := by
  simp only [br_coord, PiLp.add_apply]; ring
theorem br_smul_right (p a c : E) (r : ℝ) : br p a (r • c) = r * br p a c := by
  simp only [br_coord, PiLp.smul_apply, smul_eq_mul]; ring
theorem br_pole_left (p c : E) : br p p c = 0 := by rw [br_coord]; ring
theorem br_pole_right (p c : E) : br p c p = 0 := by rw [br_coord]; ring

theorem pl_add_left (p a b c : E) : pl p (a + b) c = pl p a c + pl p b c := by
  simp only [pl, inner_add_left, inner_add_right]; ring
theorem pl_smul_left (p a c : E) (r : ℝ) : pl p (r • a) c = r * pl p a c := by
  simp only [pl, real_inner_smul_left, real_inner_smul_right]; ring
theorem pl_add_right (p a b c : E) : pl p a (b + c) = pl p a b + pl p a c := by
  rw [pl_symm, pl_add_left, pl_symm p a b, pl_symm p a c]
theorem pl_smul_right (p a c : E) (r : ℝ) : pl p a (r • c) = r * pl p a c := by
  rw [pl_symm, pl_smul_left, pl_symm]
theorem pl_pole_left (p c : E) : pl p p c = 0 := by simp only [pl]; ring
theorem pl_pole_right (p c : E) : pl p c p = 0 := by rw [pl_symm, pl_pole_left]

/-- Two identities of the plane, for any three vectors. -/
theorem plane_br (p i a b : E) : pl p i i * br p a b = pl p i a * br p i b - br p i a * pl p i b := by
  simp only [pl, br_coord, inner_coord]; ring
theorem plane_pl (p i a b : E) : pl p i i * pl p a b = pl p i a * pl p i b + ⟪p, p⟫_ℝ * (br p i a * br p i b) := by
  simp only [pl, br_coord, inner_coord]; ring
theorem pl_nonneg (p a : E) : 0 ≤ pl p a a := by
  have : pl p a a = (p 1 * a 2 - p 2 * a 1) ^ 2 + (p 2 * a 0 - p 0 * a 2) ^ 2 + (p 0 * a 1 - p 1 * a 0) ^ 2 := by
    simp only [pl, inner_coord]; ring
  rw [this]; positivity

/-! ### Formula (2): three edges -/

/-- **The walk identity.**  `a ⊥ i ⊥ j ⊥ b`.  No other hypothesis: `a = j`, `a = b`, zero brackets, horizontal ends and any pole
are allowed. -/
theorem walk_identity (p : E) (ai : ⟪a, i⟫_ℝ = 0) (ij : ⟪i, j⟫_ℝ = 0) (jb : ⟪j, b⟫_ℝ = 0) :
    br p a j * br p i b = ⟪a, b⟫_ℝ * (⟪p, i⟫_ℝ * ⟪p, j⟫_ℝ) := by
  have key : br p a j * br p i b =
      ⟪p, p⟫_ℝ * (⟪a, i⟫_ℝ * ⟪j, b⟫_ℝ - ⟪a, b⟫_ℝ * ⟪i, j⟫_ℝ) - ⟪p, i⟫_ℝ * (⟪p, a⟫_ℝ * ⟪j, b⟫_ℝ - ⟪a, b⟫_ℝ * ⟪p, j⟫_ℝ)
        + ⟪p, b⟫_ℝ * (⟪p, a⟫_ℝ * ⟪i, j⟫_ℝ - ⟪a, i⟫_ℝ * ⟪p, j⟫_ℝ) := by
    simp only [br_coord, inner_coord]; ring
  rw [key, ai, ij, jb]; ring

/-! ### Triangles, four directions, three neighbours -/

/-- **Four directions**: the three products add up to zero. -/
theorem four_directions (p a b c d : E) :
    br p a b * br p c d + -(br p a c * br p b d) + br p a d * br p b c = 0 := by
  simp only [br_coord]; ring

/-- **Three neighbours**, for any three vectors: the sum is the determinant times `⟪p, z⟫`. -/
theorem three_general (p a b c z : E) :
    br p b c * ⟪a, z⟫_ℝ + br p c a * ⟪b, z⟫_ℝ + br p a b * ⟪c, z⟫_ℝ = br a b c * ⟪p, z⟫_ℝ := by
  simp only [br_coord, inner_coord]; ring

/-- Three vectors at a right angle to `i ≠ 0` lie in a plane. -/
theorem coplanar (hi : i ≠ 0) (ia : ⟪i, a⟫_ℝ = 0) (ib : ⟪i, b⟫_ℝ = 0) (ic : ⟪i, c⟫_ℝ = 0) : br a b c = 0 := by
  have h : ⟪i, i⟫_ℝ * br a b c = 0 := by
    have := three_general i a b c i
    have e1 : br i b c * ⟪a, i⟫_ℝ + br i c a * ⟪b, i⟫_ℝ + br i a b * ⟪c, i⟫_ℝ = 0 := by
      rw [real_inner_comm, ia, real_inner_comm, ib, real_inner_comm, ic]; ring
    rw [mul_comm, ← this, e1]
  exact (mul_eq_zero.1 h).resolve_left (inner_self_pos hi).ne'

/-- **Three neighbours of `i`** (056ap, section 3; 057zd, section 3). -/
theorem three_neighbours (p z : E) (hi : i ≠ 0) (ia : ⟪i, a⟫_ℝ = 0) (ib : ⟪i, b⟫_ℝ = 0) (ic : ⟪i, c⟫_ℝ = 0) :
    br p b c * ⟪a, z⟫_ℝ + br p c a * ⟪b, z⟫_ℝ + br p a b * ⟪c, z⟫_ℝ = 0 := by
  rw [three_general, coplanar hi ia ib ic, zero_mul]

theorem det_sq (i a b : E) (ia : ⟪i, a⟫_ℝ = 0) (ib : ⟪i, b⟫_ℝ = 0) : ⟪i, i⟫_ℝ * br p a b = br i a b * ⟪p, i⟫_ℝ := by
  have h := three_general i a b p i
  have h2 := three_general p a b i i
  rw [real_inner_comm] at ia ib
  rw [ia, ib] at h2
  have e : br a b i = br i a b := by simp only [br_coord]; ring
  rw [e] at h2; linarith

/-- Two vectors on different lines, the first not zero, have a cross product that is not zero. -/
theorem cross_ne (ha : a ≠ 0) (h : Off a b) : cross a b ≠ 0 := by
  intro e
  have e0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [cross] using congrArg (fun v : E => v 0) e
  have e1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [cross] using congrArg (fun v : E => v 1) e
  have e2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [cross] using congrArg (fun v : E => v 2) e
  have N := inner_self_pos ha
  refine h (⟪a, b⟫_ℝ / ⟪a, a⟫_ℝ) ?_
  ext k
  rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff N.ne', inner_coord, inner_coord]
  fin_cases k
  · show b 0 * _ = _ * a 0; linear_combination a 2 * e1 - a 1 * e2
  · show b 1 * _ = _ * a 1; linear_combination a 0 * e2 - a 2 * e0
  · show b 2 * _ = _ * a 2; linear_combination a 1 * e0 - a 0 * e1

/-- **On a pair of different neighbours of an active ray the determinant is never zero.**  (`a`, `b` may be horizontal.) -/
theorem neighbours_ne (hi : ⟪p, i⟫_ℝ ≠ 0) (ha : a ≠ 0) (ab : Off a b) (ia : ⟪i, a⟫_ℝ = 0) (ib : ⟪i, b⟫_ℝ = 0) :
    br p a b ≠ 0 := by
  intro e
  have i0 : i ≠ 0 := by rintro rfl; exact hi (inner_zero_right _)
  have h := det_sq (p := p) i a b ia ib
  rw [e, mul_zero] at h
  have h1 : br i a b = 0 := (mul_eq_zero.1 h.symm).resolve_right hi
  have h2 : ⟪i, i⟫_ℝ * ⟪cross a b, cross a b⟫_ℝ = br i a b ^ 2 + ⟪cross a b, cross a b⟫_ℝ * 0 := by
    have : ⟪i, i⟫_ℝ * ⟪cross a b, cross a b⟫_ℝ = br i a b ^ 2 + (⟪i, a⟫_ℝ ^ 2 * ⟪b, b⟫_ℝ + ⟪i, b⟫_ℝ ^ 2 * ⟪a, a⟫_ℝ
        - 2 * ⟪i, a⟫_ℝ * ⟪i, b⟫_ℝ * ⟪a, b⟫_ℝ) := by
      simp only [br_coord, inner_coord, cross]; simp; ring
    rw [this, ia, ib]; ring
  rw [h1] at h2
  have := mul_pos (inner_self_pos i0) (inner_self_pos (cross_ne ha ab))
  linarith

/-- The three brackets of an orthogonal triple: `[a, b]` is `⟪p, c⟫` times a factor whose sign is that of the triple. -/
theorem triple_bracket (p : E) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) : ⟪c, c⟫_ℝ * br p a b = br a b c * ⟪p, c⟫_ℝ := by
  rw [det_sq c a b (by rwa [real_inner_comm]) (by rwa [real_inner_comm])]
  congr 1; simp only [br_coord]; ring

end ProjectedSigns
