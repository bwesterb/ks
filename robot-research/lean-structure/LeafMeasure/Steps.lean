import MissedAngles.Systems
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A right angle at the ends of a path of sides (095, section 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles

namespace LeafMeasure

/-- The squared coordinate. -/
def sqc (x : E) (i : Fin 3) : ℝ := x i ^ 2

/-- **A side of label `i`**: perpendicular unit vectors with no coordinate zero, and the axis `e i` in their span. -/
structure Side (x y : E) (i : Fin 3) : Prop where
  nx : ‖x‖ = 1
  ny : ‖y‖ = 1
  perp : ⟪x, y⟫_ℝ = 0
  ix : ∀ k, x k ≠ 0
  iy : ∀ k, y k ≠ 0
  span : ∃ a b : ℝ, EuclideanSpace.single i (1 : ℝ) = a • x + b • y

theorem Side.symm {x y : E} {i : Fin 3} (h : Side x y i) : Side y x i := by
  obtain ⟨a, b, e⟩ := h.span
  exact ⟨h.ny, h.nx, by rw [real_inner_comm]; exact h.perp, h.iy, h.ix, b, a, by rw [e, add_comm]⟩

theorem inner_axis (x : E) (i : Fin 3) : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = x i := by rw [EuclideanSpace.inner_single_right]; simp

/-- The axis in terms of the two ends. -/
theorem Side.axis {x y : E} {i : Fin 3} (h : Side x y i) : EuclideanSpace.single i (1 : ℝ) = x i • x + y i • y := by
  obtain ⟨a, b, e⟩ := h.span
  have h1 := inner_axis x i; have h2 := inner_axis y i
  rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_self_one h.nx, h.perp] at h1
  rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_self_one h.ny, real_inner_comm, h.perp] at h2
  rw [← h1, ← h2, e]; congr 1 <;> congr 1 <;> ring

/-- (1): the two squares of the label add up to one. -/
theorem Side.sum {x y : E} {i : Fin 3} (h : Side x y i) : sqc x i + sqc y i = 1 := by
  have := congrArg (fun v : E => v i) h.axis
  simp at this; unfold sqc; linarith

/-- The other squares are multiplied by `u/(1-u)`. -/
theorem Side.other {x y : E} {i k : Fin 3} (h : Side x y i) (ki : k ≠ i) : sqc y k * sqc y i = sqc x k * sqc x i := by
  have := congrArg (fun v : E => v k) h.axis
  simp [ki] at this
  unfold sqc; linear_combination (y i * y k - x i * x k) * (-this)

theorem sqc_sum {x : E} (h : ‖x‖ = 1) : sqc x 0 + sqc x 1 + sqc x 2 = 1 := by
  have := inner_self_one h; rw [inner_eq] at this; unfold sqc; linarith

theorem sqc_pos {x : E} {i : Fin 3} (h : x i ≠ 0) : 0 < sqc x i := by unfold sqc; positivity

/-- Two squares of an interior ray add up to less than one. -/
theorem two_lt {x : E} (n : ‖x‖ = 1) (h : ∀ k, x k ≠ 0) {i k : Fin 3} (ik : i ≠ k) : sqc x i + sqc x k < 1 := by
  have s := sqc_sum n
  have p := fun k => sqc_pos (h k)
  have p0 := p 0; have p1 := p 1; have p2 := p 2
  fin_cases i <;> fin_cases k <;> first | exact absurd rfl ik | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)

/-- The projection bound for an axis, with its case of equality. -/
theorem bessel {x y : E} (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (o : ⟪x, y⟫_ℝ = 0) (i : Fin 3) : sqc x i + sqc y i ≤ 1 ∧ (sqc x i + sqc y i = 1 → EuclideanSpace.single i (1 : ℝ) = x i • x + y i • y) := by
  have n : ‖(EuclideanSpace.single i (1 : ℝ) : E) - (x i • x + y i • y)‖ ^ 2 = 1 - (sqc x i + sqc y i) := by
    rw [← real_inner_self_eq_norm_sq]
    have a : ⟪(EuclideanSpace.single i (1 : ℝ) : E), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by simp
    have b := inner_axis x i; have c := inner_axis y i
    have b' := b; have c' := c
    rw [real_inner_comm] at b' c'
    have o' := o; rw [real_inner_comm] at o'
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, a, b, c, b', c', o, o', inner_self_one nx, inner_self_one ny]
    unfold sqc; ring
  refine ⟨by have := sq_nonneg ‖(EuclideanSpace.single i (1 : ℝ) : E) - (x i • x + y i • y)‖; linarith, fun h => ?_⟩
  rw [h, sub_self] at n
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 n))

/-- **The squares along a path** that starts with a square at most 1/2 in the label of the first side. -/
theorem along {x : ℕ → E} {ℓ : ℕ → Fin 3} {s : ℕ} (sd : ∀ k < s, Side (x k) (x (k + 1)) (ℓ k)) (ne : ∀ k, k + 1 < s → ℓ k ≠ ℓ (k + 1)) (low : sqc (x 0) (ℓ 0) ≤ 1 / 2) :
    ∀ k, k < s → 1 / 2 ≤ sqc (x (k + 1)) (ℓ k) ∧ 1 - sqc (x (k + 1)) (ℓ k) ≤ sqc (x 0) (ℓ k) ∧ (1 ≤ k → 1 / 2 < sqc (x (k + 1)) (ℓ k)) ∧
      ∀ j, j ≠ ℓ k → sqc (x (k + 1)) j ≤ sqc (x 0) j ∧ (1 ≤ k → sqc (x (k + 1)) j < sqc (x 0) j) := by
  intro k
  induction k with
  | zero =>
    intro h
    have S := sd 0 h
    have a := S.sum
    refine ⟨by linarith, by linarith, fun h => absurd h (by norm_num), fun j hj => ⟨?_, fun h => absurd h (by norm_num)⟩⟩
    have o := S.other hj
    have p := sqc_pos (S.ix j)
    have q := sqc_pos (S.iy (ℓ 0))
    have q' := sqc_pos (S.iy j)
    by_contra c
    nlinarith
  | succ k ih =>
    intro h
    obtain ⟨a1, a2, -, a4⟩ := ih (by omega)
    have S := sd (k + 1) h
    have n := ne k h
    have v1 := (a4 _ n.symm).1
    have t := two_lt S.nx S.ix n
    have e := S.sum
    have vp := sqc_pos (S.ix (ℓ (k + 1)))
    have wp := sqc_pos (S.iy (ℓ (k + 1)))
    have up : 1 / 2 < sqc (x (k + 1 + 1)) (ℓ (k + 1)) := by linarith
    refine ⟨up.le, by linarith, fun _ => up, fun j hj => ?_⟩
    have o := S.other hj
    have jp := sqc_pos (S.ix j)
    have lt : sqc (x (k + 1 + 1)) j < sqc (x 0) j := by
      by_cases jl : j = ℓ k
      · subst jl
        refine lt_of_lt_of_le ?_ a2
        by_contra c
        nlinarith
      · refine lt_of_lt_of_le ?_ (a4 j jl).1
        by_contra c
        nlinarith
    exact ⟨lt.le, fun _ => lt⟩

/-- **One half of (2)**: with a right angle between the ends of a path of at least two sides, the first square is above 1/2. -/
theorem first_high {x : ℕ → E} {ℓ : ℕ → Fin 3} {s : ℕ} (sd : ∀ k < s, Side (x k) (x (k + 1)) (ℓ k)) (ne : ∀ k, k + 1 < s → ℓ k ≠ ℓ (k + 1)) (s2 : 2 ≤ s) (o : ⟪x 0, x s⟫_ℝ = 0) :
    1 / 2 < sqc (x 0) (ℓ 0) := by
  by_contra low
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 + 1 := ⟨s - 2, by omega⟩
  have A := along sd ne (not_lt.1 low)
  have S := sd (m + 1) (by omega)
  have S0 := sd 0 (by omega)
  have B := bessel S0.nx S.ny o (ℓ (m + 1))
  have n := ne m (by omega)
  have a := (A m (by omega)).2.2.2 _ n.symm
  have e := S.sum
  rcases Nat.eq_zero_or_pos m with rfl | m1
  · -- two sides: equality would make the first two rays equal
    have eq : sqc (x 0) (ℓ 1) + sqc (x (0 + 1 + 1)) (ℓ 1) = 1 := le_antisymm B.1 (by have := a.1; simp only [Nat.zero_add] at *; linarith)
    have h1 := B.2 eq
    have h2 := S.axis
    rw [h1] at h2
    have h3 := congrArg (fun v => ⟪x 0, v⟫_ℝ) (add_right_cancel h2)
    simp only [real_inner_smul_right, inner_self_one S0.nx] at h3
    rw [S0.perp, mul_zero, mul_one] at h3
    exact S0.ix _ h3
  · have := a.2 m1; have := B.1; linarith

/-- **(2) of section 2**: a right angle between the ends of a path of at least two sides, consecutive labels different, forces both end squares above 1/2, and the two end labels are different. -/
theorem ends {x : ℕ → E} {ℓ : ℕ → Fin 3} {s : ℕ} (sd : ∀ k < s, Side (x k) (x (k + 1)) (ℓ k)) (ne : ∀ k, k + 1 < s → ℓ k ≠ ℓ (k + 1)) (s2 : 2 ≤ s) (o : ⟪x 0, x s⟫_ℝ = 0) :
    1 / 2 < sqc (x 0) (ℓ 0) ∧ 1 / 2 < sqc (x s) (ℓ (s - 1)) ∧ ℓ 0 ≠ ℓ (s - 1) := by
  have h1 := first_high sd ne s2 o
  have h2 := first_high (x := fun k => x (s - k)) (ℓ := fun k => ℓ (s - 1 - k)) (s := s) (fun k hk => by
      have := (sd (s - 1 - k) (by omega)).symm
      rw [show s - 1 - k + 1 = s - k by omega] at this
      rw [show s - (k + 1) = s - 1 - k by omega]; exact this)
    (fun k hk => by
      have := (ne (s - 1 - (k + 1)) (by omega)).symm
      rw [show s - 1 - (k + 1) + 1 = s - 1 - k by omega] at this; exact this) s2 (by simpa [real_inner_comm] using o)
  simp only [Nat.sub_zero] at h2
  refine ⟨h1, h2, fun e => ?_⟩
  have B := bessel (sd 0 (by omega)).nx (by have := (sd (s - 1) (by omega)).ny; rwa [show s - 1 + 1 = s by omega] at this) o (ℓ 0)
  rw [← e] at h2; linarith [B.1]

/-- **The same label at both ends excludes a right angle.** -/
theorem same_label {x : ℕ → E} {ℓ : ℕ → Fin 3} {s : ℕ} (sd : ∀ k < s, Side (x k) (x (k + 1)) (ℓ k)) (ne : ∀ k, k + 1 < s → ℓ k ≠ ℓ (k + 1)) (s2 : 2 ≤ s) (e : ℓ 0 = ℓ (s - 1)) : ⟪x 0, x s⟫_ℝ ≠ 0 :=
  fun o => (ends sd ne s2 o).2.2 e

/-- Two sides of one label at a ray lead to the same ray: consecutive labels on a path are different. -/
theorem consecutive {x y z : E} {i : Fin 3} (h : Side x y i) (k : Side y z i) : z = x ∨ z = -x := by
  have a := h.axis; have b := k.axis
  rw [a, add_comm] at b
  have e := add_left_cancel b
  have s : sqc x i = sqc z i := by have := h.sum; have := k.sum; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show z i ^ 2 = x i ^ 2 from s.symm) with h' | h'
  · left; rw [h'] at e; exact (smul_right_injective E (h.ix i) e).symm
  · right; rw [h', neg_smul, ← smul_neg] at e
    have := smul_right_injective E (h.ix i) e
    rw [this, neg_neg]

end LeafMeasure
