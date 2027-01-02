import FrameTree.Metric

/-!
# The subtree of a ray

Unit vectors of `K³`, where `K` contains a root `I` of `-1`.
-/

namespace FrameTree
variable {K : Type*} [Field K] {v : K → ℝ}

/-- The inner product. -/
def ip (x y : Fin 3 → K) : K := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- `a` and `b` span the two eigenlines (for `1` and `-1`) of the traceless matrix of `x`. -/
structure HasEnds (I : K) (x : Fin 3 → K) (a b : End v) : Prop where
  a0 : x 2 * a.1 0 + (x 0 - I * x 1) * a.1 1 = a.1 0
  a1 : (x 0 + I * x 1) * a.1 0 - x 2 * a.1 1 = a.1 1
  b0 : x 2 * b.1 0 + (x 0 - I * x 1) * b.1 1 = -b.1 0
  b1 : (x 0 + I * x 1) * b.1 0 - x 2 * b.1 1 = -b.1 1

theorem ip_comm (x y : Fin 3 → K) : ip x y = ip y x := by unfold ip; ring

section
variable (hv : IsVal v) (two : (2 : K) ≠ 0) {I : K} (hI : I ^ 2 = -1)
include hv two hI

omit two hI in
theorem two_nonneg (two : (2 : K) ≠ 0) : 0 ≤ v 2 := by
  have := hv.add 1 1 one_ne_zero one_ne_zero (by rw [one_add_one_eq_two]; exact two)
  rwa [min_self, hv.one, one_add_one_eq_two] at this

theorem exists_ends {x : Fin 3 → K} (hx : ip x x = 1) : ∃ a b : End v, HasEnds I x a b := by
  unfold ip at hx
  have scale : ∀ (w : Fin 2 → K) (σ : K), w ≠ 0 → x 2 * w 0 + (x 0 - I * x 1) * w 1 = σ * w 0 → (x 0 + I * x 1) * w 0 - x 2 * w 1 = σ * w 1 →
      ∃ a : End v, x 2 * a.1 0 + (x 0 - I * x 1) * a.1 1 = σ * a.1 0 ∧ (x 0 + I * x 1) * a.1 0 - x 2 * a.1 1 = σ * a.1 1 := fun w σ w0 h1 h2 => by
    obtain ⟨l, l0, p⟩ := exists_prim hv w0
    exact ⟨⟨_, p⟩, by linear_combination l * h1, by linear_combination l * h2⟩
  have A : ∃ a : End v, x 2 * a.1 0 + (x 0 - I * x 1) * a.1 1 = 1 * a.1 0 ∧ (x 0 + I * x 1) * a.1 0 - x 2 * a.1 1 = 1 * a.1 1 := by
    by_cases h : 1 + x 2 = 0
    · refine scale ![x 0 - I * x 1, 1 - x 2] 1 (fun k => two ?_) ?_ ?_
      · have := congrFun k 1; simp at this; linear_combination h + this
      · simp; ring
      · simp; linear_combination hx - x 1 ^ 2 * hI
    · refine scale ![1 + x 2, x 0 + I * x 1] 1 (fun k => h (by simpa using congrFun k 0)) ?_ ?_
      · simp; linear_combination hx - x 1 ^ 2 * hI
      · simp; ring
  have B : ∃ a : End v, x 2 * a.1 0 + (x 0 - I * x 1) * a.1 1 = -1 * a.1 0 ∧ (x 0 + I * x 1) * a.1 0 - x 2 * a.1 1 = -1 * a.1 1 := by
    by_cases h : 1 + x 2 = 0
    · refine scale ![1 - x 2, -(x 0 + I * x 1)] (-1) (fun k => two ?_) ?_ ?_
      · have := congrFun k 0; simp at this; linear_combination h + this
      · simp; linear_combination -hx + x 1 ^ 2 * hI
      · simp; ring
    · refine scale ![-(x 0 - I * x 1), 1 + x 2] (-1) (fun k => h (by simpa using congrFun k 1)) ?_ ?_
      · simp; ring
      · simp; linear_combination -hx + x 1 ^ 2 * hI
  obtain ⟨a, a0, a1⟩ := A; obtain ⟨b, b0, b1⟩ := B
  exact ⟨a, b, by rw [a0, one_mul], by rw [a1, one_mul], by rw [b0]; ring, by rw [b1]; ring⟩

omit hv two hI in
theorem ent2 {x : Fin 3 → K} {a b : End v} (h : HasEnds I x a b) : x 2 * det a.1 b.1 = a.1 0 * b.1 1 + a.1 1 * b.1 0 := by
  unfold det; linear_combination b.1 1 * h.a0 - a.1 1 * h.b0
omit hv two hI in
theorem entm {x : Fin 3 → K} {a b : End v} (h : HasEnds I x a b) : (x 0 - I * x 1) * det a.1 b.1 = -2 * (a.1 0 * b.1 0) := by
  unfold det; linear_combination (-b.1 0) * h.a0 + a.1 0 * h.b0
omit hv two hI in
theorem entp {x : Fin 3 → K} {a b : End v} (h : HasEnds I x a b) : (x 0 + I * x 1) * det a.1 b.1 = 2 * (a.1 1 * b.1 1) := by
  unfold det; linear_combination b.1 1 * h.a1 - a.1 1 * h.b1

omit hv hI in
theorem ends_ne {x : Fin 3 → K} {a b : End v} (h : HasEnds I x a b) : det a.1 b.1 ≠ 0 := by
  intro z
  obtain ⟨i, i0, -⟩ := a.2.2
  obtain ⟨j, j0, -⟩ := b.2.2
  have h1 := ent2 h; have h2 := entm h; have h3 := entp h
  rw [z, mul_zero] at h1 h2 h3
  have e : ∀ i j, 2 * (a.1 i * b.1 j) = 0 := by
    unfold det at z
    intro i j
    fin_cases i <;> fin_cases j <;> beta_reduce
    · change 2 * (a.1 0 * b.1 0) = 0; linear_combination h2
    · change 2 * (a.1 0 * b.1 1) = 0; linear_combination z - h1
    · change 2 * (a.1 1 * b.1 0) = 0; linear_combination -z - h1
    · change 2 * (a.1 1 * b.1 1) = 0; linear_combination -h3
  exact (mul_ne_zero two (mul_ne_zero i0 j0)) (e i j)

/-- **Formula (4).** -/
theorem cross {x y : Fin 3 → K} {a b c e : End v} (h : HasEnds I x a b) (k : HasEnds I y c e) :
    (1 + ip x y) * (det a.1 b.1 * det c.1 e.1) = 2 * (det c.1 b.1 * det a.1 e.1) ∧ (1 - ip x y) * (det a.1 b.1 * det c.1 e.1) = -2 * (det e.1 b.1 * det a.1 c.1) := by
  have g : 2 * ip x y * (det a.1 b.1 * det c.1 e.1) = 2 * ((a.1 0 * b.1 1 + a.1 1 * b.1 0) * (c.1 0 * e.1 1 + c.1 1 * e.1 0)) + (-2 * (a.1 0 * b.1 0)) * (2 * (c.1 1 * e.1 1)) + (2 * (a.1 1 * b.1 1)) * (-2 * (c.1 0 * e.1 0)) := by
    rw [← ent2 h, ← ent2 k, ← entm h, ← entm k, ← entp h, ← entp k]; unfold ip; linear_combination (2 * x 1 * y 1 * (det a.1 b.1 * det c.1 e.1)) * hI
  unfold det at *
  exact ⟨mul_left_cancel₀ two (by linear_combination g), mul_left_cancel₀ two (by linear_combination -g)⟩
end
end FrameTree
