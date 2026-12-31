import PentagonCut.Main

/-!
# Controls

* `pentagon_exists`, `cut_exists`: a concrete pentagon, and a concrete cut at it; so the conclusion of `pentagon_eleven` is false without criticality.
* `table_refuses`: the checker of the table does not accept stronger claims.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut.Examples

/-- Seven integer vectors: a pentagon and two rays off it. -/
def M : Fin 7 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 1, -1], ![0, 1, 1], ![1, 2, 4], ![2, 1, 5]]

noncomputable def y (a : Fin 7) : E := WithLp.toLp 2 fun i => (M a i : ℝ)

theorem inner_y (a b : Fin 7) : ⟪y a, y b⟫_ℝ = ((M a 0 * M b 0 + M a 1 * M b 1 + M a 2 * M b 2 : ℤ) : ℝ) := by
  simp only [y, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  push_cast; ring

theorem inner_y_zero (a b : Fin 7) : ⟪y a, y b⟫_ℝ = 0 ↔ M a 0 * M b 0 + M a 1 * M b 1 + M a 2 * M b 2 = 0 := by
  rw [inner_y]; exact_mod_cast Iff.rfl

theorem rays_y : IsRays y := by
  have cr : ∀ a b : Fin 7, a ≠ b → M a 0 * M b 1 ≠ M a 1 * M b 0 ∨ M a 0 * M b 2 ≠ M a 2 * M b 0 ∨ M a 1 * M b 2 ≠ M a 2 * M b 1 := by decide
  have co : ∀ a i, y a i = (M a i : ℝ) := fun _ _ => rfl
  refine ⟨fun a h => ?_, fun a b hab r h => ?_⟩
  · have n : M a 0 * M a 0 + M a 1 * M a 1 + M a 2 * M a 2 ≠ 0 := by
      have : ∀ a : Fin 7, M a 0 * M a 0 + M a 1 * M a 1 + M a 2 * M a 2 ≠ 0 := by decide
      exact this a
    exact n ((inner_y_zero a a).1 (by rw [h, inner_zero_left]))
  · have e : ∀ i, (M b i : ℝ) = r * M a i := fun i => by
      have := congrArg (fun v : E => v i) h
      simpa [co] using this
    have k : ∀ i j, M a i * M b j = M a j * M b i := fun i j => by
      have : (M a i : ℝ) * M b j = M a j * M b i := by rw [e i, e j]; ring
      exact_mod_cast this
    rcases cr a b hab with h | h | h
    · exact h (k 0 1)
    · exact h (k 0 2)
    · exact h (k 1 2)

/-- The first five rays. -/
def c : Fin 5 → Fin 7 := Fin.castLE (by norm_num)

/-- A pentagon exists. -/
theorem pentagon_exists : IsPentagon y c :=
  ⟨by decide, fun i => (inner_y_zero _ _).2 (by revert i; decide)⟩

/-- A cut exists: the two other rays are not at a right angle. -/
theorem cut_exists : IsCut y c {5} {6} where
  left := ⟨5, rfl⟩
  right := ⟨6, rfl⟩
  cover := by
    have : ∀ v : Fin 7, v = 5 ∨ v = 6 ∨ ∃ i, v = c i := by decide
    exact this
  off_left := by rintro _ rfl; exact ⟨by simp, by decide⟩
  off_right := by rintro _ rfl; decide
  cross := by rintro _ rfl _ rfl h; exact absurd ((inner_y_zero _ _).1 h) (by decide)

/-- Without criticality the conclusion of `pentagon_eleven` is false. -/
theorem disconnected : IsRays y ∧ IsPentagon y c ∧ ¬(rest y c).Connected := ⟨rays_y, pentagon_exists, cut_exists.not_connected⟩

/-- The checker refuses, at six and six bases, the claim that the first side has no singleton row, and at five and seven bases the conclusion of 055. -/
theorem table_refuses : Tab.check (fun _ s _ => s.all fun q => !Nat.beq 1 q) 6 6 (0, 1) (0, 1) = false ∧
    Tab.check (Tab.eleven 5 7) 5 7 (0, 1) (0, 1) = false := by
  constructor <;> decide +kernel

end PentagonCut.Examples
