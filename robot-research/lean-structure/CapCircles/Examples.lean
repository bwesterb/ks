import CapCircles.Main
import Cutting.Examples
import StrictOrder.Force22

/-!
# Seven bases that force a 0: controls

* `cover22`: the hypotheses can be met, with 22 bases; there only one base is untouched, so "at least
  three untouched" is false without the hypothesis that there are seven bases.
* `one_direction`: one base has the direction (1,1,1) in its gap; the cap is needed, a single direction
  is not enough.
* `near_zero`, `near_one`: `H(0) = 0`, `H(1) = 1`.
* `wrong_line`: the checker refuses a wrong line (`84800 x`, without the 115).
-/

open scoped InnerProductSpace Real
open TriangleRules Exchange Exchange.Examples ThreeSquares

namespace CapCircles.Examples

/-- `Touched` is the notion of the library `StrictOrder`. -/
theorem touched_eq {V : Type} (x : V → E) (v : V) (t : Finset V) :
    StrictOrder.Touched x v t ↔ Touched x (x v) t := Iff.rfl

/-- **The hypotheses can be met.**  22 bases that cover the cap around a ray, one of them untouched. -/
theorem cover22 : ∃ (x : Fin 64 → E) (F : Finset (Finset (Fin 64))), Cutting.IsRays x ∧
    (∀ t ∈ F, IsBase x t ∧ 0 ∉ t) ∧ Cutting.Forces x F 0 ∧ CoversCap x F (x 0) ∧ F.card = 22 ∧
    (untouched x F (x 0)).card = 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := StrictOrder.Force22.force22
  refine ⟨_, _, h1, h2, h4, covers_of_forces (h1.ne_zero 0) h4, h5, ?_⟩
  rw [← h3]
  unfold untouched
  congr

/-- **One direction is not enough.**  The base of the three axes has (1,1,1) in its gap. -/
theorem one_direction : IsBase Cutting.Examples.axes {0, 1, 2} ∧
    InGap Cutting.Examples.axes {0, 1, 2} (vec (1, 1, 1)) := by
  refine ⟨Cutting.Examples.colourable.1, fun v _ => ?_⟩
  unfold Near Cutting.Examples.axes
  rw [norm_vec, norm_vec, inner_vec]
  have := (by decide : ∀ i : Fin 3, ¬dot (1, 1, 1) (1, 1, 1) *
    dot (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i) (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i) <
    2 * dot (1, 1, 1) (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] i) ^ 2) v
  exact_mod_cast this

/-- A ray orthogonal to the pole meets no circle inside the cap. -/
theorem share_zero {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) (hC : (70710679 / 10 ^ 8 : ℝ) < C) :
    share C S 0 = 0 := by
  have h0 : ∀ θ, hit (C * 0) (S * √(1 - 0 ^ 2)) θ = 0 := fun θ => by
    unfold hit
    refine ite_eq_right ?_
    have h1 : √(1 - 0 ^ 2 : ℝ) = 1 := by simp
    have h2 : 2 * S ^ 2 ≤ 1 := by norm_num at hC; nlinarith
    rw [h1, mul_zero, zero_add, mul_one, mul_pow]
    nlinarith [Real.cos_sq_le_one θ, sq_nonneg S, sq_nonneg (Real.cos θ)]
  rw [share_eq]
  simp only [h0]
  simp

/-- A ray in the pole is near to every place of a circle inside the cap. -/
theorem share_one {C S : ℝ} (hC : (70710679 / 10 ^ 8 : ℝ) < C) : share C S 1 = 1 := by
  have h0 : ∀ θ, hit (C * 1) (S * √(1 - 1 ^ 2)) θ = 1 := fun θ => by
    unfold hit
    refine ite_eq_left ?_
    norm_num at hC ⊢
    nlinarith
  rw [share_eq]
  simp only [h0]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have := Real.pi_pos
  field_simp
  ring

/-- `H(0) = 0` for both laws. -/
theorem near_zero : generalLaw.near 0 = 0 ∧ touchedLaw.near 0 = 0 := by
  have key : ∀ L : Law, Good L → L.near 0 = 0 := fun L hL => by
    unfold Law.near
    rw [Real.sqrt_zero, List.map_congr_left (g := fun _ => (0 : ℝ))
      fun r hr => by rw [share_zero (lat_sq r.1) (hL r hr).2, mul_zero]]
    simp
  exact ⟨key _ (okLaw_sound GeneralTable.law_ok).1, key _ (okLaw_sound TouchedTable.law_ok).1⟩

/-- `H(1) = 1` for both laws. -/
theorem near_one : generalLaw.near 1 = 1 ∧ touchedLaw.near 1 = 1 := by
  have key : ∀ L : Law, Good L → 0 < L.total → L.near 1 = 1 := fun L hL hW => by
    unfold Law.near
    rw [Real.sqrt_one, List.map_congr_left (g := fun r => (r.2 : ℝ))
      fun r hr => by rw [share_one (hL r hr).2, mul_one]]
    have : (L.map fun r => (r.2 : ℝ)).sum = L.total := by
      unfold Law.total
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    rw [this, div_self (by exact_mod_cast hW.ne')]
  have h1 := okLaw_sound GeneralTable.law_ok
  have h2 := okLaw_sound TouchedTable.law_ok
  exact ⟨key _ h1.1 h1.2, key _ h2.1 h2.2⟩

/-- The checker refuses the line without the constant. -/
theorem wrong_line : okCells generalLaw 84800 0 0 GeneralTable.cells = false := by decide +kernel

end CapCircles.Examples
