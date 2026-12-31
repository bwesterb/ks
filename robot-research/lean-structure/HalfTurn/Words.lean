import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Turns about current axes as quaternions: definitions

A frame that starts at the standard one is given by a unit quaternion `q`; a turn by the angle `t` about its current
axis `i` multiplies `q` on the right by `turn i t`.  A **word** is a finite sequence of turns. -/

open Real Quaternion

namespace HalfTurn

/-- The turn by the angle `t` about the current axis `i`. -/
noncomputable def turn (i : Fin 3) (t : ℝ) : ℍ[ℝ] :=
  ⟨cos (t / 2), if i = 0 then sin (t / 2) else 0, if i = 1 then sin (t / 2) else 0, if i = 2 then sin (t / 2) else 0⟩

/-- A finite sequence of turns: axis and signed angle. -/
abbrev Word := List (Fin 3 × ℝ)

/-- The frame after all turns of the word. -/
noncomputable def val (l : Word) : ℍ[ℝ] := (l.map fun a => turn a.1 a.2).prod

/-- **The cost**: the sum of the absolute angles. -/
noncomputable def cost (l : Word) : ℝ := (l.map fun a => |a.2|).sum

/-- The unit quaternions of the 120 degree turns that move all three axes: all four entries are ±1/2.  (The sixteen
quaternions are the eight cyclic signed permutations of determinant one, each twice.) -/
def IsCycling (p : ℍ[ℝ]) : Prop := p.re ^ 2 = 1 / 4 ∧ p.imI ^ 2 = 1 / 4 ∧ p.imJ ^ 2 = 1 / 4 ∧ p.imK ^ 2 = 1 / 4

end HalfTurn
