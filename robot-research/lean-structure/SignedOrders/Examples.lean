import SignedOrders.Main
import SignedOrders.Refusals

/-!
# Controls

* `solvable`: the rays `(1,1,1)` and `(-2,1,1)` solve a problem with one right angle and one relation; so `Solvable` can be true, and no list of steps is accepted for this problem (`never`).
* `wrong_side`: the same right angle with the relation at another coordinate has no solution; five lines by hand.
-/

open scoped InnerProductSpace
open TriangleRules

namespace SignedOrders.Examples

def good : Problem 2 := ⟨![0, 1], [(0, 1)], [(0, 0, 1)]⟩

theorem co_std (v : E) (a : Fin 3) : co (EuclideanSpace.basisFun (Fin 3) ℝ) v a = v a := by simp [co, EuclideanSpace.inner_single_left]

theorem solvable : Solvable good := by
  have o0 : InOctant (EuclideanSpace.basisFun (Fin 3) ℝ) !₂[1, 1, 1] 0 := ⟨1, fun a => by rw [co_std]; fin_cases a <;> simp [sgn]⟩
  have o1 : InOctant (EuclideanSpace.basisFun (Fin 3) ℝ) !₂[-2, 1, 1] 1 := ⟨1, fun a => by rw [co_std]; fin_cases a <;> simp [sgn]⟩
  refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ, ![!₂[1, 1, 1], !₂[-2, 1, 1]], fun v => ?_, fun e he => ?_, fun r hr => ?_⟩
  · fin_cases v
    · exact o0
    · exact o1
  · simp only [good, List.mem_singleton] at he; subst he
    rw [inner_co (EuclideanSpace.basisFun (Fin 3) ℝ)]; simp only [co_std]; simp; norm_num
  · simp only [good, List.mem_singleton] at hr; subst hr
    simp only [vv, sg, l, co_std]; simp

theorem never (steps : List (Step 2)) (z : End) : check good steps z = false := Bool.eq_false_iff.2 fun h => sound _ _ _ _ h solvable

def wrong : Problem 2 := ⟨![0, 1], [(0, 1)], [(1, 0, 1)]⟩
theorem wrong_side : ¬Solvable wrong := sound _ _ [.edge 0 false, .rel 0, .symm 1, .trans 0 2] (.less 3) (by decide +kernel)

end SignedOrders.Examples
