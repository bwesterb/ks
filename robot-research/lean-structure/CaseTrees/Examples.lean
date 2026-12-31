import CaseTrees.Main
import StrongLinks.Examples

/-! # Controls

1. The conditions of `eight_colourable` can be met, for both patterns, with 27 rays (`met`).
2. A wrong certificate is refused (`refused`): the empty one, and a correct one used for another state.
3. The conclusion can fail in the sense of the engine: for a table where no further ray may have value 1, three further rays at right angles have no colouring (`triangle_not`), so the empty state is not closed
(`not_closed`) and by `checks_good` no list of certificates proves it. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks

namespace CaseTrees.Examples

theorem met (m : Fin 2) : ∃ (x : Fin 27 → E) (e : Fin 8 → Fin 3 → Fin 27), RealRays x ∧ Exactly x e (pattern m) ∧ Colourable x := by
  obtain ⟨x, e, -, hx, ex, -⟩ := StrongLinks.Examples.exists_pattern m
  exact ⟨x, e, hx, ex, eight_colourable (Fin 27) x e m hx ex (by simp)⟩

set_option maxRecDepth 100000 in
theorem refused : check EightB.pat 5 EightB.states 0 0 = false ∧ check EightB.pat 5 EightB.states 3108 0 = false := by decide +kernel

/-- No old rays; one kind, never free. -/
def toy : Pat := ⟨fun _ => 1, 0, 0, 1, 0, 0, 128, fun _ => false⟩

theorem toy_su (k a : ℕ) : (toy.su k) TB a = false := by
  have : toy.su k = 0 := by show (0 >>> (256 * k)) % 2 ^ 256 = 0; simp
  rw [this, tb_zero]

/-- Three rays at right angles. -/
def triangle : Conf toy (Fin 3) where
  H := fun u v => u ≠ v
  kind := fun _ => 0
  lt := fun _ => by decide
  sym := fun h => h.symm
  irr := fun h => h rfl
  sq := by decide
  one := fun _ h => by rw [toy_su] at h; cases h
  alone := fun _ h => by rw [toy_su] at h; cases h
  has := fun h => by rw [toy_su] at h; cases h
  r0 := fun _ _ => by decide
  r1 := fun _ => by decide
  r2 := fun _ _ _ => by decide
  r3 := fun _ _ _ _ => by decide
  r4 := fun _ _ _ => by decide
  r5 := fun _ => by decide
  r6 := fun _ _ _ => by decide
  clash := fun _ _ _ h => absurd h (by decide +revert)

theorem triangle_not : ¬triangle.Ex := by
  rintro ⟨c, hc, J, -, h2, h3, -⟩
  have c0 : c = 0 := Nat.lt_one_iff.1 hc
  subst c0
  have no : ∀ u, ¬J u := fun u h => absurd (h2 u h) (show ¬(toy.free 0) TB 0 = true by decide)
  rcases h3 0 1 2 (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide) with h | h | h <;> exact no _ h

theorem not_closed : ¬Closed toy 3 ⟨[], 0, 0, []⟩ := fun h => triangle_not (h (Fin 3) triangle (fun _ => 0) (by simp) ⟨by simp, by simp, by simp, by simp, by simp⟩)

end CaseTrees.Examples
