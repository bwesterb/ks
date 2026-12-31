import TwoDeletions.Data798
import TwoDeletions.Data3365
import TwoDeletions.Data12061
import TwoDeletions.Data14734
import TwoDeletions.Data19899

/-!
# The five integer systems (049zzm, section 3)

READ THIS.  `table`: the five rows; `line798_meet`, `line798_no_common`, `line12061_meet`: why the last column says "impossible" twice; `L3365.disjoint_pair`, `L14734.disjoint_pair`, `L19899.disjoint_pair`: the
three pairs of disjoint minimal obstructions, and `two_ways`: on 37 and on 42 rays, both ray-critical with `d = 2`, one without and one with disjoint obstructions.
-/

open TriangleRules

namespace TwoDeletions

/-- **The table**: rays, bases, `d`, `w`; every system is KS-uncolourable and ray-critical. -/
theorem table : Row L798.x 37 20 2 3 ∧ Row L3365.x 42 22 2 3 ∧ Row L12061.x 40 23 1 4 ∧ Row L14734.x 44 23 2 3 ∧ Row L19899.x 44 23 2 3 :=
  ⟨L798.row, L3365.row, L12061.row, L14734.row, L19899.row⟩

/-- **Line 798**: each obstruction contains two of the rays 0, 1, 12. -/
theorem line798_two {S : Finset (Fin 37)} (h : Obstruction (orthGraph L798.x) S) : 0 ∈ S ∧ 1 ∈ S ∨ 0 ∈ S ∧ 12 ∈ S ∨ 1 ∈ S ∧ 12 ∈ S := triangle_two L798.edge_0_1 L798.edge_0_12 L798.edge_1_12 h

/-- So no two are disjoint. -/
theorem line798_meet {A B : Finset (Fin 37)} (hA : Obstruction (orthGraph L798.x) A) (hB : Obstruction (orthGraph L798.x) B) : ¬Disjoint A B := triangle_meet L798.edge_0_1 L798.edge_0_12 L798.edge_1_12 hA hB

/-- With `d ≥ 2` no single deletion suffices. -/
theorem no_single {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} (h : MinDeletions G d) (h2 : 2 ≤ d) (v : V) : ¬Deletes G {v} := fun k => by
  have := h.2 ⟨{v}, k, rfl⟩; rw [Finset.card_singleton] at this; omega

/-- But no ray is in all of them. -/
theorem line798_no_common (v : Fin 37) : ∃ S, Obstruction (orthGraph L798.x) S ∧ v ∉ S := no_common (no_single L798.row.deletions le_rfl) v

/-- **Line 12061**: `d = 1`, so no two obstructions are disjoint. -/
theorem line12061_meet {A B : Finset (Fin 40)} (hA : Obstruction (orthGraph L12061.x) A) (hB : Obstruction (orthGraph L12061.x) B) : ¬Disjoint A B := by
  obtain ⟨D, hD, c⟩ := L12061.row.deletions.1
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 c
  exact one_deletion hD hA hB

/-- **The two ways to need two deletions**, on 37 and on 42 rays. -/
theorem two_ways : (Row L798.x 37 20 2 3 ∧ ∀ A B, Obstruction (orthGraph L798.x) A → Obstruction (orthGraph L798.x) B → ¬Disjoint A B) ∧
    Row L3365.x 42 22 2 3 ∧ ∃ A B, Obstruction (orthGraph L3365.x) A ∧ Obstruction (orthGraph L3365.x) B ∧ Disjoint A B := by
  obtain ⟨A, B, a, b, d, -⟩ := L3365.disjoint_pair
  exact ⟨⟨L798.row, fun _ _ => line798_meet⟩, L3365.row, A, B, a.1, b.1, d⟩

end TwoDeletions
