import FourSignPaths.Kept
import FourSignPaths.Cases

/-!
# A missing sign needs at least four paths (math-model 107q): main theorem

READ THIS.  No hypothesis.  `Loss x S F`, `IsPaths x S F` and `numPaths x S F` are those of `MissingSignPaths.Statement`: `x` ray-critical, `S` misses just the base `F`, generates everything
by common perpendiculars and lies in the three coordinate planes, and the squared-cosine fields of the system and of `S` are different. -/

open OneFailure FieldRecovered MissingSignPaths
open scoped Classical
open TwoThreefold (bases)

namespace FourSignPaths

/-- **The theorem of 107q**, for any number of rays and of members of `S`. -/
def Theorem107q : Prop := ∀ (V : Type) [Fintype V] (x : V → TriangleRules.E) (S : Set V) (F : Fin 3 → V), Loss x S F → IsPaths x S F ∧
  numPaths x S F + (2 + S.ncard + (bases (TriangleRules.orthGraph x)).card) = Fintype.card V ∧ 4 ≤ numPaths x S F ∧ S.ncard + (bases (TriangleRules.orthGraph x)).card + 6 ≤ Fintype.card V

/-- The coordinates of the proof, for other files. -/
theorem exists_pl_of_loss {V : Type} [Fintype V] {x : V → TriangleRules.E} {S : Set V} {F : Fin 3 → V} (h : Loss x S F) :
    ∃ (f : Fin 3 → TriangleRules.E) (b : V → Fin 3 → ℝ), (∀ i, ∃ r : ℝ, r ≠ 0 ∧ x (F i) = r • f i) ∧ Pl (TriangleRules.orthGraph x) F S (co f x) b := by
  obtain ⟨f, b, hf, af, T, mov⟩ := exists_two h.crit h.fail h.generates h.fields
  have pl : ∀ s ∈ S, ∃ i, co f x s i = 0 := fun s hs => (h.planes s hs).imp fun i k => T.A.zero_of k
  obtain ⟨b', P⟩ := exists_pl T (kept_of_planes T pl) mov pl (covered h.crit)
  exact ⟨f, b', af, P⟩

theorem theorem107q : Theorem107q := by
  intro V _ x S F h
  obtain ⟨f, b, af, P⟩ := exists_pl_of_loss h
  obtain ⟨Q, e⟩ := paths_of h.crit af P
  have c := P.count.2.2
  have four := P.four (deg_of_critical h.crit)
  rw [← e] at c four
  exact ⟨Q, c, four, by omega⟩

end FourSignPaths
