import CentreDegrees.Rules
import WeightedWinners.Main
import NoFourTies.Main

/-!
# Centre degrees: the theorems
-/

namespace CentreDegrees

open Classical TriangleRules
open ThreeLoose (numExtra Pieces)
open WeightedWinners (Sys sys_of_pieces)
open NoFourTies

/-- The ordinary allowance at 36 follows from the table. -/
theorem ordinary36 {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} (S : Sys G x) (T : Table G) :
    Ordinary36 G := fun e => by
  have h := T.at36 e
  have c := (facts S).1.1
  have n1 := cen_eq S 1
  obtain ⟨n2, n3, n4⟩ := (facts S).2.2
  norm_num at n1
  unfold Deg at h
  have : cen G 1 = 0 := by clear * - h c n1 n2 n3 n4; omega
  rw [this]
  rcases h with ⟨-, -, h | h⟩ | ⟨-, -, h | h⟩ | ⟨-, -, h | h⟩ | ⟨-, -, h⟩ <;> obtain ⟨a, b, d⟩ := h <;> rw [a, b, d] <;> norm_num

/-- **From the two steps to the property used by the programs.** -/
theorem programRows {V : Type} [Fintype V] {x : V → E} (hx : IsKS x)
    {L : Fin 3 → Fin 3 → V} {W : Fin 4 → Fin 5 → V} (hP : Pieces x L W) : ProgramRows (orthGraph x) := by
  have S := sys_of_pieces hx hP
  have f := firstCount _ x S
  have T : Table (orthGraph x) := by
    by_cases h : numExtra (orthGraph x) ≤ 36
    · exact (f.table h).resolve_right (secondStep _ x S)
    · exact ⟨fun e => by omega, fun e => by omega, fun e => by omega⟩
  exact ⟨f.ge, AtMost37.atMost37Theorem x hx L W hP, T, f.ordinary, ordinary36 S T, rowRules S⟩

theorem centreTable : CentreTable := fun _ hx _ _ hP =>
  (programRows hx hP).table

theorem holdsForSystems : HoldsForSystems ProgramRows := fun _ hy hP =>
  programRows hy hP

/-- **math-model 026g from the statement that its programs check.** -/
theorem alwaysColouring (hF : FiniteCheckOn ProgramRows) : AlwaysColouring :=
  alwaysColouring_on hF (holdsForSystems)

theorem notThreeLoose (hF : FiniteCheckOn ProgramRows) : NotThreeLoose :=
  notThreeLoose_of (alwaysColouring hF)

end CentreDegrees
