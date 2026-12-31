import CoveredGraphs.Order1
import CoveredGraphs.Order2
import CoveredGraphs.Order3
import CoveredGraphs.Order4
import CoveredGraphs.Order5
import CoveredGraphs.Order6
import CoveredGraphs.Order7
import CoveredGraphs.Order8
import CoveredGraphs.Order9
import CoveredGraphs.Order10
import SphericalMixtures.Main

/-! # The 47 graphs are all: `listComplete`, and 084, 084b without this hypothesis -/

open SevenAndThree (NoSquare)
open SphericalMixtures (Covered graphOf listed ListComplete)

namespace CoveredGraphs

/-- The code `c` is the code of one of the 47 graphs. -/
def isListed (n c _P : ℕ) : Bool := listed.any fun g => g.1 == n && (List.range n).all fun i => (List.range n).all fun j => (bit n c i j || bit n c j i) == (g.2.contains (i, j) || g.2.contains (j, i))

theorem listed_of {n : ℕ} {B : Tree} (C : Complete n B) (h : B.all (isListed n) = true) (V : Type) [Fintype V] (G : SimpleGraph V) (card : Fintype.card V = n) (sq : NoSquare G) (cov : Covered G) :
    ∃ g ∈ listed, Nonempty (G ≃g graphOf g.1 g.2) := by
  obtain ⟨c, P, hc, ⟨σ⟩⟩ := C V G card sq cov
  have := (Tree.all_sound h).has hc
  obtain ⟨⟨m, e⟩, hg, k⟩ := List.any_eq_true.1 this
  rw [Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨hm, k⟩ := k
  dsimp only at hm k; subst hm
  refine ⟨_, hg, ⟨σ.trans ⟨Equiv.refl _, fun {i j} => ?_⟩⟩⟩
  have := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 k i.1 (List.mem_range.2 i.2)) j.1 (List.mem_range.2 j.2))
  change (i ≠ j ∧ ((i.1, j.1) ∈ e ∨ (j.1, i.1) ∈ e)) ↔ (i ≠ j ∧ (bit m c i j = true ∨ bit m c j i = true))
  rw [← Bool.or_eq_true, this, Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem]

/-- **`ListComplete`**: every square-free graph on at most ten vertices covered by triangles is one of the 47 graphs. -/
theorem listComplete : ListComplete := by
  intro V _ G sq cov h0 h10
  generalize hn : Fintype.card V = n at h0 h10
  interval_cases n
  · exact listed_of Order1.complete (by decide +kernel) V G hn sq cov
  · exact listed_of Order2.complete (by decide +kernel) V G hn sq cov
  · exact listed_of Order3.complete (by decide +kernel) V G hn sq cov
  · exact listed_of Order4.complete (by decide +kernel) V G hn sq cov
  · exact listed_of Order5.complete (by decide +kernel) V G hn sq cov
  · exact listed_of Order6.complete (by decide +kernel) V G hn sq cov
  · exact listed_of Order7.complete (by decide +kernel) V G hn sq cov
  · exact listed_of Order8.complete (by decide +kernel) V G hn sq cov
  · exact listed_of Order9.complete (by decide +kernel) V G hn sq cov
  · exact listed_of Order10.complete (by decide +kernel) V G hn sq cov

/-! ### 084 and 084b: what no longer needs a hypothesis -/

theorem exactHull : SphericalMixtures.ExactHull := SphericalMixtures.exactHull listComplete
theorem largest_seven : SphericalMixtures.Largest 7 1 := SphericalMixtures.largest_seven listComplete
theorem largest_nine : ∀ n, n = 8 ∨ n = 9 → SphericalMixtures.Largest n (1 / (3 * √5 - 5)) := SphericalMixtures.largest_nine listComplete
theorem largest_ten : SphericalMixtures.Largest 10 (1 / 2) := SphericalMixtures.largest_ten listComplete
theorem needs_seven : SphericalMixtures.Needs 7 16 := SphericalMixtures.needs_seven (SphericalMixtures.guaranteed_seven listComplete)
theorem needs_ten : SphericalMixtures.Needs 10 11 := SphericalMixtures.needs_eleven le_rfl (SphericalMixtures.guaranteed_ten listComplete)
theorem oppositeTen : SphericalMixtures.OppositeTen := SphericalMixtures.oppositeTen listComplete

/-- Only the rows 11 to 16 still use 073. -/
theorem tables (tc : SphericalMixtures.ThreeColours16) : SphericalMixtures.Table ∧ SphericalMixtures.PieceTable :=
  ⟨SphericalMixtures.table listComplete tc, SphericalMixtures.pieceTable listComplete tc⟩

end CoveredGraphs
