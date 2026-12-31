import PathsGenerate.ConwayKochen
import PathsGenerate.Moving

/-!
# Controls

* `ConwayKochen.one_contact`, `every_choice`: the 31 rays meet the hypotheses of the criterion, and there every choice generates.
* `Moving.not_every_choice`, `Moving.every_choice`: 36 rays for which the answer depends on the frame; so the condition of the criterion can fail and can hold.
* `ck_cycles` (here): the hypotheses of the deletion version are met by the 31 rays without `(0, 0, 1)`, and there are choices of six cycles.
* `colourable` (here): a list of bases with a selection has no choice of paths, so "every choice generates" says nothing there; the left side of the criterion
  is true and so is the right side.
* `labels_cyclic` (here): the order test needs the octants: a proper labelling of a ring of four different points follows a cyclic order.
-/

open TriangleRules hiding cross
open BowTies hiding cross
open SixPaths SixPaths.Examples SevenStarts
open Exchange.Examples (ck ck_isKS)

namespace PathsGenerate.Examples

/-- **The deletion setting is met by Conway and Kochen**: six cycles exist, and the criterion applies to them. -/
theorem ck_cycles : ProperOff (orthGraph ck) 0 lab3 ∧ (∃ k a b F k' a' b' F' h h', Cycles (orthGraph ck) 0 lab3 k a b F k' a' b' F' h h') ∧
    ((∀ k a b F k' a' b' F' h h', Cycles (orthGraph ck) 0 lab3 k a b F k' a' b' F' h h' → Generates (orthGraph ck) (pivots 0 k a b k' a' b' h h')) ↔
      ∀ C, Closed (orthGraph ck) C → C ≠ Set.univ → 0 ∈ C → TwoLabelsOff (orthGraph ck) 0 lab3 C) := by
  have hl : ProperOff (orthGraph ck) 0 lab3 := ck_section_three.2.1
  have hG := noSquare ck_isKS.isRays
  have hu := uncolourable_of_isKS ck_isKS
  choose k a b F hP using fun p : Pairs 3 => exists_P hu hl p.2.ne
  choose k' a' b' F' h h' hQ using fun p : Pairs 3 => exists_Q hG hu hl p.2.ne
  exact ⟨hl, ⟨k, a, b, F, k', a', b', F', h, h', hP, hQ⟩, (cycles_criterion hG hl).1⟩

/-- **With a selection inside two labels there is no choice of paths at all** (any graph): then both sides of the criterion hold. -/
theorem colourable {V : Type*} {G : SimpleGraph V} {T : Set (Finset V)} {n : ℕ} (hT : Cliques G T) (hn : 2 ≤ n) (hc : ∀ t ∈ T, n ≤ t.card + 1)
    (l : G.Coloring (Fin n)) (h : TwoLabels G T l Set.univ) : (¬∃ k a b F, Choice G T l k a b F) ∧ ∀ C, TwoLabels G T l C :=
  ⟨fun ⟨k, a, b, F, H⟩ => (paths_inside hT hn hc l Set.univ).1 ⟨k, a, b, F, H, fun _ _ => trivial⟩ h, fun C => h.subset (Set.subset_univ C)⟩

/-- **Octants are needed in the order test**: four points in a ring, all labels different, go round the four labels in a cyclic order. -/
theorem labels_cyclic : ∃ (G : SimpleGraph (Fin 4)) (l : G.Coloring (Fin 4)), ∀ i, G.Adj i (i + 1) ∧ l (i + 1) = l i + 1 :=
  ⟨⊤, SimpleGraph.Coloring.mk id fun h => h, fun i => ⟨by revert i; decide, rfl⟩⟩

end PathsGenerate.Examples
