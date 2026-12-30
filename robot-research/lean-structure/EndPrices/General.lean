import EndPrices.Main

/-!
# More general forms

* `touched_general`, `touched_union`, `pair_general`, `paths_general` (`Count.lean`) and
  `pair_any`, `price_general` below: any numbers of bases per ray, rays in no base allowed, prices that may
  depend on the pair in any way, any family of sets for the paths of length two.
* `table_graph`, `bowties_graph` (`Main.lean`): only "no ring of four" and (1) are used.
* `smallest_table`: in a smallest system every ray lies in a base, so "at most two" is enough.
-/

namespace EndPrices

open Classical TriangleRules
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

/-- **(1) for every embedded graph without a colouring**: `r w` = number of bases through `w`.  For an
extra pair `v u` the sum of `r` over the neighbours of `v` and that over the neighbours of `u` together are at
most `T - 4 + 2 r v + 2 r u`. -/
theorem pair_any {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} (hx : IsEmbedding G x)
    (hU : GraphUncolourable G (bases G)) {v u : V} (h : Partner G v u) :
    ∑ w ∈ G.neighborFinset v, numBases G w + ∑ w ∈ G.neighborFinset u, numBases G w + 4 ≤
      (bases G).card + 2 * numBases G v + 2 * numBases G u :=
  pair_general (noSquare_of hx) h (four_left hx hU h)

/-- **(4) without classes**: any prices on ordered extra pairs with sum at most 0 at each pair, any family
of sets of rays with factors `α i ≥ 0`. -/
theorem price_general {V ι : Type} [Fintype V] {G : SimpleGraph V} (hN : NoSquare G) (I : Finset ι)
    (C : ι → Finset V) (α : ι → ℤ) (hα : ∀ i ∈ I, 0 ≤ α i) (h : ℤ) (F : V → V → ℤ)
    (hF : ∀ v u, Partner G v u → F v u + F u v ≤ 0) :
    2 * h * numExtra G ≤ ∑ i ∈ I, α i * ((C i).card * ((C i).card - 1)) +
      ∑ v, (h * mm G v - ∑ u ∈ partners G v, F v u - ∑ i ∈ I, α i *
        ((({u | G.Adj v u ∧ u ∈ C i} : Finset V).card : ℤ) *
          (({u | G.Adj v u ∧ u ∈ C i} : Finset V).card - 1)
          + if v ∈ C i then (({u ∈ partners G v | u ∈ C i} : Finset V).card : ℤ) else 0)) := by
  have h1 := price_total F hF
  have h2 := Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (paths_general hN (C i)) (hα i hi)
  have h4 : (∑ v, (mm G v : ℤ)) = 2 * numExtra G := by exact_mod_cast sum_mm (G := G)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h4, Finset.sum_comm (s := Finset.univ)
    (t := I)]
  simp only [← Finset.mul_sum]
  linarith

/-- In a smallest system every ray lies in a base. -/
theorem flat_of_smallest {V : Type} [Fintype V] {x : V → E} (h : IsSmallestKS x)
    (h2 : ∀ v, numBases (orthGraph x) v ≤ 2) : Flat (orthGraph x) := by
  intro v
  obtain ⟨a, b, va, vb, ab⟩ := h.critical.in_triangle v
  have : 1 ≤ numBases (orthGraph x) v :=
    Finset.card_pos.2 ⟨{v, a, b}, mem_basesAt.2 ⟨base_of va vb ab, by simp⟩⟩
  have := h2 v
  omega

/-- **The table for a smallest system** in which every ray lies in at most two bases. -/
theorem smallest_table {V : Type} [Fintype V] {x : V → E} (h : IsSmallestKS x)
    (h2 : ∀ v, numBases (orthGraph x) v ≤ 2) :
    (Fintype.card V = 29 →
      ((bases (orthGraph x)).card = 11 → numExtra (orthGraph x) ≤ 40) ∧
      ((bases (orthGraph x)).card = 12 → numExtra (orthGraph x) ≤ 39) ∧
      ((bases (orthGraph x)).card = 13 → numExtra (orthGraph x) ≤ 38) ∧
      ((bases (orthGraph x)).card = 14 → numExtra (orthGraph x) ≤ 36)) ∧
    (Fintype.card V = 30 →
      ((bases (orthGraph x)).card = 11 → numExtra (orthGraph x) ≤ 44) ∧
      ((bases (orthGraph x)).card = 12 → numExtra (orthGraph x) ≤ 43) ∧
      ((bases (orthGraph x)).card = 13 → numExtra (orthGraph x) ≤ 42) ∧
      ((bases (orthGraph x)).card = 14 → numExtra (orthGraph x) ≤ 40)) :=
  tableTheorem (orthGraph x) x h.ks.embedding h.ks.uncol (flat_of_smallest h h2)

end EndPrices
