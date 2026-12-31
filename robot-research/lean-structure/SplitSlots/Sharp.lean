import SplitSlots.Check

/-!
# "At most two full contexts" is sharp for graphs without a cycle of four vertices

`three_full`: a graph on 29 vertices without a cycle of four vertices, eleven listed triangles, the vertex 0 prescribed; exactly three full
contexts and eight binary ones.  The slot problem has a solution, but no colouring has 0 at one.  Vertices: 1, …, 5 is the ring; 3, 7, 10 are the
third vertices of the three full bases, each excluded by two binary contexts.
-/

namespace SplitSlots.Sharp

open NoFourfold (NoSquare)
open Check

def edges : List (Fin 29 × Fin 29) :=
  [(0, 5), (0, 9), (0, 13), (0, 16), (0, 19), (0, 22), (0, 25), (0, 28), (1, 2), (1, 3), (1, 8), (1, 10), (2, 3), (2, 4), (2, 5), (3, 11),
   (3, 14), (4, 5), (4, 6), (4, 7), (6, 7), (6, 8), (6, 9), (7, 17), (7, 20), (8, 9), (8, 10), (10, 23), (10, 26), (11, 12), (11, 13), (12, 13),
   (12, 15), (14, 15), (14, 16), (15, 16), (17, 18), (17, 19), (18, 19), (18, 21), (20, 21), (20, 22), (21, 22), (23, 24), (23, 25), (24, 25),
   (24, 27), (26, 27), (26, 28), (27, 28)]

abbrev G : SimpleGraph (Fin 29) := gr edges

def T : Fin 11 → Finset (Fin 29) :=
  ![{1, 2, 3}, {2, 4, 5}, {4, 6, 7}, {6, 8, 9}, {8, 1, 10}, {11, 12, 13}, {14, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}]

/-- The picks. -/
def pick : Fin 11 → Fin 29 := ![1, 2, 4, 6, 8, 11, 14, 17, 20, 23, 26]

set_option maxRecDepth 100000 in
theorem noSquare : NoSquare G := by
  have h : ∀ a b, G.Adj a b → ∀ c, G.Adj b c → ∀ d, G.Adj c d → G.Adj d a → a = c ∨ b = d := by decide +kernel
  exact fun a b c d ab bc cd da => h a b ab c bc d cd da

theorem fulls_three : (fulls G T 0).encard = 3 := by
  have e : fulls G T 0 = (({T 0, T 2, T 4} : Finset (Finset (Fin 29))) : Set (Finset (Fin 29))) := by
    ext t
    simp only [fulls, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h, i, rfl⟩
      revert h
      unfold Full
      revert i; decide +kernel
    · have k : ∀ i : Fin 11, i = 0 ∨ i = 2 ∨ i = 4 → 0 ∉ T i ∧ ∀ a ∈ T i, ¬G.Adj 0 a := by decide +kernel
      rintro (rfl | rfl | rfl)
      · exact ⟨(k 0 (by simp)).1, (k 0 (by simp)).2, _, rfl⟩
      · exact ⟨(k 2 (by simp)).1, (k 2 (by simp)).2, _, rfl⟩
      · exact ⟨(k 4 (by simp)).1, (k 4 (by simp)).2, _, rfl⟩
  rw [e, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (by decide +kernel : ({T 0, T 2, T 4} : Finset (Finset (Fin 29))).card = 3)

set_option maxRecDepth 100000 in
/-- **With three full contexts the equivalence can fail**, also without a cycle of four vertices. -/
theorem three_full : NoSquare G ∧ (∀ i, G.IsNClique 3 (T i)) ∧ (fulls G T 0).encard = 3 ∧ (∃ f, SlotChoice G (miss T 0) (nbr G 0) f) ∧
    ¬∃ S, ColouringAt G T 0 S := by
  refine ⟨noSquare, ?_, fulls_three, ⟨fun i => pick i.1, fun i => ?_, fun i j => ?_⟩, ?_⟩
  · intro i
    have h : ∀ i, (∀ a ∈ T i, ∀ b ∈ T i, a ≠ b → G.Adj a b) ∧ (T i).card = 3 := by decide +kernel
    exact ⟨fun a ha b hb => (h i).1 a ha b hb, (h i).2⟩
  · have h : ∀ i, pick i ∈ T i ∧ ¬G.Adj 0 (pick i) := by decide +kernel
    exact h i.1
  · have h : ∀ i j, Disjoint (T i) (T j) → ¬G.Adj (pick i) (pick j) := by decide +kernel
    exact h i.1 j.1
  · refine no_colouring [[4, 6, 7], [2, 4, 5], [6, 8, 9], [1, 2, 3], [8, 1, 10], [11, 12, 13], [14, 15, 16], [17, 18, 19], [20, 21, 22],
      [23, 24, 25], [26, 27, 28]] ?_ (by decide +kernel)
    decide +kernel

/-- So this graph has the ring of five contexts that contains all three full ones. -/
theorem has_ring : ∃ c r, Ring (ctx G T 0) 5 c r ∧ ∀ t ∈ fulls G T 0, ∃ i, T (c i) = t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := three_full
  by_contra hn
  exact h5 ((split_three_full h1 h2 h3 hn).2 h4)

end SplitSlots.Sharp
