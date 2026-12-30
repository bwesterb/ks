import SixCycles.Four

/-!
# Matchings and rings in the four graphs (the table of 046c, section 5)

All statements are finite and proved by `decide`.
-/

namespace SixCycles

/-- The five edges of the matching. -/
def mat : Fin 4 → Fin 5 → Fin 10 × Fin 10 :=
  ![![(0, 1), (3, 6), (2, 7), (4, 8), (5, 9)], ![(0, 1), (3, 6), (2, 7), (5, 8), (4, 9)],
    ![(0, 1), (2, 6), (4, 7), (3, 8), (5, 9)], ![(0, 1), (2, 6), (5, 7), (4, 8), (3, 9)]]

/-- The rings of six vertices; the first and the third graph have three, and here one of them twice. -/
def rngs : Fin 4 → Fin 4 → Fin 6 → Fin 10 :=
  ![![![0, 1, 2, 3, 4, 8], ![0, 1, 9, 5, 4, 8], ![1, 2, 3, 4, 5, 9], ![1, 2, 3, 4, 5, 9]],
    ![![0, 1, 2, 7, 5, 8], ![0, 1, 9, 4, 3, 6], ![0, 6, 3, 4, 5, 8], ![1, 2, 7, 5, 4, 9]],
    ![![0, 1, 8, 3, 7, 4], ![0, 1, 9, 5, 6, 2], ![2, 3, 7, 4, 5, 6], ![2, 3, 7, 4, 5, 6]],
    ![![0, 2, 6, 4, 8, 3], ![0, 2, 7, 5, 9, 3], ![1, 4, 6, 2, 7, 5], ![1, 4, 8, 3, 9, 5]]]

/-- The same with the places in the ring as numbers modulo six. -/
def rng (g k : Fin 4) (t : ZMod 6) : Fin 10 := rngs g k t

/-- The weights of the rings. -/
def wgt : Fin 4 → Fin 4 → ℕ := ![![2, 1, 2, 0], ![1, 1, 2, 2], ![2, 2, 1, 0], ![1, 1, 2, 2]]

/-- The degree in the graph `g`. -/
def dj (g : Fin 4) (i : Fin 10) : ℕ := (Finset.univ.filter fun j => Joined g i j).card

/-- The edge `i j` lies on the ring. -/
def On (r : ZMod 6 → Fin 10) (i j : Fin 10) : Prop := ∃ t, (r t = i ∧ r (t + 1) = j) ∨ (r t = j ∧ r (t + 1) = i)

instance (r : ZMod 6 → Fin 10) (i j : Fin 10) : Decidable (On r i j) := by unfold On; infer_instance

lemma rng_adj : ∀ g k t, Joined g (rng g k t) (rng g k (t + 1)) := by decide +kernel
lemma rng_inj : ∀ g k t t', rng g k t = rng g k t' → t = t' := by decide +kernel
lemma wgt_sum : ∀ g, 5 ≤ ∑ k, wgt g k := by decide +kernel
lemma dj_mem : ∀ g i, dj g i = 2 ∨ dj g i = 3 := by decide +kernel
/-- At each edge the weights are at most the number of centre mates. -/
lemma load : ∀ g i j, Joined g i j → (∑ k, if On (rng g k) i j then wgt g k else 0) + 2 ≤ dj g i + dj g j := by decide +kernel

lemma mat_adj : ∀ g k, Joined g (mat g k).1 (mat g k).2 := by decide +kernel
lemma mat_all : ∀ g i, ∃ k, i = (mat g k).1 ∨ i = (mat g k).2 := by decide +kernel

/-- Two edges of the matching are near each other: an edge, or a path of two edges, joins them. -/
def Near (g : Fin 4) (i i' j j' : Fin 10) : Prop := Joined g i j ∨ ∃ p, p ≠ i' ∧ p ≠ j' ∧ Joined g i p ∧ Joined g p j

instance (g : Fin 4) (i i' j j' : Fin 10) : Decidable (Near g i i' j j') := by unfold Near; infer_instance

lemma mat_near : ∀ g k l, k ≠ l → ((mat g k).1 ≠ (mat g l).1 ∧ (mat g k).1 ≠ (mat g l).2 ∧ (mat g k).2 ≠ (mat g l).1 ∧ (mat g k).2 ≠ (mat g l).2) ∧
    (Near g (mat g k).1 (mat g k).2 (mat g l).1 (mat g l).2 ∨ Near g (mat g k).1 (mat g k).2 (mat g l).2 (mat g l).1 ∨
      Near g (mat g k).2 (mat g k).1 (mat g l).1 (mat g l).2 ∨ Near g (mat g k).2 (mat g k).1 (mat g l).2 (mat g l).1) := by decide +kernel

end SixCycles
