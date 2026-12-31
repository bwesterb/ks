import EvenBases.Statement
import PathSigns.Statement

/-!
# Lists of graphs instead of searches: definitions

A search in a text often says two things: *every configuration of this kind contains one of these
graphs*, and *none of these graphs fits in space*.  Here the second half is no longer assumed.  What
stays a hypothesis, `Complete`, is only about finite sets: no vectors, no signs.

The case done here is 057zzap, sections 2 and 3: the hypothesis `NoFourfold` of `EvenBases` (M413).
From other libraries: `mult`, `used`, `numFour`, `NoFourfold` (EvenBases); `digitGraph n len b`, the
graph with `n` vertices whose graph6 digits are the number `b` (PathSigns).
-/

namespace ListedSigns

open EvenBases PathSigns

variable {V : Type} [DecidableEq V]

/-- The right angles that the triples of `T` ask for. -/
def frameGraph (T : Finset (Finset V)) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ t ∈ T, v ∈ t ∧ w ∈ t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ k => ⟨k.1, k.2.2, k.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **What the generator of 057zzap lists**: 22 triples on `n` points, every point in two or four of
them, `q` points in four, no two of these in a common triple, and no two different points with two
common neighbours in `frameGraph T`. -/
structure HighFamily (n q : ℕ) (T : Finset (Finset V)) : Prop where
  three : ∀ t ∈ T, t.card = 3
  card : T.card = 22
  points : (used T).card = n
  mult : ∀ v ∈ used T, mult T v = 2 ∨ mult T v = 4
  four : numFour T = q
  apart : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ¬(EvenBases.mult T v = 4 ∧ EvenBases.mult T w = 4)
  square : ∀ a b c d, a ≠ b → c ≠ d →
    ¬((frameGraph T).Adj a c ∧ (frameGraph T).Adj b c ∧ (frameGraph T).Adj a d ∧ (frameGraph T).Adj b d)

/-- One of the listed graphs (graph6 strings with `n` vertices and `m` further characters, given by
their digits) is found in `G`: different points, and every edge of the list is an edge of `G`. -/
def Found (n m : ℕ) (L : List (List ℕ)) (G : SimpleGraph V) : Prop :=
  ∃ l ∈ L, ∃ b ∈ l, ∃ f : Fin n → V, Function.Injective f ∧
    ∀ i j, (digitGraph n (6 * m) b).Adj i j → G.Adj (f i) (f j)

/-- **The hypothesis that is left**: the list is complete.  A statement about finite sets only. -/
def Complete (n q m : ℕ) (L : List (List ℕ)) : Prop :=
  ∀ (V : Type) [DecidableEq V] (T : Finset (Finset V)), HighFamily n q T → Found n m L (frameGraph T)

/-- None of the strings has an embedding; the tables prove this. -/
def AllRefuted (n m : ℕ) (L : List (List ℕ)) : Prop := ∀ l ∈ L, ∀ b ∈ l, ThreeSquares.NotEmbeddable (g6Of n m b)

end ListedSigns
