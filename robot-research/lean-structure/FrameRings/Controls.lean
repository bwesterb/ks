import FrameRings.GraphLemma
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! # Controls for the graph lemma: two small graphs

* `four_slots`: with four slots "every simple cycle fixes a slot" is not enough.
* `cut_point`: with a cut point the lemma is false for three slots. -/

open SimpleGraph

namespace FrameRings.Examples

theorem cycle_length {n : ℕ} {H : SimpleGraph (Fin n)} {a : Fin n} {c : H.Walk a a} (hc : c.IsCycle) : c.length ≤ n := by
  have := hc.support_nodup.length_le_card
  simpa using this

/-- A property of all closed walks without a repeated point (the start aside) that holds for the finitely many of length at most `n` holds for all simple cycles. -/
theorem all_cycles {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (Q : ∀ a : Fin n, H.Walk a a → Prop)
    (h : ∀ k : Fin (n + 1), ∀ a, ∀ c ∈ H.finsetWalkLength k a a, c.support.tail.Nodup → Q a c) (a : Fin n) (c : H.Walk a a)
    (hc : c.IsCycle) : Q a c :=
  h ⟨c.length, by have := cycle_length hc; omega⟩ a c ((mem_finsetWalkLength_iff).2 rfl) hc.support_nodup

/-- The graph with points 0, 1 and three connections between them: the link 0-1, and the paths over 2 and over 3. -/
def theta : SimpleGraph (Fin 4) where
  Adj a b := (a, b) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 0), (0, 2), (2, 0), (2, 1), (1, 2), (0, 3), (3, 0), (3, 1), (1, 3)]
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel theta.Adj := fun a b => by unfold theta; infer_instance

/-- The three-cycles (0 1 2) and (0 1 3) of four slots, on the links 2-1 and 3-1. -/
def q : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
def r : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3

def σ4 : Links theta (Fin 4) where
  map a b := if (a, b) = (2, 1) then q else if (a, b) = (1, 2) then q⁻¹ else if (a, b) = (3, 1) then r
    else if (a, b) = (1, 3) then r⁻¹ else 1
  inv := by decide +kernel

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (MovesAll π) := by unfold MovesAll; infer_instance

theorem theta_connected : theta.Preconnected := by decide +kernel

theorem theta_noCut : NoCut theta := by unfold NoCut; decide +kernel

/-- **Four slots: the lemma is false.**  A connected graph without a cut point, every simple cycle fixes a slot, and no
choice is consistent. -/
theorem four_slots : theta.Preconnected ∧ NoCut theta ∧ (∀ a (c : theta.Walk a a), c.IsCycle → ¬MovesAll (σ4.along c)) ∧
    ¬∃ s, Consistent σ4 s := by
  refine ⟨theta_connected, theta_noCut, all_cycles _ (by decide +kernel), ?_⟩
  rintro ⟨s, hs⟩
  have h1 := hs 0 1 (by decide)
  have h2 := hs 0 2 (by decide)
  have h3 := hs 2 1 (by decide)
  have h4 := hs 0 3 (by decide)
  have h5 := hs 3 1 (by decide)
  rw [show σ4.map 0 1 = 1 by decide +kernel] at h1
  rw [show σ4.map 0 2 = 1 by decide +kernel] at h2
  rw [show σ4.map 2 1 = q by decide +kernel] at h3
  rw [show σ4.map 0 3 = 1 by decide +kernel] at h4
  rw [show σ4.map 3 1 = r by decide +kernel] at h5
  simp only [Equiv.Perm.one_apply] at h1 h2 h4
  rw [← h2, ← h1] at h3
  rw [← h4, ← h1] at h5
  have : ∀ i, q i = i → r i = i → False := by decide +kernel
  exact this _ h3 h5

/-- Two triangles with the common point 0. -/
def bow : SimpleGraph (Fin 5) where
  Adj a b := (a, b) ∈ [((0 : Fin 5), (1 : Fin 5)), (1, 0), (0, 2), (2, 0), (2, 1), (1, 2), (0, 3), (3, 0), (4, 0), (0, 4),
    (3, 4), (4, 3)]
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel bow.Adj := fun a b => by unfold bow; infer_instance

/-- One triangle swaps the slots 1, 2, the other the slots 0, 2. -/
def σ5 : Links bow (Fin 3) where
  map a b := if (a, b) = (1, 2) ∨ (a, b) = (2, 1) then Equiv.swap 1 2
    else if (a, b) = (3, 4) ∨ (a, b) = (4, 3) then Equiv.swap 0 2 else 1
  inv := by decide +kernel

/-- **With a cut point the lemma is false**: connected, three slots, no simple cycle moves all three, no consistent
choice. -/
theorem cut_point : bow.Preconnected ∧ ¬NoCut bow ∧ (∀ a (c : bow.Walk a a), c.IsCycle → ¬MovesAll (σ5.along c)) ∧
    ¬∃ s, Consistent σ5 s := by
  have hc : bow.Preconnected := by decide +kernel
  have h3 : ∀ a (c : bow.Walk a a), c.IsCycle → ¬MovesAll (σ5.along c) := all_cycles _ (by decide +kernel)
  have h4 : ¬∃ s, Consistent σ5 s := by
    rintro ⟨s, hs⟩
    have h1 := hs 0 1 (by decide)
    have h2 := hs 1 2 (by decide)
    have h3 := hs 0 2 (by decide)
    have h4 := hs 0 3 (by decide)
    have h5 := hs 3 4 (by decide)
    have h6 := hs 0 4 (by decide)
    rw [show σ5.map 0 1 = 1 by decide +kernel] at h1
    rw [show σ5.map 1 2 = Equiv.swap 1 2 by decide +kernel] at h2
    rw [show σ5.map 0 2 = 1 by decide +kernel] at h3
    rw [show σ5.map 0 3 = 1 by decide +kernel] at h4
    rw [show σ5.map 3 4 = Equiv.swap 0 2 by decide +kernel] at h5
    rw [show σ5.map 0 4 = 1 by decide +kernel] at h6
    simp only [Equiv.Perm.one_apply] at h1 h3 h4 h6
    rw [← h1, ← h3] at h2
    rw [← h4, ← h6] at h5
    have : ∀ i : Fin 3, Equiv.swap 1 2 i = i → Equiv.swap 0 2 i = i → False := by decide +kernel
    exact this _ h2 h5
  exact ⟨hc, fun h => h4 (exists_consistent hc h h3), h3, h4⟩

end FrameRings.Examples
