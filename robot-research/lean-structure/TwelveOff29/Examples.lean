import TwelveOff29.Forms
import TwelveOff29.Path

/-!
# Controls

* `path4_middle`: on a path of four both inner vertices are `Middle`: the choice of the frame in 087e is not narrower than in the text;
* `triangles`: the condition on rings of three or four is used: the counts alone also allow a ring of three with paths 5,1,1,1,1 (arithmetic only);
* `patterns_length`, `patterns_sum`: the list `patterns`: seventeen different ones, orders with sum twelve, five paths in each;  `line_codes`: **they are the patterns of the lines with the numbers in `Searches`**, and 45.
-/

open Classical

namespace TwelveOff29

/-! ### 1. The middle of a path of four -/

def path4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a.1 + 1 = b.1

theorem path4_adj (i j : Fin 4) : path4.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  unfold path4; rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨fun k => ?_, h⟩⟩
  subst k; omega

theorem path4_forward : Longest path4 4 id := ⟨⟨fun _ _ h => h, path4_adj, fun _ b _ => ⟨b, rfl⟩⟩, fun C => by
  unfold size; exact (Finset.card_le_univ _).trans (by simp)⟩

theorem path4_backward : Longest path4 4 Fin.rev := ⟨⟨Fin.rev_injective, fun i j => by rw [path4_adj, Fin.val_rev, Fin.val_rev]; omega, fun _ b _ => ⟨b.rev, Fin.rev_rev b⟩⟩, fun C => by
  unfold size; exact (Finset.card_le_univ _).trans (by simp)⟩

theorem path4_middle : Middle path4 2 ∧ Middle path4 1 := ⟨⟨4, _, by norm_num, path4_forward, rfl⟩, ⟨4, _, by norm_num, path4_backward, rfl⟩⟩

/-! ### 2. The list of patterns -/

theorem patterns_length : patterns.length = 17 := rfl
theorem patterns_nodup : patterns.Nodup := by decide +kernel
theorem patterns_sum : ∀ q ∈ patterns, q.1.sum + q.2.sum = 12 ∧ Multiset.card q.2 = 5 := by decide +kernel

/-- Without the condition on short rings the arithmetic leaves more: a ring of three and the paths 5,1,1,1,1. -/
theorem triangles : (({3} : Multiset ℕ), ({5, 1, 1, 1, 1} : Multiset ℕ)) ∉ patterns ∧ ({3} : Multiset ℕ).sum + ({5, 1, 1, 1, 1} : Multiset ℕ).sum = 12 ∧ Multiset.card ({5, 1, 1, 1, 1} : Multiset ℕ) = 5 := by decide +kernel

/-! ### 3. The numbers of the lines: the components of the twelve triples of a line, computed -/

/-- Do two triples share a number? -/
def meet (s t : Fin 29 × Fin 29 × Fin 29) : Bool := has t.1 s || has t.2.1 s || has t.2.2 s

/-- One component: the triples reached from `done`, in at most `n` steps, and the rest. -/
def grow : ℕ → List (Fin 29 × Fin 29 × Fin 29) → List (Fin 29 × Fin 29 × Fin 29) → List (Fin 29 × Fin 29 × Fin 29) × List (Fin 29 × Fin 29 × Fin 29)
  | 0, c, r => (c, r)
  | n + 1, c, r => let p := r.partition fun t => c.any fun s => meet s t
    grow n (p.1 ++ c) p.2

/-- Are all triples of the component joined to two others? -/
def ringB (c : List (Fin 29 × Fin 29 × Fin 29)) : Bool := c.all fun s => (c.filter fun t => meet s t).length == 3

/-- The orders of the rings and of the paths. -/
def orders : ℕ → List (Fin 29 × Fin 29 × Fin 29) → List ℕ × List ℕ
  | 0, _ => ([], [])
  | _, [] => ([], [])
  | n + 1, t :: r => let p := grow 12 [t] r
    let q := orders n p.2
    if ringB p.1 then (p.1.length :: q.1, q.2) else (q.1, p.1.length :: q.2)

/-- The numbers of the lines, in the order of `patterns`. -/
def lineNumbers : List ℕ := [5, 6, 8, 17, 24, 25, 26, 32, 30, 31, 33, 40, 41, 44, 45, 49, 53]

/-- **The names of the searches are right**: the lines with these numbers have the seventeen patterns, in this order. -/
theorem line_codes : (lineNumbers.map fun i => (((orders 12 (triples i)).1 : Multiset ℕ), ((orders 12 (triples i)).2 : Multiset ℕ))) = patterns := by decide +kernel

end TwelveOff29
