import LooseFull.Main

/-!
# Controls for the choice of the root (graphs on thirteen vertices, no geometry)
-/

open Finset
namespace LooseFull

/-- The greatest profile alone does not see every joined pair of full vertices (the remark in 094b §1):
011 is greater than 002, and 111 greater than 012, though only 002 and 012 contain a 2. -/
theorem maximum_is_not_enough : rank [0,0,2] < rank [0,1,1] ∧ rank [0,1,2] < rank [1,1,1] := by decide

/-- Two five-cycles and three isolated vertices. -/
def twoFives : SimpleGraph (Fin 13) where
  Adj a b := a.val < 10 ∧ b.val < 10 ∧ a.val / 5 = b.val / 5 ∧
    ((a.val + 1) % 5 = b.val % 5 ∨ (b.val + 1) % 5 = a.val % 5)
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨fun a h => by have := h.2.2.2; omega⟩

instance : DecidableRel twoFives.Adj := fun a b => by unfold twoFives; infer_instance

/-- A path on eleven vertices and two isolated vertices. -/
def longPath : SimpleGraph (Fin 13) where
  Adj a b := a.val < 11 ∧ b.val < 11 ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun a h => by have := h.2.2; omega⟩

instance : DecidableRel longPath.Adj := fun a b => by unfold longPath; infer_instance

theorem degree_any {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (i : Fintype (G.neighborSet v)) : @SimpleGraph.degree _ G v i = (univ.filter fun w => G.Adj v w).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp

/-- The second case of `three_loose` occurs: ten edges, three loose vertices, no full vertex. -/
theorem cycles_occur : (∑ v, twoFives.degree v = 20) ∧ numLoose twoFives = 3 ∧
    ∀ v, twoFives.degree v = 0 ∨ twoFives.degree v = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [degree_any]; decide
  · have : numLoose twoFives = (univ.filter fun v : Fin 13 => (univ.filter fun w => twoFives.Adj v w).card = 0).card := by
      unfold numLoose; congr 1; ext v; simp only [mem_filter, degree_any]
    rw [this]; decide
  · simp only [degree_any]; decide

/-- With two loose vertices `three_loose` is false: a path has neither a full vertex nor only degrees
0 and 2. -/
theorem three_needed : (∑ v, longPath.degree v = 20) ∧ numLoose longPath = 2 ∧
    (∀ v, longPath.degree v ≠ 3) ∧ longPath.degree 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [degree_any]; decide
  · have : numLoose longPath = (univ.filter fun v : Fin 13 => (univ.filter fun w => longPath.Adj v w).card = 0).card := by
      unfold numLoose; congr 1; ext v; simp only [mem_filter, degree_any]
    rw [this]; decide
  · simp only [degree_any]; decide
  · simp only [degree_any]; decide

end LooseFull
