import LooseFull.Examples
import PathsAndCycle.Main

/-!
# Controls (graphs on thirteen vertices, no geometry)
-/

open Finset
namespace PathsAndCycle
open LooseFull

/-- A nine-cycle, one edge and two isolated vertices. -/
def nine : SimpleGraph (Fin 13) where
  Adj a b := (a.val < 9 ∧ b.val < 9 ∧ ((a.val + 1) % 9 = b.val ∨ (b.val + 1) % 9 = a.val)) ∨
    a.val = 9 ∧ b.val = 10 ∨ a.val = 10 ∧ b.val = 9
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun a h => by omega⟩

instance : DecidableRel nine.Adj := fun a b => by unfold nine; infer_instance

theorem loose_count (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj] :
    numLoose G = (univ.filter fun v : Fin 13 => (univ.filter fun w => G.Adj v w).card = 0).card := by
  unfold numLoose; congr 1; ext v; simp only [mem_filter, degree_any]

set_option maxRecDepth 20000 in
/-- The hypotheses of `shape` can hold, and length nine occurs (as a graph). -/
theorem nine_shape : Shape nine id := by
  have h3 : ∀ v (i : Fintype (nine.neighborSet v)), @SimpleGraph.degree _ nine v i ≠ 3 := by
    intro v i; rw [degree_any]; clear i; revert v; decide
  refine shape (by simp only [degree_any]; decide) (by simp) (by simp only [degree_any]; decide) ?_ ?_
    (by rw [loose_count]; decide) (fun v _ h => absurd h (h3 v _)) fun v h => absurd h (h3 v _)
  · decide +kernel
  · decide +kernel

/-- **"At most two isolated" is needed**: two five-cycles and three isolated vertices have thirteen
vertices, ten edges, no vertex of degree three, and no shape: that would have only one cycle. -/
theorem two_cycles : ¬Shape twoFives id := by
  intro h
  have hs := h.singles
  have iso : ∀ (v : Fin 13) (i : Fintype (twoFives.neighborSet v)), @SimpleGraph.degree _ twoFives v i ≠ 3 := by
    intro v i; rw [degree_any]; clear i; revert v; decide
  have mem : ∀ v, v ∈ Rest twoFives id := fun v ⟨u, hu, _⟩ => iso u _ hu
  let c : Fin 3 → (rest twoFives id).ConnectedComponent := fun i =>
    (rest twoFives id).connectedComponentMk ⟨⟨10 + i.1, by omega⟩, mem _⟩
  have alone : ∀ (i : Fin 3) (w : Fin 13), ¬twoFives.Adj ⟨10 + i.1, by omega⟩ w := by decide
  have sup : ∀ i, ∀ w ∈ (c i).supp, w = ⟨⟨10 + i.1, by omega⟩, mem _⟩ := by
    intro i w hw
    obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.exact hw).symm
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h (alone i _)
  have one : ∀ i, Nat.card (c i).supp = 1 := fun i => by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((sup i _ a.2).trans (sup i _ b.2).symm)⟩,
      ⟨⟨_, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩⟩⟩
  have inj : Function.Injective fun i : Fin 3 =>
      (⟨c i, one i⟩ : {c : (rest twoFives id).ConnectedComponent // Nat.card c.supp = 1}) := by
    intro i j e
    have e1 : c i = c j := congrArg Subtype.val e
    have m : (⟨⟨10 + i.1, by omega⟩, mem _⟩ : Rest twoFives id) ∈ (c i).supp :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    rw [e1] at m
    have e2 := sup j _ m
    have := congrArg (fun z => z.1.1) e2
    exact Fin.ext (by simpa using this)
  classical
  have := Nat.card_le_card_of_injective _ inj
  simp at this hs; omega

end PathsAndCycle
