import NineOff.Main

/-! # Forests on fifteen vertices with eight or nine edges and no isolated vertex (math-model 095e, section 1) -/

open scoped Classical
open SimpleGraph Finset

namespace FifteenForests

variable {W : Type} [Fintype W] {G : SimpleGraph W}

/-- The vertices of a component, and those of degree `j`. -/
noncomputable def vertsOf (c : G.ConnectedComponent) : Finset W := {v | G.connectedComponentMk v = c}
noncomputable def num (j : ℕ) (c : G.ConnectedComponent) : ℕ := #{v ∈ vertsOf c | G.degree v = j}

/-- **The form of a component**: how many vertices have degree one, two and three.  For trees with at most five vertices this says which tree it is. -/
noncomputable def form (c : G.ConnectedComponent) : ℕ × ℕ × ℕ := (num 1 c, num 2 c, num 3 c)

/-- The number of components of a given form. -/
noncomputable def count (G : SimpleGraph W) (f : ℕ × ℕ × ℕ) : ℕ := #{c : G.ConnectedComponent | form c = f}

/-- A component of a forest is a tree: its degrees add up to twice the number of its vertices less one. -/
theorem part_sum (ac : G.IsAcyclic) (c : G.ConnectedComponent) : ∑ v ∈ vertsOf c, G.degree v + 2 = 2 * #(vertsOf c) := by
  have tree : (G.induce c.supp).IsTree := ⟨c.connected_toSimpleGraph, ac.induce _⟩
  have e := tree.card_edgeFinset
  have s := (G.induce c.supp).sum_degrees_eq_twice_card_edges
  have m : ∀ v, v ∈ vertsOf c ↔ v ∈ c.supp := fun v => by simp [vertsOf]
  have d : ∑ v : c.supp, (G.induce c.supp).degree v = ∑ v ∈ vertsOf c, G.degree v := by
    rw [Finset.sum_subtype (vertsOf c) m]
    refine sum_congr rfl fun v _ => ?_
    have := degree_induce_of_neighborSet_subset (G := G) (s := c.supp) (v := v) fun w hw => by
      have hw : G.Adj v w := hw
      exact (ConnectedComponent.sound hw.symm.reachable).trans v.2
    convert this
  have k : Fintype.card c.supp = #(vertsOf c) := by rw [Fintype.card_of_subtype (vertsOf c) m]
  rw [d] at s
  omega

/-- **The counting of section 1.**  A forest with fifteen vertices, all of degree one, two or three, has at least eight edges.  With eight its components are six edges and one path with
three vertices.  With nine they are, besides edges: one tree with five vertices and degrees 3, 2, 1, 1, 1; a claw and a path with three vertices; a path with five; paths with three and
four; or three paths with three. -/
theorem forests (ac : G.IsAcyclic) (h15 : Fintype.card W = 15) (d1 : ∀ v, 1 ≤ G.degree v) (d3 : ∀ v, G.degree v ≤ 3) :
    #G.edgeFinset + Fintype.card G.ConnectedComponent = 15 ∧ 8 ≤ #G.edgeFinset ∧
    (#G.edgeFinset = 8 → count G (2, 0, 0) = 6 ∧ count G (2, 1, 0) = 1) ∧
    (#G.edgeFinset = 9 →
      (count G (2, 0, 0) = 5 ∧ count G (3, 1, 1) = 1) ∨
      (count G (2, 0, 0) = 4 ∧ count G (3, 0, 1) = 1 ∧ count G (2, 1, 0) = 1) ∨
      (count G (2, 0, 0) = 5 ∧ count G (2, 3, 0) = 1) ∨
      (count G (2, 0, 0) = 4 ∧ count G (2, 1, 0) = 1 ∧ count G (2, 2, 0) = 1) ∨
      (count G (2, 0, 0) = 3 ∧ count G (2, 1, 0) = 3)) := by
  have sp : ∀ c : G.ConnectedComponent, #(vertsOf c) = num 1 c + num 2 c + num 3 c := fun c => by
    simp only [num, card_filter]
    rw [card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have a := d1 v; have b := d3 v
    generalize G.degree v = r at a b
    interval_cases r <;> rfl
  have ss : ∀ c : G.ConnectedComponent, ∑ v ∈ vertsOf c, G.degree v = num 1 c + 2 * num 2 c + 3 * num 3 c := fun c => by
    simp only [num, card_filter]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have a := d1 v; have b := d3 v
    generalize G.degree v = r at a b
    interval_cases r <;> rfl
  have key : ∀ c : G.ConnectedComponent, num 1 c = num 3 c + 2 := fun c => by
    have := part_sum ac c; have := sp c; have := ss c; omega
  -- the sums over all components
  have fib : ∀ f : W → ℕ, ∑ c : G.ConnectedComponent, ∑ v ∈ vertsOf c, f v = ∑ v, f v := fun f => by
    unfold vertsOf; exact sum_fiberwise _ _ _
  have t1 : ∑ c : G.ConnectedComponent, #(vertsOf c) = 15 := by
    have := fib fun _ => 1
    simpa only [sum_const, smul_eq_mul, mul_one, card_univ, h15] using this
  have t2 : ∑ c : G.ConnectedComponent, ∑ v ∈ vertsOf c, G.degree v = 2 * #G.edgeFinset := by rw [fib, sum_degrees_eq_twice_card_edges]
  have t3 := Finset.sum_congr (rfl : (univ : Finset G.ConnectedComponent) = univ) fun c _ => part_sum ac c
  rw [sum_add_distrib, ← mul_sum, t1, t2, sum_const, card_univ, smul_eq_mul] at t3
  have t4 : ∑ c : G.ConnectedComponent, (2 + (num 2 c + 2 * num 3 c)) = 15 := by
    rw [← t1]; exact sum_congr rfl fun c _ => by rw [sp, key]; omega
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at t4
  have small : ∀ c : G.ConnectedComponent, num 2 c + 2 * num 3 c ≤ ∑ c : G.ConnectedComponent, (num 2 c + 2 * num 3 c) := fun c =>
    single_le_sum (f := fun c => num 2 c + 2 * num 3 c) (fun _ _ => Nat.zero_le _) (mem_univ c)
  refine ⟨by omega, by omega, fun e8 => ?_, fun e9 => ?_⟩
  all_goals
    have cs : ∀ c : G.ConnectedComponent, num 2 c + 2 * num 3 c ≤ 3 := fun c => (small c).trans (by omega)
    have one : ∀ c : G.ConnectedComponent, (if form c = (2, 0, 0) then 1 else 0) + (if form c = (2, 1, 0) then 1 else 0) + (if form c = (2, 2, 0) then 1 else 0) +
        (if form c = (3, 0, 1) then 1 else 0) + (if form c = (2, 3, 0) then 1 else 0) + (if form c = (3, 1, 1) then 1 else 0) = 1 ∧
        (if form c = (2, 1, 0) then 1 else 0) + 2 * (if form c = (2, 2, 0) then 1 else 0) +
        2 * (if form c = (3, 0, 1) then 1 else 0) + 3 * (if form c = (2, 3, 0) then 1 else 0) + 3 * (if form c = (3, 1, 1) then 1 else 0) = num 2 c + 2 * num 3 c := fun c => by
      have k := key c; have s := cs c
      unfold form
      rw [k]
      generalize num 2 c = b at *
      generalize num 3 c = g at *
      have : g ≤ 1 := by omega
      have : b ≤ 3 := by omega
      interval_cases g <;> interval_cases b <;> first | omega | simp
    have u1 := sum_congr (rfl : (univ : Finset G.ConnectedComponent) = univ) fun c _ => (one c).1
    have u2 := sum_congr (rfl : (univ : Finset G.ConnectedComponent) = univ) fun c _ => (one c).2
    simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, card_univ, smul_eq_mul, mul_one] at u1 u2 t4
    unfold count
    omega

end FifteenForests
