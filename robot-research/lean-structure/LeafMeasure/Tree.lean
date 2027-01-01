import LeafMeasure.Steps
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Branches of a tree and sums over them (095, sections 1 and 3: the counting) -/

open SimpleGraph

namespace LeafMeasure

variable {V : Type} {G : SimpleGraph V}

/-- The branch at `x` behind the edge to `y`: what can be reached from `y` without that edge. -/
def branch (G : SimpleGraph V) (x y : V) : Set V := {z | (G.deleteEdges {s(x, y)}).Reachable y z}

theorem self_mem (x y : V) : y ∈ branch G x y := Reachable.refl _

theorem not_mem (T : G.IsAcyclic) {x y : V} (h : G.Adj x y) : x ∉ branch G x y := fun r =>
  (isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 T h)) (Reachable.symm r)

/-- Going along an edge other than the cut. -/
theorem step_mem {x y z w : V} (hz : z ∈ branch G x y) (a : G.Adj z w) (ne : s(z, w) ≠ s(x, y)) : w ∈ branch G x y :=
  Reachable.trans hz (Adj.reachable (deleteEdges_adj.2 ⟨a, ne⟩))

/-- **The two branches of an edge** make up the tree, without overlap. -/
theorem compl (T : G.IsTree) {x y : V} (h : G.Adj x y) (z : V) : z ∈ branch G x y ↔ z ∉ branch G y x := by
  constructor
  · intro h1 h2
    have h2 : (G.deleteEdges {s(x, y)}).Reachable x z := by have := h2; unfold branch at this; rw [Sym2.eq_swap] at this; exact this
    exact not_mem T.IsAcyclic h (Reachable.trans h1 h2.symm)
  · have all : ∀ z, G.Reachable x z → z ∈ branch G x y ∨ z ∈ branch G y x := by
      intro z r
      obtain ⟨p⟩ := r.symm
      induction p with
      | nil => exact Or.inr (self_mem _ _)
      | @cons u v w a p ih =>
        by_cases e : s(u, v) = s(w, y)
        · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (self_mem _ _)
          · exact Or.inl (self_mem _ _)
        · rcases ih h (Reachable.symm ⟨p⟩) with i | i
          · exact Or.inl (step_mem i a.symm (by rw [Sym2.eq_swap]; exact e))
          · exact Or.inr (step_mem i a.symm (by rw [Sym2.eq_swap, Sym2.eq_swap (a := y)]; exact e))
    intro h2
    exact (all z (T.isConnected.preconnected x z)).resolve_right h2

/-- Branches at one vertex behind different edges do not overlap. -/
theorem disjoint_branches (T : G.IsTree) {z y y' w : V} (h : G.Adj z y) (h' : G.Adj z y') (ne : y ≠ y') (hw : w ∈ branch G z y) : w ∉ branch G z y' := by
  intro hw'
  refine (compl T h w).1 hw ?_
  -- from `z` to `y'` and on to `w` without the edge `z y`
  have key : ∀ {a b : V}, (G.deleteEdges {s(z, y')}).Walk a b → a ∈ branch G z y' → a ∈ branch G y z → b ∈ branch G y z := by
    intro a b p
    induction p with
    | nil => exact fun _ h => h
    | @cons u v w' e p ih =>
      intro hu hu'
      obtain ⟨a1, a2⟩ := deleteEdges_adj.1 e
      have hv := step_mem hu a1 a2
      refine ih hv (step_mem hu' a1 fun e' => ?_)
      have nz := not_mem T.IsAcyclic h'
      rcases Sym2.eq_iff.1 e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact nz hv
      · exact nz hu
  obtain ⟨p⟩ := hw'
  exact key p (self_mem _ _) (step_mem (self_mem _ _) h' fun e => by
    rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨-, e⟩
    · exact h.ne rfl
    · exact ne e.symm)

/-- Every other vertex is in a branch. -/
theorem exists_branch (T : G.IsTree) {z w : V} (ne : w ≠ z) : ∃ y, G.Adj z y ∧ w ∈ branch G z y := by
  have key : ∀ {a b : V}, G.Walk a b → b = z → a ≠ z → ∃ y, G.Adj z y ∧ a ∈ branch G z y := by
    intro a b p
    induction p with
    | nil => exact fun h h' => absurd h h'
    | @cons u v w' e p ih =>
      intro hb hu
      by_cases c : v = z
      · subst c; exact ⟨u, e.symm, self_mem _ _⟩
      · obtain ⟨y, hy, hv⟩ := ih hb c
        refine ⟨y, hy, step_mem hv e.symm fun e' => ?_⟩
        rcases Sym2.eq_iff.1 e' with ⟨h, -⟩ | ⟨-, h⟩
        · exact c h
        · exact hu h
  obtain ⟨p⟩ := T.isConnected.preconnected w z
  exact key p rfl ne

variable [Fintype V]

open Classical in
/-- **Sums over a tree**: numbers on the directed edges, adding up to one on the two directions of each edge, have the sum `m - 1`. -/
theorem tree_sum {W : Type} [Fintype W] {H : SimpleGraph W} (T : H.IsTree) {q : W → W → ℝ} (hq : ∀ a b, H.Adj a b → q a b + q b a = 1) :
    ∑ a, ∑ b, (if H.Adj a b then q a b else 0) = Fintype.card W - 1 := by
  have h1 : ∑ a, ∑ b, (if H.Adj a b then q a b else 0) = ∑ a, ∑ b, (if H.Adj a b then q b a else 0) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp only [H.adj_comm]
  have h2 : ∑ a, ∑ b, (if H.Adj a b then q a b else 0) + ∑ a, ∑ b, (if H.Adj a b then q b a else 0) = ∑ a, (H.degree a : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · exact hq a b h
    · ring
  have h3 := H.sum_degrees_eq_twice_card_edges
  have h4 := T.card_edgeFinset
  have h3 : ∑ a, (H.degree a : ℝ) = 2 * H.edgeFinset.card := by exact_mod_cast h3
  have h4 : (H.edgeFinset.card : ℝ) + 1 = Fintype.card W := by exact_mod_cast h4
  linarith

open Classical in
/-- **Sums over a branch**: the directed edges that start in the branch behind `x y` give the number of its vertices, less one, plus the number on the edge from `y` back to `x`. -/
theorem branch_sum (T : G.IsTree) {x y : V} (h : G.Adj x y) {q : V → V → ℝ} (hq : ∀ a b, G.Adj a b → q a b + q b a = 1) :
    ∑ a ∈ Finset.univ.filter (· ∈ branch G x y), ∑ b, (if G.Adj a b then q a b else 0) = (Finset.univ.filter (· ∈ branch G x y)).card - 1 + q y x := by
  let H := G.deleteEdges {s(x, y)}
  let C := H.connectedComponentMk y
  have mem : ∀ z, z ∈ C.supp ↔ z ∈ branch G x y := fun z => by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact ⟨Reachable.symm, Reachable.symm⟩
  have TC : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, (T.IsAcyclic.anti (deleteEdges_le _)).induce _⟩
  have S := tree_sum TC (q := fun a b => q a b) fun a b e => hq a b (deleteEdges_adj.1 (show H.Adj a b from e)).1
  have nx : x ∉ branch G x y := not_mem T.IsAcyclic h
  -- edges from a vertex of the branch
  have inner : ∀ a ∈ Finset.univ.filter (· ∈ branch G x y), ∑ b, (if G.Adj a b then q a b else 0) =
      ∑ b ∈ Finset.univ.filter (· ∈ branch G x y), (if H.Adj a b then q a b else 0) + if a = y then q y x else 0 := by
    intro a ha
    have ha := (Finset.mem_filter.1 ha).2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ branch G x y)]
    congr 1
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb := (Finset.mem_filter.1 hb).2
      have : G.Adj a b ↔ H.Adj a b := by
        refine ⟨fun e => deleteEdges_adj.2 ⟨e, fun e' => ?_⟩, fun e => (deleteEdges_adj.1 e).1⟩
        rcases Sym2.eq_iff.1 e' with ⟨rfl, -⟩ | ⟨-, rfl⟩
        exacts [nx ha, nx hb]
      simp only [this]
    · by_cases e : a = y
      · subst e
        rw [if_pos rfl, Finset.sum_eq_single x]
        · rw [if_pos h.symm]
        · intro b hb bx
          have hb := (Finset.mem_filter.1 hb).2
          refine if_neg fun e => hb (step_mem ha e fun e' => ?_)
          rcases Sym2.eq_iff.1 e' with ⟨r, -⟩ | ⟨-, r⟩
          exacts [h.ne r.symm, bx r]
        · intro hx; exact (hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, nx⟩)).elim
      · rw [if_neg e]
        refine Finset.sum_eq_zero fun b hb => if_neg fun e1 => (Finset.mem_filter.1 hb).2 (step_mem ha e1 fun e' => ?_)
        rcases Sym2.eq_iff.1 e' with ⟨r, -⟩ | ⟨r, -⟩
        · rw [r] at ha; exact nx ha
        · exact e r
  rw [Finset.sum_congr rfl inner, Finset.sum_add_distrib, Finset.sum_ite_eq' _ y, if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, self_mem _ _⟩)]
  congr 1
  have conv : ∀ f : V → ℝ, ∑ a ∈ Finset.univ.filter (· ∈ branch G x y), f a = ∑ a : C, f a := fun f =>
    Finset.sum_subtype _ (fun z => by rw [Finset.mem_filter, ← mem]; simp only [Finset.mem_univ, true_and]; exact Iff.rfl) f
  have card : ((Finset.univ.filter (· ∈ branch G x y)).card : ℝ) = Fintype.card C := by
    have := conv fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this; exact this
  rw [card, ← S, conv]
  exact Finset.sum_congr rfl fun a _ => (conv fun b => if H.Adj a b then q a b else 0).trans (Finset.sum_congr rfl fun b _ => if_congr Iff.rfl rfl rfl)

end LeafMeasure
