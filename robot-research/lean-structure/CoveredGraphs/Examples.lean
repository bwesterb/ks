import CoveredGraphs.Order11
import CoveredGraphs.Order12
import CoveredGraphs.Order13
import CoveredGraphs.Main

/-! # Controls: the check fails for a list with a gap; the lists contain only square-free covered graphs -/

namespace CoveredGraphs.Examples

/-- The number of entries. -/
def size : Tree → ℕ
  | .leaf => 0
  | .node l _ _ r => size l + 1 + size r

/-- The sizes of the lists for 1, …, 13 vertices. -/
theorem sizes : [size Order1.B, size Order2.B, size Order3.B, size Order4.B, size Order5.B, size Order6.B, size Order7.B, size Order8.B, size Order9.B, size Order10.B, size Order11.B, size Order12.B,
    size Order13.B] = [0, 0, 1, 0, 1, 2, 2, 4, 11, 26, 69, 263, 1279] := by decide +kernel

/-- `B` for six vertices without its second graph. -/
def gap : Tree → Tree
  | .node (.node _ c P _) _ _ _ => .node .leaf c P .leaf
  | t => t

/-- **Control**: with one of the two graphs on six vertices left out, the check fails. -/
theorem gap_fails : (gap Order6.B).all (okB 6 (gap Order6.B)) = false := by decide +kernel
theorem whole_passes : Order6.B.all (okB 6 Order6.B) = true := by decide +kernel
/-- **Control**: with an empty list `B` the check of `A` fails. -/
theorem empty_fails : Order6.A.all (okA 6 Order6.A .leaf) = false := by decide +kernel

/-- Square-free, as a computation on the code: two rows share at most one neighbour (`x &&& (x - 1) = 0`). -/
def squareFree (n c _P : ℕ) : Bool := (pairs n).all fun p => Nat.beq (Nat.land (Nat.land (row n c p.1) (row n c p.2)) (Nat.sub (Nat.land (row n c p.1) (row n c p.2)) 1)) 0
/-- Covered, as a computation on the code: every vertex has a neighbour with which it shares one. -/
def covered (n c _P : ℕ) : Bool := (List.range n).all fun v => (List.range n).any fun a => bit n c v a && Nat.blt 0 (Nat.land (row n c v) (row n c a))

/-! Every entry is itself square-free and covered (checked as a computation, through twelve vertices). -/
theorem squareFree_3 : Order3.B.all (squareFree 3) = true := by decide +kernel
theorem covered_3 : Order3.B.all (covered 3) = true := by decide +kernel
theorem squareFree_5 : Order5.B.all (squareFree 5) = true := by decide +kernel
theorem covered_5 : Order5.B.all (covered 5) = true := by decide +kernel
theorem squareFree_6 : Order6.B.all (squareFree 6) = true := by decide +kernel
theorem covered_6 : Order6.B.all (covered 6) = true := by decide +kernel
theorem squareFree_7 : Order7.B.all (squareFree 7) = true := by decide +kernel
theorem covered_7 : Order7.B.all (covered 7) = true := by decide +kernel
theorem squareFree_8 : Order8.B.all (squareFree 8) = true := by decide +kernel
theorem covered_8 : Order8.B.all (covered 8) = true := by decide +kernel
theorem squareFree_9 : Order9.B.all (squareFree 9) = true := by decide +kernel
theorem covered_9 : Order9.B.all (covered 9) = true := by decide +kernel
theorem squareFree_10 : Order10.B.all (squareFree 10) = true := by decide +kernel
theorem covered_10 : Order10.B.all (covered 10) = true := by decide +kernel
theorem squareFree_11 : Order11.B.all (squareFree 11) = true := by decide +kernel
theorem covered_11 : Order11.B.all (covered 11) = true := by decide +kernel
theorem squareFree_12 : Order12.B.all (squareFree 12) = true := by decide +kernel
theorem covered_12 : Order12.B.all (covered 12) = true := by decide +kernel

/-- No covered square-free graph has four vertices. -/
theorem none_four (V : Type) [Fintype V] (G : SimpleGraph V) (h : Fintype.card V = 4) (sq : SevenAndThree.NoSquare G) : ¬SphericalMixtures.Covered G := fun cov => by
  obtain ⟨c, P, hc, -⟩ := Order4.complete V G h sq cov
  have e : Order4.B.all (fun _ _ => false) = true := by decide +kernel
  exact Bool.false_ne_true ((Tree.all_sound e).has hc)

end CoveredGraphs.Examples
