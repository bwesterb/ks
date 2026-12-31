import SphericalMixtures.Statement

/-!
# All square-free graphs covered by triangles: definitions and the checker

`NoSquare G`: no four-cycle (also none with a chord); `Covered G`: every vertex is in a triangle (both from SevenAndThree, SphericalMixtures).  A graph on `0, …, n - 1` is coded by one number: bit
`n i + j` says that `i` and `j` are joined.  Up to 16 vertices.

Two lists are checked: `A`, all graphs whose edges all lie in triangles (vertices without edges allowed), and `B`, the covered graphs.  Adding a triangle to a graph of `A`, or an edge outside
triangles to a graph of `B`, in all ways without a square, must give a graph of the same list, and each time a relabelling is supplied. -/

open SevenAndThree (NoSquare)
open SphericalMixtures (Covered)

namespace CoveredGraphs

/-- Bit `n i + j` of the code. -/
def bit (n c i j : ℕ) : Bool := c.testBit (n * i + j)

/-- The graph with the code `c`. -/
def ofCode (n c : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (bit n c i j = true ∨ bit n c j i = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A search tree of codes, each with its relabellings packed into one number. -/
inductive Tree
  | leaf
  | node (l : Tree) (c P : ℕ) (r : Tree)

namespace Tree
/-- The code `c` with the relabellings `P` occurs in the tree. -/
def Has : Tree → ℕ → ℕ → Prop
  | leaf, _, _ => False
  | node l c P r, x, Q => l.Has x Q ∨ (x = c ∧ Q = P) ∨ r.Has x Q
/-- All entries satisfy `p`. -/
def All (p : ℕ → ℕ → Bool) : Tree → Prop
  | leaf => True
  | node l c P r => l.All p ∧ p c P = true ∧ r.All p
def all (p : ℕ → ℕ → Bool) : Tree → Bool
  | leaf => true
  | node l c P r => l.all p && (p c P && r.all p)
/-- Search. -/
def mem (x : ℕ) : Tree → Bool
  | leaf => false
  | node l c _ r => bif x == c then true else bif Nat.blt x c then l.mem x else r.mem x
end Tree

/-! ### The checker -/

def pairs (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun i => ((List.range n).filter fun j => Nat.blt i j).map fun j => (i, j)
def triples (n : ℕ) : List (ℕ × ℕ × ℕ) := (pairs n).flatMap fun p => ((List.range n).filter fun k => Nat.blt p.2 k).map fun k => (p.1, p.2, k)

def row (n c i : ℕ) : ℕ := (c >>> (n * i)) % 2 ^ n
/-- The neighbours of a set. -/
def step (n c S : ℕ) : ℕ := (List.range n).foldr (fun i acc => bif S.testBit i then acc ||| row n c i else acc) 0
/-- Reached by paths of length 1, 2 or 3. -/
def ball (n c i : ℕ) : ℕ := row n c i ||| (step n c (row n c i) ||| step n c (step n c (row n c i)))
/-- All balls in one number. -/
def near (n c : ℕ) : ℕ := (List.range n).foldr (fun i acc => acc ||| ball n c i <<< (n * i)) 0

def edges (n c : ℕ) : List (ℕ × ℕ) := (pairs n).filter fun p => bit n c p.1 p.2 || bit n c p.2 p.1

/-- The image of `a` under the relabelling `P`: four binary digits for each vertex. -/
def dig (P a : ℕ) : ℕ := (P >>> (4 * a)) % 16
def isPerm (n P : ℕ) : Bool := (List.range n).foldr (fun a acc => acc ||| 2 ^ dig P a) 0 == 2 ^ n - 1
/-- The code of the relabelled graph with the edges `E`. -/
def image (n P : ℕ) (E : List (ℕ × ℕ)) : ℕ := E.foldr (fun e acc => acc ||| (2 ^ (n * dig P e.1 + dig P e.2) ||| 2 ^ (n * dig P e.2 + dig P e.1))) 0

/-- The graph with the edges `E`, relabelled by the first relabelling in `P`, is in the tree. -/
def lands (n : ℕ) (T : Tree) (P : ℕ) (E : List (ℕ × ℕ)) : Bool := isPerm n P && T.mem (image n P E)

def goB (n : ℕ) (T : Tree) (W : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (i, j) :: l, P => bif W.testBit (n * i + j) then goB n T W E l P else lands n T P ((i, j) :: E) && goB n T W E l (P >>> (4 * n))

def goA (n : ℕ) (T : Tree) (W : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (i, j, k) :: l, P => bif W.testBit (n * i + j) || (W.testBit (n * i + k) || W.testBit (n * j + k)) then goA n T W E l P
      else lands n T P ((i, j) :: (i, k) :: (j, k) :: E) && goA n T W E l (P >>> (4 * n))

def diag (n c : ℕ) : Bool := (List.range n).all fun i => !bit n c i i

/-- The check of one entry of `B`. -/
def okB (n : ℕ) (B : Tree) (c P : ℕ) : Bool := diag n c && goB n B (near n c) (edges n c) (pairs n) P
/-- The check of one entry of `A`: it is in `B` or has a vertex without edges. -/
def okA (n : ℕ) (A B : Tree) (c P : ℕ) : Bool :=
  diag n c && ((B.mem c || (List.range n).any fun i => (List.range n).all fun j => !bit n c i j && !bit n c j i) && goA n A (near n c) (edges n c) (triples n) P)

/-- **Every covered square-free graph on `n` vertices is in the list `B`**, up to isomorphism. -/
def Complete (n : ℕ) (B : Tree) : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n → NoSquare G → Covered G → ∃ c P, B.Has c P ∧ Nonempty (G ≃g ofCode n c)

end CoveredGraphs
