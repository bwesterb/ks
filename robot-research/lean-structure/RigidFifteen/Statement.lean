import SevenAndThree.Statement
import ThreeSquares.Statement

/-!
# The rigid fifteen rays over `t³ = t + 1` (math-model 049zzd): definitions and the one hypothesis

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (ALL right angles between the rays `x v`);
`RealRays x`: nonzero vectors on different lines; `NoSquare G`: two different vertices have at most one common neighbour; `cosSq u v`: the squared cosine.
A base is a triangle of `orthGraph x`; a proper three-colouring is `(orthGraph x).Colorable 3`.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

/-! ### Failures of proper three-colouring -/

/-- **An inclusion-minimal failure**: no proper three-colouring, and one after leaving out any vertex. -/
def Critical {V : Type} (G : SimpleGraph V) : Prop := ¬G.Colorable 3 ∧ ∀ v, (G.induce {w | w ≠ v}).Colorable 3

/-- **A KS colouring**: `c` is the set of ones; no two are joined, and every triangle has one. -/
structure IsColouring {V : Type} (G : SimpleGraph V) (c : Finset V) : Prop where
  apart : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w
  meets : ∀ t, G.IsNClique 3 t → ∃ v ∈ t, v ∈ c

/-- `v` lies in a base. -/
def InBase {V : Type} (G : SimpleGraph V) (v : V) : Prop := ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

/-- `x` is the family `y` up to the names of the rays (`e`), an isometry `U` and the lengths. -/
def IsCopy {V W : Type} (x : V → E) (y : W → E) : Prop := ∃ (e : W ≃ V) (U : E ≃ₗᵢ[ℝ] E), ∀ i, ∃ r : ℝ, x (e i) = r • U (y i)

/-- The part of a family in `S`. -/
def part {V : Type} (x : V → E) (S : Finset V) : S → E := fun v => x v

/-- The graph on `0, …, n-1` with the listed edges. -/
def listGraph (n : ℕ) (L : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val, j.val) ∈ L ∨ (j.val, i.val) ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (L : List (ℕ × ℕ)) : DecidableRel (listGraph n L).Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ _))

/-! ### The fifteen rays -/

/-- `t` is the real number with `t³ = t + 1` (there is only one, `tau_unique`; about 1.3247). -/
def IsRoot (t : ℝ) : Prop := 0 < t ∧ t ^ 3 = t + 1

/-- An element `a + b t + c t²` of `ℤ[t]`. -/
abbrev Z3 := ℤ × ℤ × ℤ

/-- Its real value. -/
def ev (t : ℝ) (p : Z3) : ℝ := p.1 + p.2.1 * t + p.2.2 * t ^ 2

/-- The ray with coordinates `p` in the axes `e₁, √t e₂, e₃` (so the metric is `diag(1, t, 1)`). -/
noncomputable def vec (t : ℝ) (p : Fin 3 → Z3) : E := !₂[ev t (p 0), √t * ev t (p 1), ev t (p 2)]

/-- **The fifteen rays**, labels 0 to 14 as in the text, in `ℤ[t]`; `(0,1,0)` is `t`, `(0,0,1)` is `t²`.  Each is a multiple of the representative in the text. -/
def table : Fin 15 → Fin 3 → Z3 :=
  ![![(0,1,0), (-1,0,0), (0,0,0)],     -- 0   t, -1, 0
    ![(1,0,0), (0,0,0), (0,0,0)],      -- 1   1, 0, 0
    ![(0,0,1), (1,0,0), (-1,0,0)],     -- 2   t², 1, -1
    ![(1,0,0), (0,0,0), (1,0,0)],      -- 3   1, 0, 1
    ![(1,0,0), (0,0,0), (0,-1,0)],     -- 4   1, 0, -t
    ![(1,0,0), (1,0,0), (0,0,0)],      -- 5   1, 1, 0
    ![(0,0,0), (-1,0,0), (1,0,0)],     -- 6   0, -1, 1
    ![(1,0,0), (0,-1,0), (0,0,0)],     -- 7   1, -t, 0
    ![(1,0,0), (1,0,0), (-1,0,0)],     -- 8   1, 1, -1
    ![(0,0,0), (1,0,0), (0,0,0)],      -- 9   0, 1, 0
    ![(0,1,0), (-1,0,0), (0,-1,0)],    -- 10  t, -1, -t
    ![(0,1,0), (-1,0,0), (1,0,0)],     -- 11  t, -1, 1
    ![(0,0,1), (1,0,0), (0,1,0)],      -- 12  t², 1, t
    ![(0,0,0), (0,0,0), (1,0,0)],      -- 13  0, 0, 1
    ![(0,0,0), (1,0,0), (0,1,0)]]      -- 14  0, 1, t

/-- The fifteen rays in space. -/
noncomputable def fifteen (t : ℝ) : Fin 15 → E := fun i => vec t (table i)

/-- **The 27 right angles of the text**: the four bases `0 5 13`, `1 6 14`, `1 9 13`, `2 11 14`, two for each row of the table there that is not yet in a base, and the two remaining edges `3 8`, `7 12`. -/
def edges15 : List (ℕ × ℕ) :=
  [(0,5), (0,13), (5,13), (1,6), (1,14), (6,14), (1,9), (1,13), (9,13), (2,11), (2,14), (11,14), (5,11), (5,10), (6,10), (4,9), (4,11), (3,9), (3,10), (0,8), (8,14), (4,12), (6,12), (2,7), (7,13), (3,8), (7,12)]

/-- The graph of the text. -/
def graph15 : SimpleGraph (Fin 15) := listGraph 15 edges15
instance : DecidableRel graph15.Adj := inferInstanceAs (DecidableRel (listGraph 15 edges15).Adj)

/-- The four bases. -/
def bases15 : List (Finset (Fin 15)) := [{0, 5, 13}, {1, 6, 14}, {1, 9, 13}, {2, 11, 14}]

/-- The six labels on no base. -/
def loose : Finset (Fin 15) := {3, 4, 7, 8, 10, 12}

/-! ### The thirteen rays -/

/-- An integer vector in `E`. -/
noncomputable def rv (z : Fin 3 → ℤ) : E := !₂[(z 0 : ℝ), (z 1 : ℝ), (z 2 : ℝ)]

/-- **The thirteen Yu–Oh rays**: the nonzero triples in `{-1, 0, 1}` up to sign (the same list as `ThreeColours.poles`). -/
def poles : Fin 13 → Fin 3 → ℤ :=
  ![![0, 0, 1], ![0, 1, -1], ![0, 1, 0], ![0, 1, 1], ![1, -1, -1], ![1, -1, 0], ![1, -1, 1], ![1, 0, -1], ![1, 0, 0], ![1, 0, 1], ![1, 1, -1], ![1, 1, 0], ![1, 1, 1]]

/-- The thirteen rays in space. -/
noncomputable def thirteen : Fin 13 → E := fun i => rv (poles i)

/-- Their 24 right angles; the first one, `1 3`, is between the face diagonals `(0,1,-1)` and `(0,1,1)`. -/
def edges13 : List (ℕ × ℕ) :=
  [(1,3), (0,2), (0,5), (0,8), (0,11), (1,4), (1,8), (1,12), (2,7), (2,8), (2,9), (3,6), (3,8), (3,10), (4,9), (4,11), (5,10), (5,11), (5,12), (6,7), (6,11), (7,9), (7,12), (9,10)]

/-- The graph of the thirteen rays, and that graph without the edge between two face diagonals. -/
def graph13 : SimpleGraph (Fin 13) := listGraph 13 edges13
def graph13' : SimpleGraph (Fin 13) := listGraph 13 edges13.tail
instance : DecidableRel graph13.Adj := inferInstanceAs (DecidableRel (listGraph 13 edges13).Adj)
instance : DecidableRel graph13'.Adj := inferInstanceAs (DecidableRel (listGraph 13 edges13.tail).Adj)

/-! ### The enumeration of section 1, only ever a hypothesis -/

/-- **The equations of `squared_intervals.hpp`** for numbers `c v w`, one for each pair of different vertices (073, section 2; the same as `ThreeColours.CosSystem`).
Weaker than the text on purpose, as in the program: the rule for right angles only for those in no triangle, the path rule only for paths without a right angle `p y` or `x q`. -/
structure CosSystem {V : Type} (G : SimpleGraph V) (c : V → V → ℝ) : Prop where
  symm : ∀ v w, c v w = c w v
  nonneg : ∀ v w, 0 ≤ c v w
  le_one : ∀ v w, c v w ≤ 1
  edge : ∀ v w, G.Adj v w → c v w = 0
  base : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ∀ u, u ≠ x → u ≠ y → u ≠ z → c u x + c u y + c u z = 1
  pair : ∀ x y, G.Adj x y → (∀ z, ¬(G.Adj x z ∧ G.Adj y z)) → ∀ u, u ≠ x → u ≠ y → c u x + c u y ≤ 1
  path : ∀ p x y q, G.Adj p x → G.Adj x y → G.Adj y q → p ≠ y → p ≠ q → x ≠ q → ¬G.Adj p y → ¬G.Adj x q → c p q = (1 - c p y) * (1 - c x q)

/-- **What the table of section 1 shows** (`geng -qfd3 | critical_colours | critical_fifteen.py`; not proved here): a graph with 4 to 15 vertices, without a four-cycle, of least degree three, that is
an inclusion-minimal failure of proper three-colouring and for which the equations have a solution, is one of the three survivors: the two on thirteen vertices and the one on fifteen.
Only about graphs and numbers; nothing about rays. -/
def Enumeration : Prop := ∀ n, 4 ≤ n → n ≤ 15 → ∀ G : SimpleGraph (Fin n), NoSquare G → (∀ v, 3 ≤ (G.neighborSet v).ncard) → Critical G → (∃ c, CosSystem G c) →
  Nonempty (G ≃g graph13) ∨ Nonempty (G ≃g graph13') ∨ Nonempty (G ≃g graph15)

/-! ### The theorem of 049zzf, only ever a hypothesis -/

/-- **049zzf, as its first sentence states it** (partly computer-assisted there; not proved here): a family of at most 31 different real rays, every one in a base, without a KS colouring, contains at most one copy of Yu–Oh. -/
def UniqueYuOh : Prop := ∀ (W : Type) [Fintype W] (y : W → E), SevenAndThree.RealRays y → (∀ v, InBase (orthGraph y) v) → (¬∃ C, IsColouring (orthGraph y) C) → Fintype.card W ≤ 31 →
  ∀ S S' : Finset W, IsCopy (part y S) thirteen → IsCopy (part y S') thirteen → S = S'

/-- The pairs of sizes that 049zzg leaves. -/
def left31 : List (ℕ × ℕ) := [(13, 16), (13, 17), (13, 18), (15, 16)]

end RigidFifteen
