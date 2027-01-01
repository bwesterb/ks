import Smallest.Reduction

/-!
# Counting independent selections from every ray: definitions

Text: math-model 077d (independence/077d-counting-from-every-ray.md).
`x : V → E` gives the rays of a finite family in real three-space by unit vectors.  The angle
between two rays is the smaller one, so "at most 45 degrees" is `1/2 ≤ ⟪x y, x z⟫ ^ 2`.
-/

open scoped InnerProductSpace
open Classical

namespace EveryRay

open TriangleRules

variable {V : Type} [Fintype V]

/-- The rays are given by unit vectors and are distinct as lines. -/
structure IsRays (x : V → E) : Prop where
  unit : ∀ v, ‖x v‖ = 1
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v

/-- The geometric bases: all orthogonal triples of the family. -/
noncomputable def bases (x : V → E) : Finset (Finset V) := (orthGraph x).cliqueFinset 3

/-- Every ray is in at least one geometric basis. -/
def Covered (x : V → E) : Prop := ∀ v, ∃ B ∈ bases x, v ∈ B

/-- `m`: the number of perpendicular pairs. -/
noncomputable def pairs (x : V → E) : ℕ := (orthGraph x).edgeFinset.card

/-- The neighbours of `u`: the rays perpendicular to it.  Their number is the degree `d(u)`. -/
noncomputable def nb (x : V → E) (u : V) : Finset V := Finset.univ.filter fun y => (orthGraph x).Adj u y

/-- The bases that contain `u`.  Their number is `r(u)`. -/
noncomputable def basesAt (x : V → E) (u : V) : Finset (Finset V) := (bases x).filter fun B => u ∈ B

/-- The extra neighbours of `u`: perpendicular to `u`, in no basis with it. -/
noncomputable def extra (x : V → E) (u : V) : Finset V := (nb x u).filter fun y => ∀ B ∈ bases x, u ∈ B → y ∉ B

/-- The rays `y`, `z` are at most 45 degrees apart (closed). -/
def Close (x : V → E) (y z : V) : Prop := 1 / 2 ≤ ⟪x y, x z⟫_ℝ ^ 2

/-- `B` of the text: the pairs of extra neighbours of `u` at distance at most 45 degrees. -/
noncomputable def closePairs (x : V → E) (u : V) : Finset (Finset V) :=
  ((extra x u).powersetCard 2).filter fun s => ∀ y ∈ s, ∀ z ∈ s, Close x y z

/-- `J` of the text: choices of an extra neighbour of `u` and a perpendicular pair in the plane of
`u` (given by the basis that it forms with `u`), with exactly 45 degrees to both members. -/
noncomputable def ties (x : V → E) (u : V) : Finset (V × Finset V) :=
  ((extra x u) ×ˢ (basesAt x u)).filter fun q => ∀ z ∈ q.2, z ≠ u → ⟪x q.1, x z⟫_ℝ ^ 2 = 1 / 2

/-- `b(u,p)` of the text: the number of rays chosen on the arm at `u` seen from the pole `p`: one of
every perpendicular pair that does not contain `p`, and every extra neighbour within 45 degrees. -/
noncomputable def arm (x : V → E) (p u : V) : ℕ :=
  ((basesAt x u).filter fun B => p ∉ B).card + ((extra x u).filter fun y => y ≠ p ∧ Close x p y).card

/-- The exceptional rays of the text: in one basis, with three to six extra neighbours, whose close
pairs form a matching of exactly `p - 3` edges. -/
def Exceptional (x : V → E) (u : V) : Prop :=
  (basesAt x u).card = 1 ∧ 3 ≤ (extra x u).card ∧ (extra x u).card ≤ 6 ∧
    (closePairs x u).card + 3 = (extra x u).card ∧
    ∀ s ∈ closePairs x u, ∀ t ∈ closePairs x u, s ≠ t → Disjoint s t

/-- `D`: the number of exceptional rays. -/
noncomputable def exceptionals (x : V → E) : ℕ := (Finset.univ.filter fun u => Exceptional x u).card

/-- Mutually nonorthogonal rays (an independent selection). -/
def Indep (x : V → E) (S : Finset V) : Prop := ∀ y ∈ S, ∀ z ∈ S, ¬(orthGraph x).Adj y z

/-- The wider choice of par. 3: `y` lies on the arm at `u` seen from `p`, is not perpendicular to
`p`, and `|u·v| tan² t < 1` for every other neighbour `v` of `p`, where `t` is the distance from `p`
to `y` (the largest `|u·v|` is `c(u,p)` of the text). -/
def Reach (x : V → E) (p u y : V) : Prop :=
  (orthGraph x).Adj p u ∧ (orthGraph x).Adj u y ∧ y ≠ p ∧ ⟪x p, x y⟫_ℝ ≠ 0 ∧
    ∀ v, (orthGraph x).Adj p v → v ≠ u → |⟪x u, x v⟫_ℝ| * (1 - ⟪x p, x y⟫_ℝ ^ 2) < ⟪x p, x y⟫_ℝ ^ 2

/-- `L_p` of the text: the additional extra neighbours, farther than 45 degrees but in reach. -/
noncomputable def wider (x : V → E) (p : V) : ℕ :=
  ∑ u ∈ nb x p, ((extra x u).filter fun y => ¬Close x p y ∧ Reach x p u y).card

/-- The remote rays at `p`: within 45 degrees, with no common perpendicular in the family. -/
noncomputable def remote (x : V → E) (p : V) : Finset V :=
  Finset.univ.filter fun y => y ≠ p ∧ Close x p y ∧ ∀ u, ¬((orthGraph x).Adj p u ∧ (orthGraph x).Adj u y)

/-- `R_p` of the text: the remote rays, one of every perpendicular pair among them. -/
noncomputable def remoteGain (x : V → E) (p : V) : ℕ :=
  (remote x p).card - (((remote x p).powersetCard 2).filter fun s => ∀ y ∈ s, ∀ z ∈ s, y ≠ z → (orthGraph x).Adj y z).card

/-- The number of listed bases that contain `y`. -/
noncomputable def mult (T : Finset (Finset V)) (y : V) : ℕ := (T.filter fun B => y ∈ B).card

end EveryRay
