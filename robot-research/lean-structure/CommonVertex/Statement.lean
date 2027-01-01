import SmallestTwoFailures.Statement

/-!
# A common ray of all failures of proper three-colouring through twenty rays: definitions and statements (math-model 049zzn, 049zzo)

Definitions and statements (as `Prop`s) only.  Consequences: `Shared.lean`; minimal counterexample: `Minimal.lean`; square rules and section 3: `Graphs.lean`; the theorem: `Main.lean`; 049zzo: `Small.lean`; controls: `Examples.lean`; Axioms: `Ax.lean`.
From `OneCopy`: `Ray`: the lines through 0 in space, `rep` a vector on each; a family is a `Finset Ray`; `copy U`: the thirteen Yu-Oh rays in the frame of the orthogonal map `U`; `Colourable X`: a KS colouring exists.
From `BowTies`, `BalancedCuts`: `Orth rep p q`: a right angle; `Proper rep X χ`: `χ` gives different labels to rays of `X` at a right angle.
From `SmallestTwoFailures`: `graph A` (all right angles in `A`), `Failure A` ("obstruction": no proper three-colouring), `Minimal A` (inclusion-minimal), `degree X p` (rays of `X` at a right angle to `p`).
From `RigidFifteen`: `IsCopy`, `fifteen t` (the fifteen rays over `t³ = t + 1`), `Enumeration`, `CosSystem G c` (the equations of the interval test for squared cosines `c`).  From `SevenAndThree`: `NoSquare G`.
No base has to exist anywhere, except in `Keystone`.
-/

open scoped Classical
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures
open SevenAndThree (NoSquare)

namespace CommonVertex

/-- **At most one deletion is enough** for a proper three-colouring. -/
def OneDeletion (X : Finset Ray) : Prop := ∃ S ⊆ X, S.card ≤ 1 ∧ ¬Failure (X \ S)

/-! ### Statements without hypotheses -/

/-- **The equivalence**: one deletion is enough exactly if all failures (if there are any) share a ray. -/
def SharedRay : Prop := ∀ X, OneDeletion X ↔ ((∃ A ⊆ X, Failure A) → ∃ v ∈ X, ∀ A ⊆ X, Failure A → v ∈ A)

/-- The bases of rays of `X`: sets of three rays, pairwise at right angles. -/
noncomputable def bases (X : Finset Ray) : Finset (Finset Ray) := (X.powersetCard 3).filter fun t => ∀ a ∈ t, ∀ b ∈ t, a ≠ b → Orth rep a b

/-- The base `t`, without `v`, has no ray with the label `i`. -/
def Misses (χ : Ray → Fin 3) (v : Ray) (t : Finset Ray) (i : Fin 3) : Prop := ∀ a ∈ t, a ≠ v → χ a ≠ i

/-- **A single ray whose deletion is enough, in a KS family**: for every proper three-colouring of the rest each label is missing in some base; only bases with `v` miss a label, and each of them misses exactly one;
so `v` is in at least three bases. -/
def Keystone : Prop := ∀ X v, ¬Colourable X → ∀ χ, Proper rep (X.erase v) χ →
  (∀ i, ∃ t ∈ bases X, Misses χ v t i) ∧ (∀ t ∈ bases X, ∀ i, Misses χ v t i → v ∈ t) ∧ (∀ t ∈ bases X, v ∈ t → ∃! i, Misses χ v t i) ∧ 3 ≤ ((bases X).filter fun t => v ∈ t).card

/-- **A minimal counterexample**: one deletion is not enough, but it is for every smaller part. -/
structure Least (H : Finset Ray) : Prop where
  bad : ¬OneDeletion H
  smaller : ∀ H' ⊂ H, OneDeletion H'

/-- `D` is a smallest failure in `H`. -/
structure Smallest (D H : Finset Ray) : Prop where
  sub : D ⊆ H
  failure : Failure D
  least : ∀ A ⊆ H, Failure A → D.card ≤ A.card

/-- The rays of `H` at a right angle to `v` that have degree three in `H`. -/
noncomputable def cubic (H : Finset Ray) (v : Ray) : Finset Ray := H.filter fun w => Orth rep v w ∧ degree H w = 3

/-- **Section 1**: a minimal counterexample has least degree three; without any one ray it needs exactly one deletion; a smallest failure `D` in it is minimal and not everything; with `k = |H| - |D|` each ray has at most
`k - 1` neighbours of degree three. -/
def Section1 : Prop := ∀ H, Least H → (∀ v ∈ H, 3 ≤ degree H v) ∧ (∀ v ∈ H, Failure (H.erase v) ∧ OneDeletion (H.erase v)) ∧
  ∀ D, Smallest D H → Minimal D ∧ D.card < H.card ∧ ∀ v ∈ H, (cubic H v).card + 1 ≤ H.card - D.card

/-- **What the program of section 2 looks for**: `D` and at least one further ray; each further ray has degree at least three; the four rules against squares; the first round of peeling and the deletion test at the rays
of `D`. -/
structure Extension (D H : Finset Ray) : Prop where
  sub : D ⊂ H
  degrees : ∀ i ∈ H \ D, 3 ≤ degree (H \ D) i + degree D i
  rule1 : ∀ i ∈ H \ D, ∀ a ∈ D, ∀ b ∈ D, a ≠ b → Orth rep i a → Orth rep i b → ∀ c ∈ D, ¬(Orth rep c a ∧ Orth rep c b)
  rule2 : ∀ i ∈ H \ D, ∀ j ∈ H \ D, i ≠ j → (D.filter fun a => Orth rep i a ∧ Orth rep j a).card ≤ 1
  rule3 : ∀ i ∈ H \ D, ∀ j ∈ H \ D, Orth rep i j → ∀ a ∈ D, ∀ b ∈ D, Orth rep i a → Orth rep j b → ¬Orth rep a b
  rule4 : ∀ i ∈ H \ D, ∀ j ∈ H \ D, i ≠ j → ∀ l ∈ H \ D, Orth rep l i → Orth rep l j → ∀ a ∈ D, ¬(Orth rep i a ∧ Orth rep j a)
  peel : ∀ v ∈ D, (cubic H v).card + 1 ≤ (H \ D).card
  fail : ∀ v ∈ D, Failure (H.erase v)

/-- **From section 1 to the search of section 2.** -/
def Extends : Prop := ∀ H D, Least H → Smallest D H → Extension D H

/-- **The four rules are complete**: for a graph `G` and a part `D` of its vertices, `G` has no square exactly if `D` and the rest have none and the four rules hold. -/
def SquareRules : Prop := ∀ (V : Type) (G : SimpleGraph V) (D : Set V), NoSquare G ↔ NoSquare (G.induce D) ∧ NoSquare (G.induce Dᶜ) ∧
  (∀ i ∉ D, ∀ a ∈ D, ∀ b ∈ D, a ≠ b → G.Adj i a → G.Adj i b → ∀ c ∈ D, ¬(G.Adj c a ∧ G.Adj c b)) ∧
  (∀ i ∉ D, ∀ j ∉ D, i ≠ j → ∀ a ∈ D, ∀ b ∈ D, G.Adj i a → G.Adj j a → G.Adj i b → G.Adj j b → a = b) ∧
  (∀ i ∉ D, ∀ j ∉ D, G.Adj i j → ∀ a ∈ D, ∀ b ∈ D, G.Adj i a → G.Adj j b → ¬G.Adj a b) ∧
  ∀ i ∉ D, ∀ j ∉ D, i ≠ j → ∀ l ∉ D, G.Adj l i → G.Adj l j → ∀ a ∈ D, ¬(G.Adj i a ∧ G.Adj j a)

/-! ### Section 3 -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The neighbours of `v`. -/
noncomputable def near (v : V) : Finset V := Finset.univ.filter fun w => G.Adj v w
/-- The vertices outside the closed neighbourhood of `v` (the graph `R`). -/
noncomputable def far (v : V) : Finset V := Finset.univ.filter fun w => w ≠ v ∧ ¬G.Adj v w
/-- The neighbours of `a` in `R`: for a neighbour `a` of `v` its group, for a member of `R` its neighbours in `R`. -/
noncomputable def group (v a : V) : Finset V := (far G v).filter fun w => G.Adj a w
/-- The neighbours of `a` that are neighbours of `v`: for a neighbour `a` of `v` its partner, if there is one. -/
noncomputable def partner (v a : V) : Finset V := (near G v).filter fun w => G.Adj a w

/-- **What the program of section 3 builds** at the root `v`. -/
structure RootAt (v : V) : Prop where
  range : 4 ≤ (near G v).card ∧ (near G v).card ≤ 6
  max : ∀ w, (near G w).card ≤ (near G v).card
  order : (far G v).card + (near G v).card = 19
  matching : ∀ a ∈ near G v, (partner G v a).card ≤ 1
  degrees : ∀ w ∈ far G v, 3 ≤ (group G v w).card ∧ (group G v w).card ≤ (near G v).card
  disjoint : ∀ a ∈ near G v, ∀ b ∈ near G v, a ≠ b → Disjoint (group G v a) (group G v b)
  compulsory : ∀ w ∈ far G v, (group G v w).card = 3 → ∃ a ∈ near G v, w ∈ group G v a
  forbidden : ∀ w ∈ far G v, (group G v w).card = (near G v).card → ∀ a ∈ near G v, w ∉ group G v a
  sizes : ∀ a ∈ near G v, 4 ≤ 1 + (group G v a).card + (partner G v a).card ∧ 1 + (group G v a).card + (partner G v a).card ≤ (near G v).card
  separate : ∀ a ∈ near G v, ∀ w ∈ group G v a, ∀ w' ∈ group G v a, w ≠ w' → Disjoint (group G v w) (group G v w')
  matched : ∀ a ∈ near G v, ∀ b ∈ near G v, G.Adj a b → ∀ w ∈ group G v a, ∀ w' ∈ group G v b, ¬G.Adj w w'
end

/-- **Section 3**: a graph without squares on twenty vertices with least degree four has such a root; the largest degree is 4, 5 or 6. -/
def Roots : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = 20 → NoSquare G → (∀ v, 4 ≤ (near G v).card) → ∃ v, RootAt G v

/-- **Section 3, the start**: a minimal counterexample with twenty rays whose smallest failure has at least nineteen: least degree four, no single deletion is enough, every pair is. -/
def Section3 : Prop := ∀ H D, Least H → H.card = 20 → Smallest D H → 19 ≤ D.card →
  (∀ v ∈ H, 4 ≤ degree H v) ∧ (∀ v ∈ H, Failure (H.erase v)) ∧ ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬Failure ((H.erase u).erase v)

/-! ### Computer results, only ever hypotheses -/

/-- **The table of section 2, rows 13 and 15**: the thirteen and the fifteen rays have no extension through twenty rays. -/
def SearchSmall : Prop := (∀ U H, Extension (copy U) H → 20 < H.card) ∧
  ∀ t, RigidFifteen.IsRoot t → ∀ D H : Finset Ray, RigidFifteen.IsCopy (RigidFifteen.part rep D) (RigidFifteen.fifteen t) → Extension D H → 20 < H.card

/-- **The table of section 2, rows 16, 17 and 18**, with the lists of 049zzh, 049zzi and 049zzk they start from and the four certificates: a minimal failure with 16, 17 or 18 rays has no extension through twenty rays. -/
def SearchLarge : Prop := ∀ D H : Finset Ray, Minimal D → 16 ≤ D.card → D.card ≤ 18 → Extension D H → 20 < H.card

/-- **The table of section 3**: a graph on twenty vertices without squares, with a root as built there, such that no single deletion gives a proper three-colouring and every deletion of two vertices does, has no solution
of the equations for squared cosines.  Only about graphs and numbers. -/
def SearchNineteen : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = 20 → NoSquare G → (∃ v, RootAt G v) → (∀ v, ¬(G.induce {w | w ≠ v}).Colorable 3) →
  (∀ u v, u ≠ v → (G.induce {w | w ≠ u ∧ w ≠ v}).Colorable 3) → ¬∃ c, RigidFifteen.CosSystem G c

/-- **All computer results used**; `Enumeration` is 049zzd. -/
structure Inputs : Prop where
  enumeration : RigidFifteen.Enumeration
  small : SearchSmall
  large : SearchLarge
  nineteen : SearchNineteen

/-! ### The theorem -/

/-- **The theorem**: through twenty rays at most one deletion gives a proper three-colouring. -/
def Twenty : Prop := ∀ X : Finset Ray, X.card ≤ 20 → OneDeletion X

/-- **The same for failures**: through twenty rays all failures share a ray. -/
def TwentyShared : Prop := ∀ X : Finset Ray, X.card ≤ 20 → (∃ A ⊆ X, Failure A) → ∃ v ∈ X, ∀ A ⊆ X, Failure A → v ∈ A

/-- **Failures without a common ray use at least 21 rays.** -/
def TwentyOne : Prop := ∀ C : Finset (Finset Ray), (∀ A ∈ C, Failure A) → (∀ v, ∃ A ∈ C, v ∉ A) → 21 ≤ (C.biUnion id).card

/-! ### 049zzo: a failure of at most fifteen rays among twenty-one -/

/-- **Tests 1 and 2** (no hypothesis): a ray outside the thirteen rays is at a right angle to at most two of them, and to two exactly if it is one of twelve rays (`CV`: up to signs the permutations of `(1,1,2)`); no two of these
twelve are at a right angle.  A ray outside the fifteen rays is at a right angle to at most two of them. -/
def Exterior : Prop := (∀ U r, r ∉ copy U → degree (copy U) r ≤ 2 ∧ (degree (copy U) r = 2 ↔ r ∈ rays U CV)) ∧ (∀ U, (rays U CV).card = 12 ∧ ∀ r ∈ rays U CV, ∀ r' ∈ rays U CV, ¬Orth rep r r') ∧
  ∀ t, RigidFifteen.IsRoot t → ∀ D : Finset Ray, RigidFifteen.IsCopy (RigidFifteen.part rep D) (RigidFifteen.fifteen t) → ∀ r ∉ D, degree D r ≤ 2

/-- **The least list** (no hypothesis): `Γ` acts on the masks, `P` permutes the places (automorphisms of `L`).  Each list has an image under both groups such that each mask is least under the part of `Γ` that fixes the masks
before it, and two places that `P` can interchange are in order.  Both tests use the one order of the masks and the one order of the places. -/
def LeastList : Prop := ∀ (k : ℕ) (M Γ : Type) [LinearOrder M] [Group Γ] [Finite Γ] [MulAction Γ M] (P : Subgroup (Equiv.Perm (Fin k))) (l : Fin k → M), ∃ g : Γ, ∃ σ ∈ P, ∃ m : Fin k → M, (∀ i, m i = g • l (σ i)) ∧
  (∀ r (h : Γ), (∀ s < r, h • m s = m s) → m r ≤ h • m r) ∧ ∀ i j, i < j → Equiv.swap i j ∈ P → m i ≤ m j

/-- **The table of 049zzo**: with tests 1 and 2 the thirteen rays have no extension with eight further rays and the fifteen none with six. -/
def SearchTwentyOne : Prop := (∀ U H, Extension (copy U) H → (∀ r ∈ H \ copy U, degree (copy U) r ≤ 2) →
    (∀ r ∈ H \ copy U, ∀ r' ∈ H \ copy U, degree (copy U) r = 2 → degree (copy U) r' = 2 → ¬Orth rep r r') → H.card ≠ 21) ∧
  ∀ t, RigidFifteen.IsRoot t → ∀ D H : Finset Ray, RigidFifteen.IsCopy (RigidFifteen.part rep D) (RigidFifteen.fifteen t) → Extension D H → (∀ r ∈ H \ D, degree D r ≤ 2) → H.card ≠ 21

/-- **049zzo**: if at most 21 rays have a failure `A` of at most fifteen, one deletion is enough, and all failures share a ray of `A`. -/
def SmallTwentyOne : Prop := ∀ X : Finset Ray, X.card ≤ 21 → ∀ A ⊆ X, Failure A → A.card ≤ 15 → OneDeletion X ∧ ∃ v ∈ A, ∀ B ⊆ X, Failure B → v ∈ B

end CommonVertex
