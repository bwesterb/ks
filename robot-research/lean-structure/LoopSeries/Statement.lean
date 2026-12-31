import Cutting.Statement

/-!
# A signed sum over subgraphs for colourings: definitions (math-model 083 and 083b)

Definitions only.

A *family* has finitely many rays `V` and finitely many *sites* `ι`.  A site is a finite set of rays; a colouring takes at most one ray of
every site, and exactly one of those sites that are called *bases*.  In the text the bases have three rays and the other sites are pairs; here
sites may have any size and may be repeated.  `ofRays` is the family that belongs to vectors in ℝ³.

`p v` is the local probability of the ray `v`.  All expectations are finite sums over the outcomes `ω : ι → Option V`: at the site `F` the ray
`v` is selected if `ω F = some v`, and nothing is selected if `ω F = none`.
-/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace LoopSeries

variable {V ι : Type}

/-- Rays and sites; `basis F` says that the site `F` must be hit. -/
structure Family (V ι : Type) where
  rays : ι → Finset V
  basis : ι → Prop

namespace Family

/-- `c` (the rays with value 1) is a colouring: at most one ray at every site, at least one at every basis. -/
def IsColouring (M : Family V ι) (c : Set V) : Prop :=
  (∀ F, ∀ v ∈ M.rays F, ∀ w ∈ M.rays F, v ∈ c → w ∈ c → v = w) ∧ ∀ F, M.basis F → ∃ v ∈ M.rays F, v ∈ c

/-- `c` is a colouring after the deletion of the ray `a`: bases through `a` need not be hit. -/
def IsColouringWithout (M : Family V ι) (a : V) (c : Set V) : Prop :=
  a ∉ c ∧ (∀ F, ∀ v ∈ M.rays F, ∀ w ∈ M.rays F, v ∈ c → w ∈ c → v = w) ∧
    ∀ F, M.basis F → a ∉ M.rays F → ∃ v ∈ M.rays F, v ∈ c

/-- **Ray-critical**: no colouring, but one after the deletion of any ray. -/
def Critical (M : Family V ι) : Prop := (¬∃ c, M.IsColouring c) ∧ ∀ a, ∃ c, M.IsColouringWithout a c

/-- **Admissible local probabilities**: `0 ≤ p < 1`, sum one on a basis, sum strictly below one on every other site.  The text asks for
`0 < p` as well; that is written as a separate hypothesis, because the last part of 083b uses `p u = 0` at one ray `u`. -/
structure Admissible (M : Family V ι) (p : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  lt_one : ∀ v, p v < 1
  sum_basis : ∀ F, M.basis F → ∑ v ∈ M.rays F, p v = 1
  sum_other : ∀ F, ¬M.basis F → ∑ v ∈ M.rays F, p v < 1

/-- `F` is the only basis through `a`. -/
def Private (M : Family V ι) (a : V) (F : ι) : Prop := a ∈ M.rays F ∧ M.basis F ∧ ∀ G, M.basis G → a ∈ M.rays G → G = F

/-- The site `G` is an extra pair `{a, y}`: two different rays, no basis. -/
def ExtraPair (M : Family V ι) (a y : V) (G : ι) : Prop := a ≠ y ∧ ¬M.basis G ∧ ∀ v, v ∈ M.rays G ↔ v = a ∨ v = y

end Family

open Classical in
/-- The law at the site `F`: the ray `v` of `F` with probability `p v`, nothing with the remaining probability. -/
noncomputable def law (M : Family V ι) (p : V → ℝ) (F : ι) : Option V → ℝ
  | none => 1 - ∑ v ∈ M.rays F, p v
  | some v => if v ∈ M.rays F then p v else 0

open Classical in
/-- The expectation of `h` if all sites choose independently by their laws. -/
noncomputable def mean [Fintype V] [Fintype ι] (M : Family V ι) (p : V → ℝ) (h : (ι → Option V) → ℝ) : ℝ :=
  ∑ ω, (∏ F, law M p F (ω F)) * h ω

open Classical in
/-- The bit `B_xF`: 1 if `x` is selected at the site `F`, otherwise 0. -/
noncomputable def bit (ω : ι → Option V) (x : V) (F : ι) : ℝ := if ω F = some x then 1 else 0

open Classical in
/-- The sites of the list `S` that contain `x`; their number is `k(x)` in the text (where `S` is the set of all sites). -/
noncomputable def sitesAt (M : Family V ι) (S : Finset ι) (x : V) : Finset ι := {F ∈ S | x ∈ M.rays F}

open Classical in
/-- The factor of the ray `x` in the definition of `Z`: `q_x(b)^(1 - k(x))` if all `k(x)` bits agree and `b` is the common bit, otherwise 0.
(`q_x(1) = p x`, `q_x(0) = 1 - p x`; the power is written as a power of the inverse.  For `k(x) = 0` the factor is 1.) -/
noncomputable def glue (M : Family V ι) (p : V → ℝ) (S : Finset ι) (x : V) (ω : ι → Option V) : ℝ :=
  if ∀ F ∈ sitesAt M S x, ω F = some x then ((p x)⁻¹) ^ ((sitesAt M S x).card - 1)
  else if ∀ F ∈ sitesAt M S x, ω F ≠ some x then ((1 - p x)⁻¹) ^ ((sitesAt M S x).card - 1)
  else 0

/-- **The partition function** with the sites `S`, in which the rays of `U` are glued.  In the text `Z(U)` is `Z M p univ U`, and `Z_L` is
`Z M p S U` with `S` the sites and `U` the rays that `L` does not use. -/
noncomputable def Z [Fintype V] [Fintype ι] (M : Family V ι) (p : V → ℝ) (S : Finset ι) (U : Finset V) : ℝ :=
  mean M p fun ω => ∏ x ∈ U, glue M p S x ω

/-! ### Subgraphs of the incidence graph

A subgraph is a function `L : V → Finset ι`: `L x` is the set of sites joined to `x`.  The degree of `x` is the number of members of `L x`. -/

open Classical in
/-- The subgraphs that use only incidences of rays in `U` and sites in `S`. -/
noncomputable def subgraphs [Fintype V] (M : Family V ι) (S : Finset ι) (U : Finset V) : Finset (V → Finset ι) :=
  Fintype.piFinset fun x => if x ∈ U then (sitesAt M S x).powerset else {∅}

open Classical in
/-- The degree of the site `F` in `L`. -/
noncomputable def siteDegree [Fintype V] (L : V → Finset ι) (F : ι) : ℕ := ({x | F ∈ L x} : Finset V).card

/-- The factor of a site of degree `d`: `a(0), a(1), a(2), a(3) = 1, 0, -1, 2` (`siteFactor_values`). -/
def siteFactor (d : ℕ) : ℝ := (-1) ^ d * (1 - d)

/-- The factor of a ray with probability `q` and degree `d`. -/
noncomputable def rayFactor (q : ℝ) (d : ℕ) : ℝ := q + (1 - q) * (-(q / (1 - q))) ^ d

/-- The weight `W(L)`. -/
noncomputable def weight [Fintype V] [Fintype ι] (p : V → ℝ) (L : V → Finset ι) : ℝ :=
  (∏ F, siteFactor (siteDegree L F)) * ∏ x, rayFactor (p x) (L x).card

/-- `L` has no vertex of degree one. -/
def NoLeaf [Fintype V] (L : V → Finset ι) : Prop := (∀ x, (L x).card ≠ 1) ∧ ∀ F, siteDegree L F ≠ 1

/-- The rays `x` and `y` are joined to a common site. -/
def Linked (L : V → Finset ι) (x y : V) : Prop := ∃ F, F ∈ L x ∧ F ∈ L y

/-- `L` is **connected through `x`**: it uses `x`, and every ray it uses is reached from `x` by steps over common sites.  (Then the used sites
are reached as well.  The same in terms of paths in the bipartite graph: `connectedThrough_iff`.) -/
def ConnectedThrough (L : V → Finset ι) (x : V) : Prop :=
  L x ≠ ∅ ∧ ∀ y, L y ≠ ∅ → Relation.ReflTransGen (Linked L) x y

/-- The bipartite graph on rays and sites with the incidences of `L`. -/
def incidence (L : V → Finset ι) : SimpleGraph (V ⊕ ι) where
  Adj a b := (∃ x F, F ∈ L x ∧ a = .inl x ∧ b = .inr F) ∨ ∃ x F, F ∈ L x ∧ b = .inl x ∧ a = .inr F
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro _ (⟨x, F, -, rfl, h⟩ | ⟨x, F, -, rfl, h⟩) <;> simp at h⟩

open Classical in
/-- The rays not used by `L`. -/
noncomputable def freeRays [Fintype V] (L : V → Finset ι) : Finset V := {x | L x = ∅}

open Classical in
/-- The sites not used by `L`. -/
noncomputable def freeSites [Fintype ι] (L : V → Finset ι) : Finset ι := {F | ∀ x, F ∉ L x}

/-! ### Opening one ray (083b) -/

open Classical in
/-- `R`: the sum of the weights of the subgraphs that use exactly the sites `J` at `a`. -/
noncomputable def sumAt [Fintype V] [Fintype ι] (M : Family V ι) (p : V → ℝ) (U : Finset V) (a : V) (J : Finset ι) : ℝ :=
  ∑ L ∈ subgraphs M Finset.univ U with L a = J, weight p L

open Classical in
/-- `A_a(J)`: the same sum without the factor of the ray `a`. -/
noncomputable def coefficient [Fintype V] [Fintype ι] (M : Family V ι) (p : V → ℝ) (U : Finset V) (a : V) (J : Finset ι) : ℝ :=
  ∑ L ∈ subgraphs M Finset.univ U with L a = J,
    (∏ F, siteFactor (siteDegree L F)) * ∏ x ∈ Finset.univ.erase a, rayFactor (p x) (L x).card

open Classical in
/-- The expectation of `h` under the law in which all rays of `U` except `a` are glued and the copies of `a` are separate. -/
noncomputable def openMean [Fintype V] [Fintype ι] (M : Family V ι) (p : V → ℝ) (U : Finset V) (a : V) (h : (ι → Option V) → ℝ) : ℝ :=
  mean M p (fun ω => (∏ x ∈ U.erase a, glue M p Finset.univ x ω) * h ω) / Z M p Finset.univ (U.erase a)

open Classical in
/-- `π_a(y)`: the probability that `y` is selected (at some site) under that law.  In the text `U` is the set of all rays. -/
noncomputable def openProb [Fintype V] [Fintype ι] (M : Family V ι) (p : V → ℝ) (U : Finset V) (a y : V) : ℝ :=
  openMean M p U a fun ω => if ∃ F, ω F = some y then 1 else 0

/-! ### Rays in space -/

/-- `F` is a listed basis, or a pair of different orthogonal rays that lies in no listed basis. -/
def IsSite (x : V → E) (T : Finset (Finset V)) (F : Finset V) : Prop :=
  F ∈ T ∨ ∃ v w, v ≠ w ∧ ⟪x v, x w⟫_ℝ = 0 ∧ (∀ u, u ∈ F ↔ u = v ∨ u = w) ∧ ∀ t ∈ T, ¬F ⊆ t

/-- **The family of rays with listed bases `T`**: one site for every listed basis and for every remaining orthogonal pair. -/
def ofRays (x : V → E) (T : Finset (Finset V)) : Family V {F : Finset V // IsSite x T F} where
  rays F := F.1
  basis F := F.1 ∈ T

/-- Every orthogonal triple is listed. -/
def AllBases (x : V → E) (T : Finset (Finset V)) : Prop :=
  ∀ u v w, u ≠ v → u ≠ w → v ≠ w → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 →
    ∃ t ∈ T, ∀ z, z ∈ t ↔ z = u ∨ z = v ∨ z = w

/-- `c` is a colouring of the rays with listed bases `T`: no right angle inside, every listed basis hit. -/
def RayColouring (x : V → E) (T : Finset (Finset V)) (c : Set V) : Prop := NoRightAngle x c ∧ ∀ t ∈ T, ∃ v ∈ t, v ∈ c

/-- The same after the deletion of the ray `a`. -/
def RayColouringWithout (x : V → E) (T : Finset (Finset V)) (a : V) (c : Set V) : Prop :=
  a ∉ c ∧ NoRightAngle x c ∧ ∀ t ∈ T, a ∉ t → ∃ v ∈ t, v ∈ c

/-- `y` is an extra neighbour of `a`: at a right angle to `a`, and in no listed basis with `a`. -/
def ExtraNeighbour (x : V → E) (T : Finset (Finset V)) (a y : V) : Prop :=
  y ≠ a ∧ ⟪x a, x y⟫_ℝ = 0 ∧ ∀ t ∈ T, a ∈ t → y ∉ t

open Classical in
/-- **The loop of 083b, section 3** at the ray `a` and its extra neighbour `y`: a connected subgraph through `a` without vertices of degree
one, which at `a` uses the listed basis through `a` and the pair `{a, y}`, and has an odd number of sites of degree two. -/
structure PrivateLoop [Fintype V] (x : V → E) (T : Finset (Finset V)) (a y : V) (L : V → Finset {F : Finset V // IsSite x T F}) : Prop where
  incident : ∀ v, ∀ F ∈ L v, v ∈ F.1
  connected : ConnectedThrough L a
  noLeaf : NoLeaf L
  at_a : ∀ F, F ∈ L a ↔ (F.1 ∈ T ∧ a ∈ F.1) ∨ ∀ v, v ∈ F.1 ↔ v = a ∨ v = y
  odd : Odd ({F | siteDegree L F = 2} : Finset {F : Finset V // IsSite x T F}).card

/-- The squared projection of the unit vector `u` on the line of `v`. -/
noncomputable def proj (u v : E) : ℝ := ⟪u, v⟫_ℝ ^ 2 / ⟪v, v⟫_ℝ

end LoopSeries
