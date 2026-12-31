import ModularRank.Main
import Dodecahedral.Unique
import Dodecahedral.Rank

/-!
# The integral rank of a list of bases: definitions and statements (math-model 057zzax, 057zzau section 1)

Definitions and statements (as `Prop`s) only.  Theorems: `Smith.lean` (invariant factors, right inverse), `Factor.lean` (the dodecahedron), `Binary.lean` (057zzau, section 1), `Components.lean`,
`Profile.lean` (057zzax, sections 1 and 3), `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
From other libraries: `RealRays x`: nonzero vectors on different lines; `IsKS x`: such vectors without a colouring; `orthGraph x`: all right angles; `mult T v`, `used T`: multiplicities and rays of the list
`T`; from `ModularRank`: `Bases x T` (members of `T` are bases of the rays `x`), `Indep R T` (rows independent), `rel T c v` (entry `v` of the sum of the rows with coefficients `c`), `row`, `rowRank K T`
(rank of the incidence matrix over `K`), `exc 2 T v = r - 2`, `dsum 2 T v` (sum of `r - 2` over the mates), `total 2 T` (sum of `r - 2`), `pairSum 2 T` (sum of `(r - 2)(r' - 2)` over the pairs of mates),
`numOf m T` (number of rays in `m` bases); from `Dodecahedral`: `twenty` (the 20 bases on 30 rays).
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used EvenFamily)
open ModularRank

namespace IntegralRank

section
variable {V : Type} [DecidableEq V]

/-- **The row lattice**: all integer combinations of the rows of `T`. -/
def lattice (T : Finset (Finset V)) : Submodule ℤ (V → ℤ) := Submodule.span ℤ (row ℤ '' (T : Set (Finset V)))

/-- `T` is a copy of the 20 bases of the dodecahedron (there may be further rays, but no further base in `T`). -/
def IsDodecahedral (T : Finset (Finset V)) : Prop := ∃ f : Fin 30 → V, Function.Injective f ∧ T = EvenBases.Dodecahedron.twenty.image (Finset.image f)

/-- `T` consists of two disjoint partitions of its rays. -/
def TwoPartitions (T : Finset (Finset V)) : Prop := ∃ P Q, Disjoint P Q ∧ T = P ∪ Q ∧ ∀ v ∈ used T, mult P v = 1 ∧ mult Q v = 1

/-- The list `T` cannot be coloured: every set of rays without a right angle misses a member of `T`. -/
def Uncolourable (x : V → E) (T : Finset (Finset V)) : Prop := ∀ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) → ∃ t ∈ T, ∀ v ∈ t, v ∉ c

/-! ### Profiles (057zzax, sections 1 and 3) -/

/-- The **high** rays: in at least three bases. -/
def high (T : Finset (Finset V)) : Finset V := (used T).filter fun v => 3 ≤ mult T v

/-- `W`, the sum of the multiplicities of the high rays. -/
def weight (T : Finset (Finset V)) : ℕ := ∑ v ∈ high T, mult T v

/-- **The ordinary graph**: vertices are the bases, joined if they have a common ray that is in no other base. -/
def ordinary (T : Finset (Finset V)) : SimpleGraph T where
  Adj s t := s ≠ t ∧ ∃ v, mult T v = 2 ∧ v ∈ s.1 ∧ v ∈ t.1
  symm := ⟨fun _ _ ⟨n, v, m, a, b⟩ => ⟨n.symm, v, m, b, a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `c`: the number of components of the ordinary graph; a base without ordinary rays counts. -/
noncomputable def comps (T : Finset (Finset V)) : ℕ := Nat.card (ordinary T).ConnectedComponent

/-- **What sections 1 and 3 prove** of the terms of a dependence modulo a prime `p ≥ 5`, if the rows are independent over ℝ and there are at most 31 rays. -/
structure Profile (T : Finset (Finset V)) : Prop where
  mult : ∀ v ∈ used T, 2 ≤ mult T v ∧ mult T v ≤ 5
  star : ∀ v ∈ used T, 1 + 6 * EvenBases.mult T v + 2 * dsum 2 T v ≤ (used T).card
  strict : ∀ v ∈ high T, 5 * EvenBases.mult T v + 2 * dsum 2 T v < T.card
  rows : T.card + 5 ≤ (used T).card
  excess : 2 * (used T).card + total 2 T = 3 * T.card
  upper : 6 * (∑ v ∈ used T, (exc 2 T v : ℝ) ^ 2 + pairSum 2 T) ≤ ((used T).card - 15) * total 2 T
  lower : 0 ≤ pairSum 2 T ∧ (weight T : ℝ) - T.card ≤ pairSum 2 T ∧ 2 * (weight T : ℝ) - 3 * T.card ≤ pairSum 2 T
  frames : 36 ≤ 4 * numOf 3 T + 6 * numOf 4 T + 9 * numOf 5 T ∧ (0 < numOf 3 T → 0 < numOf 4 T → 36 < 4 * numOf 3 T + 6 * numOf 4 T + 9 * numOf 5 T)
  sizes : 4 ≤ (high T).card ∧ (high T).card ≤ total 2 T ∧ 9 ≤ total 2 T ∧ total 2 T ≤ 16
  components : comps T + 3 ≤ (high T).card

end

/-! ### Results of computer searches, as hypotheses -/

/-- **From 057zzau** (sections 2 and following: twenty bases, thirty rays, each ray twice): two partitions, or the dodecahedron. -/
def Twenties : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → EvenFamily x T → T.card = 20 → (used T).card = 30 → (∀ v ∈ used T, mult T v = 2) →
  TwoPartitions T ∨ IsDodecahedral T

/-- **The search of 057zzax** (sections 2 and 3): no list of bases on at most 31 real rays is independent over ℝ, has a dependence modulo a prime `p ≥ 5` without zero terms, and has the properties `Profile`. -/
def OddSearch : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (p : ℕ) (c : Finset V → ZMod p), p.Prime → 5 ≤ p → RealRays x → Bases x T → (used T).card ≤ 31 → T.Nonempty →
  Indep ℝ T → (∀ t ∈ T, c t ≠ 0) → (∀ v, rel T c v = 0) → ¬Profile T

/-- **057zzaq**: on at most 31 real rays the bases of an uncolourable list are independent over the field with two elements. -/
def FullBinary : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 31 → RealRays x → Bases x T → Uncolourable x T → Indep (ZMod 2) T

/-- The searches behind the comparison of ranks: 057zzam, 057zzap, 057zzau, 057zzav, 057zzax. -/
structure Searches : Prop where
  eighteen : EvenBases.OnePattern
  fourfold : EvenBases.NoFourfold
  twenties : Twenties
  ternary : SearchResult
  odd : OddSearch

/-! ### The statements -/

open scoped Classical in
/-- **The invariant factors** (section 4), for any list of triples (no geometry): in every Smith normal form of the row lattice the number of factors is the real rank, no factor is zero, and the rank over a field
`K` is the number of factors that are not zero in `K`. -/
def FactorCount : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Finset (Finset V)) (n : ℕ) (S : Module.Basis.SmithNormalForm (lattice T) V n), rowRank ℝ T = n ∧ (∀ i, S.a i ≠ 0) ∧
  ∀ (K : Type) [Field K], rowRank K T = (univ.filter fun i => (S.a i : K) ≠ 0).card

/-- **The integer right inverse** (section 4), for any list of triples: it exists if and only if the rows are independent over every prime field. -/
def RightInverse : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Finset (Finset V)), (∀ p : ℕ, p.Prime → Indep (ZMod p) T) ↔
  ∃ B : V → Finset V → ℤ, ∀ s ∈ T, ∀ t ∈ T, ∑ v ∈ s, B v t = if s = t then 1 else 0

/-- **The dodecahedral factor** (section 4): one factor 2, all others 1 (up to sign). -/
def DodecahedralFactor : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Finset (Finset V)), IsDodecahedral T → ∀ (n : ℕ) (S : Module.Basis.SmithNormalForm (lattice T) V n), n = 20 ∧
  ∃ i, |S.a i| = 2 ∧ ∀ j, j ≠ i → |S.a j| = 1

/-- **057zzau, section 1**: through 31 rays the rank over two elements is the real rank, except for the dodecahedron, where they are 19 and 20. -/
def BinaryRank : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 31 → RealRays x → Bases x T →
  (IsDodecahedral T → rowRank (ZMod 2) T = 19 ∧ rowRank ℝ T = 20) ∧ (¬IsDodecahedral T → rowRank (ZMod 2) T = rowRank ℝ T)

/-- **057zzau, section 1**: a real dependence on at most 31 rays is a multiple of the difference of two partitions. -/
def RealRelations : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), (used T).card ≤ 31 → RealRays x → Bases x T → ∀ c : Finset V → ℝ, (∀ v, rel T c v = 0) → (∃ t ∈ T, c t ≠ 0) →
  ∃ P ⊆ T, ∃ Q ⊆ T, Disjoint P Q ∧ used P = used Q ∧ (∀ v ∈ used P, mult P v = 1 ∧ mult Q v = 1) ∧ ∃ l : ℝ, ∀ t ∈ T, c t = l * ((if t ∈ P then 1 else 0) - if t ∈ Q then 1 else 0)

/-- **Section 3**: `c ≤ H - 3`, for any independent list with at least four high rays and a dependence without zero terms over some field of characteristic not two. -/
def ComponentBound : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (K : Type) [Field K] (c : Finset V → K), (2 : K) ≠ 0 → RealRays x → Bases x T → Indep ℝ T → (∀ t ∈ T, c t ≠ 0) →
  (∀ v, rel T c v = 0) → 4 ≤ (high T).card → comps T + 3 ≤ (high T).card

/-- **057zzax, first part of the theorem**: the rank over every odd prime is the real rank. -/
def OddRank : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), (used T).card ≤ 31 → RealRays x → Bases x T → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → rowRank (ZMod p) T = rowRank ℝ T

/-- **057zzax, second part**: in every Smith normal form all factors are 1 up to sign, except for the dodecahedron, which has exactly one 2. -/
def OneFactor : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 31 → RealRays x → Bases x T → ∀ (n : ℕ) (S : Module.Basis.SmithNormalForm (lattice T) V n),
  (IsDodecahedral T → ∃ i, |S.a i| = 2 ∧ ∀ j, j ≠ i → |S.a j| = 1) ∧ (¬IsDodecahedral T → ∀ i, |S.a i| = 1)

/-- **057zzax, third part**: an uncolourable list of bases on at most 31 real rays has an integer right inverse, and all integer totals are attained by integer values of the rays. -/
def IntegerValues : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 31 → RealRays x → Bases x T → Uncolourable x T →
  (∃ B : V → Finset V → ℤ, ∀ s ∈ T, ∀ t ∈ T, ∑ v ∈ s, B v t = if s = t then 1 else 0) ∧ ∀ g : Finset V → ℤ, ∃ u : V → ℤ, ∀ t ∈ T, ∑ v ∈ t, u v = g t

end IntegralRank
