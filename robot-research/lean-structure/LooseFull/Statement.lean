import CommonMate.Statement
import OneCut.Statement
import LooseFull.Graph

/-!
# At most two loose bases, and full bases are disjoint, at thirteen: statements (094, 094b)

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines without a
colouring; `OneCut.RayCritical x`: `IsKS x`, and without any single ray there is a colouring;
`orthGraph x`: the graph of ALL right angles; `bases G`: ALL its triangles; `mul G v`: the number of
bases through `v`; `Extra G v w`: a right angle in no base; `extraDeg G v`: the number of extra
neighbours.  From `Graph.lean`: `prof` (profile), `IsMax` (a full vertex with a greatest profile),
`numLoose` (number of isolated vertices).
-/

open Classical Finset TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra extraDeg)
open OneCut (RayCritical)
namespace LooseFull

variable {V : Type} [Fintype V]

/-- **A flat family**: 29 different rays without a colouring, exactly thirteen bases, every ray in one
or two of them. -/
structure Flat (x : V → E) : Prop where
  ks : IsKS x
  order : Fintype.card V = 29
  thirteen : (bases (orthGraph x)).card = 13
  once_or_twice : ∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2

/-- The bases as a type. -/
abbrev Bas (G : SimpleGraph V) : Type := {t : Finset V // t ∈ bases G}

/-- **The graph of the bases**: two of them are joined if they share a ray. -/
def bg (G : SimpleGraph V) : SimpleGraph (Bas G) where
  Adj s t := s ≠ t ∧ ∃ v, v ∈ s.1 ∧ v ∈ t.1
  symm := ⟨fun _ _ ⟨h, v, a, b⟩ => ⟨h.symm, v, b, a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All rays of `t` occur once. -/
def Loose (G : SimpleGraph V) (t : Finset V) : Prop := ∀ v ∈ t, mul G v = 1

/-- All rays of `t` occur twice. -/
def Full (G : SimpleGraph V) (t : Finset V) : Prop := ∀ v ∈ t, mul G v = 2

/-- **`s(F)`**, the sides of `F`: bases that avoid `F` and have a ray at a right angle to a ray of `F`. -/
noncomputable def sides (G : SimpleGraph V) (F : Finset V) : Finset (Finset V) :=
  (bases G).filter fun t => Disjoint t F ∧ ∃ q ∈ F, ∃ p ∈ t, G.Adj q p

/-- **`k(v)`**: the number of bases without `v` that contain a neighbour of `v`. -/
noncomputable def kk (G : SimpleGraph V) (v : V) : ℕ :=
  ((bases G).filter fun t => v ∉ t ∧ ∃ h ∈ t, G.Adj v h).card

/-! ### The theorems -/

/-- **094, part 1**. -/
def AtMostTwoLoose : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x →
  ((bases (orthGraph x)).filter fun t => Loose (orthGraph x) t).card ≤ 2

/-- **094, part 2**: no full base meets two other full bases. -/
def NoFullMeetsTwo : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ F A B,
  F ∈ bases (orthGraph x) → A ∈ bases (orthGraph x) → B ∈ bases (orthGraph x) → F ≠ A → F ≠ B → A ≠ B →
    Full (orthGraph x) F → Full (orthGraph x) A → Full (orthGraph x) B →
    ¬Disjoint F A → ¬Disjoint F B → False

/-- **094b**: different full bases have no common ray. -/
def FullDisjoint : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ A B,
  A ∈ bases (orthGraph x) → B ∈ bases (orthGraph x) → A ≠ B → Full (orthGraph x) A →
    Full (orthGraph x) B → Disjoint A B

/-! ### Hypotheses: earlier results -/

/-- **087g**: every family of at most 29 rays without a colouring has at least thirteen bases. -/
def ThirteenBases : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 29 →
  13 ≤ (bases (orthGraph x)).card

/-- The cost of a ray with `m` extra neighbours in 046f (1): in one base `A m - 129284 (m-2)⁺`; in two
bases, each with one other shared ray (code 11), `2A` or 535000 for `m = 0, 1`; `A = 155524`. -/
noncomputable def price (G : SimpleGraph V) (v : V) : ℤ :=
  if mul G v = 1 then 155524 * (extraDeg G v : ℤ) - 129284 * ((extraDeg G v - 2 : ℕ) : ℤ)
  else if extraDeg G v = 0 then 2 * 155524 else 535000

/-- **046f (1), the instance that is used**: a ray-critical family, every ray in one or two bases, every
ray in two bases has exactly one shared mate in each of them and at most one extra neighbour.  The
savings `D ≥ 0` of the text are left out. -/
def Cost046f : Prop := ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x →
  (∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2) →
  (∀ v, mul (orthGraph x) v = 2 → extraDeg (orthGraph x) v ≤ 1 ∧ ∀ t ∈ bases (orthGraph x), v ∈ t →
    (t.filter fun w => w ≠ v ∧ mul (orthGraph x) w = 2).card = 1) →
  10000000 ≤ ∑ v, price (orthGraph x) v

/-! ### Hypotheses: the runs -/

/-- **A run with a full root** of profile `p` that is a greatest one, for the numbers of loose bases in
`L`: there is no such family.  (The table says that no record survives; that the records cover all
families is §§3-4 of 094 and is part of this hypothesis.) -/
def NoRoot (p : List ℕ) (L : ℕ → Prop) : Prop := ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x →
  Flat x → ∀ F, IsMax (bg (orthGraph x)) F → prof (bg (orthGraph x)) F = p →
    L (numLoose (bg (orthGraph x))) → False

/-- **A run with a full root** of profile `p` while a greatest profile is `q`, at most two loose bases. -/
def NoRootBelow (p q : List ℕ) : Prop := ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x →
  Flat x → ∀ F F', (bg (orthGraph x)).degree F = 3 → prof (bg (orthGraph x)) F = p →
    IsMax (bg (orthGraph x)) F' → prof (bg (orthGraph x)) F' = q →
    numLoose (bg (orthGraph x)) < 3 → False

/-- **The run `cycles`**: three loose bases, all others with two shared rays; the root `F` has at least
five sides, and no base with two shared rays has more sides than `F`. -/
def NoCycles : Prop := ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → Flat x →
  (∀ B, (bg (orthGraph x)).degree B = 0 ∨ (bg (orthGraph x)).degree B = 2) →
  numLoose (bg (orthGraph x)) = 3 → ∀ F, (bg (orthGraph x)).degree F = 2 →
    5 ≤ (sides (orthGraph x) F.1).card →
    (∀ B, (bg (orthGraph x)).degree B = 2 → (sides (orthGraph x) B.1).card ≤ (sides (orthGraph x) F.1).card) →
    (∀ B, (bg (orthGraph x)).degree B = 2 →
      ∑ v ∈ B.1, kk (orthGraph x) v ≤ 4 + (sides (orthGraph x) F.1).card) → False

/-- **The nine runs of 094 §5.** -/
structure Runs094 : Prop where
  r011 : NoRoot [0,1,1] (3 ≤ ·)
  r012 : NoRoot [0,1,2] (3 ≤ ·)
  r111 : NoRoot [1,1,1] (3 ≤ ·)
  r112 : NoRoot [1,1,2] (3 ≤ ·)
  r022 : NoRoot [0,2,2] fun _ => True
  r122 : NoRoot [1,2,2] fun _ => True
  r222 : NoRoot [2,2,2] fun _ => True
  second : NoRootBelow [0,2,2] [1,1,2]
  cycles : NoCycles

/-- **The five runs of 094b §2.** -/
structure Runs094b : Prop where
  r002 : NoRoot [0,0,2] fun _ => True
  r012 : NoRoot [0,1,2] fun _ => True
  r112 : NoRoot [1,1,2] fun _ => True
  below : ∀ p ∈ [[0,0,2],[0,1,2]], ∀ q ∈ [[0,1,1],[1,1,1]], NoRootBelow p q

end LooseFull
