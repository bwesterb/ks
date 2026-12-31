import UnreachedComponent.General
import SevenApart.Four

/-!
# Only two exceptions to reconstruction by the selection alone: definitions (math-model 064e)

Definitions only.  Theorems: `Main.lean`; at any order: `General.lean`; controls: `Examples.lean`, `Peres.lean`.

From earlier libraries: `E` (Euclidean 3-space); `OneCut.RayCritical x` (nonzero vectors on different lines, no colouring, and a colouring as soon as any one ray is
deleted); `orthGraph x` (all right angles; its triangles are the bases); `OneFailure.IsOneFailure G S F` (`S` is independent and meets every base except `F`);
`SevenPairs.reached x S` (the closure of `S`); `IslandField.Positive x S` (`S` can be oriented with all mutual inner products positive, as on an island);
`UnreachedComponent.outside x S` (the rays not reached, `O` in the text); `UnreachedComponent.ColoursOn G Y c` (`c` is a colouring of the rays in `Y`);
`ForcesOne G Y u` (every colouring of `Y` contains `u`).
-/

open TriangleRules OneFailure

namespace TwoExceptions

open UnreachedComponent

variable {V : Type}

/-- All bases (triangles) of a graph. -/
def triangles (G : SimpleGraph V) : Set (Finset V) := {t | G.IsNClique 3 t}

/-! ### The two exceptions -/

/-- **First exception**: exactly `F` is not reached.  Each ray of `F` lies in no other base and has degree three; the three neighbours outside `F` are different rays of `S`,
and each is forced to one by the rays that are reached. -/
def JustF (x : V → E) (S : Set V) (F : Fin 3 → V) : Prop :=
  outside x S = Set.range F ∧ (∀ i, mult (orthGraph x) (F i) = 1) ∧ (∀ i, {w | (orthGraph x).Adj (F i) w}.ncard = 3) ∧
    ∃ u : Fin 3 → V, Function.Injective u ∧
      ∀ i, u i ∈ S ∧ {w | (orthGraph x).Adj (F i) w} = insert (u i) {w | ∃ j, j ≠ i ∧ F j = w} ∧ ForcesOne (orthGraph x) (SevenPairs.reached x S) (u i)

/-- **Second exception**: thirty rays, fourteen bases.  Not reached: `F` and four rays that make a pentagon at one of its rays (exactly these right angles).  Each ray of `F`
lies in no other base, two of them have degree three; the 23 rays that are reached contain eleven bases and force two different rays of `S` to one. -/
def WithPentagon [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V) : Prop :=
  Fintype.card V = 30 ∧ (Cutting.bases x).card = 14 ∧ Exactly (orthGraph x) (outside x S) (Set.range F) 7 pentagon ∧
    (∀ i, mult (orthGraph x) (F i) = 1) ∧ (∃ i j, i ≠ j ∧ {w | (orthGraph x).Adj (F i) w}.ncard = 3 ∧ {w | (orthGraph x).Adj (F j) w}.ncard = 3) ∧
    (SevenPairs.reached x S).ncard = 23 ∧ (inside x (SevenPairs.reached x S)).card = 11 ∧
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ForcesOne (orthGraph x) (SevenPairs.reached x S) u ∧ ForcesOne (orthGraph x) (SevenPairs.reached x S) v

/-! ### Signs, without geometry -/

/-- **The sign equations can be solved** (064c, section 3).  `σ p q` stands for the sign of the inner product of `p` and `q`, `D x y p` for the sign of `det (x, y, p)`.
Only right angles that are present are used: for a path `p, x, y, q` (`p = q` allowed) `σ p q = - D x y p * D y x q`. -/
def SignsFit (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ (σ : V → V → ℤˣ) (D : V → V → V → ℤˣ), (∀ p q, σ p q = σ q p) ∧ (∀ p, σ p p = 1) ∧ (∀ p ∈ S, ∀ q ∈ S, σ p q = 1) ∧
    (∀ x y p, G.Adj x y → G.Adj x p → y ≠ p → D x p y = -D x y p) ∧
    (∀ x y p, G.Adj x y → G.Adj x p → G.Adj y p → D y p x = D x y p) ∧
    ∀ p x y q, G.Adj p x → G.Adj x y → G.Adj y q → p ≠ y → q ≠ x → σ p q = -(D x y p * D y x q)

/-! ### The configuration of sections 1 to 3, as a graph -/

/-- **The graph when `O` is not reached** (section 1).  `G`: any graph; `S`, `F` as above; `O`: the vertices not reached, `R` is its complement; `μ v`: the partner of `v ∈ O`
(`μ v = v`: none, only for members of `F`); `β v`: the only neighbour of `v ∈ O` in `R` (*blocker*, *normal*, *label*).  No geometry; nothing depends on the size. -/
structure Sides (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V) : Prop where
  /-- `S` is independent and meets every base except `F` -/
  one : IsOneFailure G S F
  square : SevenApart.NoSquare G
  /-- every ray lies in a base and has three neighbours -/
  inBase : ∀ v, InBase G v
  degree : ∀ v a b, ∃ w, G.Adj v w ∧ w ≠ a ∧ w ≠ b
  /-- the graph on `O` with its pairs (064c, section 1) -/
  outer : Outer G O (Set.range F) μ
  /-- `O` is connected -/
  conn : (G.induce O).Preconnected
  /-- the only right angle of `v ∈ O` to `R` is the one to `β v ∈ S` -/
  label : ∀ v ∈ O, β v ∈ S ∧ β v ∉ O ∧ G.Adj v (β v) ∧ ∀ r ∉ O, G.Adj v r → r = β v
  mate : ∀ v ∈ O, β (μ v) = β v
  /-- the rays of `S` are reached -/
  sel : ∀ s ∈ S, s ∉ O
  /-- the blockers of the three axes are different, each in a base inside `R` -/
  axes_ne : ∀ i j, i ≠ j → β (F i) ≠ β (F j)
  axes_in : ∀ i, ∃ y z, y ∉ O ∧ z ∉ O ∧ Base G (β (F i)) y z
  /-- a ray of `R` in no base inside `R` belongs to `S` and is the normal of a pair that contains no axis -/
  loose : ∀ r ∉ O, (∀ y z, y ∉ O → z ∉ O → ¬Base G r y z) → r ∈ S ∧ ∃ v ∈ O, v ∉ Set.range F ∧ μ v ∉ Set.range F ∧ β v = r

/-- **Every repair is blocked** (section 3): for a colouring `c` of `R`, a set `T ⊆ O` that contains an axis and a member of every pair whose normal is zero, all with blocker
zero, contains a right angle.  (Otherwise `c ∪ T` would be a colouring.) -/
def Blocked (G : SimpleGraph V) (O : Set V) (F : Fin 3 → V) (μ β : V → V) : Prop :=
  ∀ c, ColoursOn G Oᶜ c → ∀ T ⊆ O, (∀ t ∈ T, β t ∉ c) → (∃ i, F i ∈ T) → (∀ v ∈ O, μ v ≠ v → β v ∉ c → v ∈ T ∨ μ v ∈ T) → ∃ v ∈ T, ∃ w ∈ T, G.Adj v w

/-- **The configuration of sections 1 to 3**: everything the search may use except the signs. -/
structure Unsigned (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V) : Prop extends Sides G S O F μ β where
  /-- at least four selected rays, at least eight rays reached (064) -/
  four : 4 ≤ S.ncard
  eight : 8 ≤ Oᶜ.ncard
  /-- a ray lies in at most `T - 9` bases (027c) -/
  mult : ∀ v, mult G v + 9 ≤ (triangles G).ncard
  /-- a colouring of `R` in which the blocker of some axis is zero gives zero to at least three labels (064d, section 2) -/
  lost : ∀ c, ColoursOn G Oᶜ c → (∃ i, β (F i) ∉ c) → 3 ≤ {s | (∃ v ∈ O, β v = s) ∧ s ∉ c}.ncard
  /-- if the blockers of two axes are zero, at least four pairs have a normal that is zero (a pair is two members of this set) -/
  active : ∀ c, ColoursOn G Oᶜ c → (∃ i j, i ≠ j ∧ β (F i) ∉ c ∧ β (F j) ∉ c) → 8 ≤ {v | v ∈ O ∧ μ v ≠ v ∧ β v ∉ c}.ncard
  blocked : Blocked G O F μ β

/-- The configuration with the sign equations.  Still a statement about a graph alone. -/
structure Config (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V) : Prop extends Unsigned G S O F μ β where
  /-- the signs, those between rays of `S` all positive -/
  signs : SignsFit G S

/-- **Each ray of `S` can be selected** in a colouring of `R` that leaves the blocker of some axis at zero (that is, in a colouring of `R ∪ F`). -/
def Selectable (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (β : V → V) : Prop :=
  ∀ s ∈ S, ∃ c, ColoursOn G Oᶜ c ∧ s ∈ c ∧ ∃ i, β (F i) ∉ c

/-! ### What is not proved here -/

/-- **The search of 064e** (`supports.hpp`, `larger.cpp`): *no finite graph* on at most thirty vertices with at most fourteen triangles is a configuration with at least
fifteen vertices in `O`.  A statement about finitely many finite graphs; no vectors occur in it. -/
def LargeSearch : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Fintype.card V ≤ 30 → (triangles G).ncard ≤ 14 →
    Config G S O F μ β → Selectable G S O F β → ¬15 ≤ O.ncard

/-- **The search of 064d** in the same form (`component.cpp`, `inside.cpp`, `join.py`): the same for thirteen and fourteen vertices. -/
def MiddleSearch : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S O : Set V) (F : Fin 3 → V) (μ β : V → V), Fintype.card V ≤ 30 → (triangles G).ncard ≤ 14 →
    Config G S O F μ β → Selectable G S O F β → O.ncard ≠ 13 ∧ O.ncard ≠ 14

/-- **The theorem of 064d**, exactly: at most thirty rays and fourteen bases: the number of rays not reached is not 13 and not 14. -/
def ThirteenFourteen : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V), OneCut.RayCritical x → Fintype.card V ≤ 30 → (Cutting.bases x).card ≤ 14 →
    IsOneFailure (orthGraph x) S F → IslandField.Positive x S → (outside x S).ncard ≠ 13 ∧ (outside x S).ncard ≠ 14

end TwoExceptions
