import ForcedProjections.Statement
import Mathlib.Data.Set.Card

/-!
# The matching partition through 30 rays: definitions (math-model 072c, 057zzw, 057zzx; problem 36)

Definitions only.  Theorems: `Critical.lean`, `Contacts.lean`, `Main.lean`; controls: `Examples.lean`; list of the axioms used: `Ax.lean`.

From `BowTies`: `IsRays x` (nonzero vectors on different lines), `Orth x v w` (right angle), `IsBase x T` (three rays pairwise at right
angles), `IsColouring x S c` (`c` is the set of the 1s: a part of `S`, no right angle in it, a member in every base inside `S`; all
right angles and all bases count).  From `FourAngles`: `ForcedOneIn x S v` (`v` is in `S` and is 1 in every colouring of `S`) and
`ExceptionalPartition` (see `ContactPartition` below).

The four named hypotheses, each a computer theorem of the math model, are `Sizes072c`, `AtMostThree057zzw`, `AtLeastSix057zzx`,
`ZeroPossible057zzg`.
-/

open TriangleRules BowTies FourAngles

namespace NoMatchingPartition

variable {V ι : Type}

/-- A **ray-critical** uncolourable system: different rays, no colouring, and a colouring after any one ray is deleted. -/
structure RayCritical (x : V → E) : Prop where
  rays : IsRays x
  uncolourable : ¬∃ c, IsColouring x Set.univ c
  deleted : ∀ v, ∃ c, IsColouring x {v}ᶜ c

/-- **The hypotheses of 072c on the groups** (`π v` is the group of `v`): at least two nonempty groups, every ray has at most one
neighbour outside its group, and any two groups have at most two right angles between them. -/
structure MatchingPartition (x : V → E) (π : V → ι) : Prop where
  two_groups : ∃ v w, π v ≠ π w
  one_outside : ∀ v w w', Orth x v w → Orth x v w' → π w ≠ π v → π w' ≠ π v → w = w'
  two_between : ∀ i j, i ≠ j → {e : V × V | π e.1 = i ∧ π e.2 = j ∧ Orth x e.1 e.2}.ncard ≤ 2

/-- **Hypothesis, 072c, only the sizes** (computer): a ray-critical system of at most 31 rays with such a partition has exactly three groups,
of sizes 3, 3, 24 or 3, 3, 25.  (The rest of the theorem of 072c is proved here: `contacts_of_sizes`, `forced_contacts`.) -/
def Sizes072c : Prop := ∀ {V ι : Type} [Fintype V] (x : V → E) (π : V → ι), RayCritical x → Fintype.card V ≤ 31 → MatchingPartition x π →
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (∀ v, π v = i ∨ π v = j ∨ π v = k) ∧ {v | π v = i}.ncard = 3 ∧ {v | π v = j}.ncard = 3 ∧
    ({v | π v = k}.ncard = 24 ∨ {v | π v = k}.ncard = 25)

/-- **Hypothesis, 057zzw** (computer): a colourable system of at most 24 different rays has at most three forced ones. -/
def AtMostThree057zzw : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsRays x → Fintype.card V ≤ 24 → (∃ c, IsColouring x Set.univ c) →
  {v | ForcedOneIn x Set.univ v}.ncard ≤ 3

/-- The geometric bases inside `S`, as sets of three rays. -/
def baseSets (x : V → E) (S : Set V) : Set (Set V) := {B | ∃ T : Fin 3 → V, IsBase x T ∧ (∀ i, T i ∈ S) ∧ B = Set.range T}

/-- **Hypothesis, 057zzx** (computer): in a colourable system of at most 25 different rays with four different forced ones every colouring has at
least six 1s, and there are at least eleven bases. -/
def AtLeastSix057zzx : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsRays x → Fintype.card V ≤ 25 → (∃ c, IsColouring x Set.univ c) →
  4 ≤ {v | ForcedOneIn x Set.univ v}.ncard → (∀ c, IsColouring x Set.univ c → 6 ≤ c.ncard) ∧ 11 ≤ (baseSets x Set.univ).ncard

/-- **Hypothesis, 057zzg** (computer; used only for repeated contacts): in a system of at most 23 different rays every ray is 0 in some
colouring. -/
def ZeroPossible057zzg : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsRays x → Fintype.card V ≤ 23 → ∀ v, ∃ c, IsColouring x Set.univ c ∧ v ∉ c

/-- **The three groups with their right angles, the contacts possibly repeated**: the big group `S` and two bases `f = (x,u,v)`, `g = (y,w,z)`;
`x ⟂ y` is the only right angle between the bases; `x`, `y` have none with `S`; and `p, q, s, t` are the only neighbours in `S` of
`u, v, w, z`.  Not demanded: that `p, q, s, t` are different, or that they are forced. -/
structure ContactPartition (x : V → E) (S : Set V) (f g : Fin 3 → V) (p q s t : V) : Prop where
  cover : ∀ v, v ∈ S ∨ (∃ i, v = f i) ∨ ∃ i, v = g i
  f_out : ∀ i, f i ∉ S
  g_out : ∀ i, g i ∉ S
  f_inj : Function.Injective f
  g_inj : Function.Injective g
  apart : ∀ i j, f i ≠ g j
  f_base : IsBase x f
  g_base : IsBase x g
  one_edge : ∀ i j, Orth x (f i) (g j) ↔ i = 0 ∧ j = 0
  x_free : ∀ a ∈ S, ¬Orth x a (f 0)
  y_free : ∀ a ∈ S, ¬Orth x a (g 0)
  u : p ∈ S ∧ ∀ a ∈ S, Orth x a (f 1) ↔ a = p
  v : q ∈ S ∧ ∀ a ∈ S, Orth x a (f 2) ↔ a = q
  w : s ∈ S ∧ ∀ a ∈ S, Orth x a (g 1) ↔ a = s
  z : t ∈ S ∧ ∀ a ∈ S, Orth x a (g 2) ↔ a = t

/-- The four contacts are different rays. -/
def FourDifferent (p q s t : V) : Prop := p ≠ q ∧ p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t ∧ s ≠ t

end NoMatchingPartition
