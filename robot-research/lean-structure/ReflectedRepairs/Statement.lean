import EndpointCaps.Statement
import TwoWinners.Statement
import FlatBudget.Share

/-!
# Recovering a private ray by reflecting the winning direction: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 046 (`winner-backup/046-reflected-repairs.md`), by another model.

`G` is a graph (joined = at a right angle; it need not contain all right angles of the rays), `T` a finite
list of bases, triangles of `G`.  From other libraries: `Position G x` (nonzero vectors of 3-space, joined vertices
orthogonal; different vertices may lie on one line, which the text does not allow), `GraphUncolourable G T` (every set
of vertices without two joined ones misses some `t ∈ T`); from `NoFourfold`: `through T v` (the bases through `v`), `Covered T v`
(in a base), `Shared T v` (in two or more: a *centre*), `Extra G T v u` (joined, in no common base); from
`FlatBudget`: `Flat T` (every ray in at most two bases), `Linear T` (two
bases have at most one common ray; automatic when different vertices lie on different lines), `sharedIn T t` (the centres in the base `t`),
`extraGraph G T` (the extra pairs), `numExtra G T` (`E`), `numPairs T` (`W`), `numShared T` (`w`);
`EndpointCaps.imbalance T` (`D`); `TwoWinners.Winner f t v` (`v` is the strongest ray of `t`);
`TakeOver.share p v = ⟪p, v⟫² / ‖v‖²`; `PatternRule.dir`: the uniform probability measure on directions;
`Polygon.Frame a b c`: orthonormal; `StarBases.refl a`: the reflection in the plane orthogonal to `a`.

A covered ray that is not a centre is called *private*.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ReflectedRepairs

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open FlatBudget (Flat Linear extraGraph numExtra numPairs numShared sharedIn)
open EndpointCaps (imbalance)
open TwoWinners (Winner Separate)
open TakeOver (share Position)
open Polygon (Frame)
open StarBases (refl)

/-! ### 1. Counting -/

section Graph
variable {V : Type} [Fintype V]

/-- `m`: the number of extra neighbours of `v`. -/
noncomputable def ex (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) : ℕ :=
  (Finset.univ.filter ((extraGraph G T).Adj v)).card

/-- The number of centre mates of `v` in the base `t`. -/
noncomputable def cm {V : Type} (T : Finset (Finset V)) (t : Finset V) (v : V) : ℕ := ((sharedIn T t).erase v).card

/-- `v` is a centre of type `a b`: it lies in exactly two bases, with `a` and `b` centre mates. -/
def OfType {V : Type} (T : Finset (Finset V)) (v : V) (a b : ℕ) : Prop :=
  ∃ s t, s ≠ t ∧ through T v = {s, t} ∧ cm T s v = a ∧ cm T t v = b

/-- `c_ab`: the number of centres of type `a b`. -/
noncomputable def cen (T : Finset (Finset V)) (a b : ℕ) : ℕ := (Finset.univ.filter fun v => OfType T v a b).card

/-- The private rays: in exactly one base (when every ray is in at most two). -/
noncomputable def priv (T : Finset (Finset V)) : Finset V := Finset.univ.filter fun v => Covered T v ∧ ¬Shared T v

/-- `p₁`: the number of private rays with exactly one extra neighbour. -/
noncomputable def pOne (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ := ((priv T).filter fun v => ex G T v = 1).card

/-- `H = ∑ (m - 2)₊` over the private rays. -/
noncomputable def surplus (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ := ∑ v ∈ priv T, (ex G T v - 2)

/-- **Ray criticality**: without any one covered ray `v` and the bases through it there is a colouring. -/
def RayCritical (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  ∀ v, Covered T v → ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ v → b ≠ v → ¬G.Adj a b) ∧ ∀ t ∈ T, v ∉ t → ∃ a ∈ t, a ∈ c

/-- `c` is replaced: it wins exactly one member `t`, and `t` has another available vertex. -/
def Replaced {V α : Type} [LT α] (T : Finset (Finset V)) (f : V → α) (Av : V → Prop) (c : V) : Prop :=
  ∃ t ∈ T, Winner f t c ∧ (∀ s ∈ T, Winner f s c → s = t) ∧ ∃ y ∈ t, y ≠ c ∧ Av y

end Graph

/-! ### 2. The tables, in units of `10⁻⁷` -/

/-- `V(m)`: the cost of a private ray with `m` extra neighbours. -/
def vv (m : ℕ) : ℕ := 155524 * min m 2 + 26240 * (m - 2)

/-- `U`: the cost of a centre of type `a b` (`a ≥ b`) with `m` extra neighbours. -/
def uu : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 1 => 234938
  | 0, 0, 2 => 469875
  | 0, 0, 3 => 562925
  | 1, 0, 1 => 382500
  | 1, 0, 2 => 545985
  | 1, 1, 1 => 535000
  | a, b, m => (m + a + b) * 155524

/-- `U⁺`: `U`, and `R/2 = 35500` more at type `1 0` with `m = 0`. -/
def uplus (a b m : ℕ) : ℕ := uu a b m + if a = 1 ∧ b = 0 ∧ m = 0 then 35500 else 0

/-- `K_ab` in (3), for `h = 155524 + r`. -/
noncomputable def kk (r : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 469875 - 2 * (155524 + r)
  | 1, 0 => max (382500 - (155524 + r)) (545985 - 2 * (155524 + r))
  | 1, 1 => max 311048 (535000 - (155524 + r))
  | a, b => (a + b) * 155524

/-! ### 3. The main theorems -/

/-- **Inequality (2) of 046.**  In units of `10⁻⁷`, the private rays pay `V(m) - 71000 [m = 1]`, the centres `U⁺`;
in sum at least 1. -/
def LocalTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    Position G x → (∀ t ∈ T, G.IsNClique 3 t) → Linear T → Flat T → GraphUncolourable G T →
    ∀ a b : V → ℕ, (∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) →
    10 ^ 7 + 71000 * pOne G T ≤ ∑ v ∈ priv T, vv (ex G T v) + ∑ v with Shared T v, uplus (a v) (b v) (ex G T v)

/-- **Inequality (1) of 046.** -/
def MainTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    Position G x → (∀ t ∈ T, G.IsNClique 3 t) → Linear T → Flat T → GraphUncolourable G T →
    10 ^ 7 + 71000 * pOne G T + 129284 * surplus G T + 13 * cen T 0 0 + 7 * cen T 1 0 + 10992 * cen T 1 1 +
      39710 * imbalance T ≤ 311048 * numExtra G T + 231628 * numPairs T + 158840 * numShared T

/-- **Inequality (3) of 046**, for ray-critical systems, `0 ≤ r ≤ 71000`, `h = 155524 + r`. -/
def CriticalTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    Position G x → (∀ t ∈ T, G.IsNClique 3 t) → Linear T → Flat T → GraphUncolourable G T → RayCritical G T →
    ∀ r : ℝ, 0 ≤ r → r ≤ 71000 →
    10 ^ 7 + 2 * r * (priv T).card ≤ 2 * (155524 + r) * numExtra G T + kk r 0 0 * cen T 0 0 + kk r 1 0 * cen T 1 0 +
      kk r 1 1 * cen T 1 1 + kk r 2 0 * cen T 2 0 + kk r 2 1 * cen T 2 1 + kk r 2 2 * cen T 2 2

/-- **Simultaneous replacements** (046, section 1, for any order and any available vertices).  `T` a list of
non-empty cliques, `f` a strength without ties between joined vertices, no colouring.  `Av`: the available vertices;
each lies in at most one member, and a neighbour of it outside its member neither wins a member nor is available.
Then two members have joined winners `a`, `b`, each outside the other member, that are *not replaced*: a winner is
replaced if it wins exactly one member and there is another available vertex in it.  If the list is `Separate` (a vertex
outside a member is joined to at most one vertex of it), the two members are disjoint. -/
def ReplacementTheorem : Prop :=
  ∀ {V α : Type} [Finite V] [LinearOrder α] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α) (Av : V → Prop),
    (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → (∀ v u, G.Adj v u → f v ≠ f u) → GraphUncolourable G T →
    (∀ v, Av v → ∀ s ∈ T, ∀ t ∈ T, v ∈ s → v ∈ t → s = t) →
    (∀ v z, Av v → G.Adj v z → (∀ t ∈ T, v ∈ t → z ∉ t) → ¬Av z ∧ ∀ t ∈ T, ¬Winner f t z) →
    ∃ A ∈ T, ∃ B ∈ T, ∃ a b, Winner f A a ∧ Winner f B b ∧ G.Adj a b ∧ a ∉ B ∧ b ∉ A ∧ (Separate G T → Disjoint A B) ∧
      ∀ c, c = a ∨ c = b → ¬Replaced T f Av c

/-! ### 4. The estimates on the sphere -/

/-- `a` wins the base `a b c` and the ray `y` beats it. -/
def Lost (a b c y : E) : Set E := {p | (share p b < share p a ∧ share p c < share p a) ∧ share p a < share p y}

/-- At the direction `p` the extra neighbour `z` of `v` does not stand in the way of `v`: (4) of 046. -/
def Clear (v z p : E) : Prop := 3 * share p z < ‖p‖ ^ 2 ∧ share p z < share p v

/-- Bad directions: neither `p` nor its mirror image in the plane orthogonal to `a` is clear.  (In 046:
`M ≥ min (1/√3, b)`; one direction of this, where `a` wins, is `bad_height` in `Bad.lean`; only it is needed.) -/
def BadDir (a v z : E) : Set E := {p | ¬Clear v z p ∧ ¬Clear v z (refl a p)}

/-- The sets of 046 for a base `x, v, w` (unit vectors) and the only extra neighbour `z` of `v`:
`d = A - L`, where `L` is the share of `Lost v x w z`. -/
noncomputable def dd (x v w z : E) : ℝ := 155524 - 10 ^ 7 * PatternRule.dir.real (Lost v x w z)

/-- **The reflection estimates (6) of 046**, for all positions (proved in `Estimates.lean`). -/
def ReflectionBounds : Prop :=
  ∀ x v w z : E, Frame x v w → ‖z‖ = 1 → ⟪v, z⟫_ℝ = 0 →
    (∀ y, ‖y‖ = 1 → ⟪x, y⟫_ℝ = 0 →
      10 ^ 7 * PatternRule.dir.real (Lost x v w y ∩ BadDir x v z) ≤ dd x v w z + 25000 ∧
      (dd x v w z < 71000 →
        10 ^ 7 * PatternRule.dir.real (Lost x v w y ∩ BadDir x v z) ≤ dd x v w z + 400)) ∧
    (dd x v w z < 71000 → 10 ^ 7 * PatternRule.dir.real
      ({p | (share p v < share p x ∧ share p w < share p x) ∧ 2 * share p x ≤ ‖p‖ ^ 2} ∩ BadDir x v z) ≤
        2 * dd x v w z + 160000)

/-- **The two centre bounds of 046, section 5**: a ray `a` in two bases `B 0`, `B 1` (each given by the two other
rays), with one free blocker and one mate, or one mate in each base, as further blockers. -/
def CentreBounds : Prop :=
  (∀ (a : E) (B : Fin 2 → E × E) (U : Fin 2 → E), FlatBudget.Around a B U → U 0 = (B 0).1 →
    PatternRule.dir.real (FlatBudget.LS a B U) ≤ 382500 / 10 ^ 7) ∧
  ∀ (a : E) (B : Fin 2 → E × E) (U : Fin 3 → E), FlatBudget.Around a B U → U 0 = (B 0).1 → U 1 = (B 1).1 →
    PatternRule.dir.real (FlatBudget.LS a B U) ≤ 535000 / 10 ^ 7

end ReflectedRepairs
