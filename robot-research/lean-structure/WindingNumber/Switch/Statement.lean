/- Copied from the library SwitchCycles (M175, math-model 051m); only the namespace and the imports are changed. -/
import QuadrantSwitches.Statement
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Cycles of quadrant switches: definitions (math-model 051m)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

Part 1 is about finite directed multigraphs with costs, part 2 about a finite set of rays with colours in `ZMod m`, in
groups (no geometry), part 3 about rays of ℝ³ seen from a pole `p`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace WindingNumber

/-! ### 1. Directed multigraphs: walks, simple cycles, covers -/

section graph
variable {N A : Type}

/-- `l` is a directed walk from the vertex `u` to the vertex `v`; the arrow `a` goes from `s a` to `t a`. -/
def IsWalk (s t : A → N) : N → List A → N → Prop
  | u, [], v => u = v
  | u, a :: l, v => s a = u ∧ IsWalk s t (t a) l v

/-- **A simple cycle**: a closed walk with at least one arrow that starts from each vertex at most once.
(One arrow: a loop.  Two arrows: there and back, perhaps by parallel arrows.) -/
def IsCycle (s t : A → N) (l : List A) : Prop := l ≠ [] ∧ (l.map s).Nodup ∧ ∃ u, IsWalk s t u l u

/-- The cost of a list of arrows. -/
def cost (ℓ : A → ℤ) (l : List A) : ℤ := (l.map ℓ).sum

/-- The total cost of a list of cycles. -/
def totalCost (ℓ : A → ℤ) (L : List (List A)) : ℤ := (L.map (cost ℓ)).sum

/-- How often the cycles of the list `L` visit the vertex `g`. -/
noncomputable def visits (s : A → N) (L : List (List A)) (g : N) : ℕ := (L.map fun l => (l.map s).count g).sum

/-- **A cover of the demand `c`**: a list (with repetitions) of simple cycles that visit every `g` at least `c g` times. -/
def IsCover (s t : A → N) (c : N → ℕ) (L : List (List A)) : Prop := (∀ l ∈ L, IsCycle s t l) ∧ ∀ g, c g ≤ visits s L g

/-- The arrows together with one return loop at every vertex: sources, targets; the loop costs one. -/
def src (s : A → N) : A ⊕ N → N := Sum.elim s id
def tgt (t : A → N) : A ⊕ N → N := Sum.elim t id
def price (ℓ : A → ℤ) : A ⊕ N → ℤ := Sum.elim ℓ fun _ => 1

/-- **The dual**, the inequality (3): integers `h`, and `z` with values 0 and 1, with `h + z ≤ h + ℓ` along every arrow. -/
structure IsDual (s t : A → N) (ℓ : A → ℤ) (h z : N → ℤ) : Prop where
  zero_le : ∀ g, 0 ≤ z g
  le_one : ∀ g, z g ≤ 1
  arrow : ∀ a, h (t a) + z (t a) ≤ h (s a) + ℓ a

/-- **An integral circulation** with lower bounds `low`: conserved at every vertex. -/
structure IsCirculation [Fintype A] (s t : A → N) (low : A → ℤ) (f : A → ℤ) : Prop where
  low_le : ∀ a, low a ≤ f a
  conserved : ∀ v, ∑ a with t a = v, f a = ∑ a with s a = v, f a

end graph

/-! ### 2. Rays in groups with colours in `ZMod m` -/

section board
variable {R G : Type} {m : ℕ}

/-- The arrows: the ordered pairs of joined rays in different groups. -/
abbrev Arrow (grp : R → G) (adj : R → R → Prop) : Type := {e : R × R // adj e.1 e.2 ∧ grp e.1 ≠ grp e.2}

/-- The groups of the two ends. -/
def from' {grp : R → G} {adj : R → R → Prop} (e : Arrow grp adj) : G := grp e.1.1
def to' {grp : R → G} {adj : R → R → Prop} (e : Arrow grp adj) : G := grp e.1.2

/-- `ℓ(u, w) = D(u, w) - 1`, where `D` in `{0, …, m - 1}` is the difference of the colours. -/
def step (k : R → ZMod m) (u w : R) : ℤ := ((k w - k u).val : ℤ) - 1
def stepCost {grp : R → G} {adj : R → R → Prop} (k : R → ZMod m) (e : Arrow grp adj) : ℤ := step k e.1.1 e.1.2

/-- The number of bases of the list `T` that contain `u`. -/
noncomputable def times (T : Finset (Finset R)) (u : R) : ℕ := {t ∈ T | u ∈ t}.card

/-- `w_i` for the group `g`: the incidences of its rays of colour `i` with the bases of `T`. -/
noncomputable def wt [Fintype R] (grp : R → G) (k : R → ZMod m) (T : Finset (Finset R)) (g : G) (i : ZMod m) : ℕ :=
  ∑ u with grp u = g ∧ k u = i, times T u

/-- **The demand** `c(g) = ∑ (w_{i+1} - w_i)₊` (natural numbers: a negative difference counts as 0). -/
noncomputable def demand [Fintype R] [NeZero m] (grp : R → G) (k : R → ZMod m) (T : Finset (Finset R)) (g : G) : ℕ :=
  ∑ i, (wt grp k T g (i + 1) - wt grp k T g i)

/-- The colours after a shift by `h g` in every group `g`. -/
def shifted (grp : R → G) (k : R → ZMod m) (h : G → ℤ) (u : R) : ZMod m := k u - (h (grp u) : ZMod m)

/-- Joined rays have different colours. -/
def ProperOn (adj : R → R → Prop) (k : R → ZMod m) : Prop := ∀ u w, adj u w → k u ≠ k w

/-- **No shift helps**: after every shift of the groups that keeps the colours proper, every colour is missed by some
base of the list. -/
def Stuck (grp : R → G) (adj : R → R → Prop) (k : R → ZMod m) (T : Finset (Finset R)) : Prop :=
  ∀ h : G → ℤ, ProperOn adj (shifted grp k h) → ∀ j, ∃ t ∈ T, ∀ u ∈ t, shifted grp k h u ≠ j

end board

/-! ### 3. Rays seen from a pole -/

section space

/-- The horizontal projection, in the coordinates `a`, `b`, of the vector on the line of `y` that points to the side of the pole `p`. -/
noncomputable def proj (p a b y : E) : ℂ :=
  ⟨QuadrantSwitches.side p y * ⟪y, a⟫_ℝ, QuadrantSwitches.side p y * ⟪y, b⟫_ℝ⟩

/-- **The directed turn** `θ` in `[0, 2π)` about the pole, from the projection of `y` to that of `z`. -/
noncomputable def turn (p a b y z : E) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Complex.arg (proj p a b z) - Complex.arg (proj p a b y))

/-- The price of a step: `(θ - 90°) / 90°`. -/
noncomputable def edgePrice (p a b y z : E) : ℝ := (turn p a b y z - Real.pi / 2) / (Real.pi / 2)

/-- `ρ`: the height of `y` over the horizontal plane, divided by the length of the horizontal projection. -/
noncomputable def slope (p a b y : E) : ℝ := |⟪p, y⟫_ℝ| / ‖p‖ / ‖proj p a b y‖

/-- The angle modulo 90 degrees, in quarter turns: in `[0, 1)`. -/
noncomputable def phase (p a b y : E) : ℝ := Real.arctan (QuadrantSwitches.angle p a b y) / (Real.pi / 2)

variable {V : Type}

/-- The ordered pairs of consecutive members of a cyclic list. -/
def nexts (C : List V) : List (V × V) := C.zip (C.rotate 1)

/-- **A simple ring**: a cyclic list of different rays, each one joined to the next, the last one to the first.
(Two joined rays, there and back, also count.) -/
def IsRing (G : SimpleGraph V) (C : List V) : Prop := C ≠ [] ∧ C.Nodup ∧ ∀ e ∈ nexts C, G.Adj e.1 e.2

/-- The price of a ring: the sum of `(θ - 90°) / 90°` over its steps. -/
noncomputable def ringPrice (x : V → E) (p a b : E) (C : List V) : ℝ :=
  ((nexts C).map fun e => edgePrice p a b (x e.1) (x e.2)).sum

/-- The colour of a ray: its quadrant. -/
noncomputable def colour (x : V → E) (p a b : E) (u : V) : ZMod 4 := QuadrantSwitches.quadrant p a b (x u)

/-! The view from `p` when some rays are horizontal: the groups of 051l. -/

/-- The group of `u`, as a set of rays: `u` and the active rays in the same group (`QuadrantSwitches.SameGroup`: a common
horizontal neighbour, or horizontal neighbours perpendicular to each other). -/
def group (x : V → E) (p : E) (u : V) : Set V := {w | w = u ∨ QuadrantSwitches.SameGroup x p u w}

/-- Two active rays at a right angle. -/
def ActiveOrth (x : V → E) (p : E) (u w : V) : Prop :=
  QuadrantSwitches.Active x p u ∧ QuadrantSwitches.Active x p w ∧ Orth x u w

/-- The number of incidences of the group (a set of rays) with the untouched bases of the list `T`. -/
noncomputable def groupCount [Fintype V] (x : V → E) (T : Finset (Finset V)) (p : E) (g : Set V) : ℕ :=
  ∑ u with u ∈ g, QuadrantSwitches.mult x T p u

/-- The groups whose count is 1, 2, 3 or 5. -/
def positive [Fintype V] (x : V → E) (T : Finset (Finset V)) (p : E) : Set (Set V) :=
  {g | (∃ u, g = group x p u) ∧ groupCount x T p g ∈ ({1, 2, 3, 5} : Set ℕ)}

/-- The graph on the groups: joined if they are different and contain two active rays at a right angle. -/
def groupGraph (x : V → E) (p : E) : SimpleGraph (Set V) where
  Adj g g' := g ≠ g' ∧ ∃ u w, ActiveOrth x p u w ∧ group x p u = g ∧ group x p w = g'
  symm := ⟨fun g g' ⟨n, u, w, ⟨a, b, c⟩, e, e'⟩ => ⟨n.symm, w, u, ⟨b, a, by unfold Orth at *; rwa [real_inner_comm]⟩, e', e⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end space

end WindingNumber
