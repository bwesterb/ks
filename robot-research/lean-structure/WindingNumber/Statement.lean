import WindingNumber.Switch.Statement
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Counting extra visits as well as turns: definitions (math-model 051n)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

Rings are cyclic lists of different vertices (`IsRing`, in `Switch/Statement.lean`): each one is joined to the next, the last one to the first;
two joined vertices, there and back, are a ring.  `nexts C` is the list of the steps (ordered pairs) of the cyclic list `C`.
All turns are counted in the positive direction; in this file they are measured in full turns (1 = 360 degrees).
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace WindingNumber

variable {V : Type}

/-- The sum of `q` over the steps of the cyclic list `C`. -/
def along {M : Type} [AddCommMonoid M] (q : V → V → M) (C : List V) : M := ((nexts C).map fun e => q e.1 e.2).sum

/-- The sum of `q` over all steps of a list of rings. -/
def total {M : Type} [AddCommMonoid M] (q : V → V → M) (L : List (List V)) : M := (L.map (along q)).sum

/-- How often the rings of the list `L` visit `u`. -/
noncomputable def ringVisits (L : List (List V)) (u : V) : ℕ := (L.map fun C => C.count u).sum

/-- **A cover of the weight `r`**: a list (with repetitions) of simple rings of `G` that visit every `u` at least `r u` times. -/
def RingCover (G : SimpleGraph V) (r : V → ℕ) (L : List (List V)) : Prop := (∀ C ∈ L, IsRing G C) ∧ ∀ u, r u ≤ ringVisits L u

/-- The turn in the positive direction from the place of `u` to the place of `w`, in `[0, 1)`; `α u` is the angle of `u` in full turns
(any real number; whole numbers do not matter). -/
noncomputable def turnFrac (α : V → ℝ) (u w : V) : ℝ := Int.fract (α w - α u)

/-- **The winding number** of a ring: the sum of its positive turns, in full turns. -/
noncomputable def winding (α : V → ℝ) (C : List V) : ℝ := along (turnFrac α) C

/-- The winding number of a cyclic order that is given by a linear order after a cut: a step costs one if it crosses the cut. -/
noncomputable def crossing {K : Type} [LinearOrder K] (o : V → K) (u w : V) : ℤ := if o w < o u then 1 else 0

/-- **The dual**: integers `h` and `s ≥ 0` with `h b + s b ≤ h a + q a b` for every step `a → b` of the graph. -/
structure IsPotential (G : SimpleGraph V) (q : V → V → ℤ) (h s : V → ℤ) : Prop where
  nonneg : ∀ a, 0 ≤ s a
  step_le : ∀ a b, G.Adj a b → h b + s b ≤ h a + q a b

/-- **An integral circulation** on the steps of `G` that passes through every `u` at least `r u` times. -/
structure IsFlow [Fintype V] (G : SimpleGraph V) (r : V → ℕ) (f : V → V → ℕ) : Prop where
  support : ∀ u w, f u w ≠ 0 → G.Adj u w
  conserved : ∀ u, ∑ w, f w u = ∑ w, f u w
  weight_le : ∀ u, r u ≤ ∑ w, f u w

/-- The number of members of the list `T` that contain `u`, each `t` counted `m t` times. -/
noncomputable def weighted (T : Finset (Finset V)) (m : Finset V → ℕ) (u : V) : ℕ := ∑ t ∈ T with u ∈ t, m t

/-! ### Groups of rays with `m` slots each

`R` is a finite set of rays, `A` the graph of the right angles that count, `grp` the group of a ray, `k` its colour in `ZMod m` (for `m = 4`: its
quadrant), `T` a list of sets of pairwise joined rays, `Γ` the finite set of the groups in use, `φ g` the common angle of the group `g` in units of `1/m` turn. -/

section slots
variable {R H : Type} {m : ℕ}

/-- The slots: `m` places for every group, occupied or not. -/
abbrev Slot (Γ : Finset H) (m : ℕ) : Type := {g // g ∈ Γ} × ZMod m

/-- **The graph on the slots**: two slots of one group are always joined; slots of different groups are joined if they contain joined rays. -/
def slotGraph (A : SimpleGraph R) (grp : R → H) (k : R → ZMod m) (Γ : Finset H) : SimpleGraph (Slot Γ m) where
  Adj a b := a.1 = b.1 ∧ a.2 ≠ b.2 ∨ a.1 ≠ b.1 ∧ ∃ u w, A.Adj u w ∧ (grp u = a.1 ∧ k u = a.2) ∧ (grp w = b.1 ∧ k w = b.2)
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun ⟨n, u, w, a, h1, h2⟩ => ⟨n.symm, w, u, a.symm, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 rfl) fun h => h.1 rfl⟩

/-- The angle of a slot in full turns. -/
noncomputable def slotAngle {Γ : Finset H} (φ : H → ℝ) (a : Slot Γ m) : ℝ := ((a.2.val : ℝ) + φ a.1) / m

/-- **The weight of a slot**: one plus the number of occurrences of its rays in the list `T`. -/
noncomputable def slotWeight [Fintype R] {Γ : Finset H} (grp : R → H) (k : R → ZMod m) (T : Finset (Finset R)) (a : Slot Γ m) : ℕ := 1 + wt grp k T a.1 a.2

/-- The price of a step between slots: the turn in units of `1/m` of a circle, minus one (for `m = 4`: `(θ - 90°)/90°`). -/
noncomputable def slotPrice {Γ : Finset H} (φ : H → ℝ) (a b : Slot Γ m) : ℝ := m * turnFrac (slotAngle φ) a b - 1

/-- **What is used of the geometry** in sections 3 and 4, for any list `T` (it may have colourings). -/
structure Dial [Fintype R] (A : SimpleGraph R) (grp : R → H) (k : R → ZMod m) (T : Finset (Finset R)) (Γ : Finset H) (φ : H → ℝ) : Prop where
  two_le : 2 ≤ m
  mem_adj : ∀ u w, A.Adj u w → grp u ∈ Γ
  mem_base : ∀ t ∈ T, ∀ u ∈ t, grp u ∈ Γ
  cliques : ∀ t ∈ T, A.IsClique t
  /-- joined rays have different colours -/
  proper : ∀ u w, A.Adj u w → k u ≠ k w
  /-- the turn between joined rays of different groups is more than `1/m` of a circle -/
  turn_pos : ∀ u w, A.Adj u w → grp u ≠ grp w → 0 < (step k u w : ℝ) + (φ (grp w) - φ (grp u))

/-- The same, and no choice of one slot in every group works. -/
structure Clock [Fintype R] (A : SimpleGraph R) (grp : R → H) (k : R → ZMod m) (T : Finset (Finset R)) (Γ : Finset H) (φ : H → ℝ) : Prop
    extends Dial A grp k T Γ φ where
  /-- if one colour `h g` is chosen in every group `g` and the rays with the chosen colours are pairwise not joined, they miss a member of `T` -/
  stuck : ∀ h : H → ZMod m, (∀ u w, A.Adj u w → ¬(k u = h (grp u) ∧ k w = h (grp w))) → ∃ t ∈ T, ∀ u ∈ t, k u ≠ h (grp u)

/-- A group moves if its `m` weights are not all equal. -/
def Moving [Fintype R] (grp : R → H) (k : R → ZMod m) (T : Finset (Finset R)) (g : H) : Prop := ∃ i j, wt grp k T g i ≠ wt grp k T g j

end slots

/-! ### Rays seen from a pole of the system

`x : V → E` are the rays, `p` the pole (in the text `p = x v` with a ray `v` that cannot be zero), `a`, `b` axes of the horizontal plane.  The group of a ray
is `group x p u`, its slot in the group the quadrant `colour x p a b u`; `T` is a list of bases, `untouched x T p` those without a horizontal ray. -/

section rays

/-- The right angles between active rays (not horizontal, not on the line of the pole). -/
def activeGraph (x : V → E) (p : E) : SimpleGraph V where
  Adj := ActiveOrth x p
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, by have := h.2.2; unfold Orth at *; rwa [real_inner_comm]⟩⟩
  loopless := ⟨fun u h => h.1.1 (by
    have : x u = 0 := inner_self_eq_zero.1 h.2.2
    rw [this, inner_zero_right])⟩

/-- The groups of the active rays. -/
noncomputable def activeGroups [Fintype V] (x : V → E) (p : E) : Finset (Set V) := {u | QuadrantSwitches.Active x p u}.toFinset.image (group x p)

/-- `w_i` of the group `g`: the occurrences in untouched bases of its rays in quadrant `i`. -/
noncomputable def occ [Fintype V] (x : V → E) (T : Finset (Finset V)) (p a b : E) (g : Set V) (i : ZMod 4) : ℕ :=
  wt (group x p) (colour x p a b) (QuadrantSwitches.untouched x T p) g i

/-- The group moves: its four numbers `w_i` are not all equal. -/
def Moves [Fintype V] (x : V → E) (T : Finset (Finset V)) (p a b : E) (g : Set V) : Prop := ∃ i j, occ x T p a b g i ≠ occ x T p a b g j

/-- **`I` is the first and `O` the last slot of the run**: the numbers `w` are a constant `c`, plus one on the slots `I, I+1, …, O`, which are not all four. -/
def IsRun (w : ZMod 4 → ℕ) (I O : ZMod 4) : Prop := O ≠ I - 1 ∧ ∃ c, ∀ i, w i = c + if (i - I).val ≤ (O - I).val then 1 else 0

end rays

end WindingNumber
