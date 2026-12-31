import QuadrantSwitches.Main

/-!
# Five untouched bases: definitions and statements (math-model 057zd)

`x : V → E` with `IsRays x`: finitely many different rays; `p` the pole (in the text a ray `X = x v`); `T` a list of bases;
`U`, `W` two perpendicular horizontal rays, the mates of `X` (`U`, `V` in the text).  The words horizontal, active, untouched, quadrant and
`angle` (the tangent of the azimuth modulo 90 degrees) are those of `QuadrantSwitches/Statement.lean`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

namespace ProjectedSigns

variable {V : Type}

/-- The hypotheses of 057zd, section 1, as far as they are used: five untouched bases, no two of them with a common ray; `U`, `W` are
perpendicular horizontals with neighbours in untouched bases; no other two horizontals are perpendicular; the list `T` prevents a zero at the pole. -/
structure FiveSetting (x : V → E) (T : Finset (Finset V)) (p : E) (U W : V) : Prop where
  rays : IsRays x
  bases : Bases x T
  pole : p ≠ 0
  blocks : Blocks x T p
  five : (untouched x T p).card = 5
  disjoint : ∀ t ∈ untouched x T p, ∀ t' ∈ untouched x T p, t ≠ t' → Disjoint t t'
  horU : Horizontal x p U
  horW : Horizontal x p W
  mates : Orth x U W
  only : ∀ h h', Horizontal x p h → Horizontal x p h' → Orth x h h' → h = U ∨ h = W
  posU : meeting x T p U ≠ 0
  posW : meeting x T p W ≠ 0

/-- An **anchor**: a ray of an untouched base that is a neighbour of `U` or `W`. -/
def Anchor (x : V → E) (T : Finset (Finset V)) (p : E) (U W u : V) : Prop :=
  u ∈ usedRays x T p ∧ (Orth x U u ∨ Orth x W u)

/-- **The order of five untouched bases.**  `s` anchors and `15 - s` other rays `e 0, e 1, …` in untouched bases. -/
structure FiveOrder [Fintype V] (x : V → E) (T : Finset (Finset V)) (p : E) (U W : V) (s : ℕ) (a b : E) (e : Fin (15 - s) → V) : Prop where
  axes : Axes p a b
  two_le : 2 ≤ s
  le_five : s ≤ 5
  /-- `s = m(U) + m(W)`, counted in untouched bases -/
  count : meeting x T p U + meeting x T p W = s
  /-- the anchors have angle 0: the borders of the quadrants are just before them -/
  anchor_angle : ∀ u, Anchor x T p U W u → angle p a b (x u) = 0
  /-- they lie in the quadrants `0, 1, …, s - 1` modulo 4 -/
  anchor_quadrant : ∀ j : ZMod 4, {u | Anchor x T p U W u ∧ quadrant p a b (x u) = j}.toFinset.card =
    (Finset.univ.filter fun i : Fin s => ((i : ℕ) : ZMod 4) = j).card
  /-- the anchors in even quadrants are neighbours of one of `U`, `W`, those in odd quadrants of the other -/
  anchor_side : ∃ U' W', (U' = U ∧ W' = W ∨ U' = W ∧ W' = U) ∧ ∀ u, Anchor x T p U W u →
    (quadrant p a b (x u) = 0 ∨ quadrant p a b (x u) = 2 → Orth x U' u) ∧
    (quadrant p a b (x u) = 1 ∨ quadrant p a b (x u) = 3 → Orth x W' u)
  injective : Function.Injective e
  range : ∀ u, (u ∈ usedRays x T p ∧ ¬Anchor x T p U W u) ↔ ∃ i, e i = u
  /-- increasing azimuth modulo 90 degrees; rays with equal angles stand in some order -/
  mono : Monotone fun i => angle p a b (x (e i))
  /-- **ray `i` lies in quadrant `(s + i) mod 4`** -/
  quadrant : ∀ i, quadrant p a b (x (e i)) = ((s + (i : ℕ) : ℕ) : ZMod 4)
  /-- **an untouched base has three consecutive quadrants in the order of increasing angle**, and its three angles are different -/
  base : ∀ t ∈ untouched x T p, ∃ v : Fin 3 → V, t = {v 0, v 1, v 2} ∧
    QuadrantSwitches.quadrant p a b (x (v 1)) = QuadrantSwitches.quadrant p a b (x (v 0)) + 1 ∧
    QuadrantSwitches.quadrant p a b (x (v 2)) = QuadrantSwitches.quadrant p a b (x (v 1)) + 1 ∧
    angle p a b (x (v 0)) < angle p a b (x (v 1)) ∧ angle p a b (x (v 1)) < angle p a b (x (v 2))

/-- A ray that lies in a base. -/
def Covered [Fintype V] (x : V → E) (u : V) : Prop := ∃ t ∈ allBases x, u ∈ t

/-- `m(u)`: the neighbours of `u` outside its own bases, among the covered rays. -/
noncomputable def extra [Fintype V] (x : V → E) (u : V) : ℕ :=
  {w | Orth x u w ∧ Covered x w ∧ ∀ t ∈ allBases x, ¬(u ∈ t ∧ w ∈ t)}.toFinset.card

/-- The **attached** sides: covered horizontal rays, not `U` or `W`, with a neighbour in an untouched base. -/
noncomputable def attached [Fintype V] (x : V → E) (v U W : V) : Finset V :=
  {h | Covered x h ∧ Horizontal x (x v) h ∧ h ≠ U ∧ h ≠ W ∧ meeting x (allBases x) (x v) h ≠ 0}.toFinset

/-- **The theorem that 057zd takes from the search**, "the local conclusion" of its section 4: any number of bases, no two with a common
ray; `v, U, W` one of them; `U` and `W` have neighbours outside the base; exactly five bases are untouched by `v`; at most five sides are
attached.  Then there is a colouring with `v` at zero.  Uncovered rays may be present.  This is used as a hypothesis, not proved here. -/
def LocalConclusion : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (v U W : V), IsRays x →
    (∀ t ∈ allBases x, ∀ t' ∈ allBases x, t ≠ t' → Disjoint t t') →
    v ≠ U → v ≠ W → {v, U, W} ∈ allBases x → extra x U ≠ 0 → extra x W ≠ 0 →
    (untouched x (allBases x) (x v)).card = 5 → (attached x v U W).card ≤ 5 → ¬CannotBeZero x v

end ProjectedSigns
