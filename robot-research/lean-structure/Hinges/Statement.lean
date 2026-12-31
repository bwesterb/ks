import Mathlib

/-!
# The rays with changing angles (hinges): definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 079 (`hinges/079-the-rays-with-changing-angles.md`), sections 2, 3, 4 and 6.

Setting of section 6: `F` is any ordered field (for instance a subfield of `ℝ`) that contains the coordinates of
unit vectors `x v` on the rays, and `D` is any derivation of `F` into itself.  Vectors are `Fin 3 → F`, with
Mathlib's dot product `⬝ᵥ` and cross product `⨯₃`.
-/

open Matrix

namespace Hinges

variable {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The derivation applied to the three coordinates. -/
def Dv (D : Derivation ℤ F F) (a : Fin 3 → F) : Fin 3 → F := fun i => D (a i)

/-- Unit vectors. -/
def UnitRays (x : V → Fin 3 → F) : Prop := ∀ v, x v ⬝ᵥ x v = 1

/-- Different rays: no two of the vectors are parallel. -/
def Distinct (x : V → Fin 3 → F) : Prop := ∀ v w, v ≠ w → x v ⨯₃ x w ≠ 0

/-- The graph of right angles. -/
def perp (x : V → Fin 3 → F) : SimpleGraph V where
  Adj v w := v ≠ w ∧ x v ⬝ᵥ x w = 0
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [dotProduct_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `p` is an **angular velocity** of the edge `v w`: `D (x v) = p × x v` and `D (x w) = p × x w`. -/
def IsVel (x : V → Fin 3 → F) (D : Derivation ℤ F F) (v w : V) (p : Fin 3 → F) : Prop :=
  Dv D (x v) = p ⨯₃ x v ∧ Dv D (x w) = p ⨯₃ x w

/-- The angular velocity of the edge `v w`, by a formula (`vel_spec`: it is one; `vel_unique`: the only one). -/
def vel (x : V → Fin 3 → F) (D : Derivation ℤ F F) (v w : V) : Fin 3 → F :=
  x v ⨯₃ Dv D (x v) + (Dv D (x w) ⬝ᵥ (x v ⨯₃ x w)) • x v

/-- `v` is a **hinge**: an angle between two of its neighbours changes (section 6). -/
def Hinge (x : V → Fin 3 → F) (D : Derivation ℤ F F) (v : V) : Prop :=
  ∃ y z, (perp x).Adj v y ∧ (perp x).Adj v z ∧ D (x y ⬝ᵥ x z) ≠ 0

/-- The **block** of the velocity point `p`: the ends of the edges with angular velocity `p`. -/
def Block (x : V → Fin 3 → F) (D : Derivation ℤ F F) (p : Fin 3 → F) : Set V :=
  {v | ∃ w, (perp x).Adj v w ∧ vel x D v w = p}

/-- The graph stays connected when any one vertex is left out. -/
def TwoConnected (G : SimpleGraph V) : Prop := ∀ h : V, (G.induce {h}ᶜ).Connected

/-- The standing hypotheses: unit vectors on different rays; the graph of right angles is connected and stays
connected without any one ray; every ray has a neighbour; the derivation changes some inner product. -/
structure Moving (x : V → Fin 3 → F) (D : Derivation ℤ F F) : Prop where
  unit : UnitRays x
  distinct : Distinct x
  conn : (perp x).Connected
  two : TwoConnected (perp x)
  nbr : ∀ v, ∃ w, (perp x).Adj v w
  moves : ∃ u w, D (x u ⬝ᵥ x w) ≠ 0

/-! ### Section 2 -/

/-- **The angular velocity of an edge exists and is unique.** -/
def VelocityTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    UnitRays x → ∀ v w, (perp x).Adj v w → IsVel x D v w (vel x D v w) ∧ ∀ p, IsVel x D v w p → p = vel x D v w

/-- **The three edges of a base have the same angular velocity.** -/
def BaseTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    UnitRays x → ∀ u v w, (perp x).Adj u v → (perp x).Adj v w → (perp x).Adj u w →
      vel x D u v = vel x D v w ∧ vel x D u v = vel x D u w

/-- **The points at a ray lie on a line in its direction, and measure the change of the angles at it**:
`D (y·z) = (p_xy - p_xz)·(y × z)`, the difference is a multiple of `x`, and so is `y × z`. -/
def LineTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    UnitRays x → ∀ v y z, (perp x).Adj v y → (perp x).Adj v z →
      D (x y ⬝ᵥ x z) = (vel x D v y - vel x D v z) ⬝ᵥ (x y ⨯₃ x z) ∧
      (∃ c : F, vel x D v y - vel x D v z = c • x v) ∧ ∃ c : F, x y ⨯₃ x z = c • x v

/-- **A ray is a hinge exactly when its line carries two different points.** -/
def HingeTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    UnitRays x → Distinct x → ∀ v, Hinge x D v ↔
      ∃ y z, (perp x).Adj v y ∧ (perp x).Adj v z ∧ vel x D v y ≠ vel x D v z

/-- **Blocks** (section 2): every edge inside the block of `p` has velocity `p`; inner products inside a block
are constant; two different blocks share at most one ray, and a shared ray is a hinge. -/
def BlockTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    UnitRays x → Distinct x →
      (∀ p, ∀ u ∈ Block x D p, ∀ w ∈ Block x D p, (perp x).Adj u w → vel x D u w = p) ∧
      (∀ p, ∀ u ∈ Block x D p, ∀ w ∈ Block x D p, D (x u ⬝ᵥ x w) = 0) ∧
      (∀ p q, p ≠ q → ∀ u ∈ Block x D p ∩ Block x D q, ∀ w ∈ Block x D p ∩ Block x D q, u = w) ∧
      (∀ p q, p ≠ q → ∀ u ∈ Block x D p ∩ Block x D q, Hinge x D u) ∧
      ∀ u, Hinge x D u → ∃ p q, p ≠ q ∧ u ∈ Block x D p ∩ Block x D q

/-- **At least two blocks, and every block contains at least two hinges** (section 2). -/
def TwoHingesTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    Moving x D →
      (∃ p q, p ≠ q ∧ (Block x D p).Nonempty ∧ (Block x D q).Nonempty) ∧
      ∀ p, (Block x D p).Nonempty → ∃ u ∈ Block x D p, ∃ w ∈ Block x D p, u ≠ w ∧ Hinge x D u ∧ Hinge x D w

/-! ### Section 3 -/

/-- **No triangle of blocks**: three different blocks do not meet two by two in three different rays. -/
def NoTriangleTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    UnitRays x → Distinct x → ∀ a b c : Fin 3 → F, a ≠ b → b ≠ c → a ≠ c → ∀ u v w : V, u ≠ v → v ≠ w → u ≠ w →
      u ∈ Block x D a ∩ Block x D b → v ∈ Block x D b ∩ Block x D c → w ∈ Block x D c ∩ Block x D a → False

/-- **A block contains at most half the hinges**: the hinges of a block can be sent, one to one, to hinges
outside the block. -/
def HalfTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    Moving x D → ∀ p, ∃ φ : V → V, (∀ u ∈ Block x D p, Hinge x D u → Hinge x D (φ u) ∧ φ u ∉ Block x D p) ∧
      ∀ u ∈ Block x D p, ∀ w ∈ Block x D p, Hinge x D u → Hinge x D w → φ u = φ w → u = w

/-! ### Section 4 -/

/-- **The hinges span three-space, also when any one of them is left out**: no nonzero vector is orthogonal
to all hinges but one. -/
def SpanTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    Moving x D → ∀ (h₀ : V) (n : Fin 3 → F), (∀ h, Hinge x D h → h ≠ h₀ → n ⬝ᵥ x h = 0) → n = 0

/-- The same with Mathlib's span: the hinges other than `h₀` span everything. -/
def SpanTheorem' : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    Moving x D → ∀ h₀ : V, Submodule.span F (x '' {h | Hinge x D h ∧ h ≠ h₀}) = ⊤

/-- **At least four hinges.** -/
def FourTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    Moving x D → ∀ a b c : V, ∃ h, Hinge x D h ∧ h ≠ a ∧ h ≠ b ∧ h ≠ c

/-- **The angular velocities of the edges span three-space affinely**: no nonzero vector is orthogonal to all
their differences. -/
def VelocitySpanTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    Moving x D → ∀ n : Fin 3 → F,
      (∀ u v u' v', (perp x).Adj u v → (perp x).Adj u' v' → n ⬝ᵥ (vel x D u v - vel x D u' v') = 0) → n = 0

end Hinges

namespace Hinges

variable {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **A block contains at most half the hinges**, as a count. -/
def HalfCountTheorem : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Finite V] (x : V → Fin 3 → F)
    (D : Derivation ℤ F F), Moving x D → ∀ p, 2 * (Block x D p ∩ {h | Hinge x D h}).ncard ≤ {h | Hinge x D h}.ncard

/-! ### Section 5 (the step with the derivation only) -/

/-- **The three quantities that determine a ray from two hinges of its block are constant**: every ray `z` has
two hinges `u`, `v` on different lines with `D (u·z) = 0`, `D (v·z) = 0` and `D (det (u, v, z)) = 0`. -/
def ReconstructionStep : Prop :=
  ∀ {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : V → Fin 3 → F) (D : Derivation ℤ F F),
    Moving x D → ∀ z, ∃ u v, Hinge x D u ∧ Hinge x D v ∧ x u ⨯₃ x v ≠ 0 ∧
      D (x u ⬝ᵥ x z) = 0 ∧ D (x v ⬝ᵥ x z) = 0 ∧ D (x z ⬝ᵥ (x u ⨯₃ x v)) = 0

end Hinges
