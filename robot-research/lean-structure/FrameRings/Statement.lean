import FrameRings.Links
import OneCut.Statement
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# A simple ring of frames that cycles all three axes: definitions (math-model 060)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; the graph lemma: `GraphLemma.lean`.

`G` is a graph; for a system of rays `x : V → E` it is `orthGraph x`, the graph of all right angles.  Everything up to
`Colourable` is about any graph; the axes and the turning are about rays.
-/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FrameRings

/-! ### Frames, slots, the two graphs -/

section graph
variable {V : Type} (G : SimpleGraph V)

/-- The points of a **frame**: a triangle of `G` (a base), or an edge that is in no triangle (an extra pair; its third
axis is not a ray of the system). -/
def IsFrameSet (t : Finset V) : Prop :=
  G.IsNClique 3 t ∨ G.IsNClique 2 t ∧ ∀ u, ∃ w ∈ t, ¬G.Adj u w

/-- The frames of `G`.  Each base and each extra pair is taken once. -/
def Frame : Type := {t : Finset V // IsFrameSet G t}

instance : Membership V (Frame G) := ⟨fun F v => v ∈ F.1⟩

/-- **The frame graph**: two different frames are linked if they have a ray in common. -/
def frameGraph : SimpleGraph (Frame G) where
  Adj F F' := F ≠ F' ∧ ∃ v, v ∈ F ∧ v ∈ F'
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ k => k.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The graph of rays and frames**: a ray and a frame are linked if the ray is in the frame. -/
def rayFrameGraph : SimpleGraph (V ⊕ Frame G) where
  Adj
    | .inl v, .inr F => v ∈ F
    | .inr F, .inl v => v ∈ F
    | _, _ => False
  symm := ⟨by rintro (v | F) (w | F') h <;> exact h⟩
  loopless := ⟨by rintro (v | F) h <;> exact h⟩

/-- A numbering of the three slots of each frame: different rays of a frame have different slots.  An extra pair has
one slot that belongs to no ray. -/
structure Slots where
  /-- the slot of the ray `v` in the frame `F` (without meaning if `v` is not in `F`) -/
  place : Frame G → V → Fin 3
  inj : ∀ F : Frame G, ∀ v ∈ F, ∀ w ∈ F, place F v = place F w → v = w

variable {G}

/-- The bijections of the links of the frame graph take a common ray to itself. -/
def KeepsRays (L : Slots G) (σ : Links (frameGraph G) (Fin 3)) : Prop :=
  ∀ F F' : Frame G, F ≠ F' → ∀ v, v ∈ F → v ∈ F' → σ.map F F' (L.place F v) = L.place F' v

/-- **Incidence maps** (section 4): every ray `v` gets three auxiliary slots, and `m v F` takes the slots of the frame
`F` to those of `v`, the slot of `v` itself to 0. -/
def IsIncidence (L : Slots G) (m : V → Frame G → Equiv.Perm (Fin 3)) : Prop :=
  ∀ (F : Frame G), ∀ v ∈ F, m v F (L.place F v) = 0

/-- The incidence maps as bijections on the links of the graph of rays and frames. -/
def incidence (m : V → Frame G → Equiv.Perm (Fin 3)) : Links (rayFrameGraph G) (Fin 3) where
  map
    | .inr F, .inl v => m v F
    | .inl v, .inr F => (m v F)⁻¹
    | _, _ => 1
  inv := by rintro (v | F) (w | F') h <;> first | exact h.elim | simp

variable (G)

/-- A colouring of the graph: a set of points (the 1s), no two joined, with one in every triangle. -/
def Colourable : Prop :=
  ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) ∧ ∀ t : Finset V, G.IsNClique 3 t → ∃ v ∈ t, v ∈ c

/-- **Deleting the right angles inside any one frame leaves the graph connected.**  It follows from "connected after
deleting any two edges" (`frameTough_of_two_edges`), and also from "connected after deleting any point, at least three
neighbours everywhere" (`frameTough_of_noCut`). -/
def FrameTough : Prop :=
  ∀ F : Frame G, (G.deleteEdges {e | ∀ v ∈ e, v ∈ F}).Preconnected

/-- The hypothesis of the text: connected after deleting any two edges. -/
def TwoEdges : Prop := ∀ e f : Sym2 V, (G.deleteEdges {e, f}).Preconnected

/-- Every point of every frame has a neighbour outside the frame. -/
def LeavesFrames : Prop := ∀ F : Frame G, ∀ v ∈ F, ∃ u, G.Adj v u ∧ u ∉ F

end graph

/-! ### Axes and turning -/

/-- Three axes in space: nonzero vectors, pairwise at right angles.  Only their lines matter. -/
structure IsAxes (f : Fin 3 → E) : Prop where
  ne_zero : ∀ i, f i ≠ 0
  orth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0

/-- The two vectors span the same line. -/
def SameLine (a b : E) : Prop := ∃ r : ℝ, r ≠ 0 ∧ b = r • a

/-- The angle between two lines, from 0 to 90 degrees. -/
noncomputable def lineAngle (a b : E) : ℝ := min (InnerProductGeometry.angle a b) (InnerProductGeometry.angle a (-b))

/-- **The turning** from the axes `f` to the axes `g`, axis `i` going to axis `i`: half the sum of the three angles.
If one of the axes stays (the pivot), it is the angle by which each of the other two moves (`turning_eq`), so it is the
angle of the smaller of the rotations about the pivot with this matching. -/
noncomputable def turning (f g : Fin 3 → E) : ℝ := (∑ i, lineAngle (f i) (g i)) / 2

/-- The same three lines, in any order. -/
def SameFrame (f g : Fin 3 → E) : Prop := ∃ π : Equiv.Perm (Fin 3), ∀ i, SameLine (f i) (g (π i))

/-- **060b as ONE hypothesis.**  Three axes `f 0, f 1, ..., f n`, at each step one axis stays (so the step is a turn
about it), and at the end the axes are the first ones again with all three moved.  Then the total turning is at least
180 degrees; and more, if the frames `f 0, ..., f (n - 1)` are different frames of lines. -/
def HalfTurn : Prop :=
  ∀ (n : ℕ) (f : ℕ → Fin 3 → E), (∀ k ≤ n, IsAxes (f k)) → (∀ k < n, ∃ i, SameLine (f k i) (f (k + 1) i)) →
    (∃ π : Equiv.Perm (Fin 3), MovesAll π ∧ ∀ i, SameLine (f n i) (f 0 (π i))) →
    Real.pi ≤ ∑ k ∈ Finset.range n, turning (f k) (f (k + 1)) ∧
      ((∀ k < n, ∀ l < n, k ≠ l → ¬SameFrame (f k) (f l)) →
        Real.pi < ∑ k ∈ Finset.range n, turning (f k) (f (k + 1)))

/-- The axes of the frames of a system of rays, numbered: the rays of a frame are among its three axes. -/
structure Axes {V : Type} (x : V → E) extends Slots (orthGraph x) where
  /-- the three axes of a frame -/
  axis : Frame (orthGraph x) → Fin 3 → E
  isAxes : ∀ F, IsAxes (axis F)
  on_ray : ∀ F : Frame (orthGraph x), ∀ v ∈ F, axis F (place F v) = x v

/-- The cost of the bijection `β` from the axes of `F` to the axes of `F'`. -/
noncomputable def Axes.turn {V : Type} {x : V → E} (L : Axes x) (F F' : Frame (orthGraph x)) (β : Equiv.Perm (Fin 3)) :
    ℝ := turning (L.axis F) (fun i => L.axis F' (β i))

/-- **Shortest turns**: every link of the frame graph keeps the common ray and turns by at most 45 degrees.  At exactly
45 degrees both directions are allowed. -/
def IsShortest {V : Type} {x : V → E} (L : Axes x) (σ : Links (frameGraph (orthGraph x)) (Fin 3)) : Prop :=
  KeepsRays L.toSlots σ ∧ ∀ F F', (frameGraph (orthGraph x)).Adj F F' → L.turn F F' (σ.map F F') ≤ Real.pi / 4

/-- The bijections `β 0, ..., β (n - 1)`, one after the other. -/
def around {S : Type*} (β : ℕ → Equiv.Perm S) : ℕ → Equiv.Perm S
  | 0 => 1
  | n + 1 => β n * around β n

/-- **A simple ring of frames**: frames `F 0, ..., F (n - 1)`, all different, `F n = F 0`; the ray `v k` is in `F k` and
in `F (k + 1)`; the bijection `β k` takes the slots of `F k` to those of `F (k + 1)` and keeps `v k`; and going around
once moves all three axes. -/
structure IsRing {V : Type} {G : SimpleGraph V} (L : Slots G) (n : ℕ) (F : ℕ → Frame G) (v : ℕ → V)
    (β : ℕ → Equiv.Perm (Fin 3)) : Prop where
  closed : F n = F 0
  different : ∀ k < n, ∀ l < n, F k = F l → k = l
  pivot : ∀ k < n, v k ∈ F k ∧ v k ∈ F (k + 1)
  keeps : ∀ k < n, β k (L.place (F k) (v k)) = L.place (F (k + 1)) (v k)
  moves : MovesAll (around β n)

/-- The total turning of a ring. -/
noncomputable def Axes.total {V : Type} {x : V → E} (L : Axes x) (n : ℕ) (F : ℕ → Frame (orthGraph x))
    (β : ℕ → Equiv.Perm (Fin 3)) : ℝ := ∑ k ∈ Finset.range n, L.turn (F k) (F (k + 1)) (β k)

end FrameRings
