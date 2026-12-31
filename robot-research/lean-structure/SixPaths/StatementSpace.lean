import SixPaths.Statement
import FrameRings.Statement

/-!
# Alternating paths that determine rays: definitions that need space or frames (math-model 060h, sections 1 and 4)

From `FrameRings`: `Frame G` (a base, or an edge in no base), `Slots G` (a numbering of the three slots of each frame, `L.place F u` is
the slot of the ray `u`), `Axes x` (three axes for each frame of a system of rays), `IsAxes`, `IsIncidence`, `IsRing`, `L.turn`, `L.total`.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings

namespace SixPaths

/-- **The octant of a ray up to sign**, seen in the axes `f`: which of the first two coordinates have the sign of the third. -/
noncomputable def octant (f : Fin 3 → E) (u : E) : Fin 4 := by
  classical exact if 0 < ⟪u, f 0⟫_ℝ * ⟪u, f 2⟫_ℝ then (if 0 < ⟪u, f 1⟫_ℝ * ⟪u, f 2⟫_ℝ then 0 else 1)
    else if 0 < ⟪u, f 1⟫_ℝ * ⟪u, f 2⟫_ℝ then 2 else 3

variable {V : Type} {G : SimpleGraph V}

/-- **Labels for the slots of all frames**: in each frame `F` the three slots have different labels (`lab F` is a permutation), and each ray
other than `v` keeps its label `l`.  The label of `v` depends on the frame: in a base it is the missing one, in a frame of two rays
either available label is allowed. -/
def FrameLabels (L : Slots G) (v : V) (l : V → Fin 3) (lab : Frame G → Equiv.Perm (Fin 3)) : Prop :=
  ∀ F : Frame G, ∀ u ∈ F, u ≠ v → lab F (L.place F u) = l u

/-- **The matchings by translations**, as maps from the slots of the frame `F` to three auxiliary slots at the ray `u`: the slot `s` goes to
the difference of the labels of `s` and of `u` in `F`. -/
def labelMaps (L : Slots G) (lab : Frame G → Equiv.Perm (Fin 3)) (u : V) (F : Frame G) : Equiv.Perm (Fin 3) :=
  Equiv.addRight (-lab F (L.place F u)) * lab F

/-- The turn from `F` to `F'` about the ray `u` that belongs to the maps `m`: first to the auxiliary slots at `u`, then back.  So all turns
about one ray fit together: going from `F` to `F''` directly or through `F'` is the same (`turnAt_trans`). -/
def turnAt (m : V → Frame G → Equiv.Perm (Fin 3)) (u : V) (F F' : Frame G) : Equiv.Perm (Fin 3) := (m u F')⁻¹ * m u F

/-- **A ring of frames for the cycle** `c 0, ..., c (n - 1)`: the frames `F 0, ..., F (n - 1)` are different, `F n = F 0`, the rays are
different, and `c k` is in `F k` and in `F (k + 1)`. -/
structure IsFrameRing (n : ℕ) (F : ℕ → Frame G) (c : ℕ → V) : Prop where
  closed : F n = F 0
  different : ∀ i < n, ∀ j < n, F i = F j → i = j
  pivots : ∀ i < n, ∀ j < n, c i = c j → i = j
  pivot : ∀ i < n, c i ∈ F i ∧ c i ∈ F (i + 1)

end SixPaths
