import ThreePoles.Statement
import AveragedFrames.Sphere

/-!
# Orthonormal frames of good poles: the averaging part of 085 (definitions)

Source: `three-poles/085-three-perpendicular-poles.md`, sections 2 to 6.  From `ThreePoles` (section 1): `covered T`, `mult T v`, `GoodFrame x T p` (`p` orthonormal, and exactly one base of `T` misses the
cap of 45 degrees round each `p i`), `FrameOfGoodPoles` (existence, proved in `Main.lean`).  From `Sphere.lean`: `nu`, Haar probability on the group `U3` of all isometries of space.
-/

open Classical TriangleRules OneMistake
open FrameCover (U3)
open TouchingIslands (mult)
open ThreePoles (covered GoodFrame)

namespace AveragedFrames

variable {V : Type}

/-- `D = ∑ r(v)²` over the covered rays. -/
noncomputable def diag (T : Finset (Finset V)) : ℕ := ∑ v ∈ covered T, mult T v ^ 2

/-- **The probability that a random orthonormal frame consists of good poles**: `e` a fixed orthonormal frame, `g` a random isometry. -/
noncomputable def frameProb (x : V → E) (T : Finset (Finset V)) (e : Fin 3 → E) : ℝ :=
  nu.real {g : U3 | GoodFrame x T fun i => (g : E →L[ℝ] E) (e i)}

/-- **The hypotheses of the theorem**: twelve orthogonal triples of nonzero vectors, and every cap of 45 degrees misses at least one of them.
(Nothing about colourings; the vectors need not be on different lines.) -/
structure TwelveBases (x : V → E) (T : Finset (Finset V)) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  triples : ∀ t ∈ T, (orthGraph x).IsNClique 3 t
  twelve : T.card = 12
  missed : ∀ p : E, p ≠ 0 → (failing T (cap x p)).Nonempty

/-- **(1) of 085**: for `D ≥ 44` the probability is more than `min(0.024, 0.002 + 0.0034 (D - 44))`. -/
def FrameBound : Prop := ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), TwelveBases x T → 44 ≤ diag T → ∀ e : Fin 3 → E, Orthonormal ℝ e →
  min 0.024 (0.002 + 0.0034 * ((diag T : ℝ) - 44)) < frameProb x T e

/-- **The table of 085**: at most 29, 30, 31, 32 covered rays. -/
def FrameTable : Prop := ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), TwelveBases x T → ∀ e : Fin 3 → E, Orthonormal ℝ e →
  ((covered T).card ≤ 29 → 50 ≤ diag T ∧ 0.0224 < frameProb x T e) ∧ ((covered T).card ≤ 30 → 48 ≤ diag T ∧ 0.0156 < frameProb x T e) ∧
  ((covered T).card ≤ 31 → 46 ≤ diag T ∧ 0.0088 < frameProb x T e) ∧ ((covered T).card ≤ 32 → 44 ≤ diag T ∧ 0.0020 < frameProb x T e)

end AveragedFrames
