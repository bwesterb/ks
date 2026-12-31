import FrameRings.Statement
import DyadicAngles.Statement
import ThreeLoose.Statement
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Two separated integral turns in every ring of frames: definitions

Definitions only.  Main theorems: `Main.lean`; any field in place of the real numbers: `General.lean`; controls: `Examples.lean`.
Text: `math-model/turn-fields/080-integral-turns-in-every-ring.md`, by another model.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x` (different rays, orthogonal), `BowTies.IsRays x` (nonzero vectors on
different lines); `FrameRings.Frame G` (a triangle of `G`, or an edge in no triangle), `FrameRings.rayFrameGraph G` (ray joined to frame if it
belongs to it); `DyadicAngles.sqCos` (the squared cosine), `DyadicAngles.OverTwo O` (`2` is in the maximal ideal of `O`);
`ThreeLoose.numExtra G` (the number **E** of edges in no triangle).  The number **T** of bases is `(G.cliqueFinset 3).card`.
A `ValuationSubring K` is a subring `O` with `t ∈ O` or `t⁻¹ ∈ O` for all `t`: the valuation ring of any valuation of the field `K`.
-/

open scoped InnerProductSpace
open TriangleRules FrameRings DyadicAngles

namespace IntegralTurns

/-! ### Any set of points and frames -/

section Abstract
variable {V Φ : Type} (mem : V → Φ → Prop) (I : V → Φ → Φ → Prop)

/-- A **ring** of `m` frames: `m ≥ 2` different frames `F k` and `m` different rays `v k` (indices modulo `m`), where `v k` is in `F k` and in
`F (k + 1)`.  It is a simple cycle of the graph of rays and frames (`ring_of_cycle` in `Rings.lean`). -/
structure IsRing (m : ℕ) (F : ZMod m → Φ) (v : ZMod m → V) : Prop where
  two_le : 2 ≤ m
  frames : Function.Injective F
  rays : Function.Injective v
  left : ∀ k, mem (v k) (F k)
  right : ∀ k, mem (v k) (F (k + 1))

/-- The turns number `j` and `k` of a ring are different and do not follow each other. -/
def Separated {m : ℕ} (j k : ZMod m) : Prop := j ≠ k ∧ j ≠ k + 1 ∧ k ≠ j + 1

/-- **One incidence per class**: `K v F` (kept) selects from the frames at each ray `v` exactly one of every class of `I v`
(`I v F G`: the turn at `v` from `F` to `G` is integral). -/
structure Selection (K : V → Φ → Prop) : Prop where
  sub : ∀ v F, K v F → mem v F
  one : ∀ v F, mem v F → ∃ G, K v G ∧ I v F G
  only : ∀ v F G, K v F → K v G → I v F G → F = G

/-- The bipartite graph of the kept incidences, on all rays and all frames. -/
def keptGraph (K : V → Φ → Prop) : SimpleGraph (V ⊕ Φ) where
  Adj
    | .inl v, .inr F => K v F
    | .inr F, .inl v => K v F
    | _, _ => False
  symm := ⟨by rintro (v | F) (w | F') h <;> exact h⟩
  loopless := ⟨by rintro (v | F) h <;> exact h⟩

open Classical in
/-- The frames at the ray `v`; their number is `k_v`. -/
noncomputable def framesAt [Fintype Φ] (v : V) : Finset Φ := {F | mem v F}

open Classical in
/-- The class of the frame `F` at `v`: the frames at `v` `G` whose turn from `F` is integral. -/
noncomputable def classAt [Fintype Φ] (v : V) (F : Φ) : Finset Φ := {G ∈ framesAt mem v | I v F G}

open Classical in
/-- `δ_v = k_v - p_v`: the number of frames at `v` minus the number of their classes. -/
noncomputable def delta [Fintype Φ] (v : V) : ℕ := (framesAt mem v).card - ((framesAt mem v).image (classAt mem I v)).card

/-- `t`: the number of components of the graph of kept incidences. -/
noncomputable def trees (K : V → Φ → Prop) : ℕ := Nat.card (keptGraph K).ConnectedComponent

/-- A set `Q` of turns (a ray and an unordered pair of frames) is **without cycles at every pivot**: for each ray the pairs of frames that `Q`
compares there are the edges of a forest. -/
def NoCycles (Q : Finset (V × Sym2 Φ)) : Prop := ∀ v, (SimpleGraph.fromEdgeSet {e : Sym2 Φ | (v, e) ∈ Q}).IsAcyclic

end Abstract

/-! ### Real rays -/

section Real
variable {V : Type} (x : V → E) (O : ValuationSubring ℝ)

/-- **The turn at `v` between the frames `F` and `G` is integral** (`F = G` is allowed here): the squared cosine of the angle between a ray of `F`
and a ray of `G`, both different from `v`, is in `O`.  In the text: `cos θ ∈ O`, `θ` the shorter rotation about `v`; the same by `integral_iff_cos`. -/
def Integral (v : V) (F G : Frame (orthGraph x)) : Prop :=
  v ∈ F ∧ v ∈ G ∧ ∀ a ∈ F, a ≠ v → ∀ b ∈ G, b ≠ v → sqCos (x a) (x b) ∈ O

/-- The ray `v` is the pivot of an integral turn between two different frames; the same as `δ_v > 0` (`positive_iff`). -/
def Positive (v : V) : Prop := ∃ F G, F ≠ G ∧ Integral x O v F G

/-- The angle `θ` is a rational multiple of `π`. -/
def RationalAngle (θ : ℝ) : Prop := ∃ r : ℚ, θ = r * Real.pi

/-- **All turns are rational multiples of `π`**: the angle between a ray of `F` and a ray of `G`, for two different frames with a common ray. -/
def AllTurnsRational : Prop := ∀ (F G : Frame (orthGraph x)) (v a b : V), F ≠ G → v ∈ F → v ∈ G → a ∈ F → a ≠ v → b ∈ G → b ≠ v →
  RationalAngle (InnerProductGeometry.angle (x a) (x b))

variable [Fintype V]

/-- There are finitely many frames. -/
noncomputable instance : Fintype (Frame (orthGraph x)) := by
  classical exact inferInstanceAs (Fintype {t : Finset V // IsFrameSet (orthGraph x) t})

/-- **T**: the number of bases. -/
noncomputable def numBases : ℕ := by classical exact ((orthGraph x).cliqueFinset 3).card

/-- **E**: the number of right angles in no base. -/
noncomputable def numExtra : ℕ := ThreeLoose.numExtra (orthGraph x)

/-- `δ_v` for the integral turns at `O`. -/
noncomputable def del (v : V) : ℕ := delta (fun v (F : Frame (orthGraph x)) => v ∈ F) (Integral x O) v

/-- **D** `= ∑ δ_v`. -/
noncomputable def total : ℕ := ∑ v, del x O v

open Classical in
/-- All integral turns: the pairs of a ray `v` and an unordered pair of different frames whose turn at `v` is integral. -/
noncomputable def integralTurns : Finset (V × Sym2 (Frame (orthGraph x))) :=
  {q | ∃ F G, F ≠ G ∧ q.2 = s(F, G) ∧ Integral x O q.1 F G}

/-- Every ray is in a base. -/
def Covered : Prop := ∀ v, ∃ t : Finset V, (orthGraph x).IsNClique 3 t ∧ v ∈ t

open Classical in
/-- `r_v`: the number of bases that contain `v`. -/
noncomputable def multiplicity (v : V) : ℕ := {t ∈ (orthGraph x).cliqueFinset 3 | v ∈ t}.card

end Real

/-! ### Results of other texts, used only for twelve bases -/

/-- **066f** (computer-assisted): 29 rays, each in a base, exactly twelve bases, no colouring: at least 26 right angles outside the bases. -/
def TwentySix : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 → Covered x → numBases x = 12 → 26 ≤ numExtra x

/-- **056ay with 056w** (computer-assisted): 30 rays, exactly twelve bases, no colouring but one after deleting any ray: at least 27 right angles
outside the bases. -/
def TwentySeven : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → (∀ v, Needed (orthGraph x) v) → Fintype.card V = 30 → numBases x = 12 →
  27 ≤ numExtra x

/-- **056x** (computer-assisted): at most 30 rays without a colouring have at least twelve bases. -/
def TwelveBases : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → 12 ≤ numBases x

end IntegralTurns
