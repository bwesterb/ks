import Mathlib
import Cutting.Statement
import ThreeSquares.Statement

/-!
# Seven bases that force a 0: definitions

Hand proof: math-model 025 (`math-model/cap-cover`, "Seven bases forcing zero need at least three
untouched bases").  Definitions only.  Main theorems: `Main.lean`; weighted covers: `General.lean`;
controls: `Examples.lean`.

Reused: `Exchange.Near u v` (the lines of `u` and `v` are less than 45 degrees apart),
`Exchange.IsBase x t` (three pairwise orthogonal rays), `Exchange.InGap x t u` (no ray of `t` is less
than 45 degrees from `u`), `Cutting.Forces x F v` (the bases in `F` force `v` to 0),
`Cutting.BasePrice k` (a forced 0 needs `k` bases that miss it), `ThreeSquares.cosSq u v` (squared
cosine).
-/

open scoped InnerProductSpace Real
open TriangleRules Exchange ThreeSquares

namespace CapCircles

/-! ### Circles of latitude -/

/-- Circle number `h` consists of the directions at angle `2 arctan (h / 8192)` from the pole.  This is
the cosine of that angle, a rational number. -/
noncomputable def latCos (h : ℕ) : ℝ := (8192 ^ 2 - (h : ℝ) ^ 2) / (8192 ^ 2 + (h : ℝ) ^ 2)

/-- The sine of the polar angle of circle number `h`. -/
noncomputable def latSin (h : ℕ) : ℝ := 2 * 8192 * h / (8192 ^ 2 + (h : ℝ) ^ 2)

/-- A circle has polar angle with cosine `C` and sine `S`; a ray makes with the pole an angle with
cosine `c`.  `share C S c` is the part of the circle that is less than 45 degrees from the ray:
`C c + S √(1 - c²) cos θ` is the scalar product, and `1 < 2 y²` says `|y| > cos 45°`. -/
noncomputable def share (C S c : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (-π)..π, if 1 < 2 * (C * c + S * √(1 - c ^ 2) * Real.cos θ) ^ 2 then (1 : ℝ) else 0

/-- A list of circles with weights: pairs (number of the circle, weight). -/
abbrev Law := List (ℕ × ℕ)

/-- Sum of the weights. -/
def Law.total (L : Law) : ℕ := (L.map Prod.snd).sum

/-- `L.near x`: the probability that a direction `u` is less than 45 degrees from a given ray with
squared cosine `x` to the pole.  Here `u` lies on a circle chosen with probability proportional to its
weight, at a uniform place on that circle.  This is `H(x)` of the text. -/
noncomputable def Law.near (L : Law) (x : ℝ) : ℝ :=
  (L.map fun r => (r.2 : ℝ) * share (latCos r.1) (latSin r.1) √x).sum / L.total

/-- The 18 circles of the law GENERAL of the text, rounded to circles with rational cosine and sine. -/
def generalLaw : Law :=
  [(179, 859), (358, 1761), (537, 2770), (717, 3773), (897, 4736), (1079, 5620), (1261, 6413),
   (1445, 7101), (1629, 7646), (1816, 8040), (2004, 8258), (2195, 8267), (2388, 8096), (2583, 7699),
   (2781, 6949), (2982, 5934), (3186, 4389), (3393, 1690)]

/-- The 20 circles of the law TOUCHED of the text, rounded in the same way. -/
def touchedLaw : Law :=
  [(104, 336), (209, 709), (313, 1137), (418, 1580), (523, 2031), (628, 2485), (732, 2924),
   (838, 3373), (943, 3817), (1049, 4257), (1156, 4670), (1262, 5075), (1369, 5520), (1477, 5937),
   (1585, 6392), (1694, 6895), (1802, 7534), (1912, 8537), (2023, 10478), (2134, 16313)]

/-! ### Covers -/

variable {V : Type}

/-- The gaps of the bases in `F` cover the open cap of 45 degrees around the line of `p`. -/
def CoversCap (x : V → E) (F : Finset (Finset V)) (p : E) : Prop :=
  ∀ u : E, Near u p → ∃ t ∈ F, InGap x t u

/-- The base `t` is *touched* by `p`: a ray of `t` is orthogonal to `p`.  (`StrictOrder.Touched x v t`
is `Touched x (x v) t`.) -/
def Touched (x : V → E) (p : E) (t : Finset V) : Prop := ∃ a ∈ t, ⟪x a, p⟫_ℝ = 0

open Classical in
/-- The untouched bases of `F`. -/
noncomputable def untouched (x : V → E) (F : Finset (Finset V)) (p : E) : Finset (Finset V) :=
  {t ∈ F | ¬Touched x p t}

end CapCircles
