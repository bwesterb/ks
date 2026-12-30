import SevenCaps.Checker
import Cutting.Statement
import CapCircles.Statement

/-!
# Seven gaps of bases cannot cover a cap of 45 degrees: definitions

Hand proof: math-model 025b (`math-model/cap-cover`, "Seven bases cannot force a zero"), with the extension lemma of the
lean-handoff and of 025d.  Definitions only.  The finite check of the text is a hypothesis `FiniteCheck` about whole numbers in
`Core.lean`; `Main.lean` discharges it.

Reused: `Exchange.IsBase x t` (three pairwise orthogonal rays), `CapCircles.CoversCap x F p` (every direction less than 45
degrees from `p` lies in the gap of a base of `F`: no ray of that base is less than 45 degrees from it), `Cutting.Forces x F v`
(every choice of rays with `v` and without a right angle misses a base of `F`), `Cutting.BasePrice k` (whenever a finite list of
bases that miss `v` forces `v` to 0, it has at least `k` members).
-/

namespace SevenCaps

/-- **The finite check.**  `Λ`: circles and pairs of circles with weights.  `L`: table of safe half widths on
intervals of squared heights.  `T`: a tree of triangular cells, with a transport plan for every row in every cell.  All three
functions are evaluated on natural numbers and integers; there is no real number in this statement. -/
structure FiniteCheck (Λ : Law) (L : Line) (T : Tri) : Prop where
  law : Λ.ok = true
  table : lineOK Λ.radii L 1 0 = true
  cells : triOK Λ (Λ.total * W) T 1 0 0 0 true L L L = true

/-- A list of bases is *uncolourable* if no set of rays without a right angle meets every base of the list. -/
def Uncolourable {V : Type} (x : V → TriangleRules.E) (F : Finset (Finset V)) : Prop :=
  ∀ c : Set V, Cutting.NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c

end SevenCaps
