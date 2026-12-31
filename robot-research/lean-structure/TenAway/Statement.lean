import FlatTwelve.Statement
import TwentyFiveExtra.Statement
import IntegralTurns.Statement

/-!
# Every ray misses ten bases, at most thirty rays: definitions (math-model 056ay)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: ALL right angles; `bases G`: ALL triangles; `mul G v`: the
number `r(v)` of bases through `v`; `Twelve x`: `IsKS x`, no ray can be left out, at most thirty rays, exactly twelve bases; `FlatTwelve.NoForm N H b m`: the search
`ordinary_mates.py b N H` leaves nothing (`Rules` lists what it uses; `m = 15` interior rays).  For a graph `G` of right angles and a LIST `T` of bases: `IsEmbedding G x`,
`GraphUncolourable G T`, `RayCritical G T`, `Flat T` (each ray in at most two), `FlatBudget.numExtra G T` (right angles outside the list), `codes T` (056r).
-/

open Classical TriangleRules
open TwoThreefold (bases mul Twelve)

namespace TenAway

/-! ### 1. The theorems -/

/-- **The theorem of 056ay**: at most thirty rays without a colouring: every ray is outside at least ten bases, `r(v) ≤ T - 10`. -/
def RuleOfTen : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ v, 10 ≤ ((bases (orthGraph x)).filter fun t => v ∉ t).card

/-- **Its consequence**: thirty rays, twelve bases, no ray can be left out: 6 rays are in two bases and 24 in one. -/
def SixOrdinary : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → Fintype.card V = 30 → (∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2) ∧
    (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card = 6 ∧ (Finset.univ.filter fun v => mul (orthGraph x) v = 1).card = 24

/-! ### 2. The search of this text -/

/-- **The four calculations of section 2**: `ordinary_mates.py 2 30` and `ordinary_mates.py 3 30`, for one and for two ordinary mates `H` (131,055 + 62,408 + 10,419 + 10,451
initial graphs; 513,757,271 + 160,723,887 + 877,753,507 + 479,688,275 nodes; no open leaf).  Same finite problem as the two searches of `FlatTwelve`, with 30 rays. -/
def FourCalculations : Prop := ∀ H b, H = 1 ∨ H = 2 → b = 2 ∨ b = 3 → FlatTwelve.NoForm 30 H b 15

/-! ### 3. Earlier results without a library of their own -/

/-- **057zl** (computer-assisted, not proved here), in its own words: "the bound `r(v) ≤ T - 10` holds except possibly at twelve bases on 30 rays". -/
def ExceptLastCase : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ¬((bases (orthGraph x)).card = 12 ∧ Fintype.card V = 30) →
    ∀ v, mul (orthGraph x) v + 10 ≤ (bases (orthGraph x)).card

section
variable {V : Type} [Fintype V]

/-- The systems of 056w: twelve listed bases that cover thirty rays, each in one or two; no colouring for the list and the right angles of `G`; ray-critical. -/
structure Listed (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)) : Prop where
  emb : IsEmbedding G x
  tri : ∀ t ∈ T, G.IsNClique 3 t
  flat : FlatBudget.Flat T
  unc : GraphUncolourable G T
  crit : ReflectedRepairs.RayCritical G T
  twelve : T.card = 12
  rays : (T.biUnion id).card = 30
end

/-- **056w** (computer-assisted, not proved here), its sections 2 to 5: "the two remaining cases in 056r are at `E = 26`", the tree (codes `10 20 20 20 21 22`) and the pentagon
(`11 11 11 20 21 21`), and neither exists. -/
def TwoCases : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), Listed x G T → FlatBudget.numExtra G T = 26 →
    BlockedCandidates.codes T ≠ [0, 1, 0, 3, 1, 1] ∧ BlockedCandidates.codes T ≠ [0, 0, 3, 1, 2, 0]

/-- **The theorem of 056w**: at least 27 right angles outside the list, at least 63 in all. -/
def TwentySevenListed : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), Listed x G T →
    27 ≤ FlatBudget.numExtra G T ∧ 63 ≤ TwentyFiveExtra.numRight G T

/-- **The numerical estimates of 056r that are not proved in Lean**: three winners at a deleted base (its section 3) and the turn of a mark (its section 5). -/
structure Estimates : Prop where
  winners : BlockedCandidates.ThreeWinners BlockedCandidates.jText
  turn : BlockedCandidates.MarkTurn

/-- **Everything that is assumed**, each a named statement; only `four` is new in 056ay. -/
structure Assumed : Prop where
  four : FourCalculations
  last : ExceptLastCase
  /-- 056x: at least twelve bases -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 056v, 056o, 056z, 057zh, 056ar with 056bm, 056ad, 047f, 057k -/
  earlier : FlatTwelve.Earlier

end TenAway
