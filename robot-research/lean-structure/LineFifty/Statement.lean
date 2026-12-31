import HigherCounts.Statement

/-!
# One more extra right angle for line 50 of `flat12.txt`: definitions and the theorem

The text is `GAIN.md` of M478: twelve bases on 29 rays in the pattern of line 50,
`0,1,2 0,3,4 5,6,7 5,8,9 10,11,12 10,13,14 1,15,16 17,18,19 17,20,21 2,22,23 3,24,25 26,27,28`, need at least 28 right angles outside the bases; the bound before was 27.

Only definitions.  `Rows.lean`: the finite enumeration and the integer prices; `Main.lean`: the theorem `lineFifty : Named → LineFifty`; `Examples.lean`: controls; `Ax.lean`: axioms.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines without a colouring; `orthGraph x`: the graph of ALL right angles.  For a graph `G`:
`EndPrices.bases G`: ALL triangles; `IsShared G v`: `v` lies in two bases or more (a *centre*); `Partner G v u`: joined, in no common base (an *extra pair*); `zz`, `mm`, `qq`: the numbers `z`, `m`, `q` of centre
mates, of extra neighbours, of extra neighbours that are centres.  `HigherCounts.AtLeast i n`: if the bases of a system of 29 rays are exactly those of line `i` (counted from 1), renamed, then it
has at least `n` extra pairs and at least `n + 36` right angles.

**What is assumed** is the structure `Named`, five results of other texts, nothing else.  In particular:
* no price is assumed: those that are used are theorems of `ManyMates` and `HigherCounts` (some are weaker than in the text);
* the two degree inequalities of 056r, the savings of 046f and the inequality of 066c are theorems of `SavingsProof`, `TwentyFiveExtra`, `HigherCounts`;
* 056ag (every ray in one or two bases) is not needed: here it is a property of the pattern;
* 066g is not needed beside 066i, and `E ≥ 27` (056r) is not assumed: `E = 24, 25, 26` are checked too.
-/

open Classical TriangleRules

namespace LineFifty

/-- **The systems of 066i**: 29 real rays without a colouring, exactly twelve bases, every ray in a base. -/
structure Covered {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  order : Fintype.card V = 29
  twelve : (EndPrices.bases (orthGraph x)).card = 12
  cover : ∀ v, ∃ t ∈ EndPrices.bases (orthGraph x), v ∈ t

/-- **A small end** of an extra pair of centres: `z = m = q = 1`, or `z = 0`, `m = 2`, `q = 1`. -/
def SmallEnd {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  EndPrices.zz G v = 1 ∧ EndPrices.mm G v = 1 ∧ EndPrices.qq G v = 1 ∨ EndPrices.zz G v = 0 ∧ EndPrices.mm G v = 2 ∧ EndPrices.qq G v = 1

/-- **066i**: the extra pairs of centres form a matching, with small ends.  `Covered`, `SmallEnd` and this statement have the same words as in the library `OrdinaryMatching` (M481). -/
def OrdinaryMatching : Prop := ∀ {V : Type} [Fintype V] (x : V → E), Covered x →
  (∀ v u w, EndPrices.IsShared (orthGraph x) v → EndPrices.IsShared (orthGraph x) u → EndPrices.IsShared (orthGraph x) w → Partner (orthGraph x) v u → Partner (orthGraph x) v w → u = w) ∧
  ∀ v u, EndPrices.IsShared (orthGraph x) v → EndPrices.IsShared (orthGraph x) u → Partner (orthGraph x) v u → SmallEnd (orthGraph x) v ∧ SmallEnd (orthGraph x) u

/-- **The named hypotheses**: five results of other texts that rest on computer searches; none is proved here. -/
structure Named : Prop where
  /-- 056x: at least twelve bases through thirty rays.  It gives `m ≥ 1` at the private rays and at the code 10 (with 046f). -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 057zh for rays: `z + m + q ≤ 4` at a centre, `≤ 5` at a private ray -/
  load : SixUntouched.LoadBound
  /-- 056bq: with ten bases on at most 24 rays any ray can be given zero.  It gives `m ≥ 2` at the code 00 (066e, section 1). -/
  forcing : HigherCounts.TenForcing
  /-- 066d: a redundant base of three centres costs 28 extra pairs.  It gives `m ≥ 1` at the code 20 if `E ≤ 27`. -/
  redundant : HigherCounts.RedundantBase
  /-- 066i -/
  matching : OrdinaryMatching

/-- **The theorem**: at least 28 extra pairs, hence at least 64 right angles, on line 50. -/
def TwentyEight : Prop := HigherCounts.AtLeast 50 28

end LineFifty
