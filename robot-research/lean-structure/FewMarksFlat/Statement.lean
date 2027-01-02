import FewMarksThirty.Small
import SharedPerpendiculars.Statement
import NoSharedExtra.Count

/-!
# Two ordinary choices with at most five marks on 29 rays (math-model 107v): statements

`LooseFull.Flat x`: 29 rays without a colouring, thirteen bases, each ray in one or two.  `marks`, `Compatible`, `fulls`, `ords`: see `FewMarksPair.Statement` (107u); `IsMatching`: 094g. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open LooseFull (kk Flat)
open FewMarksPair
open NoSharedExtra (IsMatching)

namespace FewMarksFlat

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- `ζ`: the other ordinary rays at a right angle to `u` or `v`. -/
noncomputable def zeta (u v : V) : ℕ := #{w | mul G w = 2 ∧ w ≠ u ∧ w ≠ v ∧ (G.Adj u w ∨ G.Adj v w)}

/-- The available rays: members of a base without `u`, `v`, at a right angle to neither. -/
noncomputable def avail (u v : V) : Finset V := {w | ¬G.Adj u w ∧ ¬G.Adj v w ∧ ∃ t ∈ bases G, u ∉ t ∧ v ∉ t ∧ w ∈ t}

/-- `h(p)`: the ordinary mates of `p`. -/
noncomputable def hmates (p : V) : ℕ := #{w | mul G w = 2 ∧ G.Adj p w ∧ TwoThreefold.Together G p w}

/-- The cap on `h + q` at a private ray, for `h = 0, 1, 2`; `L` is the limit on `ζ`. -/
def cap (L h : ℕ) : ℕ := if h = 2 then (if L < 4 then 4 else 3) else if h = 1 then 3 else if L < 4 then 3 else 2

end

/-- The greatest matchings of the graph of the bases have `n` edges. -/
def Nu {V : Type} [Fintype V] (x : V → E) (n : ℕ) : Prop := (∃ M : Finset V, IsMatching x M ∧ #M = n) ∧ ∀ M : Finset V, IsMatching x M → #M ≤ n

/-- **The input of the run with the limit `L`** (section 2): `f` full bases, greatest matching `n`, no extra pair of ordinary rays, the bounds on `k`, the caps, and for every compatible pair with `ζ ≤ L`:
`k(u) + k(v) ≥ 6`, and at least `6 + r` if there is a common perpendicular in `r` bases (so 8 if it is ordinary, 7 if it is private). -/
structure Input (L f n : ℕ) {V : Type} [Fintype V] (x : V → E) : Prop where
  flat : Flat x
  full : fulls (orthGraph x) = f
  nu : Nu x n
  noExtra : ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → (orthGraph x).Adj u v → ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t
  ordinary : ∀ v, mul (orthGraph x) v = 2 → 2 ≤ kk (orthGraph x) v ∧ kk (orthGraph x) v ≤ 5
  capped : ∀ p, mul (orthGraph x) p = 1 → hmates (orthGraph x) p ≤ 2 ∧ ords (orthGraph x) p ≤ cap L (hmates (orthGraph x) p)
  tested : ∀ u v, Compatible (orthGraph x) u v → zeta (orthGraph x) u v ≤ L → 6 ≤ kk (orthGraph x) u + kk (orthGraph x) v ∧
    ∀ w, (orthGraph x).Adj u w → (orthGraph x).Adj v w → 6 + mul (orthGraph x) w ≤ kk (orthGraph x) u + kk (orthGraph x) v

/-- **A row**: nothing is left.  (That the patterns of 094h cover all families with these `f`, `n` is part of the hypothesis.) -/
def Row (L f n : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), ¬Input L f n x

/-- **The runs**: all six rows at the limit 8 (no limit), and at the limit 3 the three rows that were completed for all their patterns. -/
structure Runs : Prop where
  all05 : Row 8 0 5
  all14 : Row 8 1 4
  all15 : Row 8 1 5
  all24 : Row 8 2 4
  all25 : Row 8 2 5
  all34 : Row 8 3 4
  three05 : Row 3 0 5
  three14 : Row 3 1 4
  three25 : Row 3 2 5

/-- **The kinds of the sixty patterns of 094h.** -/
def Kinds : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∃ n, Nu x n ∧ (fulls (orthGraph x), n) ∈ ({(0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4)} : Finset (ℕ × ℕ))

/-- The cited results: 087g, 057zh, 093, 094h. -/
structure Cited : Prop where
  thirteen : LooseFull.ThirteenBases
  load : SixUntouched.LoadBound
  one : ForcedOne.OneNeeds 25
  noExtra : SharedPerpendiculars.NoExtra
  kinds : Kinds

/-- **The theorem of 107v**: some compatible pair of ordinary rays leaves at most five marks; and with `ζ ≤ 3` if there is no full base, or for one full base and `n = 4`, or for two and `n = 5`. -/
def Theorem107v : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → (∃ u v, Compatible (orthGraph x) u v ∧ marks (orthGraph x) u v ≤ 5) ∧
  ((fulls (orthGraph x) = 0 ∨ (fulls (orthGraph x) = 1 ∧ Nu x 4) ∨ (fulls (orthGraph x) = 2 ∧ Nu x 5)) → ∃ u v, Compatible (orthGraph x) u v ∧ marks (orthGraph x) u v ≤ 5 ∧ zeta (orthGraph x) u v ≤ 3)

/-- **Section 1, the number of available rays**: `27 - M - (o - 2 - ζ)` for `o` ordinary rays; for 29 rays this is `19 - M + ζ`. -/
def Available : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Family G → ∀ u v, Compatible G u v →
  #(avail G u v) + marks G u v + #{w : V | mul G w = 2} = 29 + zeta G u v

end FewMarksFlat
