import ExtraPairThirty.Main
import LooseFull.Statement
import TwelveOff29.Statement

/-! # At least thirteen bases through 29 rays (math-model 087g, with 092d)

Goal: `LooseFull.ThirteenBases`, which other libraries have as a hypothesis, and its consequence for twelve bases on thirty rays. -/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away side
open TwoThreefold (bases mul Together)
open CommonMate (Extra extraDeg)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open NineOff (numB)
open TwelveOff29 (graph Closed size Longest paths NoPair)

namespace ThirteenBelowThirty

/-- **What is known by hand** (092d section 3, 087g sections 1 and 2) about a ray-critical family of `N` rays with twelve bases and without a base of three ordinary rays.
`graph G` is the graph of bases: two bases are joined if they share a ray. -/
structure Facts {V : Type} [Fintype V] (x : V → E) (N : ℕ) : Prop where
  crit : RayCritical x
  order : Fintype.card V = N
  twelve : numB x = 12
  /-- every ray is private or ordinary; `36 - N` are ordinary -/
  flat : ∀ v, 1 ≤ mul (orthGraph x) v ∧ mul (orthGraph x) v ≤ 2
  ordinary : (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card + N = 36
  /-- the graph of bases has maximum degree two, no cycle of length three or four, and `N - 24` path components -/
  two : ∀ b, (graph (orthGraph x)).degree b ≤ 2
  short : FlatFits.NoShortRing (graph (orthGraph x))
  paths : Multiset.card (paths (graph (orthGraph x))) + 24 = N
  /-- 092c -/
  pairs : NoPair (orthGraph x)
  /-- 091m: an ordinary ray has at least `28 - N` ordinary mates -/
  mates : ∀ v, mul (orthGraph x) v = 2 → 28 ≤ N + sharedMates (orthGraph x) v ∧ sharedMates (orthGraph x) v ≤ 2
  /-- 066k, section 1 -/
  two_extra : ∀ v, mul (orthGraph x) v = 2 → sharedMates (orthGraph x) v = 0 → 2 ≤ extraDeg (orthGraph x) v
  /-- 047f -/
  degrees : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, (orthGraph x).degree v + 12 ≤ N

/-- **The choice of the frame** `F` with its neighbours `U`, `W`: on a longest cycle; or there is no cycle and `F` is the middle of a longest path, `U` before it (on the longer arm)
and `W` after it. -/
def Root {B : Type} [Fintype B] (H : SimpleGraph B) (F U W : B) : Prop :=
  (Closed H (H.connectedComponentMk F) ∧ ∀ C, Closed H C → size H C ≤ size H (H.connectedComponentMk F)) ∨
  ((∀ C, ¬Closed H C) ∧ ∃ (n : ℕ) (f : Fin n → B) (h₀ : n / 2 - 1 < n) (h₁ : n / 2 < n) (h₂ : n / 2 + 1 < n), 3 ≤ n ∧ Longest H n f ∧
    f ⟨n / 2, h₁⟩ = F ∧ f ⟨n / 2 - 1, h₀⟩ = U ∧ f ⟨n / 2 + 1, h₂⟩ = W)

/-- **A run of 087g** for `N` rays and a key: the base `F = {a, b, c}` with the ordinary rays `a`, `b` and the private ray `c` is chosen as in section 1, `a` lies in `U`, `b` in `W`,
and `i`, `j` are the numbers of further bases that meet `U`, `W` (the uses of the old normals of the planes of `a` and `b`).  No such family exists. -/
def NoRooted (N i j : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Facts x N → ∀ (F U W : {t // t ∈ bases (orthGraph x)}) (a b c : V), F.1 = {a, b, c} → F ≠ U → F ≠ W → U ≠ W → a ∈ U.1 → b ∈ W.1 →
    mul (orthGraph x) a = 2 → mul (orthGraph x) b = 2 → mul (orthGraph x) c = 1 → (graph (orthGraph x)).degree U = i + 1 → (graph (orthGraph x)).degree W = j + 1 →
    Root (graph (orthGraph x)) F U W → False

/-- **The runs of 087g**: keys 33, 41, 49 for 26, 27, 28 rays. -/
structure Runs : Prop where
  k33 : ∀ N, 26 ≤ N → N ≤ 28 → NoRooted N 1 1
  k41 : ∀ N, 26 ≤ N → N ≤ 28 → NoRooted N 1 0
  k49 : ∀ N, 26 ≤ N → N ≤ 28 → NoRooted N 0 0

/-- **The runs of 092d**: keys 22224 to 22228, in the words of `NineOff`: no critical family of `N` rays with twelve bases has a base of three ordinary rays (then exactly eight bases
avoid it). -/
def Runs092d : Prop := ∀ N, 24 ≤ N → N ≤ 28 → NineOff.NoFrame N 12 2 2 2

/-- **The earlier results.** -/
structure Cited : Prop where
  /-- 057zj, 056ay, 047f, 056x, 057zh, 091m; 066j; the runs of 092c -/
  before : ExtraPairThirty.Through29
  /-- 089 -/
  zero : NineOff.PrescribedZero
  /-- 087f -/
  order29 : TwelveOff29.AtLeast13

end ThirteenBelowThirty
