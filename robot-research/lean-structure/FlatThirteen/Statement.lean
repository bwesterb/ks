import SevenChoices.Main
import SixUntouched.Statement
import TwoHighStars.Statement

/-!
# No flat system on 29 covered rays with thirteen bases (math-model 097l): statements

From earlier libraries: `LooseFull.Flat x`: 29 rays without a labelling, exactly thirteen bases, every ray in one or two of them; `bases G`: ALL bases; `mul G v`: the number of bases through `v`; `NoFull x`: no base has all its
rays in two bases; `IsMatching x M`: rays in two bases each, no two in a common base.  Ordinary: in two bases; private: in one.
-/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open OneCut (RayCritical)
open LooseFull (Flat kk)
open InternalRays (NoFull)
open NoSharedExtra (IsMatching)
open TwoHighStars (sharedMates)

namespace FlatThirteen

section
variable {V : Type} [Fintype V] (x : V → E)

/-- **Seven choices and the missed base** `F`: independent, five ordinary and two private rays, in every base except `F`. -/
structure Seven (S F : Finset V) : Prop where
  indep : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b
  five : #{v ∈ S | mul (orthGraph x) v = 2} = 5
  two : #{v ∈ S | mul (orthGraph x) v = 1} = 2
  seven : #S = 7
  base : F ∈ bases (orthGraph x)
  missed : ∀ v ∈ S, v ∉ F
  met : ∀ t ∈ bases (orthGraph x), t ≠ F → ∃ v ∈ S, v ∈ t

/-- `q`: the number of ordinary axes of the frame `F`. -/
noncomputable def qq (F : Finset V) : ℕ := #{a ∈ F | mul (orthGraph x) a = 2}

/-- `h`: the number of interior choices, at a right angle to no axis. -/
noncomputable def hh (S F : Finset V) : ℕ := #{v ∈ S | ∀ a ∈ F, ¬(orthGraph x).Adj a v}

/-- The sum of `k` over the frame (`k_eq`: this `kk` is the `k` of the text). -/
noncomputable def ks (F : Finset V) : ℕ := ∑ a ∈ F, kk (orthGraph x) a

/-- **The moves of section 2**: exchange a blocker `y` for its axis `a` of the same multiplicity; the next missed base is the base of `y` without `a`. -/
inductive Reach (S F : Finset V) : Finset V → Finset V → Prop
  | start : Reach S F S F
  | move {S' F' : Finset V} {a y : V} {t : Finset V} : Reach S F S' F' → a ∈ F' → y ∈ S' → (orthGraph x).Adj a y → mul (orthGraph x) a = mul (orthGraph x) y →
      t ∈ bases (orthGraph x) → y ∈ t → a ∉ t → Reach S F (insert a (S'.erase y)) t

/-- **The data of the search in row `q h`**, with every test of sections 1 to 4 that concerns the whole family. -/
structure Setup (S F : Finset V) (q h : ℕ) : Prop where
  crit : RayCritical x
  flat : Flat x
  no_full : NoFull x
  /-- 094g: no extra pair of ordinary rays -/
  ordinary : ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → (orthGraph x).Adj u v → ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t
  /-- 094i: one of the fifteen diagrams -/
  three_odd : Nat.card {c : (LooseFull.bg (orthGraph x)).ConnectedComponent // Nat.card c.supp % 2 = 1} = 3
  at_most : ∀ M : Finset V, IsMatching x M → #M ≤ 5
  seven : Seven x S F
  q_eq : qq x F = q
  h_eq : hh x S F = h
  /-- each choice that is not interior blocks exactly one axis -/
  one_axis : ∀ v ∈ S, (∀ a ∈ F, ¬(orthGraph x).Adj a v) ∨ ∃! a, a ∈ F ∧ (orthGraph x).Adj a v
  /-- each axis is blocked -/
  blocked : ∀ a ∈ F, ∃ v ∈ S, (orthGraph x).Adj a v
  /-- the old base of an ordinary axis: one ordinary choice, and a private ray -/
  old : ∀ a ∈ F, mul (orthGraph x) a = 2 → ∃ m ∈ S, mul (orthGraph x) m = 2 ∧ ∃ p, mul (orthGraph x) p = 1 ∧ a ≠ m ∧ a ≠ p ∧ m ≠ p ∧ {a, m, p} ∈ bases (orthGraph x) ∧ {a, m, p} ≠ F
  /-- a sole blocker has a side with both mates blocked by other choices -/
  sole : ∀ a ∈ F, ∀ y ∈ S, (orthGraph x).Adj a y → (∀ z ∈ S, (orthGraph x).Adj a z → z = y) →
    ∃ t ∈ bases (orthGraph x), y ∈ t ∧ a ∉ t ∧ ∀ z ∈ t, z ≠ y → ∃ w ∈ S, w ≠ y ∧ (orthGraph x).Adj z w
  /-- 057zh: six bases untouched by each ray and its plane -/
  load : ∀ v, mul (orthGraph x) v + TwoThreefold.load (orthGraph x) v + 6 ≤ 13
  /-- 047f -/
  interiors : ∀ e : Fin 3 → E, Orthonormal ℝ e → 15 ≤ #{v | SevenApart30.Interior (TwelveInterior.coords e (x v))}
  /-- 094i, section 1: an ordinary ray with four private mates has two extra neighbours -/
  extras : ∀ v, mul (orthGraph x) v = 2 → sharedMates (orthGraph x) v = 0 → 2 ≤ CommonMate.extraDeg (orthGraph x) v
  /-- the moves, at `h = 4`: every selection that is reached is of the same kind, has one blocker for each axis, no more ordinary axes, and for the same number no greater sum of `k` -/
  moves : h = 4 → ∀ S' F', Reach x S F S' F' → Seven x S' F' ∧ (∀ a ∈ F', ∃! v, v ∈ S' ∧ (orthGraph x).Adj a v) ∧ qq x F' ≤ q ∧ (qq x F' = q → ks x F' ≤ ks x F)

end

/-- **A row of the table of section 4**: no candidate.  (That the frames and completions cover all such families is part of the hypothesis.) -/
def Row (q h : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S F : Finset V), ¬Setup x S F q h

/-- The fifteen rows. -/
def Runs : Prop := ∀ q ≤ 2, ∀ h ≤ 4, Row q h

/-- **094i**: no full base. -/
def NoFullBase : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → NoFull x

/-- **The theorem of 097l**: 29 rays with exactly thirteen bases, each ray in one or two of them, have a labelling. -/
def NoFlat : Prop := ∀ (V : Type) [Fintype V] (x : V → E), ¬Flat x

/-- **098 at 29 rays**: a ray-critical family with thirteen bases has no ray in four bases, and at most two rays in three. -/
def AtMostTwo : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V = 29 → #(bases (orthGraph x)) = 13 → (∀ v, mul (orthGraph x) v ≤ 3) ∧ #{v | mul (orthGraph x) v = 3} ≤ 2

/-- **The consequence**: one or two threefold rays. -/
def OneOrTwo : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V = 29 → #(bases (orthGraph x)) = 13 → #{v | mul (orthGraph x) v = 3} = 1 ∨ #{v | mul (orthGraph x) v = 3} = 2

end FlatThirteen
