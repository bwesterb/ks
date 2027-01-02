import TwentyAvailable.Main
import ManyMisses.Protect
import OrdinaryInteriors.Statement
import DenseStarts.Statement
import LooseFull.Statement

/-!
# Two prescribed rays and nine bases left (math-model 107zzc, 107zzd): statements

From earlier libraries: `bases G`: ALL bases; `mul G v`: the number of bases through `v`; `missed G u v`: the bases without `u` and `v`; `av B M`: the available rays (in a base of `B`, not marked); `nm B M`: the number of
marks, counted per base; `Good x u v`: some independent selection contains `u` and `v` and meets all bases but at most one.
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul Together load)
open FourMarksNine ProjectChoice
open OneCut (RayCritical)

namespace TwoPrescribed
variable {V : Type} [Fintype V] (x : V → E)

/-- The marked rays: at a right angle to `u` or `v`. -/
def Marks (u v : V) : Set V := {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}

/-- The available rays. -/
noncomputable def Av (u v : V) : Finset V := av (missed (orthGraph x) u v) (Marks x u v)

/-- **The choice of the theorems**: two compatible rays that meet all but nine bases, at most five marks there. -/
structure Choice (u v : V) : Prop where
  ne : u ≠ v
  compatible : ¬(orthGraph x).Adj u v
  nine : #(missed (orthGraph x) u v) = 9
  five : nm (missed (orthGraph x) u v) (Marks x u v) ≤ 5

/-- What is known of every failure (107zz, 107zzb), at any order. -/
structure Failure (u v : V) : Prop where
  ks : IsKS x
  choice : Choice x u v
  fail : ¬Good x u v
  marks : nm (missed (orthGraph x) u v) (Marks x u v) = 5
  weights : ∀ a ∈ Av x u v, mul (orthGraph x) a = 1 ∨ mul (orthGraph x) a = 2
  total : #(Av x u v) + #{a ∈ Av x u v | mul (orthGraph x) a = 2} = 22
  degree : ∀ a ∈ Av x u v, 3 ≤ #{b ∈ Av x u v | (orthGraph x).Adj a b}

/-- **What sections 2 and 3 of 107zzc exclude**: thirteen bases, 20 or 21 available rays, the other four bases split 3 + 1 or 2 + 2. -/
structure Left13 (u v : V) : Prop extends Failure x u v where
  order : Fintype.card V ≤ 30
  thirteen : #(bases (orthGraph x)) = 13
  available : #(Av x u v) = 20 ∨ #(Av x u v) = 21
  split : mul (orthGraph x) u = 3 ∧ mul (orthGraph x) v = 1 ∨ mul (orthGraph x) u = 1 ∧ mul (orthGraph x) v = 3 ∨ mul (orthGraph x) u = 2 ∧ mul (orthGraph x) v = 2

/-- **The search of 107zzc.**  (That graphs, lists and attachments cover all such families is part of the hypothesis.) -/
def Run13 : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (u v : V), ¬Left13 x u v

/-- **What sections 1 to 3 of 107zzd exclude**: twelve bases, `u` in two of them and `v` in one. -/
structure Left12 (u v : V) : Prop extends Failure x u v where
  crit : RayCritical x
  order : Fintype.card V = 30
  twelve : #(bases (orthGraph x)) = 12
  once_or_twice : ∀ w, mul (orthGraph x) w = 1 ∨ mul (orthGraph x) w = 2
  split : mul (orthGraph x) u = 2 ∧ mul (orthGraph x) v = 1
  available : 20 ≤ #(Av x u v) ∧ #(Av x u v) ≤ 22
  /-- every other ray is a neighbour of one of the two -/
  neighbours : #{w | w ∈ Marks x u v} + #(Av x u v) = 28
  common : #{w | (orthGraph x).Adj u w ∧ (orthGraph x).Adj v w} ≤ 1
  /-- the private choice has a neighbour outside its base -/
  outside : ∃ w, (orthGraph x).Adj v w ∧ ¬Together (orthGraph x) v w
  /-- 066k -/
  extra_private : ∀ a b, (orthGraph x).Adj a b → ¬Together (orthGraph x) a b → mul (orthGraph x) a = 1 ∨ mul (orthGraph x) b = 1
  /-- 056n, section 4 -/
  extra_load : ∀ a b, (orthGraph x).Adj a b → ¬Together (orthGraph x) a b → load (orthGraph x) a + load (orthGraph x) b ≤ 8
  /-- 057zh -/
  loads : ∀ a, mul (orthGraph x) a + load (orthGraph x) a ≤ 6
  /-- 056av -/
  ordinary_base : ∀ t ∈ bases (orthGraph x), (∀ a ∈ t, mul (orthGraph x) a = 2) → ∃ w, mul (orthGraph x) w = 2 ∧ ∀ a ∈ t, ¬(orthGraph x).Adj a w

/-- **The search of 107zzd.** -/
def Run12 : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (u v : V), ¬Left12 x u v

/-- **056n, section 4**: through thirty rays with twelve bases, `k(a) + k(b) ≤ 8` at an extra pair. -/
def PairLoad : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → #(bases (orthGraph x)) = 12 → ∀ a b, (orthGraph x).Adj a b → ¬Together (orthGraph x) a b →
  load (orthGraph x) a + load (orthGraph x) b ≤ 8

end TwoPrescribed
