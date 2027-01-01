import SevenApart.Forced
import SevenApart.Four

/-!
# A bound on the shared rays: definitions (math-model 096c)

From the earlier libraries: `IsRays x`: the vectors `x a` of real three-space are nonzero and on different
lines; `IsBase x t`: `t` consists of three rays, pairwise at a right angle; `NoRightAngle x c`: no two different
members of `c` are at a right angle; `Uncolourable x F`: every such `c` misses a base of the list `F`.
The list `F` need not contain all the bases; all right angles are respected.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart
open Classical

namespace SharedRays

variable {V : Type}

/-- The number `r(v)` of listed bases that contain `v`. -/
noncomputable def mult (F : Finset (Finset V)) (v : V) : ℕ := (F.filter fun t => v ∈ t).card

/-- The listed bases missed by the selection `S`. -/
noncomputable def missed (F : Finset (Finset V)) (S : Finset V) : Finset (Finset V) := F.filter fun t => ∀ a ∈ t, a ∉ S

/-- A selection: no two members at a right angle. -/
def Sel (x : V → E) (S : Finset V) : Prop := NoRightAngle x (S : Set V)

/-- An uncolourable list of bases of distinct rays. -/
structure System (x : V → E) (F : Finset (Finset V)) : Prop where
  rays : IsRays x
  base : ∀ t ∈ F, IsBase x t
  uncol : Uncolourable x F

/-- In every uncolourable system a selection of `k` rays misses at least `m` bases. -/
def Misses (k m : ℕ) : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)), System x F →
  ∀ S : Finset V, Sel x S → S.card = k → m ≤ (missed F S).card

/-- **Hypothesis: 064zzh** (by hand there): five rays, no two at a right angle, miss at least two bases. -/
def FiveMissTwo : Prop := Misses 5 2

/-- **Hypothesis: 096**, first part (by hand there): four such rays miss at least three bases. -/
def FourMissThree : Prop := Misses 4 3

/-- **Hypothesis: 096**, second part (by hand there): three such rays miss at least four bases. -/
def ThreeMissFour : Prop := Misses 3 4

/-- `v` can be added to the selection `S`. -/
def Available (x : V → E) (S : Finset V) (v : V) : Prop := ∀ s ∈ S, ⟪x v, x s⟫_ℝ ≠ 0

/-- A missed base with exactly one available axis, and that axis added. -/
def Step (x : V → E) (F : Finset (Finset V)) (S S' : Finset V) : Prop :=
  ∃ t ∈ missed F S, ∃ v ∈ t, Available x S v ∧ (∀ w ∈ t, Available x S w → w = v) ∧ S' = insert v S

end SharedRays
