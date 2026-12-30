import Polygon.Exact
import ThreeLoose.Main

/-!
# Polygons with two orthogonal sides, and the number of right angles: definitions and statements

Only definitions and statements (as `Prop`s).  Proofs: `Quadrant.lean`, `Main.lean`, `Area.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `IsSmallestKS x`, `orthGraph x`
(`lean-rules`); `Position b u`, `Wrong b u`, `Poly a u` (`Polygon`: a base with neighbours; the
directions at which it goes wrong; the directions nearer to `a` than to every `u j`);
`IsTable` (`TakeOver`); `numExtra G`, the number of *extra* right angles (in no common base), and
`Pieces x L W` (`ThreeLoose`: loose bases and bow-ties without common rays, no other bases).
-/

open Classical TriangleRules
open scoped InnerProductSpace

namespace Mates

/-- The share of the part of a polygon around `v` between two neighbouring sides whose feet are the
angle `x` apart (together with the opposite polygon's part): all sides touch the circle of 45 degrees. -/
noncomputable def f (x : ℝ) : ℝ :=
  x / Real.pi - 1 + 2 / Real.pi * Real.arccos (Real.sin (x / 2) / √2)

/-- The share of a quadrant between the two mates that contains `a` further sides, equally spaced. -/
noncomputable def s (a : ℕ) : ℝ := (a + 1) * f (Real.pi / (2 * (a + 1)))

/-- `Q*(d)`: the least of `s a + s b` over `a + b = d`. -/
noncomputable def Qstar (d : ℕ) : ℝ :=
  (Finset.range (d + 1)).inf' ⟨0, by simp⟩ fun a => s a + s (d - a)

/-- **Theorem C.**  A base whose rays have `d 0, d 1, d 2` neighbours, in any position, goes wrong
for at most the share `1 - Q*(d 0) - Q*(d 1) - Q*(d 2)` of the directions. -/
def TheoremC : Prop :=
  TakeOver.IsTable fun d => 1 - ∑ i, Qstar (d i)

/-- The bases of `x` that contain the ray `v`. -/
noncomputable def through {V : Type} [Fintype V] (x : V → E) (v : V) : Finset (Finset V) :=
  {t ∈ (orthGraph x).cliqueFinset 3 | v ∈ t}

/-- Every ray lies in one, two or three bases, and of two rays of a base at least one lies in no
other base.  So the bases form loose bases, bow-ties, and stars of three. -/
structure Stars {V : Type} [Fintype V] (x : V → E) : Prop where
  one : ∀ v, 1 ≤ (through x v).card
  three : ∀ v, (through x v).card ≤ 3
  mates : ∀ t ∈ (orthGraph x).cliqueFinset 3, ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
    (through x v).card = 1 ∨ (through x w).card = 1

/-- **The count.**  A Kochen-Specker system of `n` rays and `T` bases as in `Stars` has at least
`n + 33 - 3 T` extra right angles. -/
def CountTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Stars x →
    Fintype.card V + 33 ≤ 3 * ((orthGraph x).cliqueFinset 3).card +
      ThreeLoose.numExtra (orthGraph x)

/-- **Three loose bases and four bow-ties** (29 rays, 11 bases): at least 29 extra right angles.
Any system of this shape, not only a smallest one. -/
def TwentyNine : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ThreeLoose.Pieces x L W →
      29 ≤ ThreeLoose.numExtra (orthGraph x)

/-- The same for a smallest system with 29 rays, 11 bases and exactly three loose bases: that it has
this shape need not be assumed. -/
def TwentyNineSmallest : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsSmallestKS x → Fintype.card V = 29 →
    ((orthGraph x).cliqueFinset 3).card = 11 →
    (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = 3 →
      29 ≤ ThreeLoose.numExtra (orthGraph x)

end Mates
