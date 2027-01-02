import FourMarksNine.Plane
import FewMarksFlat.Main
import SlidingBasis.Statement

/-!
# Two choices cannot cause the obstruction with two stars (math-model 107w): statements

`times B v`: the number of lists of `B` with `v`; `Repair G B M`: an independent set of available rays meeting at least eight of the nine bases (both from M630, 107y/090g). -/

open Classical Finset TriangleRules
open scoped InnerProductSpace
open TwoThreefold (bases mul)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair)

namespace FourMarksNine

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (B : Finset (Finset V)) (M : Set V)

/-- **Nine bases**, all bases on their union.  `M` is the set of the marked rays. -/
structure Nine : Prop where
  sub : B ⊆ bases G
  nine : #B = 9
  all : ∀ t ∈ bases G, (∀ v ∈ t, ∃ s ∈ B, v ∈ s) → t ∈ B

/-- The available rays. -/
noncomputable def av : Finset V := {v | v ∉ M ∧ 1 ≤ times B v}

/-- The number of marks. -/
noncomputable def nm : ℕ := ∑ t ∈ B, #{v ∈ t | v ∈ M}

/-- The size of the list at `t`. -/
noncomputable def sz (t : Finset V) : ℕ := #{v ∈ t | v ∉ M}

/-- The number of lists of size `j`. -/
noncomputable def cnt (j : ℕ) : ℕ := #{t ∈ B | sz M t = j}

/-- The available rays in two or more lists. -/
noncomputable def rep : Finset V := {v | v ∉ M ∧ 2 ≤ times B v}

/-- **What the three supports of 090f have in common**: lists of sizes 1, 2, 2, 2, 3, 3, 3, 3, 3, and six repeated rays, each in two lists. -/
structure Support : Prop where
  sizes : cnt B M 1 = 1 ∧ cnt B M 2 = 3 ∧ cnt B M 3 = 5
  six : #(rep B M) = 6
  twice : ∀ v ∈ rep B M, times B v = 2

/-- **The two pentagons**: five of the repeated rays are in two full lists each; one list consists of repeated rays, and two of its members are in a further list with another repeated ray. -/
structure Pentagon : Prop extends Support B M where
  five : ∃ P ⊆ rep B M, #P = 5 ∧ ∀ v ∈ P, #{t ∈ B | v ∈ t ∧ sz M t = 3} = 2
  centre : ∃ t ∈ B, (∀ v ∈ t, v ∈ rep B M) ∧ ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ (∃ s ∈ B, a ∈ s ∧ s ≠ t ∧ ∃ d ∈ s, d ≠ a ∧ d ∈ rep B M) ∧ ∃ s ∈ B, b ∈ s ∧ s ≠ t ∧ ∃ d ∈ s, d ≠ b ∧ d ∈ rep B M

/-- **The two stars**: three repeated rays (the axes) are in two full lists each, the three others form a list; in an orthonormal frame `e` the singleton is `s = (1,1,1)`, the pairs are the cyclic
permutations of `(1,t,1+t)`, `(1,1,-1)`, `t = (√5-3)/2`. -/
structure Stars (x : V → E) : Prop extends Support B M where
  three : ∃ P ⊆ rep B M, #P = 3 ∧ (∀ v ∈ P, #{t ∈ B | v ∈ t ∧ sz M t = 3} = 2) ∧ ∃ t ∈ B, sz M t = 3 ∧ ∀ v, v ∈ rep B M → v ∉ P → v ∈ t
  coords : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∃ s p q : V, {s, p, q} ∈ B ∧ p ∈ M ∧ q ∈ M ∧ ∃ r : ℝ, x s = r • cyc e 1 1 1 0) ∧
    ∀ i, ∃ g b n : V, {g, b, n} ∈ B ∧ n ∈ M ∧ (∃ r : ℝ, x g = r • cyc e 1 gt (1 + gt) i) ∧ ∃ r : ℝ, x b = r • cyc e 1 1 (-1) i

end

/-- **090f**: a failure with at most five marks has at least sixteen available rays; at equality there are five marks and the support is a pentagon or the two stars. -/
def Smallest : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → nm B M ≤ 5 → ¬Repair (orthGraph x) B M →
  16 ≤ #(av B M) ∧ (#(av B M) = 16 → nm B M = 5 ∧ (Pentagon B M ∨ Stars B M x))

/-- **The theorem of 107w.** -/
def Theorem107w : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, Nine (orthGraph x) B → ¬Repair (orthGraph x) B M →
  (nm B M ≤ 4 → 18 ≤ #(av B M)) ∧
  (nm B M ≤ 5 → #(av B M) = 16 → ∀ u v, (∀ t ∈ B, u ∉ t ∧ v ∉ t) → (∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w) → Pentagon B M)

/-- **Section 4**: in a flat uncolourable family any compatible pair with at most five marks and `ζ ≤ 2` is part of an independent set meeting twelve bases. -/
def SmallZeta : Prop := ∀ (V : Type) [Fintype V] (x : V → E), LooseFull.Flat x → ∀ u v, Compatible (orthGraph x) u v → marks (orthGraph x) u v ≤ 5 → FewMarksFlat.zeta (orthGraph x) u v ≤ 2 →
  ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I}

end FourMarksNine
