import OddHoles.Main
import EndPrices.Count
import ReflectedRepairs.Statement

/-!
# Two disjoint odd holes from a ring of five: definitions

Definitions and the named hypotheses (`Prop`s) only; proofs in the other files, main theorems in `Main.lean`, controls in `Examples.lean`.
Sources: math-model 052d (`odd-holes/052d-two-holes-from-a-pentagon.md`) and 052e (`odd-holes/052e-twelve-bases-force-a-pentagon.md`), by
another model.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `IsKS x` (finite or not: nonzero vectors on
different lines without a colouring; **all** orthogonal triples count as bases), from `lean-rules`; `OddHoles.IsOddHole G C`: `C` is the vertex set of an
induced cycle of odd length at least five; `OddHoles.mult T v`: the number of members of `T` that contain `v`; `OddHoles.NoFourCycle G`: two
different vertices have at most one common neighbour (true for rays: `OddHoles.noFourCycle`).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoHoles

/-- `c 0, …, c 4` is a pentagon: five different vertices, each joined to the next (indices modulo 5).  Chords are not mentioned: without a
four-cycle there are none (`Ring.hole`). -/
structure Ring {V : Type} (G : SimpleGraph V) (c : Fin 5 → V) : Prop where
  inj : Function.Injective c
  adj : ∀ i, G.Adj (c i) (c (i + 1))

section Graph
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The bases: all triangles. -/
noncomputable def bases : Finset (Finset V) := G.cliqueFinset 3

/-- **r**: the number of bases through `v`.  *Shared*: `2 ≤ r`; *private*: `r = 1`. -/
noncomputable def r (v : V) : ℕ := OddHoles.mult (bases G) v

/-- **k**: the number of bases that avoid `v` and contain a neighbour of `v`. -/
noncomputable def k (v : V) : ℕ := {t ∈ bases G | v ∉ t ∧ ∃ u ∈ t, G.Adj v u}.card

/-- The number of bases that contain `u` and not `v`. -/
noncomputable def away (u v : V) : ℕ := {t ∈ bases G | u ∈ t ∧ v ∉ t}.card

/-- The common neighbours of `u` and `v`. -/
noncomputable def cn (u v : V) : Finset V := {w | G.Adj w u ∧ G.Adj w v}

/-- The mates of `v`: the other members of the bases through `v`. -/
noncomputable def mates (v : V) : Finset V := {u | G.Adj v u ∧ (cn G v u).Nonempty}

/-- The extra neighbours of `v`: joined to `v`, in no common base. -/
noncomputable def extra (v : V) : Finset V := {u | G.Adj v u ∧ cn G v u = ∅}

/-! ### 052e: a graph without a pentagon -/

/-- The *second sphere* of `v`: the vertices at distance exactly two. -/
noncomputable def second (v : V) : Finset V := {u | u ≠ v ∧ ¬G.Adj v u ∧ ∃ p, G.Adj v p ∧ G.Adj p u}

/-- **`U(v)`**: the number of bases with all members at distance at least three from `v` (or in another component). -/
noncomputable def far (v : V) : ℕ := {t ∈ bases G | ∀ u ∈ t, u ≠ v ∧ ¬G.Adj v u ∧ ∀ p, G.Adj v p → ¬G.Adj p u}.card

/-- **`J(v)`**: 1 if two joined members of the second sphere are both shared, else 0. -/
noncomputable def spoil (v : V) : ℕ := if ∃ u ∈ second G v, ∃ w ∈ second G v, G.Adj u w ∧ 2 ≤ r G u ∧ 2 ≤ r G w then 1 else 0

/-- **e**: the number of extra neighbours. -/
noncomputable def ex (v : V) : ℕ := (extra G v).card

/-- **z**: the number of shared mates. -/
noncomputable def zz (v : V) : ℕ := {u ∈ mates G v | 2 ≤ r G u}.card

/-- **q**: the number of shared rays in a base. -/
noncomputable def qq (t : Finset V) : ℕ := {u ∈ t | 2 ≤ r G u}.card

/-- **c** at a vertex: the number of bases through `v` in which all three rays are shared. -/
noncomputable def cc (v : V) : ℕ := {t ∈ bases G | v ∈ t ∧ qq G t = 3}.card

/-- The number of bases with exactly `j` shared rays: `ℓ, a, b, c` of the text for `j = 0, 1, 2, 3`. -/
noncomputable def numQ (j : ℕ) : ℕ := {t ∈ bases G | qq G t = j}.card

/-- **k⁰** `= z + e`. -/
noncomputable def k0 (v : V) : ℕ := zz G v + ex G v

/-- The shared vertices. -/
noncomputable def sh : Finset V := {v | 2 ≤ r G v}

/-- The right side of **(4)** in 052e, with `2E = ∑ e`:
`3T² + 12T - 7R₂ + ∑ d r² - 5K + 6n - 6E₀ - 4W₀ - L + b + P`. -/
noncomputable def rhs4 : ℤ :=
  let T : ℤ := (bases G).card
  let E2 : ℤ := ∑ v, (ex G v : ℤ)
  let K : ℤ := E2 + ∑ v ∈ sh G, ((r G v : ℤ) - 1) * (2 * r G v + ex G v)
  let E0twice : ℤ := E2 + 2 * ∑ v ∈ sh G, ((r G v : ℤ) - 1) * ex G v
  let W0 : ℤ := numQ G 2 + 3 * numQ G 3 + ∑ v ∈ sh G, ((r G v : ℤ) - 2) * zz G v
  let L : ℤ := ∑ v ∈ sh G, max 0 ((k0 G v : ℤ) - 2) * max 0 ((k0 G v : ℤ) - 3)
  let P : ℤ := ∑ v ∈ sh G with cc G v ≠ 0, ((k0 G v : ℤ) + 2 * r G v - if cc G v = 1 then 4 else 0)
  3 * T ^ 2 + 12 * T - 7 * ∑ v, (r G v : ℤ) ^ 2 + ∑ v, (2 * r G v + ex G v : ℤ) * (r G v : ℤ) ^ 2 - 5 * K + 6 * Fintype.card V - 3 * E0twice - 4 * W0 - L
    + numQ G 2 + P

/-- **What the checker of 052e, section 4, leaves over**, for `n` rays and twelve bases: every ray in at most two bases, every private ray with two extra
neighbours, and `(ℓ, a, b, c) = (4, 5, 0, 3)` with slack at most 2 in (4) if `n = 29`; `(5, 4, 1, 2)` if `n = 30`, with slack at most 3 if no ray lies in two
bases of three shared rays.  (The right side of (4) is at least 36, so `rhs4 - 36` is the slack.) -/
def Leftover : Prop :=
  (∀ v, r G v ≤ 2) ∧ (∀ v, r G v = 1 → 2 ≤ ex G v) ∧
    ((Fintype.card V = 29 ∧ numQ G 1 = 5 ∧ numQ G 2 = 0 ∧ numQ G 3 = 3 ∧ rhs4 G ≤ 38) ∨
      (Fintype.card V = 30 ∧ numQ G 1 = 4 ∧ numQ G 2 = 1 ∧ numQ G 3 = 2 ∧ ((∀ v, cc G v ≤ 1) → rhs4 G ≤ 39)))

end Graph

/-- **The second integer check** (proved: `second_check` in `Main`): the output of `twelve_without_five.py`, 052e, section 4.  It rests on 027c, on the two averages of
046f and 046g, on (4) and on the inequality `14 E ≤ 36 n - 684` of 052b.  `RayCritical`: without the bases through any one ray there is a colouring. -/
def SecondCheck : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → ReflectedRepairs.RayCritical (orthGraph x) (bases (orthGraph x)) → (∀ v, 1 ≤ r (orthGraph x) v) →
    (Fintype.card V = 29 ∨ Fintype.card V = 30) → (bases (orthGraph x)).card = 12 → (∀ c, ¬Ring (orthGraph x) c) → Leftover (orthGraph x)

end TwoHoles
