import PathsGenerate.Main

/-!
# How many bases can carry the six paths?  Definitions (math-model 060j)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `octant f u` (the octant of `u` up to sign in the axes `f`), `IsPath`, `Pairs 4` (the six pairs of labels) from `SixPaths` (060h); `Off f u`
(no zero coordinate), `size f u j` (the size of the coordinate `j`), `slot a b` (the coordinate in which the octants `a`, `b` differ), `coloring hf h` (the
labelling by octants), `Choice` (one alternating path for each pair of labels, with its supporting bases) from `PathsGenerate` (060i).

Numbering: the text gives the label `i ∈ {1, 2, 3}` when the sign of the coordinate `i` differs from the other two, so that the slot is `a ⊕ b`.  `octant`
uses other names for the four octants; `slot` is the same coordinate, read off from these names.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths

namespace DirectContacts

open PathsGenerate

/-- **The number `D_r(x) = log₂ (|x_r| / √|x_s x_t|)`** of the text, with `{r, s, t}` the three coordinates. -/
noncomputable def D (f : Fin 3 → E) (r : Fin 3) (u : E) : ℝ := Real.logb 2 (size f u r / √(size f u (r + 1) * size f u (r + 2)))

/-- The number `d_r(F)` of the text for a ray `u` of a base whose missing label is `m`: `D` at the slot of `u`, the coordinate in which its octant differs from
the octant `m`. -/
noncomputable def d (f : Fin 3 → E) (m : Fin 4) (u : E) : ℝ := D f (slot m (octant f u)) u

variable {V : Type}

/-- **A direct contact** between the bases `t` and `t'` (three rays each): the rays `u ∈ t` and `w ∈ t'` are at a right angle, `t` has no ray in the octant
of `w`, and `t'` none in the octant of `u`.  This is a path with one contact. -/
structure Direct (f : Fin 3 → E) (x : V → E) (t : Finset V) (u : V) (t' : Finset V) (w : V) : Prop where
  base : (orthGraph x).IsNClique 3 t
  base' : (orthGraph x).IsNClique 3 t'
  mem : u ∈ t
  mem' : w ∈ t'
  right : ⟪x u, x w⟫_ℝ = 0
  miss : ∀ v ∈ t, octant f (x v) ≠ octant f (x w)
  miss' : ∀ v ∈ t', octant f (x v) ≠ octant f (x u)

/-- **The supporting bases** of a choice of paths, each counted once. -/
def supporting {n : ℕ} (k : Pairs n → ℕ) (F : Pairs n → ℕ → Finset V) : Set (Finset V) := {t | ∃ p, ∃ i ≤ k p, t = F p i}

/-- The contacts of a choice of paths, as pairs of rays. -/
def contacts {n : ℕ} (k : Pairs n → ℕ) (a b : Pairs n → ℕ → V) : Set (Sym2 V) := {e | ∃ p, ∃ i < k p, e = s(a p i, b p i)}

/-- **The graph of the direct paths** on the bases: two bases are joined if they are the two bases of a chosen path with one contact. -/
def directGraph {n : ℕ} (k : Pairs n → ℕ) (F : Pairs n → ℕ → Finset V) : SimpleGraph (Finset V) :=
  SimpleGraph.fromRel fun t t' => ∃ p, k p = 1 ∧ t = F p 0 ∧ t' = F p 1

end DirectContacts
