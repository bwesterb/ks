import SeventyTwo.Statement
import HoleLimits.Mean

/-!
# Two holes suffice through 29 rays, and a prescribed hole on thirty: statements (062d, 062e)

From other libraries: `E` is Euclidean 3-space; `orthGraph x` joins different members with
orthogonal vectors; `SeventyTwo.Rays x`: nonzero vectors, no two on one line;
`SeventyTwo.angles x`: the number of right angles; `IsKS x`: a Kochen-Specker system.
`Q` (file `Mean.lean`) and `ell` (file `Coord.lean`) are the averaged cost of a gap and the
length of the erasing arc.
-/

open TriangleRules SeventyTwo

namespace HoleLimits

/-- `H` is a set of holes: the other rays have a proper labelling with three labels. -/
def Holes {V : Type} (x : V → E) (H : Finset V) : Prop :=
  ∃ c : V → Fin 3, ∀ v w, v ∉ H → w ∉ H → (orthGraph x).Adj v w → c v ≠ c w

/-- At most `k` holes suffice. -/
def HolesSuffice {V : Type} (x : V → E) (k : ℕ) : Prop := ∃ H : Finset V, H.card ≤ k ∧ Holes x H

/-- The ray `v` lies in a base. -/
def Covered {V : Type} (x : V → E) (v : V) : Prop :=
  ∃ w u, (orthGraph x).Adj v w ∧ (orthGraph x).Adj v u ∧ (orthGraph x).Adj w u

/-- **The computed integral (hypothesis).**  What `loss_arcs.cpp` certifies (062d §6), in radians
and with exact decimals: a nondecreasing concave function `U` that bounds `Q` from above, and its
values at 30°, 30° + 1/16°, 36°, 45° and 60°; the program gives each value up to two units in the
twelfth decimal, and only the sides that are used are listed. -/
structure LossTable (U : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Set.Ici 0) U
  mono : MonotoneOn U (Set.Ici 0)
  bound : ∀ a, 0 ≤ a → Q a ≤ U a
  at60 : U (Real.pi / 3) ≤ 0.025087824399
  at45 : U (Real.pi / 4) ≤ 0.024022337210
  at45' : 0.024022337208 ≤ U (Real.pi / 4)
  at36 : U (Real.pi / 5) ≤ 0.021047906693
  at30 : U (Real.pi / 6) ≤ 0.018281919199
  at30' : 0.018312110193 ≤ U (481 / 480 * (Real.pi / 6))

open Classical in
/-- **062e, part 1**: 29 rays, at least twenty of them in bases. -/
def Part1 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → Fintype.card V = 29 →
  20 ≤ (Finset.univ.filter (Covered x)).card → HolesSuffice x 2

/-- **062d, part 1**: at most 28 rays, no further hypothesis. -/
def Through28 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → Fintype.card V ≤ 28 →
  HolesSuffice x 2

/-- **062e, part 2**: 30 rays in bases, any ray `z` prescribed as a hole: two others suffice. -/
def Part2 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → Fintype.card V = 30 →
  (∀ v, Covered x v) → ∀ z, HolesSuffice (fun v : {v : V // v ≠ z} => x v.1) 2

/-- **062e, part 3**: 30 rays in bases, at most 68 right angles. -/
def Part3 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → Fintype.card V = 30 →
  (∀ v, Covered x v) → angles x ≤ 68 → HolesSuffice x 2

end HoleLimits
