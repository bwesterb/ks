import NoFourfold.Statement
import NoFourfold.Count
import TwoStars.Statement

/-!
# Two joined stars of three bases: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 023b
(`incidences/023b-joined-stars-impossible.md`).  Proofs: `Single.lean`, `Leaf.lean` (areas),
`Heights.lean` (vectors), `Count.lean`, `Charge.lean`, `Saturate.lean` (graph), `Rows.lean` (counts, common
saturation), `Main.lean` (elimination, angular loss, theorem), `Common.lean`.  Controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (different rays, orthogonal),
`GraphUncolourable G T` (every set of vertices without two joined ones misses some `t ∈ T`)
(`lean-rules`); `IsRays x` (nonzero, on different lines; `BowTies`); `share p v = ⟪p, v⟫² / ‖v‖²`
(`TakeOver`); `dir`, the uniform probability measure on directions (`PatternRule`); and from
`NoFourfold` (math-model 019), for a list `T` of bases:
* `through T v`: the listed bases that contain `v`;
* `Extra G T v u`: `v u` is a right angle and no listed base contains both;
* `G u = (4/π) arcsin (sin (πu/4) / √2)`;  `F k m`: the bound for a ray in `k` bases with `m` beaters.
-/

open scoped InnerProductSpace

namespace JoinedStars

open Classical TriangleRules
open NoFourfold (through Extra)
open TakeOver (share Position)
open PatternRule (dir)

variable {V : Type}

/-- Eleven bases on at least 29 rays; each of the two rays `v`, `w` lies in three or more of them, and
`{v, w, y}` is one of them.  (It follows that there are 29 rays, that `v`, `w` lie in exactly three
bases and every other ray in one.) -/
structure IsJoinedStars (x : V → E) (T : Finset (Finset V)) (v w y : V) : Prop where
  rays : BowTies.IsRays x
  base : ∀ t ∈ T, (orthGraph x).IsNClique 3 t
  eleven : T.card = 11
  cover : 29 ≤ (T.biUnion id).card
  three₁ : 3 ≤ (through T v).card
  three₂ : 3 ≤ (through T w).card
  ne : v ≠ w
  common : ({v, w, y} : Finset V) ∈ T

/-- **Theorem (math-model 023b).**  Eleven triples of pairwise orthogonal rays that cover at least 29
rays, two different rays `v`, `w` in three (or more) of them each, and one triple that contains both:
some set of rays without a right angle meets every triple.  There may be further rays, further
bases and any number of further right angles. -/
def JoinedStarsTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (v w : V), BowTies.IsRays x →
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → T.card = 11 → 29 ≤ (T.biUnion id).card →
    v ≠ w → 3 ≤ (through T v).card → 3 ≤ (through T w).card → (∃ t ∈ T, v ∈ t ∧ w ∈ t) →
    ¬GraphUncolourable (orthGraph x) T

/-! ### A single beater -/

/-- `V(k)` of the text. -/
noncomputable def single (k : ℕ) : ℝ :=
  ((k + 1) * NoFourfold.G (k / (k + 1)) - k * NoFourfold.G 1) / 2

/-- **A single beater**: `S` a finite set of bases through `v`, `u` a ray at a right angle to `v` (it may lie
in one of these bases).  The directions at which `v` is the strongest ray of some base of `S` and
weaker than `u` have at most the share `V(|S|)`. -/
def SingleTheorem : Prop :=
  ∀ {V : Type} (x : V → E) (G : SimpleGraph V) (S : Finset (Finset V)) (v u : V), Position G x →
    (∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t) → G.Adj v u →
    dir.real {p | (∃ t ∈ S, ∀ z ∈ t, z ≠ v → share p (x z) < share p (x v)) ∧
      share p (x v) < share p (x u)} ≤ single S.card

/-! ### Bases that saturate a star -/

/-- The bases that contain neither centre (the loose bases). -/
noncomputable def loose (T : Finset (Finset V)) (v w : V) : Finset (Finset V) := {t ∈ T | v ∉ t ∧ w ∉ t}

/-- `o` meets the pair of leaves of every base of the star of `v` (at right angles in no common base). -/
def Saturates (x : V → E) (T : Finset (Finset V)) (v : V) (o : Finset V) : Prop :=
  ∀ t ∈ through T v, ∃ a ∈ t, a ≠ v ∧ ∃ b ∈ o, Extra (orthGraph x) T a b

/-- The number of loose bases that saturate the star of `c`. -/
noncomputable def saturating (x : V → E) (T : Finset (Finset V)) (v w c : V) : ℕ :=
  ((loose T v w).filter (Saturates x T c)).card

/-- The number of ordered pairs of different loose bases without a right angle between them (`2e` in
the text). -/
noncomputable def unjoined (x : V → E) (T : Finset (Finset V)) (v w : V) : ℕ :=
  ((loose T v w).offDiag.filter fun q => ¬∃ a ∈ q.1, ∃ b ∈ q.2, Extra (orthGraph x) T a b).card

/-- **Common saturation lemma.**  Two different loose bases that have a ray at a right angle to `y`
and saturate both stars; `r`, `s ≥ 3` the numbers of loose bases that saturate the one and the other
star: more than `2 (min r s - 2)` pairs of loose bases are not joined. -/
def CommonSaturation : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (v w y : V) (D D' : Finset V),
    IsJoinedStars x T v w y → D ∈ loose T v w → D' ∈ loose T v w → D ≠ D' →
    (∃ b ∈ D, ⟪x y, x b⟫_ℝ = 0) → (∃ b ∈ D', ⟪x y, x b⟫_ℝ = 0) →
    Saturates x T v D → Saturates x T w D → Saturates x T v D' → Saturates x T w D' →
    3 ≤ saturating x T v w v → 3 ≤ saturating x T v w w →
    2 * (2 * (min (saturating x T v w v) (saturating x T v w w) - 2)) < unjoined x T v w

end JoinedStars
