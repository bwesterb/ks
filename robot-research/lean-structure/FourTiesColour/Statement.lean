import PromotedCentres.Statement
import MarkedComparisons.Statement

/-!
# Four bow-ties and three loose bases always have a colouring: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 043c
(`winner-promotion/043c-four-bowties-colour.md`), by another model.  Proofs: `Costs.lean`, `Total.lean` (inequality (3)),
`Count.lean` (sections 1, 3 and 4), `Main.lean`; `LocalBounds.lean` and what it imports (section 5); `Final.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`: rays (nonzero vectors on different lines) without a colouring, all
right angles counted; `ThreeLoose.Pieces x L W`: the bases are exactly the loose bases `L` and the two bases of every bow-tie
`W`, on different rays; `PatternRule.dir`: the uniform probability measure on directions; `Polygon.Frame a b c`: orthonormal;
`Mates.at' b c θ = cos θ b + sin θ c`; `PromotedCentres.Loss a b c ρ σ Φ Θ s`: the event of a ray `a` in a frame `a b c`:
in one of its bases, with mates at the azimuths `Φ i` and `Φ i + 90°`, it is stronger than `ρ` times the first and `σ` times
the second mate, and it is weaker than `s k` times some blocker at the azimuth `Θ k`;
`TurnsHarmonic.jc`, `js`: the costs `j`, `jₛ` of the fourth harmonic; `TurnsHarmonic.F2 θ = cos² 2θ`;
`TurnsHarmonic.Pairing`: a set of disjoint pairs; `MarkedComparisons.pen θ = (1 - √2 tan β)₊`, `β` the angle between `θ` and
the nearest multiple of 90°; `MarkedComparisons.rew θ θ' = (1 - 2 |cos (θ - θ')|)₊`.
-/

open Classical TriangleRules

namespace FourTiesColour

open TurnsHarmonic (jc js F2 Pairing)
open MarkedComparisons (pen rew)
open PromotedCentres (Loss)
open Polygon (Frame)

/-! ### 1. The local costs, in angles -/

/-- The number of centres in a list of extra neighbours (`true` = centre): `q`. -/
def cnt {m : ℕ} (s : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => s i = true).card

/-- The number of bases through an extra neighbour. -/
noncomputable def mult (b : Bool) : ℝ := if b then 2 else 1

/-- **The cost `C(x)` of a private ray is at most `cap`**, for all positions.  `a` is the ray, `b` and `c` its mates; the
mate at the azimuth 0 has the factor `ρ` when winners are selected: `1000/953` if it is a centre (the ray is a wing), 1 if
not (the ray is loose).  `θ i`: the azimuths of its `m` extra neighbours; `s i`: is it a centre?  Then it is compared with
the factor 1.1.  `M`: a set of disjoint pairs of extra neighbours. -/
def PrivateBound (ρ : ℝ) {m : ℕ} (s : Fin m → Bool) (cap : ℝ) : Prop :=
  ∀ a b c : E, Frame a b c → ∀ θ : Fin m → ℝ, ∃ M : Finset (Fin m × Fin m), Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (Loss a b c ρ 1 (fun _ : Fin 1 => 0) θ fun i => if s i then 11 / 10 else 1)
      + 12096 * ∑ i, pen (θ i) + 2016 * ∑ i, mult (s i) * jc (F2 (θ i))
      - 12096 * ∑ p ∈ M, rew (θ p.1) (θ p.2) ≤ cap

/-- **The cost `C(x)` of a centre is at most `cap`**, for all positions.  `a` is the ray; its two bases have their mates at
the azimuths `0, 90°` and `α, α + 90°`; all four are private, with the factor `953/1000` against the centre when winners are
selected.  A private extra neighbour is compared with the factor `1/1.1`. -/
def CentreBound {m : ℕ} (s : Fin m → Bool) (cap : ℝ) : Prop :=
  ∀ a b c : E, Frame a b c → ∀ (α : ℝ) (θ : Fin m → ℝ), ∃ M : Finset (Fin m × Fin m), Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (Loss a b c (953 / 1000) (953 / 1000) ![0, α] θ fun i => if s i then 1 else 10 / 11)
      + 12096 * ∑ i, min (pen (θ i)) (pen (θ i - α))
      + 2016 * (js (F2 α) + ∑ i, mult (s i) * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
      - 12096 * ∑ p ∈ M, rew (θ p.1) (θ p.2) ≤ cap

/-! ### 2. The tables -/

/-- The table for the centres: the middle column of section 2, by `m` and `q`. -/
def capC : ℕ → ℕ → ℤ
  | 0, 0 => 10584
  | 1, 0 => 200000
  | 1, 1 => 320000
  | 2, 0 => 360000
  | 2, 1 => 473900
  | 2, 2 => 610000
  | 3, 0 => 418200
  | 3, 1 => 541750
  | 4, 0 => 469500
  | _, _ => 0

/-- The table for the wings: `256800 + 28500 (m-2) + 89850 q - 95000 (2-m)₊`. -/
def capW (m q : ℕ) : ℤ := 256800 + 28500 * (m - 2) + 89850 * q - 95000 * (2 - m : ℕ)

/-- The table for the loose rays: `295750 + 41050 (m-2) + 93500 q - 95000 (2-m)₊`. -/
def capL (m q : ℕ) : ℤ := 295750 + 41050 * (m - 2) + 93500 * q - 95000 * (2 - m : ℕ)

/-- **The local bounds of section 2**: inequalities about at most five angles.  Since `m + q ≤ 4` at a wing and at a centre
and `m + q ≤ 5` at a loose ray, these are 27 inequalities.  `Main.lean` takes them as a hypothesis, `LocalBounds.lean`
proves them, `Final.lean` has the theorems without hypotheses. -/
structure LocalBounds : Prop where
  wing : ∀ (m : ℕ) (s : Fin m → Bool), 1 ≤ m → m + cnt s ≤ 4 → PrivateBound (1000 / 953) s (capW m (cnt s))
  loose : ∀ (m : ℕ) (s : Fin m → Bool), 1 ≤ m → m + cnt s ≤ 5 → PrivateBound 1 s (capL m (cnt s))
  centre : ∀ (m : ℕ) (s : Fin m → Bool), 1 ≤ m → m + cnt s ≤ 4 → CentreBound s (capC m (cnt s))

/-! ### 3. The theorem -/

/-- **The theorem of 043c**: there is no Kochen-Specker system whose bases are exactly the bases of four disjoint bow-ties
and three loose bases (29 rays). -/
def NoSystem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ¬ThreeLoose.Pieces x L W

/-- The same with a colouring: rays of 3-space whose bases are four bow-ties and three loose bases have a set `S` of rays
without two at a right angle that contains a ray of every base. -/
def HasColouring : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), BowTies.IsRays x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ThreeLoose.Pieces x L W →
      ∃ S : Set V, (∀ v ∈ S, ∀ u ∈ S, ¬(orthGraph x).Adj v u) ∧ ∀ t ∈ (orthGraph x).cliqueFinset 3, ∃ v ∈ t, v ∈ S

/-- A smallest system with 29 rays and 11 bases does not have exactly three loose bases. -/
def NotThreeLoose : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsSmallestKS x → Fintype.card V = 29 →
    ((orthGraph x).cliqueFinset 3).card = 11 → (Exchange.loose ((orthGraph x).cliqueFinset 3)).card ≠ 3

end FourTiesColour
