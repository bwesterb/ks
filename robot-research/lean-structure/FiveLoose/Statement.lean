import OneException.Statement

/-!
# Loose bases and two rays: definitions and statements

Hand proofs: math-model 041c and 041d (`math-model/matching/041c-simultaneous-omissions.md`, `041d-five-loose-bases.md`).
Definitions and statements only.

Reused: `Cutting.IsRays x` (nonzero vectors on different lines), `Exchange.IsBase x A` (three pairwise orthogonal rays),
`Cutting.NoRightAngle x c` (no two different members of `c` orthogonal), and from `OneException` (math-model 041b)
`cosSq x p q` (the squared cosine of the angle of the rays `p`, `q`), `Setup`, `Tight`, `IsExtra`, `Bipartite`, `marked`, `ordGraph`,
`ExposedIndependent`, `ExposedOddCycle`.
-/

open TriangleRules Exchange Classical
open scoped InnerProductSpace

namespace FiveLoose

/-- The rays `p`, `q` **extend over** the list `L`: some set of rays without a right angle contains `p`, `q` and a ray of every
base of `L`. -/
def Extends {V : Type} (x : V → E) (L : Finset (Finset V)) (p q : V) : Prop :=
  ∃ c : Set V, Cutting.NoRightAngle x c ∧ p ∈ c ∧ q ∈ c ∧ ∀ A ∈ L, ∃ v ∈ A, v ∈ c

/-- **`Pick k τ`**: two different rays whose squared cosine is at least `τ` extend over any list of at most `k` pairwise disjoint
bases that avoid both. -/
def Pick (k : ℕ) (τ : ℝ) : Prop :=
  ∀ {V : Type} (x : V → E) (L : Finset (Finset V)) (p q : V), Cutting.IsRays x →
    (∀ A ∈ L, IsBase x A ∧ p ∉ A ∧ q ∉ A) → (∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B) → L.card ≤ k →
    p ≠ q → τ ≤ OneException.cosSq x p q → Extends x L p q

/-- **No remaining case** (041c and 041d together): with at most one exceptional shared ray `h` and both exposed sets
independent there are at least 31 rays. -/
def NoTight : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), OneException.Setup x T h →
    OneException.ExposedIndependent (OneException.ordGraph h) T →
    OneException.ExposedIndependent (OneException.ordGraph h) (OneException.unmarked T h) → 31 ≤ (Partial.raysOf T).card

/-- **The odd cycle**: a minimal uncolourable list on at most 30 rays with at most one exceptional shared ray has an odd cycle of
length at least five among the exposed bases of `G` or of `G'`. -/
def OddCycle30 : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), OneException.Setup x T h → (Partial.raysOf T).card ≤ 30 →
    OneException.ExposedOddCycle (OneException.ordGraph h) T ∨
      OneException.ExposedOddCycle (OneException.ordGraph h) (OneException.unmarked T h)

/-- **Two shared rays of degree at least five**: an uncolourable list on at most 30 rays whose graph of bases is bipartite (no
bound on the number of bases through a ray). -/
def TwoExtra30 : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) → SevenCaps.Uncolourable x T →
    (Partial.raysOf T).card ≤ 30 → OneException.Bipartite T →
    ∃ v w, v ≠ w ∧ OneException.IsExtra x T v ∧ OneException.IsExtra x T w

/-- **Two exceptional rays or an odd cycle**, without bipartiteness. -/
def TwoExtraOrCycle30 : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) → SevenCaps.Uncolourable x T →
    (Partial.raysOf T).card ≤ 30 →
    (∃ v w, v ≠ w ∧ OneException.IsExtra x T v ∧ OneException.IsExtra x T w) ∨ ∃ T₀ ⊆ T, ∃ h, OneException.Setup x T₀ h ∧
      (OneException.ExposedOddCycle (OneException.ordGraph h) T₀ ∨
        OneException.ExposedOddCycle (OneException.ordGraph h) (OneException.unmarked T₀ h))

end FiveLoose
