import Smallest.System

/-!
# The interval test: definitions and statements

Only definitions and statements (as `Prop`s).  Proofs: `Cos.lean`, `Thales.lean`, `Forced.lean`,
`Untouched.lean`.  From `lean-rules`: `E` (Euclidean 3-space), `Realizes`, `VectorUncolourable`,
`IsEmbedding`, `IsKS`, `orthGraph`.
-/

open scoped InnerProductSpace

namespace Interval

open TriangleRules

/-- `cos²` of the angle between the lines of `v` and `w`; the vectors need not have length 1. -/
noncomputable def csq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v w : F) : ℝ :=
  ⟪v, w⟫_ℝ ^ 2 / (‖v‖ ^ 2 * ‖w‖ ^ 2)

/-! ### Rows, edges, paths -/

/-- **ROW**, any dimension: `v ≠ 0`, `b` an orthogonal family of nonzero vectors, as many as the
dimension.  The `cos²` add up to 1. -/
def Row : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type} [Fintype ι] (v : F) (b : ι → F), v ≠ 0 → (∀ i, b i ≠ 0) →
    (∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0) → Fintype.card ι = Module.finrank ℝ F →
    ∑ i, csq v (b i) = 1

/-- **EDGE**, any inner product space, any finite orthogonal family: at most 1. -/
def Edge : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type} [Fintype ι] (v : F) (b : ι → F), (∀ i, b i ≠ 0) →
    (∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0) → ∑ i, csq v (b i) ≤ 1

/-- **PATH** for unit vectors of `ℝ³`, in the words of the task. -/
def PathUnit : Prop :=
  ∀ p a b q : E, ‖p‖ = 1 → ‖a‖ = 1 → ‖b‖ = 1 → ‖q‖ = 1 →
    ⟪p, a⟫_ℝ = 0 → ⟪a, b⟫_ℝ = 0 → ⟪b, q⟫_ℝ = 0 →
    ⟪p, q⟫_ℝ ^ 2 = (1 - ⟪p, b⟫_ℝ ^ 2) * (1 - ⟪a, q⟫_ℝ ^ 2)

/-- **PATH** for nonzero vectors of `ℝ³`. -/
def Path : Prop :=
  ∀ p a b q : E, p ≠ 0 → a ≠ 0 → b ≠ 0 → q ≠ 0 →
    ⟪p, a⟫_ℝ = 0 → ⟪a, b⟫_ℝ = 0 → ⟪b, q⟫_ℝ = 0 →
    csq p q = (1 - csq p b) * (1 - csq a q)

/-- **PATH in any dimension**: only `≤` is left. -/
def PathLe : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p a b q : F),
    p ≠ 0 → a ≠ 0 → b ≠ 0 → q ≠ 0 →
    ⟪p, a⟫_ℝ = 0 → ⟪a, b⟫_ℝ = 0 → ⟪b, q⟫_ℝ = 0 →
    csq p q ≤ (1 - csq p b) * (1 - csq a q)

/-! ### Forced moves -/

variable {V : Type*}

/-- `v` is 0 because of the 1s in `S`: it is joined to one of them. -/
def Zero (G : SimpleGraph V) (S : Set V) (v : V) : Prop := ∃ o ∈ S, G.Adj v o

/-- The 1s in `S` are refuted by at most `s` forced moves in `G`.
* `orth`: two 1s are joined; no move is needed.
* `clash`: a base has three 0s; this counts as one move.
* `move`: `a` and `b` are 0 and `{a, b, c}` is a base, so `c` is 1; one move. -/
inductive Refuted (G : SimpleGraph V) : ℕ → Set V → Prop
  | orth {s : ℕ} {S : Set V} {u w : V} (hu : u ∈ S) (hw : w ∈ S) (h : G.Adj u w) : Refuted G s S
  | clash {s : ℕ} {S : Set V} {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
      (ha : Zero G S a) (hb : Zero G S b) (hc : Zero G S c) : Refuted G (s + 1) S
  | move {s : ℕ} {S : Set V} {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
      (ha : Zero G S a) (hb : Zero G S b) (h : Refuted G s (insert c S)) : Refuted G (s + 1) S

/-- Nonzero vectors, joined vertices orthogonal.  Weaker than `IsEmbedding`: different vertices may
lie on one line. -/
structure Orthogonal (G : SimpleGraph V) (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  orth : ∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0

/-- **PHI, `s ≤ 1`**: the rays are orthogonal. -/
def Phi1 : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), Orthogonal G x →
  ∀ v w, Refuted G 1 {v, w} → ⟪x v, x w⟫_ℝ = 0

/-- **PHI, `s ≤ 2`**: `cos² ≤ 1/9`. -/
def Phi2 : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), Orthogonal G x →
  ∀ v w, Refuted G 2 {v, w} → csq (x v) (x w) ≤ 1 / 9

/-- **PHI, `s ≤ 3`**: `cos² ≤ 1/5`. -/
def Phi3 : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), Orthogonal G x →
  ∀ v w, Refuted G 3 {v, w} → csq (x v) (x w) ≤ 1 / 5

/-! ### Five untouched bases -/

open Classical in
/-- **Five untouched, for vectors.**  `T`: listed triples without a colouring.  `p ≠ 0` any direction
(it need not be one of the vectors) such that at most two listed triples have a vector on the line
of `p`.  Then at least five listed triples have no vector orthogonal to `p`. -/
def FiveVectors : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (p : E),
    Realizes x T → VectorUncolourable x T → p ≠ 0 →
    {t ∈ T | ∃ v ∈ t, ∃ r : ℝ, x v = r • p}.card ≤ 2 →
    5 ≤ {t ∈ T | ∀ v ∈ t, ⟪x v, p⟫_ℝ ≠ 0}.card

open Classical in
/-- **Five untouched, for systems** (`A/ten/NINE/PROOF.md`, Lemma 7): a ray of a Kochen-Specker system in
at most two bases; at least five bases contain neither it nor a neighbour of it. -/
def FiveUntouched : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → ∀ v,
    {t ∈ (orthGraph x).cliqueFinset 3 | v ∈ t}.card ≤ 2 →
    5 ≤ {t ∈ (orthGraph x).cliqueFinset 3 | v ∉ t ∧ ∀ u ∈ t, ¬(orthGraph x).Adj v u}.card

open Classical in
/-- **The general count of Lemma 7.**  `q` orthogonal to `p` gives a residue: a vector has it if it is
orthogonal to `q` or lies in the plane of `p` and `q`.  If no listed triple contains the lines of `p`
and `q`, then of the triples without a vector orthogonal to `p` all but at least four have a vector
of this residue. -/
def ResidueCount : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (p q : E),
    Realizes x T → VectorUncolourable x T → p ≠ 0 → q ≠ 0 → ⟪p, q⟫_ℝ = 0 →
    (¬∃ t ∈ T, (∃ v ∈ t, ∃ r : ℝ, x v = r • p) ∧ ∃ w ∈ t, ∃ r : ℝ, x w = r • q) →
    {t ∈ T | (∀ v ∈ t, ⟪x v, p⟫_ℝ ≠ 0) ∧ ∃ v ∈ t, ⟪x v, q⟫_ℝ = 0 ∨ ∃ r s : ℝ, x v = r • p + s • q}.card
      + 4 ≤ {t ∈ T | ∀ v ∈ t, ⟪x v, p⟫_ℝ ≠ 0}.card

end Interval
