import SharedDegree.Statement

/-!
# One exceptional shared ray: definitions and statements

Hand proof: math-model 041b (`math-model/matching/041b-one-exceptional-ray.md`).  Definitions and statements only; proofs:
`Matching.lean` (graphs), `Repair.lean` (colourings), `Count.lean`, `Equality.lean`, `Omit.lean`; main theorems: `Main.lean`.

Reused: `Exchange.IsBase x t` (three different, pairwise orthogonal rays), `Cutting.IsRays x` (nonzero vectors on different
lines), `Cutting.NoRightAngle x c` (no two different members of `c` orthogonal), `SevenCaps.Uncolourable x T` (no set of rays
without a right angle meets every base of the list `T`), `Partial.raysOf T` (all rays of the bases in `T`),
`SharedDegree.Matchable H M` (the vertices in `M` have a perfect matching inside `M` by edges of `H`), `SharedDegree.HasExtra`,
`SharedDegree.baseGraph`.

`V` is the type of rays; only the rays in the bases of the list `T` count.
-/

open TriangleRules Exchange Classical
open scoped InnerProductSpace

namespace OneException

/-! ### 1. Exposed vertices of a graph -/

section Graph
variable {W : Type*}

/-- `M` is the set of vertices covered by a maximum matching of `H` on the vertices `U`. -/
def IsMax (H : SimpleGraph W) (U M : Finset W) : Prop :=
  M ⊆ U ∧ SharedDegree.Matchable H M ∧ ∀ M' ⊆ U, SharedDegree.Matchable H M' → M'.card ≤ M.card

/-- `a` is *exposed*: **some** maximum matching of `H` on `U` leaves `a` unmatched. -/
def Exposed (H : SimpleGraph W) (U : Finset W) (a : W) : Prop := a ∈ U ∧ ∃ M, IsMax H U M ∧ a ∉ M

/-- No two exposed vertices are joined. -/
def ExposedIndependent (H : SimpleGraph W) (U : Finset W) : Prop :=
  ∀ a b, Exposed H U a → Exposed H U b → ¬H.Adj a b

/-- A cycle of odd length at least five, all of whose vertices are exposed. -/
def ExposedOddCycle (H : SimpleGraph W) (U : Finset W) : Prop :=
  ∃ (a : W) (p : H.Walk a a), p.IsCycle ∧ Odd p.length ∧ 5 ≤ p.length ∧ ∀ b ∈ p.support, Exposed H U b

end Graph

/-! ### 2. The two graphs of bases -/

variable {V : Type}

/-- **The graph `G`** on bases: joined if they share a ray other than `h`.  (`G'` is the same graph on `unmarked T h`.) -/
def ordGraph (h : V) : SimpleGraph (Finset V) where
  Adj A B := A ≠ B ∧ ∃ v, v ≠ h ∧ v ∈ A ∧ v ∈ B
  symm := ⟨fun _ _ ⟨n, v, h0, h1, h2⟩ => ⟨n.symm, v, h0, h2, h1⟩⟩
  loopless := ⟨fun _ n => n.1 rfl⟩

/-- The bases through `h`. -/
noncomputable def marked (T : Finset (Finset V)) (h : V) : Finset (Finset V) := T.filter fun A => h ∈ A

/-- The bases that miss `h`: the vertices of `G'`. -/
noncomputable def unmarked (T : Finset (Finset V)) (h : V) : Finset (Finset V) := T.filter fun A => h ∉ A

/-- **All shared rays except possibly `h` are ordinary**: if `v ≠ h` lies in two bases `A`, `B` of the list, then every ray of
the list orthogonal to `v` lies in `A` or in `B` (so `v` has degree four and lies in no third base). -/
def OnlyException (x : V → E) (T : Finset (Finset V)) (h : V) : Prop :=
  ∀ A ∈ T, ∀ B ∈ T, A ≠ B → ∀ v, v ≠ h → v ∈ A → v ∈ B → ∀ C ∈ T, ∀ w ∈ C, ⟪x v, x w⟫_ℝ = 0 → w ∈ A ∨ w ∈ B

/-- An uncolourable list from which no base can be left out. -/
def Minimal (x : V → E) (T : Finset (Finset V)) : Prop :=
  SevenCaps.Uncolourable x T ∧ ∀ B ∈ T, ¬SevenCaps.Uncolourable x (T.erase B)

/-- The standing hypotheses: different rays, a minimal uncolourable list of bases, at most one exceptional shared ray `h`. -/
structure Setup (x : V → E) (T : Finset (Finset V)) (h : V) : Prop where
  rays : Cutting.IsRays x
  base : ∀ t ∈ T, IsBase x t
  only : OnlyException x T h
  minimal : Minimal x T

/-- **Section 1.**  Bases through `h` are exposed in `G`, the others in `G` or in `G'`. -/
def BasesMatter : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Setup x T h →
    (∀ A ∈ T, h ∈ A → Exposed (ordGraph h) T A) ∧
    ∀ A ∈ T, h ∉ A → Exposed (ordGraph h) T A ∨ Exposed (ordGraph h) (unmarked T h) A

/-- **The main theorem (section 2)**: if the exposed vertices are independent in `G` and in `G'` and there are at most 30 rays,
then there are exactly 30, and `h` lies in at least three bases. -/
def ThirtyRays : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Setup x T h →
    ExposedIndependent (ordGraph h) T → ExposedIndependent (ordGraph h) (unmarked T h) → (Partial.raysOf T).card ≤ 30 →
    (Partial.raysOf T).card = 30 ∧ 3 ≤ (marked T h).card

/-- **The odd cycle**: on at most 29 rays, or on 30 rays if `h` lies in at most two bases, one of the two exposed subgraphs has a
cycle of odd length at least five. -/
def OddCycle : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Setup x T h → (Partial.raysOf T).card ≤ 30 →
    (Partial.raysOf T).card ≤ 29 ∨ (marked T h).card ≤ 2 →
    ExposedOddCycle (ordGraph h) T ∨ ExposedOddCycle (ordGraph h) (unmarked T h)

/-! ### 3. Lists that need not be minimal -/

/-- `v` lies in two bases `A`, `B` of the list and some ray of the list is orthogonal to `v` and in neither of the two: a shared
ray of degree at least five (`five_le_degree`). -/
def IsExtra (x : V → E) (T : Finset (Finset V)) (v : V) : Prop :=
  ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ v ∈ A ∧ v ∈ B ∧ ∃ C ∈ T, ∃ w ∈ C, ⟪x v, x w⟫_ℝ = 0 ∧ w ∉ A ∧ w ∉ B

/-- The graph of the bases of `T` (joined if they share a ray) is bipartite: `f` gives the side. -/
def Bipartite (T : Finset (Finset V)) : Prop :=
  ∃ f : Finset V → Bool, ∀ A ∈ T, ∀ B ∈ T, (SharedDegree.baseGraph V).Adj A B → f A ≠ f B

/-- **Two exceptional rays, bipartite lists**: an uncolourable list on at most 30 rays, every ray in at most two bases, the graph
of bases bipartite: two different shared rays have degree at least five. -/
def TwoExtraBipartite : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) → SevenCaps.Uncolourable x T →
    (Partial.raysOf T).card ≤ 30 → (∀ v, (marked T v).card ≤ 2) → Bipartite T →
    ∃ v w, v ≠ w ∧ IsExtra x T v ∧ IsExtra x T w

/-- **Two exceptional rays or an odd cycle**: an uncolourable list on at most 29 rays (or on 30 with every ray in at most two
bases) has two different shared rays of degree at least five, or there are a minimal uncolourable part `T₀` and a ray `h` as in
`Setup` with an exposed odd cycle in `G` or `G'`. -/
def TwoExtraOrCycle : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) → SevenCaps.Uncolourable x T →
    (Partial.raysOf T).card ≤ 30 → (Partial.raysOf T).card ≤ 29 ∨ (∀ v, (marked T v).card ≤ 2) →
    (∃ v w, v ≠ w ∧ IsExtra x T v ∧ IsExtra x T w) ∨ ∃ T₀ ⊆ T, ∃ h, Setup x T₀ h ∧
      (ExposedOddCycle (ordGraph h) T₀ ∨ ExposedOddCycle (ordGraph h) (unmarked T₀ h))

/-! ### 4. The structure at 30 rays (sections 3 and 4) -/

/-- The square of the cosine of the angle between the rays `h` and `v`. -/
noncomputable def cosSq (x : V → E) (h v : V) : ℝ := ⟪x h, x v⟫_ℝ ^ 2 / (‖x h‖ ^ 2 * ‖x v‖ ^ 2)

/-- The bases exposed in `G'`. -/
noncomputable def free (T : Finset (Finset V)) (h : V) : Finset (Finset V) :=
  T.filter fun A => Exposed (ordGraph h) (unmarked T h) A

/-- `Y`: exposed in `G'` and joined to some base in `G`. -/
noncomputable def sideY (T : Finset (Finset V)) (h : V) : Finset (Finset V) :=
  (free T h).filter fun A => ∃ B ∈ T, (ordGraph h).Adj A B

/-- The *loose* bases: they miss `h` and share no ray with another base. -/
noncomputable def loose (T : Finset (Finset V)) (h : V) : Finset (Finset V) :=
  T.filter fun A => h ∉ A ∧ ∀ B ∈ T, ¬(ordGraph h).Adj A B

/-- `Z`: the bases not exposed in `G'`.  In the text: the set `X` and the bases that share only `h`. -/
noncomputable def sideZ (T : Finset (Finset V)) (h : V) : Finset (Finset V) := T \ free T h

/-- The *isolated marked* bases: they contain `h` and share no other ray. -/
noncomputable def alone (T : Finset (Finset V)) (h : V) : Finset (Finset V) :=
  T.filter fun A => h ∈ A ∧ ∀ B ∈ T, ¬(ordGraph h).Adj A B

/-- The rays other than `h` that lie in just one base, a member of `Z`.  (In the text: `P` and the `2b` rays of the isolated
marked bases.) -/
noncomputable def sideP (T : Finset (Finset V)) (h : V) : Finset V :=
  ((Partial.raysOf (sideZ T h)).erase h) \ Partial.raysOf (sideY T h)

/-- `Q`: the rays that lie in just one base, a member of `Y`. -/
noncomputable def sideQ (T : Finset (Finset V)) (h : V) : Finset V :=
  Partial.raysOf (sideY T h) \ Partial.raysOf (sideZ T h)

/-- The hypotheses of the case of equality. -/
structure Tight (x : V → E) (T : Finset (Finset V)) (h : V) : Prop extends Setup x T h where
  indep : ExposedIndependent (ordGraph h) T
  indep' : ExposedIndependent (ordGraph h) (unmarked T h)
  card : (Partial.raysOf T).card ≤ 30

/-- **Equality, section 3.**  Five private rays on one side, `t - 1` on the other; equation (5); one nontrivial component; the
rays of `Q` are active at `h`, and pairwise nonorthogonal if there are at least three. -/
def EqualityCase : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Tight x T h →
    (free T h).card = 8 ∧ (sideP T h).card = 5 ∧ (sideQ T h).card + 1 = (marked T h).card ∧
    ∑ q ∈ sideQ T h, (1 - cosSq x h q) + ∑ p ∈ sideP T h, cosSq x h p = 1 ∧
    (∀ q ∈ sideQ T h, ⟪x h, x q⟫_ℝ ≠ 0) ∧
    (3 ≤ (sideQ T h).card → ∀ q ∈ sideQ T h, ∀ r ∈ sideQ T h, ⟪x q, x r⟫_ℝ ≠ 0) ∧
    ∀ K ⊆ T, (∀ A ∈ K, ∃ B ∈ T, (ordGraph h).Adj A B) → (∀ A ∈ K, ∀ B ∈ T, (ordGraph h).Adj A B → B ∈ K) → K.Nonempty →
      ∀ A ∈ T, (∃ B ∈ T, (ordGraph h).Adj A B) → A ∈ K

/-- **A matching for each omission, section 4.**  For every `q₀` in `Q` a set `M` of bases that miss `h` has a perfect matching
in `G'` and contains all bases that miss `h` except the loose ones and those with a ray of `Q` other than `q₀`; so no
colouring of the loose bases contains `h` and all of `Q` but `q₀`. -/
def Omission : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Tight x T h → ∀ q₀ ∈ sideQ T h,
    (∃ M ⊆ unmarked T h, SharedDegree.Matchable (ordGraph h) M ∧
      ∀ A ∈ unmarked T h, (A ∉ M ↔ A ∈ loose T h ∨ ∃ q ∈ sideQ T h, q ≠ q₀ ∧ q ∈ A)) ∧
    ∀ c, Cutting.NoRightAngle x c → h ∈ c → (∀ q ∈ sideQ T h, q ≠ q₀ → q ∈ c) → ∃ A ∈ loose T h, ∀ v ∈ A, v ∉ c

/-- **The sizes in the case of equality, section 4**: `t` between 3 and 5, between 3 and `8 - t` loose bases; with an isolated
marked base (there is at most one) `t = 3` and at most four loose bases. -/
def EqualitySizes : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Tight x T h →
    3 ≤ (marked T h).card ∧ (marked T h).card ≤ 5 ∧ 3 ≤ (loose T h).card ∧ (alone T h).card ≤ 1 ∧
    ((alone T h).card = 0 → (loose T h).card + (marked T h).card ≤ 8) ∧
    ((alone T h).card = 1 → (loose T h).card ≤ 4 ∧ (marked T h).card = 3)

end OneException
