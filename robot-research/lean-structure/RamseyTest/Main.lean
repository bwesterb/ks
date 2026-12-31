import RamseyTest.Derivation
import RamseyTest.Converse
import OneCut.Examples

/-!
# A Ramsey test for algebraic squared cosines: main theorems of 078

READ THIS.  `x : V → E` unit vectors, one on each ray; `F = cosField x`.  *F is algebraic* means that every number of `F` is algebraic over the rational numbers.
`witness`, `witness_Y`, `witness_Z`: the half "not algebraic ⇒ not Ramsey", with the explicit colouring; `test_Y`, `test_Z`: the three equivalent conditions.
The outside theorem (`RamseyClassification`) is a hypothesis of `test_Y`, `test_Z` and `test_smallest` only; the rank theorem 072b (`RankSix`) of `witness_Y` and `test_Y` only.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares OneFailure CosineField

namespace RamseyTest

variable {V : Type} {x : V → E}

/-- **One colouring rule for all dimensions with at most `32^16` colours and no congruent copy of `P` in one colour.** -/
def Coloured (P : Set E) : Prop := ∃ N ≤ 32 ^ 16, ∃ c : ∀ m, EuclideanSpace ℝ (Fin m) → Fin N, ∀ m (b : P → EuclideanSpace ℝ (Fin m)), Congruent (Subtype.val : P → E) b → ¬∃ k, ∀ i, c m (b i) = k

/-- A larger set has the same colouring. -/
theorem Coloured.mono {P Q : Set E} (h : Coloured Q) (sub : Q ⊆ P) : Coloured P := by
  obtain ⟨N, hN, c, hc⟩ := h
  exact ⟨N, hN, c, fun m b hb ⟨k, hk⟩ => hc m (fun q => b ⟨q, sub q.2⟩) (fun _ _ => hb _ _) ⟨k, fun _ => hk _⟩⟩

/-- **Section 3.**  A set `Y` of unit vectors with `-p` for each `p`, and a derivation without common fit on `Y`: at most sixteen points of `Y`, on at most ten lines, are not Euclidean
Ramsey, with at most `32^16` colours in every dimension. -/
theorem witness {D : Derivation ℚ ℝ ℝ} {Y : Set E} (unit : ∀ p ∈ Y, ‖p‖ = 1) (neg : ∀ p ∈ Y, -p ∈ Y) (h : ¬∃ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm ∧ ∃ b, ∀ p ∈ Y, Fit D H b p) :
    ∃ T : Finset E, ↑T ⊆ Y ∧ T.card ≤ 16 ∧ (∃ Q : Finset E, Q.card ≤ 10 ∧ ∀ p ∈ T, p ∈ Q ∨ -p ∈ Q) ∧ ¬RamseySet (T : Set E) ∧ Coloured (T : Set E) := by
  obtain ⟨T, h1, h2, h3, w, hw⟩ := exists_weights unit neg h
  obtain ⟨c, hc⟩ := uniform_colouring hw
  exact ⟨T, h1, h2, h3, not_ramsey hw, _, colours_le (by rwa [Fintype.card_coe]), c, hc⟩

/-- If `F` is not algebraic, some derivation of `ℝ` changes an inner product. -/
theorem derivation_of_transcendental (unit : ∀ v, ‖x v‖ = 1) (hF : ¬∀ c ∈ cosField x, IsAlgebraic ℚ c) : ∃ D : Derivation ℚ ℝ ℝ, ∃ v w, D ⟪x v, x w⟫_ℝ ≠ 0 := by
  rw [algebraic_iff unit] at hF
  push Not at hF
  obtain ⟨v, w, h⟩ := hF
  obtain ⟨D, hD⟩ := exists_derivation h
  exact ⟨D, v, w, by rw [hD]; exact one_ne_zero⟩

theorem finite_Y [Finite V] (f : V → V) : (pointsY x f).Finite := by
  refine (((Set.finite_range x).union (Set.finite_range fun v => -x v)).union ((Set.finite_range fun v => cr (x v) (x (f v))).union (Set.finite_range fun v => -cr (x v) (x (f v))))).subset ?_
  rintro p (⟨v, rfl | rfl⟩ | ⟨v, -, rfl | rfl⟩)
  exacts [Or.inl (Or.inl ⟨v, rfl⟩), Or.inl (Or.inr ⟨v, rfl⟩), Or.inr (Or.inl ⟨v, rfl⟩), Or.inr (Or.inr ⟨v, rfl⟩)]

theorem finite_Z [Finite V] (f : V → V → ℝ) : (pointsZ x f).Finite := by
  refine (((Set.finite_range x).union (Set.finite_range fun v => -x v)).union ((Set.finite_range fun q : V × V => (√2)⁻¹ • (x q.1 + f q.1 q.2 • x q.2)).union
    (Set.finite_range fun q : V × V => -((√2)⁻¹ • (x q.1 + f q.1 q.2 • x q.2))))).subset ?_
  rintro p (⟨v, rfl | rfl⟩ | ⟨v, w, -, rfl | rfl⟩)
  exacts [Or.inl (Or.inl ⟨v, rfl⟩), Or.inl (Or.inr ⟨v, rfl⟩), Or.inr (Or.inl ⟨(v, w), rfl⟩), Or.inr (Or.inr ⟨(v, w), rfl⟩)]

/-! ### Through 31 rays -/

section
variable [Fintype V] (h72 : RankSix) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (unit : ∀ v, ‖x v‖ = 1) {f : V → V} (hf : Choice x f)
include h72 hc n unit hf

/-- **A transcendental number in `F`: at most sixteen points of `Y`, at most ten directions, that are not Euclidean Ramsey** (hypothesis: 072b); also `Y` itself has a colouring with at most
`32^16` colours in every dimension. -/
theorem witness_Y (hF : ¬∀ c ∈ cosField x, IsAlgebraic ℚ c) :
    (∃ T : Finset E, ↑T ⊆ pointsY x f ∧ T.card ≤ 16 ∧ (∃ Q : Finset E, Q.card ≤ 10 ∧ ∀ p ∈ T, p ∈ Q ∨ -p ∈ Q) ∧ ¬RamseySet (T : Set E) ∧ Coloured (T : Set E)) ∧
    Coloured (pointsY x f) := by
  obtain ⟨D, hD⟩ := derivation_of_transcendental unit hF
  have k := witness (pointsY_unit unit hf) pointsY_neg (no_fit_Y h72 hc n unit hf hD)
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := id k
  exact ⟨k, h5.mono h1⟩

/-- **Theorem of 078**, at most 31 rays (hypotheses: 072b and the outside theorem): `F` is algebraic; `Y` is Euclidean Ramsey; every subset of `Y` with at most sixteen points is. -/
theorem test_Y (hout : RamseyClassification) :
    [∀ c ∈ cosField x, IsAlgebraic ℚ c, RamseySet (pointsY x f), ∀ T ⊆ pointsY x f, T.ncard ≤ 16 → RamseySet T].TFAE := by
  tfae_have 1 → 2 := fun hF => by
    rw [algebraic_iff unit] at hF
    obtain ⟨o⟩ : Nonempty V := by
      obtain ⟨u, -⟩ := hc.ks.uncolourable ∅ (by simp)
      exact ⟨u⟩
    obtain ⟨y, z, h1, h2, h3⟩ := (AnyDeletion.critical_of hc).in_triangle o
    have al : ∀ e, ∀ p ∈ pointsY x f, IsAlgebraic ℚ ⟪x e, p⟫_ℝ := fun e => by
      have c1 : ∀ v, IsAlgebraic ℚ ⟪x e, cr (x v) (x (f v))⟫_ℝ := fun v => algebraic_cr (hF _ _) (hF _ _) (hF _ _) (hF _ _) (hF _ _) (hF _ _)
      rintro p (⟨v, rfl | rfl⟩ | ⟨v, -, rfl | rfl⟩)
      exacts [hF _ _, by rw [inner_neg_right]; exact (hF _ _).neg, c1 v, by rw [inner_neg_right]; exact (c1 v).neg]
    exact ramsey_of_algebraic hout (finite_Y f) (pointsY_unit unit hf) pointsY_neg (frame_of_base unit ⟨h1, h2, h3⟩) (pointsY_ray x f o) (pointsY_ray x f y) (pointsY_ray x f z)
      fun p hp => ⟨al o p hp, al y p hp, al z p hp⟩
  tfae_have 2 → 3 := fun h T hT _ => ramsey_subset hT h
  tfae_have 3 → 1 := fun h => by
    by_contra hF
    obtain ⟨T, h1, h2, -, h4, -⟩ := (witness_Y h72 hc n unit hf hF).1
    exact h4 (h _ h1 (by rwa [Set.ncard_coe_finset]))
  tfae_finish

end

/-- If every ray is in two bases, `Y` consists of the original signed vectors. -/
theorem pointsY_eq (h : ∀ v, ¬Private x v) (f : V → V) : pointsY x f = {p | ∃ v, p = x v ∨ p = -x v} := by
  ext p; exact ⟨fun k => k.resolve_right fun ⟨v, hv, _⟩ => h v hv, Or.inl⟩

/-! ### Every order, with bisectors (section 5) -/

/-- **What section 5 assumes of a finite family of rays**: unit vectors on different lines, every ray in a base, the graph of the right angles connected, also without any one ray. -/
structure Covered (x : V → E) : Prop where
  unit : ∀ v, ‖x v‖ = 1
  lines : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  base : ∀ v, ∃ y z, Base (orthGraph x) v y z
  connected : (orthGraph x).Connected
  without : ∀ v, (OneCut.without x v).Preconnected

section
variable [Finite V] (h : Covered x) {f : V → V → ℝ} (hf : ∀ v w, f v w = 1 ∨ f v w = -1)
include h hf

omit [Finite V] in
/-- **Section 5: a transcendental number in `F`**, any number of rays, no hypothesis on uncolourability, no outside result: at most sixteen points of the signed rays and bisectors, at most ten
directions, are not Euclidean Ramsey, with at most `32^16` colours in every dimension. -/
theorem witness_Z (hF : ¬∀ c ∈ cosField x, IsAlgebraic ℚ c) :
    (∃ T : Finset E, ↑T ⊆ pointsZ x f ∧ T.card ≤ 16 ∧ (∃ Q : Finset E, Q.card ≤ 10 ∧ ∀ p ∈ T, p ∈ Q ∨ -p ∈ Q) ∧ ¬RamseySet (T : Set E) ∧ Coloured (T : Set E)) ∧
    Coloured (pointsZ x f) := by
  obtain ⟨D, hD⟩ := derivation_of_transcendental h.unit hF
  have k := witness (pointsZ_unit h.unit hf) pointsZ_neg (no_fit_Z h.unit h.lines h.base h.connected.preconnected h.without hf hD)
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := id k
  exact ⟨k, h5.mono h1⟩

/-- **The theorem with bisectors, any number of rays** (hypothesis: the outside theorem, used only for algebraic ⇒ Ramsey). -/
theorem test_Z (hout : RamseyClassification) :
    [∀ c ∈ cosField x, IsAlgebraic ℚ c, RamseySet (pointsZ x f), ∀ T ⊆ pointsZ x f, T.ncard ≤ 16 → RamseySet T].TFAE := by
  have unit := h.unit
  tfae_have 1 → 2 := fun hF => by
    rw [algebraic_iff unit] at hF
    obtain ⟨o⟩ := h.connected.nonempty
    obtain ⟨y, z, hB⟩ := h.base o
    have al : ∀ e, ∀ p ∈ pointsZ x f, IsAlgebraic ℚ ⟪x e, p⟫_ℝ := fun e => by
      have c1 : ∀ v w, IsAlgebraic ℚ ⟪x e, (√2)⁻¹ • (x v + f v w • x w)⟫_ℝ := fun v w => by
        rw [real_inner_smul_right, inner_add_right, real_inner_smul_right]
        refine algebraic_root.mul ((hF _ _).add ?_)
        rcases hf v w with k | k <;> rw [k]
        exacts [by rw [one_mul]; exact hF _ _, by rw [neg_one_mul]; exact (hF _ _).neg]
      rintro p (⟨v, rfl | rfl⟩ | ⟨v, w, -, rfl | rfl⟩)
      exacts [hF _ _, by rw [inner_neg_right]; exact (hF _ _).neg, c1 v w, by rw [inner_neg_right]; exact (c1 v w).neg]
    exact ramsey_of_algebraic hout (finite_Z f) (pointsZ_unit unit hf) pointsZ_neg (frame_of_base unit hB) (pointsZ_ray x f o) (pointsZ_ray x f y) (pointsZ_ray x f z)
      fun p hp => ⟨al o p hp, al y p hp, al z p hp⟩
  tfae_have 2 → 3 := fun h T hT _ => ramsey_subset hT h
  tfae_have 3 → 1 := fun k => by
    by_contra hF
    obtain ⟨T, h1, h2, -, h4, -⟩ := (witness_Z h hf hF).1
    exact h4 (k _ h1 (by rwa [Set.ncard_coe_finset]))
  tfae_finish

end

/-- **Smallest Kochen-Specker systems satisfy the conditions of section 5** (051, no hypothesis). -/
theorem covered_of_smallest [Fintype V] (hx : IsSmallestKS x) (unit : ∀ v, ‖x v‖ = 1) : Covered x := by
  have hc := OneCut.rayCritical_of_smallest hx
  have base : ∀ v, ∃ y z, Base (orthGraph x) v y z := fun v => by
    obtain ⟨y, z, h1, h2, h3⟩ := (AnyDeletion.critical_of hc).in_triangle v
    exact ⟨y, z, h1, h2, h3⟩
  have wo := OneCut.connected_of_smallest hx
  obtain ⟨o, -⟩ := hx.ks.uncolourable ∅ (by simp)
  refine ⟨unit, hx.ks.not_parallel, base, { preconnected := fun u w => ?_, nonempty := ⟨o⟩ }, fun v => (wo v).preconnected⟩
  -- a third ray, and a path without it
  obtain ⟨p, q, hB⟩ := base u
  obtain ⟨h, h1, h2⟩ : ∃ h, u ≠ h ∧ w ≠ h := by
    by_cases e : w = p
    · exact ⟨q, hB.2.1.ne, by rw [e]; exact hB.2.2.ne⟩
    · exact ⟨p, hB.1.ne, e⟩
  exact ((wo h).preconnected ⟨u, h1⟩ ⟨w, h2⟩).map (⟨Subtype.val, fun a => a⟩ : OneCut.without x h →g orthGraph x)

/-- **The test for a smallest system**: only the outside theorem is assumed. -/
theorem test_smallest [Fintype V] (hx : IsSmallestKS x) (unit : ∀ v, ‖x v‖ = 1) {f : V → V → ℝ} (hf : ∀ v w, f v w = 1 ∨ f v w = -1) (hout : RamseyClassification) :
    [∀ c ∈ cosField x, IsAlgebraic ℚ c, RamseySet (pointsZ x f), ∀ T ⊆ pointsZ x f, T.ncard ≤ 16 → RamseySet T].TFAE := test_Z (covered_of_smallest hx unit) hf hout

end RamseyTest
