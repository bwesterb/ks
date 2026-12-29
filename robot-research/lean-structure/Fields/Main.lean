import Fields.Places

/-!
# Main theorems

`IsKS x`: the vectors `x v` of `ℝ³` are a Kochen-Specker system.
-/

namespace Fields

open TriangleRules NumberField IsDedekindDomain
open scoped InnerProductSpace

variable {V : Type}

/-! ### 1. The colouring at an odd prime -/

/-- **1a.**  A ternary form over `ℚ` that is anisotropic over `ℚ_p`, `p` an odd prime: all rays of
`ℚ³` together have a 010-colouring for its orthogonality. -/
theorem odd_prime_over_Q {M : Matrix (Fin 3) (Fin 3) ℚ} (hM : M.IsSymm) (p : ℕ) [Fact p.Prime]
    (h2 : p ≠ 2) (ha : Anisotropic (M.map (algebraMap ℚ ℚ_[p]))) : Colourable M :=
  odd_prime_rat hM p h2 ha

/-- **1b.**  The same over a number field, at a prime that does not divide 2. -/
theorem odd_prime_over_number_field {F : Type*} [Field F] [NumberField F]
    {M : Matrix (Fin 3) (Fin 3) F} (hM : M.IsSymm) (v : HeightOneSpectrum (𝓞 F)) (h2 : ¬Dyadic v)
    (ha : AnisotropicAt M v) : Colourable M := by
  by_contra h
  exact h2 (dyadic_of_anisotropic hM h v ha)

/-! ### 2. Rational systems -/

/-- **2a.**  A Kochen-Specker system all of whose invariants are rational (squared cosines,
products of three cosines round a triangle, and the longer cycles) consists, after a rotation, of
rays with whole-number coordinates (not all three even). -/
theorem rational_system {x : V → E} (hx : IsKS x) (h : ∀ a l, ∃ q : ℚ, (q : ℝ) = invariant x a l) :
    ∃ z : V → Fin 3 → ℤ, IntegerCoordinates x z := integer_coordinates hx h

/-- **2b.**  A Kochen-Specker system of whole-number rays has bases of all three types: numbers of
odd coordinates `1, 1, 1`, and `1, 2, 2`, and `3, 2, 2`.  In particular it has a ray with three
odd coordinates. -/
theorem three_types_of_bases {x : V → E} (hx : IsKS x) {z : V → Fin 3 → ℤ}
    (h : IntegerCoordinates x z) : ∀ t ∈ [(1, 1, 1), (1, 2, 2), (3, 2, 2)], ∃ u v w,
      ⟪x u, x v⟫_ℝ = 0 ∧ ⟪x u, x w⟫_ℝ = 0 ∧ ⟪x v, x w⟫_ℝ = 0 ∧
      oddCount (z u) = t.1 ∧ oddCount (z v) = t.2.1 ∧ oddCount (z w) = t.2.2 :=
  three_kinds_of_bases hx h

/-- **2c.**  Parity over `ℚ`, no hypothesis: a positive definite form over `ℚ` for which the rays of
`ℚ³` have no 010-colouring is anisotropic over `ℚ₂` and isotropic over `ℚ_p` for every odd `p`. -/
theorem parity_over_Q {M : Matrix (Fin 3) (Fin 3) ℚ} (hM : M.IsSymm)
    (hpos : ∀ v, v ≠ 0 → 0 < bil M v v) (h : ¬Colourable M) (p : ℕ) [Fact p.Prime] :
    Anisotropic (M.map (algebraMap ℚ ℚ_[p])) ↔ p = 2 := rational_places hM hpos h p

/-! ### 3. Twins -/

/-- **3.**  A system with coordinates in a field `K` and form `M`; an embedding `s : K → ℝ` at which
the form is still positive definite.  Then the conjugate rays are again a Kochen-Specker system
with exactly the same right angles.  If the invariants generate `K` and `s` is not the embedding
of the start, the two systems are not congruent. -/
theorem twin {K : Type*} [Field K] {ι : K →+* ℝ} {M : Matrix (Fin 3) (Fin 3) K}
    {y : V → Fin 3 → K} {x : V → E} (hx : IsKS x) (H : HasCoordinates ι M y x) (s : K →+* ℝ)
    (hs : (M.map s).PosDef) : ∃ x' : V → E, IsKS x' ∧ HasCoordinates s M y x' ∧
      orthGraph x' = orthGraph x ∧
      (Subfield.closure {k | ∃ a l, k = invariantIn M y a l} = ⊤ → s ≠ ι → ¬Congruent x x') := by
  obtain ⟨x', h1, h2, h3⟩ := exists_twin hx H s hs
  refine ⟨x', h1, h2, ?_, fun hg hne => not_congruent H h2 hx.ne_zero h1.ne_zero hg hne⟩
  ext u v; simp only [orthGraph_adj, h3]

/-! ### 4. Parity over a number field -/

/-- Coordinates with `-M` are possible at an embedding where `M` is negative definite. -/
theorem invariantIn_neg {K : Type*} [Field K] {M : Matrix (Fin 3) (Fin 3) K}
    (y : V → Fin 3 → K) (a : V) (l : List V) : invariantIn (-M) y a l = invariantIn M y a l := by
  have : ∀ u v, bil (-M) u v = -bil M u v := by intro u v; simp [bil, Matrix.neg_mulVec]
  simp only [invariantIn, this, neg_div_neg_eq]

/-- **4a.**  Assume Hilbert reciprocity for the number field `F`.  For a Kochen-Specker system with
coordinates in `F` and form `M`: every finite place at which `M` is anisotropic lies above 2, and
the number of real embeddings at which `M` is definite plus the number of places above 2 at which
`M` is anisotropic is even.  The first number is at least 1. -/
theorem parity {F : Type*} [Field F] [NumberField F] (hrec : HilbertReciprocity F) {ι : F →+* ℝ}
    {M : Matrix (Fin 3) (Fin 3) F} {y : V → Fin 3 → F} {x : V → E} (hx : IsKS x)
    (H : HasCoordinates ι M y x) :
    (∀ v : HeightOneSpectrum (𝓞 F), AnisotropicAt M v → Dyadic v) ∧ DefiniteAt M ι ∧
    {v : HeightOneSpectrum (𝓞 F) | Dyadic v ∧ AnisotropicAt M v}.Finite ∧
    Even ({s : F →+* ℝ | DefiniteAt M s}.ncard +
      {v : HeightOneSpectrum (𝓞 F) | Dyadic v ∧ AnisotropicAt M v}.ncard) := by
  obtain ⟨h1, h2, h3⟩ := parity_form hrec H.symm H.anisotropic (not_colourable hx H)
  refine ⟨h1, ?_, h2, h3⟩
  -- the real form is a Gram matrix
  obtain ⟨b, hb, -⟩ := H
  intro v hv
  have e : ⟪∑ i, v i • b i, ∑ i, v i • b i⟫_ℝ = bil (M.map ι) v v := by
    simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hb, bil, dotProduct, Matrix.mulVec, Matrix.map_apply]
    ring
  rw [hv, inner_self_eq_zero] at e
  exact funext fun i => Fintype.linearIndependent_iff.1 b.linearIndependent _ e i

/-- **4b.  Twin or 2-adic.**  Under Hilbert reciprocity, and if the invariants generate `F`: the
system has a twin (a Kochen-Specker system with the same right angles that is not congruent to it),
or its form is anisotropic at a place above 2. -/
theorem twin_or_dyadic {F : Type*} [Field F] [NumberField F] (hrec : HilbertReciprocity F)
    {ι : F →+* ℝ} {M : Matrix (Fin 3) (Fin 3) F} {y : V → Fin 3 → F} {x : V → E} (hx : IsKS x)
    (H : HasCoordinates ι M y x)
    (hgen : Subfield.closure {k | ∃ a l, k = invariantIn M y a l} = ⊤) :
    (∃ x' : V → E, IsKS x' ∧ orthGraph x' = orthGraph x ∧ ¬Congruent x x') ∨
      ∃ v : HeightOneSpectrum (𝓞 F), Dyadic v ∧ AnisotropicAt M v := by
  by_cases hv : ∃ v : HeightOneSpectrum (𝓞 F), Dyadic v ∧ AnisotropicAt M v
  · exact Or.inr hv
  left
  obtain ⟨-, hι, -, he⟩ := parity hrec hx H
  have h0 : {v : HeightOneSpectrum (𝓞 F) | Dyadic v ∧ AnisotropicAt M v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun v h => hv ⟨v, h⟩
  rw [h0, Set.ncard_empty, add_zero] at he
  -- a second real embedding
  have hfin : {s : F →+* ℝ | DefiniteAt M s}.Finite := by
    have : Finite (F →+* ℝ) := by
      refine Finite.of_injective (fun s : F →+* ℝ => (algebraMap ℝ ℂ).comp s) fun s t h => ?_
      ext k; exact (algebraMap ℝ ℂ).injective (RingHom.congr_fun h k)
    exact Set.toFinite _
  obtain ⟨s, hs, hne⟩ : ∃ s, DefiniteAt M s ∧ s ≠ ι := by
    by_contra hn
    push Not at hn
    have : {s : F →+* ℝ | DefiniteAt M s} = {ι} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hι, hn⟩
    rw [this, Set.ncard_singleton] at he
    exact absurd he (by decide)
  rcases definite_sign (by rw [Matrix.IsSymm, ← Matrix.transpose_map, H.symm.eq]) hs with hp | hp
  · obtain ⟨x', h1, -, h3, h4⟩ := twin hx H s hp
    exact ⟨x', h1, h3, h4 hgen hne⟩
  · -- negative definite at `s`: use `-M`
    have hnc : ¬Colourable (-M) := by
      rintro ⟨c, hc⟩
      have : ∀ u v, bil (-M) u v = 0 ↔ bil M u v = 0 := by
        intro u v; simp [bil, Matrix.neg_mulVec]
      refine not_colourable hx H ⟨c, hc.ray, fun u v hu hv h => hc.pair u v hu hv ((this _ _).2 h),
        fun u v w hu hv hw h1 h2 h3 => hc.base u v w hu hv hw ((this _ _).2 h1) ((this _ _).2 h2)
          ((this _ _).2 h3)⟩
    have hp' : ((-M).map s).PosDef := by
      convert hp using 1; ext i j; simp
    obtain ⟨x', h1, h2, h3⟩ := exists_twin' hx H (-M) s hp' (by
      intro u v; simp [bil, Matrix.neg_mulVec])
    refine ⟨x', h1, by ext u v; simp only [orthGraph_adj, h3], fun hc => hne ?_⟩
    have : Set.EqOn s ι {k | ∃ a l, k = invariantIn M y a l} := by
      rintro _ ⟨a, l, rfl⟩
      rw [← invariant_eq H hx.ne_zero, invariant_congr hc h1.ne_zero, invariant_eq h2 h1.ne_zero,
        invariantIn_neg]
    have h5 := RingHom.eqOn_field_closure this
    rw [hgen] at h5
    exact RingHom.ext fun k => h5 (Set.mem_univ k)

/-- **4c.  The same for the field of the invariants.**  `F = coordField x`, the field generated by
the invariants of the system, is a number field (true if the system is rigid).  Under Hilbert
reciprocity for `F`, the system has a twin or is a system over `F` for a form that is anisotropic
at a place above 2. -/
theorem system_twin_or_dyadic {x : V → E} (hx : IsKS x) [NumberField (coordField x)]
    (hrec : HilbertReciprocity (coordField x)) :
    (∃ x' : V → E, IsKS x' ∧ orthGraph x' = orthGraph x ∧ ¬Congruent x x') ∨
      ∃ (M : Matrix (Fin 3) (Fin 3) (coordField x)) (y : V → Fin 3 → coordField x)
        (v : HeightOneSpectrum (𝓞 (coordField x))),
        HasCoordinates (coordField x).subtype M y x ∧ Dyadic v ∧ AnisotropicAt M v := by
  have hin : ∀ a l, invariant x a l ∈ coordField x := fun a l =>
    Subfield.subset_closure ⟨a, l, rfl⟩
  obtain ⟨a, b, c, y, -, -, -, H⟩ := coordinates hx (coordField x) hin
  have hgen : Subfield.closure {k | ∃ a' l, k = invariantIn (diag3 a b c) y a' l} = ⊤ := by
    have : (coordField x).subtype '' {k | ∃ a' l, k = invariantIn (diag3 a b c) y a' l}
        = {r | ∃ a l, r = invariant x a l} := by
      ext r; constructor
      · rintro ⟨_, ⟨a', l, rfl⟩, rfl⟩
        exact ⟨a', l, (invariant_eq H hx.ne_zero a' l).symm⟩
      · rintro ⟨a', l, rfl⟩
        exact ⟨_, ⟨a', l, rfl⟩, (invariant_eq H hx.ne_zero a' l).symm⟩
    have hm : (Subfield.closure {k | ∃ a' l, k = invariantIn (diag3 a b c) y a' l}).map
        (coordField x).subtype = coordField x := by
      rw [RingHom.map_field_closure, this]; rfl
    refine top_unique fun k _ => ?_
    have hk : (k : ℝ) ∈ (Subfield.closure {k | ∃ a' l, k = invariantIn (diag3 a b c) y a' l}).map
        (coordField x).subtype := by rw [hm]; exact k.2
    obtain ⟨k', h1, h2⟩ := hk
    have : k' = k := Subtype.ext h2
    exact this ▸ h1
  rcases twin_or_dyadic hrec hx H hgen with h | ⟨v, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, y, v, H, h1, h2⟩

end Fields
