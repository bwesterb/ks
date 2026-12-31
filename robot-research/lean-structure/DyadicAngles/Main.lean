import DyadicAngles.Place

/-!
# Main theorems

Text: `math-model/valuations/069-monsky-at-the-angles.md`.  `x : V → E` is a system of rays with `IsKS x`; the index type
may be infinite and nothing is asked about criticality.  `O` is any valuation ring of `ℝ` over 2.

* `exists_overTwo`: such an `O` exists (section 1).
* `three_pivots`, `four_pivots`: at least three pivots are exceptional for `q = 4`, at least four for `q = 2`.
* `every_frame`: in every orthonormal frame some squared coordinate fails the test for `q = 4`.
* `component_four`, `component_two`: no component that is left after deleting the exceptional pivots dominates.
* `rational_pivots`: if all squared cosines are rational, four pivots have an angle with an even denominator.
* `ring_condition_four`, `ring_condition_two`: formula (2) of section 4; `no_map_four`, `no_map_two`: no ring map to
  the field with four (two) elements.
* `half_mem_four`, `half_mem_two`: formula (3).
-/

open scoped InnerProductSpace
open TriangleRules

namespace DyadicAngles

variable {V : Type} {x : V → E}

/-- **There is a valuation ring of `ℝ` over 2.** -/
theorem exists_overTwo : ∃ O : ValuationSubring ℝ, OverTwo O := by
  obtain ⟨O, h, -⟩ := exists_over (A := (Int.castRingHom ℝ).range) (Ideal.span {2}) (by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨⟨_, n, rfl⟩, h⟩
    have : (1 : ℝ) = 2 * (n : ℝ) := congrArg Subtype.val h
    have : (1 : ℤ) = 2 * n := by exact_mod_cast this
    omega) (Ideal.mem_span_singleton_self 2)
  exact ⟨O, h⟩

section
variable {O : ValuationSubring ℝ} (hO : OverTwo O)
include hO

theorem exc_eq (n : ℕ) : exc x (fixRing hO n) = exceptional x O (2 ^ n) := by
  unfold exc exceptional; simp only [mem_fix]

theorem map_four : ∃ φ : fixRing hO 2 →+* F4, ∀ a, φ a = 0 → resHom hO 2 a = 0 :=
  to_four (two_zero hO) (resHom hO 2) (resHom_pow hO 2)

theorem map_two : ∃ φ : fixRing hO 1 →+* ZMod 2, ∀ a, φ a = 0 → resHom hO 1 a = 0 :=
  to_two (two_zero hO) (resHom hO 1) (resHom_pow hO 1)

/-- **At least three pivots are exceptional for `q = 4`.** -/
theorem three_pivots (hx : IsKS x) : 3 ≤ (exceptional x O 4).encard := by
  obtain ⟨φ, -⟩ := map_four hO
  have := bound hx.ne_zero (fix_root hO) φ hx.uncolourable F4.avoids
  rw [exc_eq] at this
  exact le_trans (by norm_num) this

/-- **At least four pivots are exceptional for `q = 2`.** -/
theorem four_pivots (hx : IsKS x) : 4 ≤ (exceptional x O 2).encard := by
  obtain ⟨φ, h⟩ := map_two hO
  have := bound_two hx.ne_zero (fix_root hO) φ (fun t ht => fix_inv hO t fun h0 => ht (by
    by_contra hne
    have h1 : φ t = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hne
    have h2 : φ (1 - t) = 0 := by rw [map_sub, map_one, h1, sub_self]
    have h3 := h _ h2
    rw [map_sub, map_one, h0, sub_zero] at h3
    exact one_ne_zero h3)) hx.uncolourable
  rwa [exc_eq] at this

/-- **Every orthonormal frame**, of rays of the system or not, has a unit ray of the system with a squared coordinate that is
not integral or has a residue outside `𝔽₄`. -/
theorem every_frame (hx : IsKS x) {b : Fin 3 → E} (hb : Orthonormal ℝ b) :
    ∃ v i, ¬Reduces O 4 (sqCos (x v) (b i)) := by
  by_contra hn
  push Not at hn
  obtain ⟨φ, -⟩ := map_four hO
  obtain ⟨S, hS, -⟩ := F4.avoids ∅ (by simp)
  have ip : ∀ p q : E, (fun j => p j) ⬝ᵥ (fun j => q j) = ⟪p, q⟫_ℝ := fun p q => by
    rw [dot3, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  let F : Fin 3 → R3 := fun i j => b i j
  have hF : Frame F := by
    have h1 : (Matrix.of F) * (Matrix.of F).transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply', Matrix.one_apply]
      exact (ip (b i) (b j)).trans ((orthonormal_iff_ite.1 hb) i j)
    have h2 := mul_eq_one_comm.1 h1
    refine ⟨fun i => ?_, fun p q => ?_⟩
    · exact (ip (b i) (b i)).trans (by simp [hb.norm_eq_one])
    · change (Matrix.of F).mulVec p ⬝ᵥ (Matrix.of F).mulVec q = p ⬝ᵥ q
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  refine global hx.ne_zero φ hx.uncolourable hS hF fun v w _ i => fix_root hO _ ((mem_fix hO).2 ?_)
  have e : co F (U x v) i ^ 2 = sqCos (x v) (b i) := by
    have h1 : co F (U x v) i = ⟪x v, b i⟫_ℝ / ‖x v‖ := by
      rw [← ip, dot3]; simp only [co, F, U, dot3]; ring
    rw [h1, sqCos, hb.norm_eq_one, one_pow, mul_one, div_pow]
  rw [e]; exact hn v i

/-- **No component of what remains after deleting the pivots exceptional for `q = 4` dominates the system.** -/
theorem component_four (hx : IsKS x) (C : ((orthGraph x).induce (exceptional x O 4)ᶜ).ConnectedComponent) :
    ¬Dominates (orthGraph x) (Subtype.val '' C.supp) := by
  obtain ⟨φ, -⟩ := map_four hO
  obtain ⟨S, hS, -⟩ := F4.avoids ∅ (by simp)
  refine no_dominating hx.ne_zero (fix_root hO) φ hx.uncolourable hS ?_ (component_conn C)
  rintro _ ⟨v, -, rfl⟩
  rw [exc_eq]; exact v.2

/-- **The same for `q = 2`.** -/
theorem component_two (hx : IsKS x) (C : ((orthGraph x).induce (exceptional x O 2)ᶜ).ConnectedComponent) :
    ¬Dominates (orthGraph x) (Subtype.val '' C.supp) := by
  obtain ⟨φ, -⟩ := map_two hO
  refine no_dominating hx.ne_zero (fix_root hO) φ hx.uncolourable (F2.colouring 0) ?_ (component_conn C)
  rintro _ ⟨v, -, rfl⟩
  rw [exc_eq]; exact v.2

/-- **Rational systems**: if all squared cosines are rational, then at least four pivots have two rays whose squared cosine
is a fraction with an even denominator. -/
theorem rational_pivots (hx : IsKS x) (hq : ∀ a b, ∃ r : ℚ, (r : ℝ) = sqCos (x a) (x b)) :
    4 ≤ {v | ∃ a b, (orthGraph x).Adj v a ∧ (orthGraph x).Adj v b ∧ a ≠ b ∧
      ∃ r : ℚ, (r : ℝ) = sqCos (x a) (x b) ∧ 2 ∣ r.den}.encard := by
  refine (four_pivots hO hx).trans (Set.encard_le_encard ?_)
  rintro v ⟨a, b, ha, hb, hab, h⟩
  obtain ⟨r, hr⟩ := hq a b
  refine ⟨a, b, ha, hb, hab, r, hr, ?_⟩
  rw [← hr, reduces_rat hO] at h
  exact not_not.1 h
end

/-! ### The ring condition -/

/-- A place with few exceptional pivots outside `D`. -/
theorem exists_place {D : Set V} {q : ℕ} (h : dyadicIdeal (localAngles x D) q ≠ ⊤) :
    ∃ O : ValuationSubring ℝ, OverTwo O ∧ exceptional x O q ⊆ D := by
  obtain ⟨O, hO, hA, hI⟩ := exists_over _ h (Ideal.subset_span (Or.inl rfl))
  refine ⟨O, hO, ?_⟩
  rintro v ⟨a, b, ha, hb, hab, hr⟩
  by_contra hv
  have hu : sqCos (x a) (x b) ∈ localAngles x D := ⟨v, a, b, hv, ha, hb, hab, rfl⟩
  have hm := Subring.subset_closure hu
  exact hr (reduces_iff.2 ⟨hA _ hm, hI _ (Ideal.subset_span (Or.inr ⟨⟨_, hm⟩, hu, rfl⟩))⟩)

/-- **Formula (2), `q = 4`**: without the angles at any two pivots, `1 ∈ (2, u⁴ - u)` in `ℤ[u]`. -/
theorem ring_condition_four (hx : IsKS x) {D : Set V} (hD : D.encard ≤ 2) :
    1 ∈ dyadicIdeal (localAngles x D) 4 := by
  rw [← Ideal.eq_top_iff_one]; by_contra h
  obtain ⟨O, hO, hs⟩ := exists_place h
  exact absurd ((three_pivots hO hx).trans ((Set.encard_le_encard hs).trans hD)) (by decide)

/-- **Formula (2), `q = 2`**: without the angles at any three pivots, `1 ∈ (2, u² - u)` in `ℤ[u]`. -/
theorem ring_condition_two (hx : IsKS x) {D : Set V} (hD : D.encard ≤ 3) :
    1 ∈ dyadicIdeal (localAngles x D) 2 := by
  rw [← Ideal.eq_top_iff_one]; by_contra h
  obtain ⟨O, hO, hs⟩ := exists_place h
  exact absurd ((four_pivots hO hx).trans ((Set.encard_le_encard hs).trans hD)) (by decide)

/-- **There is no ring map to the field with four elements.** -/
theorem no_map_four (hx : IsKS x) {D : Set V} (hD : D.encard ≤ 2) : IsEmpty (localRing x D →+* F4) :=
  no_map_of (by decide) (by decide) (by decide) (ring_condition_four hx hD)

/-- **There is no ring map to the field with two elements.** -/
theorem no_map_two (hx : IsKS x) {D : Set V} (hD : D.encard ≤ 3) : IsEmpty (localRing x D →+* ZMod 2) :=
  no_map_of (by decide) (by decide) (by decide) (ring_condition_two hx hD)

theorem half_of {D : Set V} {q : ℕ} (hs : SmallResidues x q) (h : (1 / 2 : ℝ) ∉ localRing x D) :
    ∃ O : ValuationSubring ℝ, OverTwo O ∧ exceptional x O q ⊆ D := by
  obtain ⟨O, hO, hA, -⟩ := exists_over (A := localRing x D) (Ideal.span {2}) (by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨n, hn⟩
    have : (1 : ℝ) = 2 * (n : ℝ) := congrArg Subtype.val hn
    exact h (by rw [show (1 / 2 : ℝ) = n by linarith]; exact n.2)) (Ideal.mem_span_singleton_self 2)
  refine ⟨O, hO, ?_⟩
  rintro v ⟨a, b, ha, hb, hab, hr⟩
  by_contra hv
  apply hr
  have hm : sqCos (x a) (x b) ∈ O := hA _ (Subring.subset_closure ⟨v, a, b, hv, ha, hb, hab, rfl⟩)
  have hF : sqCos (x a) (x b) ∈ angleField x := Subfield.subset_closure ⟨a, b, rfl⟩
  let P := O.comap (angleField x).subtype
  have hP : ∀ t : angleField x, t ∈ P.nonunits ↔ (t : ℝ) ∈ O.nonunits := by
    intro t
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap]
    simp
  have h2 := hs P ((hP 2).2 hO) ⟨⟨_, hF⟩, hm⟩
  have h3 : (⟨_, hF⟩ : angleField x) ^ q - ⟨_, hF⟩ ∈ P.nonunits := by
    have : IsLocalRing.residue P (⟨⟨_, hF⟩, hm⟩ ^ q - ⟨⟨_, hF⟩, hm⟩) = 0 := by rw [map_sub, map_pow, h2, sub_self]
    rw [IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff] at this
    exact this
  exact reduces_iff.2 ⟨hm, (hP _).1 h3⟩

/-- **Formula (3), `q = 4`**: if the residue fields of the field of squared cosines at the places over 2 lie in `𝔽₄`, then one
half is an integer polynomial in the squared cosines that remain without any two pivots. -/
theorem half_mem_four (hx : IsKS x) (hs : SmallResidues x 4) {D : Set V} (hD : D.encard ≤ 2) :
    (1 / 2 : ℝ) ∈ localRing x D := by
  by_contra h
  obtain ⟨O, hO, h'⟩ := half_of hs h
  exact absurd ((three_pivots hO hx).trans ((Set.encard_le_encard h').trans hD)) (by decide)

/-- **Formula (3), `q = 2`**: the same without any three pivots, if the residue fields are `𝔽₂`. -/
theorem half_mem_two (hx : IsKS x) (hs : SmallResidues x 2) {D : Set V} (hD : D.encard ≤ 3) :
    (1 / 2 : ℝ) ∈ localRing x D := by
  by_contra h
  obtain ⟨O, hO, h'⟩ := half_of hs h
  exact absurd ((four_pivots hO hx).trans ((Set.encard_le_encard h').trans hD)) (by decide)

end DyadicAngles
