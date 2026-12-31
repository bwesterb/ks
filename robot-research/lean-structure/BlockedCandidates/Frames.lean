import BlockedCandidates.Statement

/-!
# From any base to the standard base

`exists_iso`: a linear isometry carries the standard base to a given orthonormal triple; `dir_iso`: it keeps probabilities.  `quarter`: a unit vector
orthogonal to `a` is, up to its sign and the sign of `c`, at an angle in `[0, π/2]` from `b`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open TriangleRules
open PatternRule (dir)
open TakeOver (share)
open TwoAverages (Cand)
open Mates (at')
open Polygon (Frame)

lemma frame_ax : Frame (ax 0) (ax 1) (ax 2) := by
  constructor <;> simp [ax, EuclideanSpace.inner_single_left]

lemma exists_iso {a b c : E} (h : Frame a b c) : ∃ L : E ≃ₗᵢ[ℝ] E, L (ax 0) = a ∧ L (ax 1) = b ∧ L (ax 2) = c := by
  have on : Orthonormal ℝ ![a, b, c] := by
    rw [orthonormal_iff_ite]
    have h1 := h.ab; have h2 := h.ac; have h3 := h.bc
    have h1' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
    have h2' : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h2
    have h3' : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h.na, h.nb, h.nc, h1, h2, h3, h1', h2', h3']
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range ![a, b, c]) := by
    rw [on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)]
  let B := OrthonormalBasis.mk on sp
  let L := (EuclideanSpace.basisFun (Fin 3) ℝ).equiv B (Equiv.refl _)
  have e : ∀ i, L (ax i) = ![a, b, c] i := fun i => by
    have : ax i = EuclideanSpace.basisFun (Fin 3) ℝ i := by simp [ax]
    rw [this]
    show (EuclideanSpace.basisFun (Fin 3) ℝ).equiv B (Equiv.refl _) _ = _
    rw [OrthonormalBasis.equiv_apply_basis]; simp [B]
  exact ⟨L, e 0, e 1, e 2⟩

lemma dir_iso (L : E ≃ₗᵢ[ℝ] E) (S : Set E) : dir.real {p | L p ∈ S} = dir.real S := by
  have m : MeasurePreserving L.toHomeomorph.toMeasurableEquiv dir dir := PatternRule.dir_preserving L
  have := m.measure_preimage_equiv S
  unfold Measure.real; rw [← this]; rfl

lemma share_iso (L : E ≃ₗᵢ[ℝ] E) (p v : E) : share (L p) (L v) = share p v := by
  unfold share; rw [L.inner_map_map, L.norm_map]

lemma cand_iso (L : E ≃ₗᵢ[ℝ] E) (p v : E) : Cand (L p) (L v) ↔ Cand p v := by
  unfold Cand; rw [L.inner_map_map, L.norm_map]

lemma at_iso (L : E ≃ₗᵢ[ℝ] E) (b c : E) (t : ℝ) : L (at' b c t) = at' (L b) (L c) t := by
  unfold at'; rw [map_add, map_smul, map_smul]

lemma share_neg' (p v : E) : share p (-v) = share p v := by unfold share; rw [inner_neg_right, norm_neg, neg_sq]
lemma cand_neg' (p v : E) : Cand p (-v) ↔ Cand p v := by unfold Cand; rw [inner_neg_right, neg_sq]

lemma refl_apply {a : E} (ha : ‖a‖ = 1) (p : E) : StarBases.refl a p = p - (2 * ⟪a, p⟫_ℝ) • a := by
  unfold StarBases.refl
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, ha]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
  rw [two_smul ℕ, neg_sub, two_mul, add_smul]

lemma refl_iso (L : E ≃ₗᵢ[ℝ] E) {a : E} (ha : ‖a‖ = 1) (p : E) : StarBases.refl (L a) (L p) = L (StarBases.refl a p) := by
  rw [refl_apply (by rw [L.norm_map]; exact ha), refl_apply ha, L.inner_map_map, map_sub, map_smul]

lemma frame_neg {a b c c' : E} (h : Frame a b c) (e : c' = c ∨ c' = -c) : Frame a b c' := by
  rcases e with rfl | rfl
  · exact h
  · exact ⟨h.na, h.nb, by rw [norm_neg]; exact h.nc, h.ab, by rw [inner_neg_right, h.ac, neg_zero], by rw [inner_neg_right, h.bc, neg_zero]⟩

lemma frame_swap {a b c : E} (h : Frame a b c) : Frame a c b :=
  ⟨h.na, h.nc, h.nb, h.ac, h.ab, by rw [real_inner_comm]; exact h.bc⟩

lemma frame_rot {a b c : E} (h : Frame a b c) : Frame b a c :=
  ⟨h.nb, h.na, h.nc, by rw [real_inner_comm]; exact h.ab, h.bc, h.ac⟩

lemma coords_of {a b c y : E} (h : Frame a b c) (ny : ‖y‖ = 1) (ha : ⟪a, y⟫_ℝ = 0) :
    y = ⟪b, y⟫_ℝ • b + ⟪c, y⟫_ℝ • c ∧ ⟪b, y⟫_ℝ ^ 2 + ⟪c, y⟫_ℝ ^ 2 = 1 := by
  have e := SharedWinner.norm_sq' h y
  have r : ∀ v, ⟪y, v⟫_ℝ = ⟪v, y⟫_ℝ := fun v => real_inner_comm _ _
  rw [r, r, r, ha, ny] at e
  have e : ⟪b, y⟫_ℝ ^ 2 + ⟪c, y⟫_ℝ ^ 2 = 1 := by linarith
  refine ⟨?_, e⟩
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
  have h1 := h.nb; have h2 := h.nc; have h3 := h.bc
  have h3' : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h1, h2, h3, h3', ny, r]
  linarith

lemma quarter {a b c y : E} (h : Frame a b c) (ny : ‖y‖ = 1) (ha : ⟪a, y⟫_ℝ = 0) :
    ∃ c', (c' = c ∨ c' = -c) ∧ ∃ θ ∈ Set.Icc 0 (Real.pi / 2), y = at' b c' θ ∨ y = -at' b c' θ := by
  obtain ⟨e, s⟩ := coords_of h ny ha
  set C := ⟪b, y⟫_ℝ
  set S := ⟪c, y⟫_ℝ
  have C1 : |C| ≤ 1 := by rw [abs_le_one_iff_mul_self_le_one]; nlinarith
  have hc : Real.cos (Real.arccos |C|) = |C| := Real.cos_arccos (by linarith [abs_nonneg C]) C1
  have hs : Real.sin (Real.arccos |C|) = |S| := by
    rw [Real.sin_arccos, sq_abs, show 1 - C ^ 2 = S ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hI : Real.arccos |C| ∈ Set.Icc 0 (Real.pi / 2) := ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (abs_nonneg C)⟩
  rcases le_total 0 C with h1 | h1 <;> rcases le_total 0 S with h2 | h2
  · exact ⟨c, Or.inl rfl, _, hI, Or.inl (by unfold at'; rw [hc, hs, abs_of_nonneg h1, abs_of_nonneg h2]; exact e)⟩
  · exact ⟨-c, Or.inr rfl, _, hI, Or.inl (by unfold at'; rw [hc, hs, abs_of_nonneg h1, abs_of_nonpos h2, neg_smul_neg]; exact e)⟩
  · exact ⟨-c, Or.inr rfl, _, hI, Or.inr (by
      unfold at'; rw [hc, hs, abs_of_nonpos h1, abs_of_nonneg h2, neg_add, neg_smul, neg_neg, smul_neg, neg_neg]; exact e)⟩
  · exact ⟨c, Or.inl rfl, _, hI, Or.inr (by
      unfold at'; rw [hc, hs, abs_of_nonpos h1, abs_of_nonpos h2, neg_add, neg_smul, neg_neg, neg_smul, neg_neg]; exact e)⟩

lemma at_comp (b c : E) (t : ℝ) : at' b c (Real.pi / 2 - t) = at' c b t := by
  unfold at'; rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]

/-- A second base with the ray `a`: its two other rays, up to sign, are at the angles `s`, `s + π/2`. -/
lemma second_base {a b c u w : E} (h : Frame a b c) (h' : Frame a u w) :
    ∃ s, (u = at' b c s) ∧ (w = at' b c (s + Real.pi / 2) ∨ w = -at' b c (s + Real.pi / 2)) := by
  obtain ⟨e, s⟩ := coords_of h h'.nb h'.ab
  obtain ⟨e', s'⟩ := coords_of h h'.nc h'.ac
  set C := ⟪b, u⟫_ℝ
  set S := ⟪c, u⟫_ℝ
  set C' := ⟪b, w⟫_ℝ
  set S' := ⟪c, w⟫_ℝ
  have hC : -1 ≤ C ∧ C ≤ 1 := abs_le.1 (by rw [abs_le_one_iff_mul_self_le_one]; nlinarith)
  obtain ⟨t, h1, h2⟩ : ∃ t, Real.cos t = C ∧ Real.sin t = S := by
    have hs : Real.sin (Real.arccos C) = |S| := by
      rw [Real.sin_arccos, show 1 - C ^ 2 = S ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_total 0 S with h | h
    · exact ⟨Real.arccos C, Real.cos_arccos hC.1 hC.2, by rw [hs, abs_of_nonneg h]⟩
    · exact ⟨-Real.arccos C, by rw [Real.cos_neg]; exact Real.cos_arccos hC.1 hC.2, by rw [Real.sin_neg, hs, abs_of_nonpos h, neg_neg]⟩
  have o : C * C' + S * S' = 0 := by
    have := h'.bc
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at this
    exact this
  refine ⟨t, by unfold at'; rw [h1, h2]; exact e, ?_⟩
  have g : (C' = -S ∧ S' = C) ∨ (C' = S ∧ S' = -C) := by
    have k : (C * S' - S * C') ^ 2 = 1 := by nlinarith
    have : C * S' - S * C' = 1 ∨ C * S' - S * C' = -1 := by
      have : (C * S' - S * C' - 1) * (C * S' - S * C' + 1) = 0 := by linear_combination k
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases this with k | k
    · left; exact ⟨by linear_combination -C' * s + C * o - S * k, by linear_combination -S' * s + S * o + C * k⟩
    · right; exact ⟨by linear_combination -C' * s + C * o - S * k, by linear_combination -S' * s + S * o + C * k⟩
  unfold at'
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, h1, h2]
  rcases g with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · left; rw [g1, g2] at e'; exact e'
  · right; rw [g1, g2] at e'; rw [e']; module

end BlockedCandidates
