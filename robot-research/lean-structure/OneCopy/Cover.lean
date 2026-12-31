import OneCopy.Signs

/-! # The list of matrices contains every position with one of the descriptions (049zze, section 2) -/

open TriangleRules BowTies BalancedCuts Interval
open scoped Classical InnerProductSpace

namespace OneCopy

variable {U V : E ≃ₗᵢ[ℝ] E}

def CZ : List (ℤ × ℤ × ℤ) := [(1, 1, 2), (1, 1, -2), (1, -1, 2), (-1, 1, 2), (1, 2, 1), (1, -2, 1), (1, 2, -1), (-1, 2, 1), (2, 1, 1), (-2, 1, 1), (2, 1, -1), (2, -1, 1)]
def LZ : List (ℤ × ℤ × ℤ) := [(1, 2, 3), (-1, 2, 3), (1, -2, 3), (1, 2, -3), (1, 3, 2), (-1, 3, 2), (1, -3, 2), (1, 3, -2), (2, 1, 3), (-2, 1, 3), (2, -1, 3), (2, 1, -3),
  (2, 3, 1), (-2, 3, 1), (2, -3, 1), (2, 3, -1), (3, 1, 2), (-3, 1, 2), (3, -1, 2), (3, 1, -2), (3, 2, 1), (-3, 2, 1), (3, -2, 1), (3, 2, -1)]
def ZZ : List (ℤ × ℤ × ℤ) := YZ ++ CZ

theorem ZV_eq : YV ++ CV = ZZ.map whole := by decide +kernel
theorem CV_eq : CV = CZ.map whole := by decide +kernel
theorem LV_eq : LV = LZ.map whole := by decide +kernel
theorem BV_eq : bodyV = bodyZ.map whole := by decide +kernel

/-- The symmetry takes the line of `a` to the line of `b`. -/
def Takes (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (a b : ℤ × ℤ × ℤ) : Prop := YuOh.act σ s a = b ∨ YuOh.act σ s a = neg3 b
instance (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (a b : ℤ × ℤ × ℤ) : Decidable (Takes σ s a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- The image has the same squared length; a quick test before the 48 symmetries. -/
def quick (c : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (z p : ℤ × ℤ × ℤ) : Prop := dotZ c.1 c.1 = dotZ z z ∧ dotZ c.2 c.2 = dotZ p p ∧ dotZ c.1 c.2 ^ 2 = dotZ z p ^ 2
instance (c : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (z p : ℤ × ℤ × ℤ) : Decidable (quick c z p) := inferInstanceAs (Decidable (_ ∧ _))

/-- **Representatives**: every pair of different rays of `Z` comes from the list by a symmetry of the cube. -/
theorem representatives : ∀ z ∈ ZZ, ∀ p ∈ ZZ, z ≠ p → ∃ i : Fin choices.length, quick choices[i] z p ∧ ∃ σ : Equiv.Perm (Fin 3), ∃ s : Fin 3 → Bool, Takes σ s choices[i].1 z ∧ Takes σ s choices[i].2 p := by decide +kernel

theorem rep_C : ∀ z ∈ LZ, ∀ p ∈ CZ, dotZ z p = 0 → ∃ σ : Equiv.Perm (Fin 3), ∃ s : Fin 3 → Bool, Takes σ s (1, 2, 3) z ∧ Takes σ s (1, -2, 1) p := by decide +kernel
theorem rep_B : ∀ z ∈ LZ, ∀ p ∈ bodyZ, dotZ z p = 0 → ∃ σ : Equiv.Perm (Fin 3), ∃ s : Fin 3 → Bool, Takes σ s (1, 2, 3) z ∧ Takes σ s (1, 1, -1) p := by decide +kernel

theorem takes_toE {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → Bool} {a b : ℤ × ℤ × ℤ} (h : Takes σ s a b) : ∃ c : ℝ, c ≠ 0 ∧ YuOh.signed σ s (toE a) = c • toE b := by
  rw [YuOh.signed_toE]
  rcases h with h | h
  · exact ⟨1, one_ne_zero, by rw [h, one_smul]⟩
  · exact ⟨-1, by norm_num, by rw [h]; ext i; fin_cases i <;> simp [toE, neg3]⟩

/-- **Reduction to representatives.** -/
theorem to_pair {W : E ≃ₗᵢ[ℝ] E} {z p v q z0 p0 v0 q0 : ℤ × ℤ × ℤ} (h : ∃ r : ℝ, r ≠ 0 ∧ W (toE v) = r • toE z) (ho : ⟪toE p, W (toE q)⟫_ℝ = 0) {σ τ : Equiv.Perm (Fin 3)} {s t : Fin 3 → Bool} (h1 : Takes σ s z0 z)
    (h2 : Takes σ s p0 p) (h3 : Takes τ t v0 v) (h4 : Takes τ t q0 q) : ∃ W', Rel base W base W' ∧ ∃ r : ℝ, 0 < r ∧ W' (toE v0) = r • toE z0 ∧ ⟪toE p0, W' (toE q0)⟫_ℝ = 0 := by
  obtain ⟨r, r0, h⟩ := h
  obtain ⟨c1, n1, e1⟩ := takes_toE h1
  obtain ⟨c2, n2, e2⟩ := takes_toE h2
  obtain ⟨c3, n3, e3⟩ := takes_toE h3
  obtain ⟨c4, n4, e4⟩ := takes_toE h4
  let T := ((YuOh.signed τ t).trans W).trans (YuOh.signed σ s).symm
  have eT : ∀ x, T x = (YuOh.signed σ s).symm (W (YuOh.signed τ t x)) := fun _ => rfl
  have rel : Rel base W base T := by
    refine ⟨(YuOh.signed σ s).symm, Or.inl ⟨signed_symm_copy σ s, ?_⟩⟩
    rw [move_copy, ← signed_copy (U := W.trans (YuOh.signed σ s).symm) τ t]; rfl
  have z' : (YuOh.signed σ s).symm (toE z) = c1⁻¹ • toE z0 := by
    rw [LinearIsometryEquiv.symm_apply_eq, map_smul, e1, smul_smul, inv_mul_cancel₀ n1, one_smul]
  have g1 : T (toE v0) = (c3 * r * c1⁻¹) • toE z0 := by rw [eT, e3, map_smul, map_smul, h, map_smul, z', smul_smul, smul_smul]
  have g2 : ⟪toE p0, T (toE q0)⟫_ℝ = 0 := by
    rw [← (YuOh.signed σ s).inner_map_map, eT, LinearIsometryEquiv.apply_symm_apply, e2, e4, map_smul, inner_smul_left, inner_smul_right, ho, mul_zero, mul_zero]
  have n : c3 * r * c1⁻¹ ≠ 0 := by positivity
  rcases lt_or_gt_of_ne n with n | n
  · refine ⟨(LinearIsometryEquiv.neg ℝ).trans T, ?_, -(c3 * r * c1⁻¹), by linarith, ?_, ?_⟩
    · obtain ⟨g, h⟩ := rel
      exact ⟨g, by rw [neg_copy]; exact h⟩
    · rw [LinearIsometryEquiv.trans_apply]; simp [g1]
    · rw [LinearIsometryEquiv.trans_apply]; simp [g2]
  · exact ⟨T, rel, _, n, g1, g2⟩

theorem choices_ok : ∀ i : Fin choices.length, 0 < dotZ choices[i].1 choices[i].1 ∧ 0 < dotZ choices[i].1 choices[i].1 * dotZ choices[i].2 choices[i].2 - dotZ choices[i].1 choices[i].2 ^ 2 := by decide +kernel

/-- The relative position. -/
theorem rel_base (U V : E ≃ₗᵢ[ℝ] E) : Rel U V base (V.trans U.symm) := by
  refine ⟨U.symm, Or.inl ⟨?_, ?_⟩⟩
  · rw [move_copy]; congr 1; ext v; simp
  · rw [move_copy]

theorem good_ZZ : ∀ z ∈ ZZ ++ LZ, Good (whole z) := by decide +kernel

theorem same_line {z v : ℤ × ℤ × ℤ} (gz : Good (whole z)) (gv : Good (whole v)) (h : pt U (whole z) = pt V (whole v)) : ∃ r : ℝ, r ≠ 0 ∧ (V.trans U.symm) (toE v) = r • toE z := by
  obtain ⟨r, hr, e⟩ := rep_pt (U := U) gz
  obtain ⟨s, hs, e'⟩ := rep_pt (U := V) gv
  refine ⟨s⁻¹ * r, by positivity, ?_⟩
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_eq, map_smul, mul_smul, ← toE_vec, ← toE_vec, ← e, h, e', smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem orth_line {p q : ℤ × ℤ × ℤ} (gp : Good (whole p)) (gq : Good (whole q)) (h : Orth rep (pt U (whole p)) (pt V (whole q))) : ⟪toE p, (V.trans U.symm) (toE q)⟫_ℝ = 0 := by
  obtain ⟨r, hr, e⟩ := rep_pt (U := U) gp
  obtain ⟨s, hs, e'⟩ := rep_pt (U := V) gq
  rw [Orth, e, e', inner_smul_left, inner_smul_right] at h
  rw [LinearIsometryEquiv.trans_apply, ← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply, ← toE_vec, ← toE_vec]
  simpa [hr, hs] using h

/-- **The first description gives a listed matrix.** -/
theorem first_listed (h : First U V) : ∃ W, Listed W ∧ Rel U V base W := by
  obtain ⟨a, h1, h2, p, hp, q, hq, o, pa, qa⟩ := h
  have get : ∀ {U : E ≃ₗᵢ[ℝ] E} {a}, a ∈ big U → ∃ z ∈ ZZ, pt U (whole z) = a := fun h => by
    rw [big, ZV_eq] at h
    obtain ⟨v, hv, e⟩ := mem_rays.1 h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
    exact ⟨z, hz, e⟩
  obtain ⟨z, hz, ez⟩ := get h1
  obtain ⟨v, hv, ev⟩ := get h2
  obtain ⟨p, hp', rfl⟩ := get hp
  obtain ⟨q, hq', rfl⟩ := get hq
  have gd : ∀ {z}, z ∈ ZZ → Good (whole z) := fun h => good_ZZ _ (List.mem_append_left _ h)
  obtain ⟨i, -, σ, s, i1, i2⟩ := representatives z hz p hp' (fun e => pa (by rw [← ez, e]))
  obtain ⟨j, -, τ, t, j1, j2⟩ := representatives v hv q hq' (fun e => qa (by rw [← ev, e]))
  obtain ⟨W, rel, r, r0, w1, w2⟩ := to_pair (same_line (gd hz) (gd hv) (ez.trans ev.symm)) (orth_line (gd hp') (gd hq') o) i1 i2 j1 j2
  have rel' := (rel_base U V).trans rel
  obtain ⟨a1, a2⟩ := choices_ok i
  obtain ⟨b1, b2⟩ := choices_ok j
  rcases le_total i j with l | l
  · exact ⟨W, Or.inl ⟨i, j, l, fromPair W r0 w1 w2 ⟨a1, b1, a2, b2⟩⟩, rel'⟩
  · refine ⟨W.symm, Or.inl ⟨j, i, l, fromPair W.symm (inv_pos.2 r0) ?_ ?_ ⟨b1, a1, b2, a2⟩⟩, rel'.trans (rel_symm W)⟩
    · rw [LinearIsometryEquiv.symm_apply_eq, map_smul, w1, smul_smul, inv_mul_cancel₀ r0.ne', one_smul]
    · rw [← W.inner_map_map, LinearIsometryEquiv.apply_symm_apply, real_inner_comm]; exact w2

/-- **The second description gives a listed matrix.** -/
theorem second_listed (h : Second U V) : ∃ W, Listed W ∧ Rel U V base W := by
  obtain ⟨a, h1, h2, p, hp, q, hq, o, pa, qa⟩ := h
  rw [LV_eq] at h1 h2
  rw [CV_eq] at hp
  rw [BV_eq] at hq
  have get : ∀ {U : E ≃ₗᵢ[ℝ] E} {a} {L : List (ℤ × ℤ × ℤ)}, a ∈ rays U (L.map whole) → ∃ z ∈ L, pt U (whole z) = a := fun h => by
    obtain ⟨v, hv, e⟩ := mem_rays.1 h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
    exact ⟨z, hz, e⟩
  obtain ⟨z, hz, ez⟩ := get h1
  obtain ⟨v, hv, ev⟩ := get h2
  obtain ⟨p, hp', rfl⟩ := get hp
  obtain ⟨q, hq', rfl⟩ := get hq
  have g1 : ∀ {z}, z ∈ LZ → Good (whole z) := fun h => good_ZZ _ (List.mem_append_right _ h)
  have g2 : ∀ {z}, z ∈ CZ → Good (whole z) := fun h => good_ZZ _ (List.mem_append_left _ (List.mem_append_right _ h))
  have g3 : ∀ {z}, z ∈ bodyZ → Good (whole z) := fun h => good_bodyZ h
  have dt : ∀ {z p : ℤ × ℤ × ℤ}, dot (whole z) (whole p) = ⟨0, 0⟩ → dotZ z p = 0 := fun h => by simpa [dot, whole, Num.add, Num.mul, dotZ] using congrArg Num.a h
  obtain ⟨σ, s, i1, i2⟩ := rep_C z hz p hp' (dt ((orth_pt (g1 hz) (g2 hp')).1 (ez ▸ orth_symm pa)))
  obtain ⟨τ, t, j1, j2⟩ := rep_B v hv q hq' (dt ((orth_pt (g1 hv) (g3 hq')).1 (ev ▸ orth_symm qa)))
  obtain ⟨W, rel, r, r0, w1, w2⟩ := to_pair (same_line (g1 hz) (g1 hv) (ez.trans ev.symm)) (orth_line (g2 hp') (g3 hq') o) i1 i2 j1 j2
  exact ⟨W, Or.inr (fromPair W r0 w1 w2 (by decide)), (rel_base U V).trans rel⟩

/-- **049zze, section 2**: every position with one of the descriptions is that of a listed matrix, up to an orthogonal map and interchange. -/
theorem listed (h : First U V ∨ Second U V) : ∃ W, Listed W ∧ Rel U V base W := h.elim first_listed second_listed

end OneCopy
