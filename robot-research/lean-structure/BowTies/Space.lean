import BowTies.Statement

/-! # Linear algebra in ℝ³ (proofs) -/

open scoped InnerProductSpace
open Classical TriangleRules

namespace BowTies

theorem sym0 {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪b, a⟫_ℝ = 0 := by
  rwa [real_inner_comm]

/-- No four nonzero vectors of ℝ³ are pairwise orthogonal. -/
theorem no_four {a b c u : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0)
    (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0)
    (ua : ⟪u, a⟫_ℝ = 0) (ub : ⟪u, b⟫_ℝ = 0) (uc : ⟪u, c⟫_ℝ = 0) : False := by
  have h : LinearIndependent ℝ ![a, b, c, u] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i; fin_cases i <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first | assumption | (apply sym0; assumption)
  have := h.fintype_card_le_finrank
  simp at this

theorem inner_self_pos {a : E} (ha : a ≠ 0) : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.2 ha

/-- A vector orthogonal to two vectors of a base is a multiple of the third. -/
theorem third {a b c v : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0)
    (va : ⟪v, a⟫_ℝ = 0) (vb : ⟪v, b⟫_ℝ = 0) : ∃ r : ℝ, v = r • c := by
  refine ⟨⟪v, c⟫_ℝ / ⟪c, c⟫_ℝ, ?_⟩
  by_contra h
  have hN := (inner_self_pos hc).ne'
  refine no_four ha hb hc (sub_ne_zero.2 h) ab ac bc ?_ ?_ ?_
  · rw [inner_sub_left, real_inner_smul_left, va, sym0 ac]; ring
  · rw [inner_sub_left, real_inner_smul_left, vb, sym0 bc]; ring
  · rw [inner_sub_left, real_inner_smul_left]; field_simp; ring

/-- A vector orthogonal to `a` lies in the plane of `b` and `c`. -/
theorem expand {a b c v : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0)
    (va : ⟪v, a⟫_ℝ = 0) : ∃ r s : ℝ, v = r • b + s • c := by
  have hN := (inner_self_pos hb).ne'
  obtain ⟨s, hs⟩ := third (v := v - (⟪v, b⟫_ℝ / ⟪b, b⟫_ℝ) • b) ha hb hc ab ac bc
    (by rw [inner_sub_left, real_inner_smul_left, va, sym0 ab]; ring)
    (by rw [inner_sub_left, real_inner_smul_left]; field_simp; ring)
  exact ⟨_, s, by rw [← hs]; abel⟩

/-- `cos²` of `v` with two orthogonal vectors: the sum is at most 1 (without denominators). -/
theorem bessel {d e v : E} (hd : d ≠ 0) (he : e ≠ 0) (de : ⟪d, e⟫_ℝ = 0) :
    ⟪v, d⟫_ℝ ^ 2 * ⟪e, e⟫_ℝ + ⟪v, e⟫_ℝ ^ 2 * ⟪d, d⟫_ℝ ≤ ⟪v, v⟫_ℝ * ⟪d, d⟫_ℝ * ⟪e, e⟫_ℝ := by
  have hD := inner_self_pos hd
  have hF := inner_self_pos he
  have ed : ⟪e, d⟫_ℝ = 0 := sym0 de
  have h : 0 ≤ ⟪v - (⟪v, d⟫_ℝ / ⟪d, d⟫_ℝ) • d - (⟪v, e⟫_ℝ / ⟪e, e⟫_ℝ) • e,
      v - (⟪v, d⟫_ℝ / ⟪d, d⟫_ℝ) • d - (⟪v, e⟫_ℝ / ⟪e, e⟫_ℝ) • e⟫_ℝ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, de, ed,
    real_inner_comm v d, real_inner_comm v e] at h
  have h2 : 0 ≤ ⟪v, v⟫_ℝ - ⟪v, d⟫_ℝ ^ 2 / ⟪d, d⟫_ℝ - ⟪v, e⟫_ℝ ^ 2 / ⟪e, e⟫_ℝ := by
    refine le_of_le_of_eq h ?_
    field_simp
    ring
  have h3 := mul_nonneg h2 (mul_pos hD hF).le
  have h4 : (⟪v, v⟫_ℝ - ⟪v, d⟫_ℝ ^ 2 / ⟪d, d⟫_ℝ - ⟪v, e⟫_ℝ ^ 2 / ⟪e, e⟫_ℝ) *
      (⟪d, d⟫_ℝ * ⟪e, e⟫_ℝ) = ⟪v, v⟫_ℝ * ⟪d, d⟫_ℝ * ⟪e, e⟫_ℝ -
      (⟪v, d⟫_ℝ ^ 2 * ⟪e, e⟫_ℝ + ⟪v, e⟫_ℝ ^ 2 * ⟪d, d⟫_ℝ) := by
    field_simp
    ring
  rw [h4] at h3
  linarith

/-- Two orthogonal vectors are not both less than 45 degrees from `p`. -/
theorem near_not_orth {p u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (pu : Near p u) (pv : Near p v) :
    ⟪u, v⟫_ℝ ≠ 0 := by
  intro uv
  have h := bessel (v := p) hu hv uv
  have hU := inner_self_pos hu
  have hW := inner_self_pos hv
  unfold Near at pu pv
  simp only [← real_inner_self_eq_norm_sq] at pu pv
  have h1 := mul_lt_mul_of_pos_right pu hW
  have h2 := mul_lt_mul_of_pos_right pv hU
  nlinarith

/-- `c, a, a'` a base, `d ⊥ a` and `e ⊥ a'`: the projections of `d`, `e` along `c` are orthogonal. -/
theorem proj_identity {c a a' d e : E} (hc : c ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0)
    (ca : ⟪c, a⟫_ℝ = 0) (ca' : ⟪c, a'⟫_ℝ = 0) (aa' : ⟪a, a'⟫_ℝ = 0)
    (da : ⟪d, a⟫_ℝ = 0) (ea' : ⟪e, a'⟫_ℝ = 0) :
    ⟪d, e⟫_ℝ * ⟪c, c⟫_ℝ = ⟪d, c⟫_ℝ * ⟪e, c⟫_ℝ := by
  have ac : ⟪a, c⟫_ℝ = 0 := sym0 ca
  have a'c : ⟪a', c⟫_ℝ = 0 := sym0 ca'
  have a'a : ⟪a', a⟫_ℝ = 0 := sym0 aa'
  obtain ⟨s, t, rfl⟩ := expand ha hc ha' ac aa' ca' da
  obtain ⟨s', t', rfl⟩ := expand ha' hc ha a'c a'a ca ea'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ac, a'c,
    a'a, ca]
  ring

/-- **The heart of the bow-tie theorem.**  Bases `c a a'`, `c b b'` and `f d d'`, `f e e'` with the
four right angles `a d`, `a' e`, `b d'`, `b' e'`: then `e` and `d'` are on one line.
(The centres `c`, `f` may be parallel, and arms may lie on the common line of the planes.) -/
theorem four_arms {c a a' b b' f d d' e e' : E}
    (hc : c ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hf : f ≠ 0) (hd : d ≠ 0) (hd' : d' ≠ 0) (he' : e' ≠ 0)
    (ca : ⟪c, a⟫_ℝ = 0) (ca' : ⟪c, a'⟫_ℝ = 0) (aa' : ⟪a, a'⟫_ℝ = 0)
    (cb : ⟪c, b⟫_ℝ = 0) (cb' : ⟪c, b'⟫_ℝ = 0) (bb' : ⟪b, b'⟫_ℝ = 0)
    (fd : ⟪f, d⟫_ℝ = 0) (fd' : ⟪f, d'⟫_ℝ = 0) (dd' : ⟪d, d'⟫_ℝ = 0)
    (ef : ⟪e, f⟫_ℝ = 0) (e'f : ⟪e', f⟫_ℝ = 0) (ee' : ⟪e, e'⟫_ℝ = 0)
    (da : ⟪d, a⟫_ℝ = 0) (ea' : ⟪e, a'⟫_ℝ = 0) (d'b : ⟪d', b⟫_ℝ = 0) (e'b' : ⟪e', b'⟫_ℝ = 0) :
    ∃ r : ℝ, e = r • d' := by
  have h1 := proj_identity hc ha ha' ca ca' aa' da ea'
  have h2 := proj_identity hc hb hb' cb cb' bb' d'b e'b'
  obtain ⟨α, β, rfl⟩ := expand hf hd hd' fd fd' dd' ef
  obtain ⟨γ, δ, rfl⟩ := expand hf hd hd' fd fd' dd' e'f
  have d'd : ⟪d', d⟫_ℝ = 0 := sym0 dd'
  have hB := bessel (v := c) hd hd' dd'
  rw [real_inner_comm d c, real_inner_comm d' c] at hB
  have hN := inner_self_pos hc
  have hD := inner_self_pos hd
  have hD' := inner_self_pos hd'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, dd',
    d'd] at h1 h2 ee'
  generalize ⟪d, d⟫_ℝ = D at *
  generalize ⟪d', d'⟫_ℝ = D' at *
  generalize ⟪c, c⟫_ℝ = N at *
  generalize ⟪d, c⟫_ℝ = p at *
  generalize ⟪d', c⟫_ℝ = q at *
  by_cases hα : α = 0
  · exact ⟨β, by rw [hα]; simp⟩
  exfalso
  have e0 : α * γ * D = -(β * δ * D') := by linarith
  have hδ : δ ≠ 0 := by
    intro h
    have : γ = 0 := by
      rw [h] at e0
      simpa [hα, hD.ne'] using e0
    exact he' (by rw [h, this]; simp)
  have e1 : δ * D * D' * N = δ * D' * p ^ 2 - γ * D * p * q := by
    apply mul_left_cancel₀ hα
    linear_combination δ * D' * h1 + p * q * e0
  have e2 : δ * D * D' * N = γ * D * p * q + δ * D * q ^ 2 := by linear_combination D * h2
  have e3 : 2 * (D * D' * N) = D' * p ^ 2 + D * q ^ 2 := by
    apply mul_left_cancel₀ hδ
    linear_combination e1 + e2
  nlinarith [mul_pos (mul_pos hD hD') hN]

/-- Two different lines have only one common perpendicular. -/
theorem perp_unique {b d a c : E} (hb : b ≠ 0) (ha : a ≠ 0) (hbd : ∀ r : ℝ, d ≠ r • b)
    (ab : ⟪a, b⟫_ℝ = 0) (ad : ⟪a, d⟫_ℝ = 0) (cb : ⟪c, b⟫_ℝ = 0) (cd : ⟪c, d⟫_ℝ = 0) :
    ∃ r : ℝ, c = r • a := by
  have hN := (inner_self_pos hb).ne'
  have ba : ⟪b, a⟫_ℝ = 0 := sym0 ab
  have da : ⟪d, a⟫_ℝ = 0 := sym0 ad
  refine third (a := b) (b := d - (⟪b, d⟫_ℝ / ⟪b, b⟫_ℝ) • b) hb (sub_ne_zero.2 (hbd _)) ha
    ?_ ba ?_ cb ?_
  · rw [inner_sub_right, real_inner_smul_right]; field_simp; ring
  · rw [inner_sub_left, real_inner_smul_left, da, ba]; ring
  · rw [inner_sub_right, real_inner_smul_right, cd, cb]; ring

theorem inner_coord (u v : E) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem cross_orth_left (u v : E) : ⟪cross u v, u⟫_ℝ = 0 := by
  rw [inner_coord]; simp [cross]; ring

theorem cross_orth_right (u v : E) : ⟪cross u v, v⟫_ℝ = 0 := by
  rw [inner_coord]; simp [cross]; ring

end BowTies
