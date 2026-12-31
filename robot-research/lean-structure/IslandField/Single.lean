import IslandField.Algebra

/-! # Unit representatives; the rays of `S` from an exact middle (section 1, first case) -/

open scoped InnerProductSpace
open TriangleRules CosineField LinearRelations OneFailure

namespace IslandField

variable {V : Type} {x : V → E} {S : Set V} {L : Subfield ℝ}

/-- Squared cosines are squares of inner products of unit representatives. -/
theorem cosSq_units {y : V → E} (hy : ∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v) {v w : V} (hv : v ∈ S) (hw : w ∈ S) :
    cosSq (x v) (x w) = ⟪y v, y w⟫_ℝ ^ 2 := by
  obtain ⟨n1, r, hr, e1⟩ := hy v hv
  obtain ⟨n2, s, hs, e2⟩ := hy w hw
  rw [← smul_cosSq hr hs, ← e1, ← e2, CosineField.cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, n1, n2]; simp

/-- Unit representatives with all inner products positive. -/
theorem Positive.units (h : Positive x S) : ∃ y : V → E, (∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v) ∧ ∀ v ∈ S, ∀ w ∈ S, 0 < ⟪y v, y w⟫_ℝ := by
  obtain ⟨ε, h⟩ := h
  have n : ∀ v ∈ S, 0 < ‖ε v • x v‖ := fun v hv => norm_pos_iff.2 fun e => by have := h v hv v hv; rw [e] at this; simp at this
  refine ⟨fun v => ‖ε v • x v‖⁻¹ • ε v • x v, fun v hv => ⟨?_, ‖ε v • x v‖⁻¹ * ε v, ?_, smul_smul _ _ _⟩, fun v hv w hw => ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; have := (n v hv).ne'; field_simp
  · refine mul_ne_zero (inv_ne_zero (n v hv).ne') fun e => ?_
    have := n v hv; rw [e] at this; simp at this
  · rw [real_inner_smul_left, real_inner_smul_right]
    have := n v hv; have := n w hw; have := h v hv w hw
    positivity

/-- The basis of three axes (of any lengths), and the coordinates in it. -/
theorem axes_basis {e : Fin 3 → E} (he : IsAxes e) : ∃ β : Module.Basis (Fin 3) ℝ E, (∀ i, β i = e i) ∧ ∀ p i, β.repr p i = ⟪e i, p⟫_ℝ / ⟪e i, e i⟫_ℝ := by
  have li : LinearIndependent ℝ e := linearIndependent_of_ne_zero_of_inner_eq_zero he.ne_zero fun i j hij => he.orth i j hij
  let β := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have hβ : ∀ i, β i = e i := fun i => by simp [β]
  refine ⟨β, hβ, fun p i => ?_⟩
  rw [eq_div_iff (inner_self_ne_zero.2 (he.ne_zero i))]
  conv_rhs => rw [← β.sum_repr p, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [hβ, real_inner_smul_right]
  · intro j _ hj; rw [hβ, real_inner_smul_right, he.orth i j hj.symm, mul_zero]
  · simp

theorem gramIn_axes {e : Fin 3 → E} (he : IsAxes e) {β : Module.Basis (Fin 3) ℝ E} (hβ : ∀ i, β i = e i) (h : ∀ i, ⟪e i, e i⟫_ℝ ∈ L) : GramIn L β := fun i j => by
  rw [hβ, hβ]
  by_cases hij : i = j
  · subst hij; exact h i
  · rw [he.orth i j hij]; exact L.zero_mem

/-- **The first case.**  `s` the exact middle of `a` and `b` in `S`.  Then the rays of `S` are known over any field `L` that contains their squared cosines, if for each ray
`t` of `S` the number `U/α + V/β` is not 0; here `U = a·t / ((s·a)(s·t))`, `V = b·t / ((s·b)(s·t))`, `α = 1/c(s,a) - 1`, `β = 1/c(s,b) - 1`. -/
theorem known_of_middle {y : V → E} (hy : ∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v) (hL : ∀ v ∈ S, ∀ w ∈ S, ⟪y v, y w⟫_ℝ ^ 2 ∈ L)
    (h0 : ∀ v ∈ S, ∀ w ∈ S, ⟪y v, y w⟫_ℝ ≠ 0) {s a b : V} (hs : s ∈ S) (ha : a ∈ S) (hb : b ∈ S) (sa : ⟪y s, y a⟫_ℝ ^ 2 < 1) (sb : ⟪y s, y b⟫_ℝ ^ 2 < 1)
    (pr : ⟪y a, y b⟫_ℝ = ⟪y s, y a⟫_ℝ * ⟪y s, y b⟫_ℝ)
    (hN : ∀ t ∈ S, ⟪y a, y t⟫_ℝ / (⟪y s, y a⟫_ℝ * ⟪y s, y t⟫_ℝ) / (1 / ⟪y s, y a⟫_ℝ ^ 2 - 1) +
      ⟪y b, y t⟫_ℝ / (⟪y s, y b⟫_ℝ * ⟪y s, y t⟫_ℝ) / (1 / ⟪y s, y b⟫_ℝ ^ 2 - 1) ≠ 0) : Known L x S := by
  have ns := (hy s hs).1; have na := (hy a ha).1; have nb := (hy b hb).1
  have ka := h0 s hs a ha; have kb := h0 s hs b hb
  set k := ⟪y s, y a⟫_ℝ with hk
  set l := ⟪y s, y b⟫_ℝ with hl
  have k2 : 0 < k ^ 2 := by positivity
  have l2 : 0 < l ^ 2 := by positivity
  set α := 1 / k ^ 2 - 1 with hα
  set β := 1 / l ^ 2 - 1 with hβ
  have α0 : 0 < α := by rw [hα, sub_pos]; exact (one_lt_div k2).2 sa
  have β0 : 0 < β := by rw [hβ, sub_pos]; exact (one_lt_div l2).2 sb
  have αL : α ∈ L := L.sub_mem (L.div_mem L.one_mem (hL s hs a ha)) L.one_mem
  have βL : β ∈ L := L.sub_mem (L.div_mem L.one_mem (hL s hs b hb)) L.one_mem
  have as : ⟪y a, y s⟫_ℝ = k := real_inner_comm _ _
  have bs : ⟪y b, y s⟫_ℝ = l := real_inner_comm _ _
  let A : E := k⁻¹ • y a - y s
  let B : E := l⁻¹ • y b - y s
  have sA : ⟪y s, A⟫_ℝ = 0 := by simp only [A, inner_sub_right, real_inner_smul_right, ns, ← hk]; field_simp; ring
  have sB : ⟪y s, B⟫_ℝ = 0 := by simp only [B, inner_sub_right, real_inner_smul_right, ns, ← hl]; field_simp; ring
  have AB : ⟪A, B⟫_ℝ = 0 := by
    simp only [A, B, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, ns, pr, as, ← hl]; field_simp; ring
  have AA : ⟪A, A⟫_ℝ = α := by
    simp only [A, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, ns, na, as, ← hk, hα]; field_simp; ring
  have BB : ⟪B, B⟫_ℝ = β := by
    simp only [B, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, ns, nb, bs, ← hl, hβ]; field_simp; ring
  have A0 : A ≠ 0 := fun e => α0.ne' (by rw [← AA, e, inner_zero_left])
  have B0 : B ≠ 0 := fun e => β0.ne' (by rw [← BB, e, inner_zero_left])
  have s0 : y s ≠ 0 := fun e => by rw [e, inner_zero_left] at ns; norm_num at ns
  have he : IsAxes ![y s, A, B] := by
    refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | rwa [real_inner_comm]
  obtain ⟨γ, h1, h2⟩ := axes_basis he
  refine ⟨γ, gramIn_axes he h1 fun i => ?_, fun t ht => ?_⟩
  · fin_cases i
    · show ⟪y s, y s⟫_ℝ ∈ L; rw [ns]; exact L.one_mem
    · show ⟪A, A⟫_ℝ ∈ L; rw [AA]; exact αL
    · show ⟪B, B⟫_ℝ ∈ L; rw [BB]; exact βL
  · obtain ⟨nt, r, hr, et⟩ := hy t ht
    have kt := h0 s hs t ht
    set m := ⟪y s, y t⟫_ℝ with hm
    have t0 : x t ≠ 0 := fun e => by rw [et, e, smul_zero, inner_zero_left] at nt; norm_num at nt
    -- the numbers `U`, `V`
    set U := ⟪y a, y t⟫_ℝ / (k * m) with hU
    set W := ⟪y b, y t⟫_ℝ / (l * m) with hW
    have At : ⟪A, y t⟫_ℝ = m * (U - 1) := by simp only [A, inner_sub_left, real_inner_smul_left, ← hm, hU]; field_simp
    have Bt : ⟪B, y t⟫_ℝ = m * (W - 1) := by simp only [B, inner_sub_left, real_inner_smul_left, ← hm, hW]; field_simp
    have p := parseval s0 A0 B0 sA sB AB (y t) (y t)
    rw [real_inner_comm (y s) (y t), real_inner_comm A (y t), real_inner_comm B (y t), nt, ns, AA, BB, At, Bt, ← hm] at p
    have key := solve_uv (L := L) (α := α) (β := β) (m := 1 / m ^ 2) (U := U) (V := W) αL βL (L.div_mem L.one_mem (hL s hs t ht)) α0.ne' β0.ne'
      (by rw [hU, div_pow, mul_pow]; exact L.div_mem (hL a ha t ht) (L.mul_mem (hL s hs a ha) (hL s hs t ht)))
      (by rw [hW, div_pow, mul_pow]; exact L.div_mem (hL b hb t ht) (L.mul_mem (hL s hs b hb) (hL s hs t ht)))
      (by
        have e : 1 / m ^ 2 * 1 = 1 / m ^ 2 * (m * m / 1 + m * (U - 1) * (m * (U - 1)) / α + m * (W - 1) * (m * (W - 1)) / β) := congrArg _ p
        have a0 := α0.ne'; have b0 := β0.ne'
        rw [mul_one] at e; rw [e]; field_simp; ring) (hN t ht)
    refine ⟨t0, m⁻¹ * r, mul_ne_zero (inv_ne_zero kt) hr, fun i => ?_⟩
    have e : m⁻¹ * r * γ.repr (x t) i = m⁻¹ * γ.repr (y t) i := by rw [et, map_smul]; simp [mul_assoc]
    rw [e, h2]
    fin_cases i
    · show m⁻¹ * (⟪y s, y t⟫_ℝ / ⟪y s, y s⟫_ℝ) ∈ L
      rw [ns, ← hm, div_one, inv_mul_cancel₀ kt]; exact L.one_mem
    · show m⁻¹ * (⟪A, y t⟫_ℝ / ⟪A, A⟫_ℝ) ∈ L
      rw [AA, At, show m⁻¹ * (m * (U - 1) / α) = (U - 1) / α by field_simp]; exact L.div_mem (L.sub_mem key.1 L.one_mem) αL
    · show m⁻¹ * (⟪B, y t⟫_ℝ / ⟪B, B⟫_ℝ) ∈ L
      rw [BB, Bt, show m⁻¹ * (m * (W - 1) / β) = (W - 1) / β by field_simp]; exact L.div_mem (L.sub_mem key.2 L.one_mem) βL

end IslandField
