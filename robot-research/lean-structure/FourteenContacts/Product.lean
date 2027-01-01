import FourteenContacts.Statement
import TriangleRules.Statement

/-! Section 3: the product obstruction. -/

open scoped InnerProductSpace
open TriangleRules

namespace FourteenContacts

/-- Two pairs with the same nonzero product and no common first member have no common member. -/
theorem pairs_apart {a b c d g : ℝ} (g0 : g ≠ 0) (h1 : a * b = -g) (h2 : c * d = -g) (n1 : c ≠ a) (n2 : d ≠ a) : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have b0 : b ≠ 0 := fun k => g0 (by rw [k] at h1; linarith)
  refine ⟨n1.symm, n2.symm, fun k => n2 ?_, fun k => n1 ?_⟩
  · subst k; exact mul_left_cancel₀ b0 (by linarith)
  · subst k; exact mul_right_cancel₀ b0 (by linarith)

/-- **Multiplying the four equations.** -/
theorem four_products {P Q S T : Fin 2 → ℝ} {g c : ℝ} (g0 : g ≠ 0) (c0 : c ≠ 0) (h1 : ∀ i, P i * Q i = -1) (h2 : ∀ j, S j * T j = -g) (n1 : P 1 ≠ P 0) (n2 : Q 1 ≠ P 0) (n3 : S 1 ≠ S 0) (n4 : T 1 ≠ S 0)
    (H : ∀ i j, ∃ u v, (u = P i ∨ u = Q i) ∧ (v = S j ∨ v = T j) ∧ u * v = -c) : c ^ 4 = g ^ 2 := by
  choose u v hu hv huv using H
  have a1 := pairs_apart one_ne_zero (h1 0) (h1 1) n1 n2
  have a2 := pairs_apart g0 (h2 0) (h2 1) n3 n4
  have u0 : ∀ i j, u i j ≠ 0 := fun i j k => c0 (by have := huv i j; rw [k] at this; linarith)
  have v0 : ∀ i j, v i j ≠ 0 := fun i j k => c0 (by have := huv i j; rw [k] at this; linarith)
  have vne : ∀ i, v i 0 ≠ v i 1 := fun i k => by
    rcases hv i 0 with a | a <;> rcases hv i 1 with b | b <;> rw [a, b] at k
    exacts [a2.1 k, a2.2.1 k, a2.2.2.1 k, a2.2.2.2 k]
  have une : ∀ j, u 0 j ≠ u 1 j := fun i k => by
    rcases hu 0 i with a | a <;> rcases hu 1 i with b | b <;> rw [a, b] at k
    exacts [a1.1 k, a1.2.1 k, a1.2.2.1 k, a1.2.2.2 k]
  have pu : ∀ i, u i 0 * u i 1 = -1 := fun i => by
    have ne : u i 0 ≠ u i 1 := fun k => vne i (mul_left_cancel₀ (u0 i 0) (by rw [huv i 0, k, huv i 1]))
    rcases hu i 0 with a | a <;> rcases hu i 1 with b | b
    · exact absurd (a.trans b.symm) ne
    · rw [a, b, h1]
    · rw [a, b, mul_comm, h1]
    · exact absurd (a.trans b.symm) ne
  have pv : ∀ j, v 0 j * v 1 j = -g := fun j => by
    have ne : v 0 j ≠ v 1 j := fun k => une j (mul_right_cancel₀ (v0 0 j) (by rw [huv 0 j, k, huv 1 j]))
    rcases hv 0 j with a | a <;> rcases hv 1 j with b | b
    · exact absurd (a.trans b.symm) ne
    · rw [a, b, h2]
    · rw [a, b, mul_comm, h2]
    · exact absurd (a.trans b.symm) ne
  calc c ^ 4 = (u 0 0 * v 0 0) * (u 0 1 * v 0 1) * ((u 1 0 * v 1 0) * (u 1 1 * v 1 1)) := by rw [huv, huv, huv, huv]; ring
    _ = (u 0 0 * u 0 1) * (u 1 0 * u 1 1) * ((v 0 0 * v 1 0) * (v 0 1 * v 1 1)) := by ring
    _ = g ^ 2 := by rw [pu, pu, pv, pv]; ring

/-- Two unit vectors at a right angle can be completed to a frame. -/
theorem exists_third {a b : E} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) : ∃ c, IsFrame a b c := by
  have sa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, na]; norm_num
  have sb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nb]; norm_num
  refine ⟨!₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0], na, nb, ?_, ab, ?_, ?_⟩
  · have : ‖(!₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : E)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq]
      rw [inner_eq] at sa sb ab
      simp
      linear_combination (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * sa + sb - (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * ab
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · rw [inner_eq]; simp; ring
  · rw [inner_eq]; simp; ring

theorem unit {a : E} (h : a ≠ 0) : ‖‖a‖⁻¹ • a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h
theorem unit_inner {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪‖a‖⁻¹ • a, ‖b‖⁻¹ • b⟫_ℝ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, h]; simp
theorem unit_zero {a u : E} (h : ⟪a, u⟫_ℝ = 0) : ⟪u, ‖a‖⁻¹ • a⟫_ℝ = 0 := by rw [real_inner_smul_right, real_inner_comm, h, mul_zero]
theorem of_unit {a : E} (h : a ≠ 0) : a = ‖a‖ • (‖a‖⁻¹ • a) := by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- Vectors are compared by coordinates. -/
theorem smul_of {a b n u w : E} (F : IsFrame a b n) (r : ℝ) (h1 : ⟪u, a⟫_ℝ = r * ⟪w, a⟫_ℝ) (h2 : ⟪u, b⟫_ℝ = r * ⟪w, b⟫_ℝ) (h3 : ⟪u, n⟫_ℝ = r * ⟪w, n⟫_ℝ) : u = r • w := by
  rw [F.repr u, h1, h2, h3]; conv_rhs => rw [F.repr w]
  simp only [smul_add, smul_smul]

/-- **The product obstruction.** -/
theorem product_obstruction : ProductObstruction := by
  intro A B C p q s t B0 AB CB AC par hp hq pB sB pne sne H
  have A0 : A ≠ 0 := fun k => AC (by rw [k, inner_zero_left])
  obtain ⟨n, F⟩ := exists_third (unit A0) (unit B0) (unit_inner AB)
  set a := ‖A‖⁻¹ • A with ha; set b := ‖B‖⁻¹ • B with hb
  have eA := of_unit A0; rw [← ha] at eA
  have eB := of_unit B0; rw [← hb] at eB
  have nA := norm_ne_zero_iff.2 A0; have nB := norm_ne_zero_iff.2 B0
  have Cb : ⟪C, b⟫_ℝ = 0 := by rw [hb, real_inner_smul_right, CB, mul_zero]
  have orA : ∀ u, ⟪A, u⟫_ℝ = ‖A‖ * ⟪u, a⟫_ℝ := fun u => by conv_lhs => rw [eA, real_inner_smul_left, real_inner_comm]
  have za : ∀ {u}, ⟪A, u⟫_ℝ = 0 → ⟪u, a⟫_ℝ = 0 := fun {u} k => by rw [orA] at k; exact (mul_eq_zero.1 k).resolve_left nA
  set c := ⟪C, a⟫_ℝ with hc
  set d := ⟪C, n⟫_ℝ with hd
  have c0 : c ≠ 0 := fun k => AC (by rw [orA, ← hc, k, mul_zero])
  have rC : C = c • a + d • n := by have := F.repr C; rw [Cb, zero_smul, add_zero] at this; exact this
  have d0 : d ≠ 0 := fun k => par (c * ‖A‖⁻¹) (by rw [mul_smul, ← ha]; conv_lhs => rw [rC, k, zero_smul, add_zero])
  have onB : ∀ u, ⟪u, a⟫_ℝ = 0 → ⟪u, n⟫_ℝ = 0 → u = (⟪u, b⟫_ℝ * ‖B‖⁻¹) • B := fun u h1 h2 => by
    rw [mul_smul, ← hb]; conv_lhs => rw [F.repr u, h1, h2, zero_smul, zero_smul, zero_add, add_zero]
  -- the two slots at `A`
  have hp' : ∀ i, ⟪p i, a⟫_ℝ = 0 ∧ ⟪q i, a⟫_ℝ = 0 ∧ ⟪p i, n⟫_ℝ ≠ 0 ∧ ⟪q i, n⟫_ℝ ≠ 0 ∧ ⟪p i, b⟫_ℝ * ⟪q i, b⟫_ℝ + ⟪p i, n⟫_ℝ * ⟪q i, n⟫_ℝ = 0 := fun i => by
    obtain ⟨-, -, h1, h2, h3⟩ := hp i
    refine ⟨za h1, za h2, fun k => (pB i _).1 (onB _ (za h1) k), fun k => (pB i _).2 (onB _ (za h2) k), ?_⟩
    rw [F.inner, za h1] at h3; linarith
  -- the two slots at `C`, with the coordinate along the horizontal vector `(-d, c)`
  have orC : ∀ u, ⟪C, u⟫_ℝ = c * ⟪u, a⟫_ℝ + d * ⟪u, n⟫_ℝ := fun u => by rw [F.inner, Cb]; ring
  have hs : ∀ u, ⟪C, u⟫_ℝ = 0 → (∀ r : ℝ, u ≠ r • B) → ∃ m, m ≠ 0 ∧ ⟪u, a⟫_ℝ = -d * m ∧ ⟪u, n⟫_ℝ = c * m := fun u h1 h2 => by
    rw [orC] at h1
    refine ⟨⟪u, n⟫_ℝ / c, fun k => ?_, ?_, by field_simp⟩
    · have k' : ⟪u, n⟫_ℝ = 0 := (div_eq_zero_iff.1 k).resolve_right c0
      rw [k', mul_zero, add_zero] at h1
      exact h2 _ (onB u ((mul_eq_zero.1 h1).resolve_left c0) k')
    · field_simp; linarith
  choose m m0 ma mn using fun j => hs (s j) (hq j).2.2.1 fun r => (sB j r).1
  choose l l0 la ln using fun j => hs (t j) (hq j).2.2.2.1 fun r => (sB j r).2
  have g0 : c ^ 2 + d ^ 2 ≠ 0 := by positivity
  have st : ∀ j, ⟪s j, b⟫_ℝ * ⟪t j, b⟫_ℝ + (c ^ 2 + d ^ 2) * (m j * l j) = 0 := fun j => by
    have := (hq j).2.2.2.2; rw [F.inner, ma, la, mn, ln] at this; linarith
  have key := four_products (P := fun i => ⟪p i, b⟫_ℝ / ⟪p i, n⟫_ℝ) (Q := fun i => ⟪q i, b⟫_ℝ / ⟪q i, n⟫_ℝ) (S := fun j => ⟪s j, b⟫_ℝ / m j) (T := fun j => ⟪t j, b⟫_ℝ / l j) (g := c ^ 2 + d ^ 2) (c := c) g0 c0
    (fun i => by obtain ⟨-, -, h1, h2, h3⟩ := hp' i; field_simp; linarith) (fun j => by have := m0 j; have := l0 j; have := st j; field_simp; linarith) ?_ ?_ ?_ ?_ ?_
  · have : 0 < d ^ 2 := by positivity
    have : 0 < c ^ 2 := by positivity
    nlinarith
  · intro k; obtain ⟨a1, -, h1, -, -⟩ := hp' 0; obtain ⟨a2, -, h2, -, -⟩ := hp' 1
    rw [div_eq_div_iff h2 h1] at k
    exact (pne (⟪p 1, n⟫_ℝ / ⟪p 0, n⟫_ℝ)).1 (smul_of F _ (by rw [a1, a2, mul_zero]) (by field_simp; linarith) (by field_simp))
  · intro k; obtain ⟨a1, -, h1, -, -⟩ := hp' 0; obtain ⟨-, a2, -, h2, -⟩ := hp' 1
    rw [div_eq_div_iff h2 h1] at k
    exact (pne (⟪q 1, n⟫_ℝ / ⟪p 0, n⟫_ℝ)).2 (smul_of F _ (by rw [a1, a2, mul_zero]) (by field_simp; linarith) (by field_simp))
  · intro k; have h1 := m0 0; have h2 := m0 1
    rw [div_eq_div_iff h2 h1] at k
    exact (sne (m 1 / m 0)).1 (smul_of F _ (by rw [ma, ma]; field_simp) (by field_simp; linarith) (by rw [mn, mn]; field_simp))
  · intro k; have h1 := m0 0; have h2 := l0 1
    rw [div_eq_div_iff h2 h1] at k
    exact (sne (l 1 / m 0)).2 (smul_of F _ (by rw [ma, la]; field_simp) (by field_simp; linarith) (by rw [mn, ln]; field_simp))
  · intro i j
    obtain ⟨u, hu, v, hv, uv⟩ := H i j
    obtain ⟨p1, q1, p2, q2, -⟩ := hp' i
    have m1 := m0 j; have l1 := l0 j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    have one : ∀ {u v : E} {k : ℝ}, k ≠ 0 → ⟪u, a⟫_ℝ = 0 → ⟪u, n⟫_ℝ ≠ 0 → ⟪v, n⟫_ℝ = c * k → ⟪u, v⟫_ℝ = 0 → ⟪u, b⟫_ℝ / ⟪u, n⟫_ℝ * (⟪v, b⟫_ℝ / k) = -c := fun {u v k} k0 h1 h2 h3 h4 => by
      rw [F.inner, h1, h3] at h4; field_simp; linarith
    have noC : ∀ {u : E}, ⟪u, a⟫_ℝ = 0 → ⟪u, n⟫_ℝ ≠ 0 → ⟪u, C⟫_ℝ ≠ 0 := fun {u} h1 h2 k => by
      rw [real_inner_comm, orC, h1, mul_zero, zero_add] at k; exact mul_ne_zero d0 h2 k
    have nm := mul_ne_zero nA (mul_ne_zero (neg_ne_zero.2 d0) m1); have nl := mul_ne_zero nA (mul_ne_zero (neg_ne_zero.2 d0) l1)
    rcases hu with rfl | rfl | rfl
    · rcases hv with rfl | rfl | rfl
      · exact absurd uv AC
      · rw [orA, ma] at uv; exact absurd uv nm
      · rw [orA, la] at uv; exact absurd uv nl
    · rcases hv with rfl | rfl | rfl
      · exact absurd uv (noC p1 p2)
      · exact ⟨_, _, .inl rfl, .inl rfl, one m1 p1 p2 (mn j) uv⟩
      · exact ⟨_, _, .inl rfl, .inr rfl, one l1 p1 p2 (ln j) uv⟩
    · rcases hv with rfl | rfl | rfl
      · exact absurd uv (noC q1 q2)
      · exact ⟨_, _, .inr rfl, .inl rfl, one m1 q1 q2 (mn j) uv⟩
      · exact ⟨_, _, .inr rfl, .inr rfl, one l1 q1 q2 (ln j) uv⟩

end FourteenContacts
