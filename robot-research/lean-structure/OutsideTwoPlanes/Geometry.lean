import OutsideTwoPlanes.Statement
import OneFailure.Pairs

/-! # Section 1 for vectors: the weights and the quadratic -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies FifteenActive TwoThreefold

namespace OutsideTwoPlanes

lemma ip0 {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

/-- **By orthogonal expansion the three weights in each basis sum to one.** -/
theorem weight_sum {X Y a b c : E} (hC : ⟪X, Y⟫_ℝ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0)
    (bc : ⟪b, c⟫_ℝ = 0) : weight X Y a + weight X Y b + weight X Y c = 1 := by
  have h := OneFailure.parseval ha hb hc ab ac bc X Y
  have k : ∀ v : E, weight X Y v = ⟪X, v⟫_ℝ * ⟪v, Y⟫_ℝ / ⟪v, v⟫_ℝ / ⟪X, Y⟫_ℝ := fun v => by
    rw [weight, real_inner_comm v Y, div_div, mul_comm ⟪v, v⟫_ℝ]
  rw [k, k, k, ← add_div, ← add_div, ← h, div_self hC]

/-- The weights on either plane vanish. -/
theorem weight_zero {X Y v : E} (h : ⟪v, X⟫_ℝ = 0 ∨ ⟪v, Y⟫_ℝ = 0) : weight X Y v = 0 := by
  rcases h with h | h <;> simp [weight, ip0 h]

theorem weight_symm (X Y v : E) : weight X Y v = weight Y X v := by
  unfold weight; rw [real_inner_comm X Y, mul_comm ⟪X, v⟫_ℝ]

/-- **A binary quadratic with three projective zeros vanishes**, for any bilinear form `B`: if `B(v,v) = v·v` on three different lines of
the plane perpendicular to `n`, then on the whole plane. -/
theorem plane_of_three (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {n p q r : E} (hn : n ≠ 0) (hp : p ≠ 0) (pq : ∀ t : ℝ, q ≠ t • p)
    (pr : ∀ t : ℝ, r ≠ t • p) (qr : ∀ t : ℝ, r ≠ t • q) (np : ⟪n, p⟫_ℝ = 0) (nq : ⟪n, q⟫_ℝ = 0) (nr : ⟪n, r⟫_ℝ = 0)
    (Bp : B p p = ⟪p, p⟫_ℝ) (Bq : B q q = ⟪q, q⟫_ℝ) (Br : B r r = ⟪r, r⟫_ℝ) {v : E} (nv : ⟪n, v⟫_ℝ = 0) : B v v = ⟪v, v⟫_ℝ := by
  have P : ⟪p, p⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hp
  set d := ⟪p, q⟫_ℝ / ⟪p, p⟫_ℝ
  have q0 : q - d • p ≠ 0 := sub_ne_zero.2 (pq d)
  have o : ⟪p, q - d • p⟫_ℝ = 0 := by rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ P, sub_self]
  have o' : ⟪n, q - d • p⟫_ℝ = 0 := by rw [inner_sub_right, real_inner_smul_right, nq, np]; simp
  have span : ∀ u : E, ⟪n, u⟫_ℝ = 0 → ∃ s t : ℝ, u = s • p + t • q := fun u hu => by
    obtain ⟨s, t, e⟩ := FifteenActive.mem_span_pair hp q0 hn o np o' hu
    exact ⟨s - t * d, t, by rw [e]; module⟩
  have ex : ∀ s t : ℝ, B (s • p + t • q) (s • p + t • q) - ⟪s • p + t • q, s • p + t • q⟫_ℝ =
      s * t * (B p q + B q p - 2 * ⟪p, q⟫_ℝ) := fun s t => by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, Bp, Bq, real_inner_comm p q]
    ring
  obtain ⟨s, t, e⟩ := span r nr
  have s0 : s ≠ 0 := by rintro rfl; exact qr t (by rw [e, zero_smul, zero_add])
  have t0 : t ≠ 0 := by rintro rfl; exact pr s (by rw [e, zero_smul, add_zero])
  have K : B p q + B q p - 2 * ⟪p, q⟫_ℝ = 0 := by
    have := ex s t
    rw [← e, Br, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero s0 t0)
  obtain ⟨s, t, rfl⟩ := span v nv
  have := ex s t
  rw [K, mul_zero] at this
  exact sub_eq_zero.1 this

/-- **No ray is perpendicular to three rays of weight one.**  `n` is any nonzero vector. -/
theorem no_three_ones {X Y n p q r : E} (hC : ⟪X, Y⟫_ℝ ≠ 0) (hn : n ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (pq : ∀ t : ℝ, q ≠ t • p)
    (pr : ∀ t : ℝ, r ≠ t • p) (qr : ∀ t : ℝ, r ≠ t • q) (np : ⟪n, p⟫_ℝ = 0) (nq : ⟪n, q⟫_ℝ = 0) (nr : ⟪n, r⟫_ℝ = 0)
    (wp : weight X Y p = 1) (wq : weight X Y q = 1) (wr : weight X Y r = 1) : False := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => ⟪X, u⟫_ℝ * ⟪Y, v⟫_ℝ / ⟪X, Y⟫_ℝ)
    (fun a b c => by rw [inner_add_right]; ring) (fun a b c => by rw [real_inner_smul_right, smul_eq_mul]; ring)
    (fun a b c => by rw [inner_add_right]; ring) (fun a b c => by rw [real_inner_smul_right, smul_eq_mul]; ring)
  have Bv : ∀ v, B v v = ⟪X, v⟫_ℝ * ⟪Y, v⟫_ℝ / ⟪X, Y⟫_ℝ := fun v => rfl
  have one : ∀ {v : E}, v ≠ 0 → weight X Y v = 1 → B v v = ⟪v, v⟫_ℝ := fun {v} hv h => by
    have v0 : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hv
    rw [weight, div_eq_one_iff_eq (mul_ne_zero hC v0)] at h
    rw [Bv, h, mul_div_cancel_left₀ _ hC]
  -- a vector of the plane perpendicular to X
  let k := ⟪X, q⟫_ℝ • p - ⟪X, p⟫_ℝ • q
  have Xq : ⟪X, q⟫_ℝ ≠ 0 := fun h => by simp [weight, h] at wq
  have Xp : ⟪X, p⟫_ℝ ≠ 0 := fun h => by simp [weight, h] at wp
  have k0 : k ≠ 0 := fun h => pq ((⟪X, p⟫_ℝ)⁻¹ * ⟪X, q⟫_ℝ) (by
    rw [mul_smul, sub_eq_zero.1 h, smul_smul, inv_mul_cancel₀ Xp, one_smul])
  have nk : ⟪n, k⟫_ℝ = 0 := by simp [k, inner_sub_right, real_inner_smul_right, np, nq]
  have Xk : ⟪X, k⟫_ℝ = 0 := by simp only [k, inner_sub_right, real_inner_smul_right]; ring
  have := plane_of_three B hn hp pq pr qr np nq nr (one hp wp) (one hq wq) (one hr wr) nk
  rw [Bv, Xk, zero_mul, zero_div] at this
  exact inner_self_ne_zero.2 k0 this.symm

/-- **The weight at the base of `A`**: if `v` lies in the plane of `X` and `h`, `h` perpendicular to `X` and `Y`, its weight is
`(X·v)²` up to the lengths, so not negative. -/
theorem weight_plane {X Y h A v : E} (hC : ⟪X, Y⟫_ℝ ≠ 0) (X0 : X ≠ 0) (h0 : h ≠ 0) (A0 : A ≠ 0) (hX : ⟪h, X⟫_ℝ = 0) (hY : ⟪h, Y⟫_ℝ = 0)
    (AX : ⟪A, X⟫_ℝ = 0) (Ah : ⟪A, h⟫_ℝ = 0) (Av : ⟪A, v⟫_ℝ = 0) : weight X Y v = ⟪X, v⟫_ℝ ^ 2 / (⟪X, X⟫_ℝ * ⟪v, v⟫_ℝ) := by
  obtain ⟨s, t, e⟩ := FifteenActive.mem_span_pair X0 h0 A0 (ip0 hX) AX Ah Av
  have x0 : ⟪X, X⟫_ℝ ≠ 0 := inner_self_ne_zero.2 X0
  have e1 : ⟪X, v⟫_ℝ = s * ⟪X, X⟫_ℝ := by rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, ip0 hX]; ring
  have e2 : ⟪Y, v⟫_ℝ = s * ⟪X, Y⟫_ℝ := by
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, ip0 hY, real_inner_comm X Y]; ring
  rw [weight, e1, e2]
  by_cases v0 : ⟪v, v⟫_ℝ = 0
  · rw [v0]; simp only [mul_zero, div_zero]
  · field_simp

end OutsideTwoPlanes
