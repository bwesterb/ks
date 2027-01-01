import CycleOfBlockers.Tests

/-! # Type 12: the three blockers dropped (064zx §4, 064zz §4, 064zv §4) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice SecondReturn

namespace CycleOfBlockers

variable {b u a T n l : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Drop A, B, C**; `σ` is the sign of `n`, `W = σ w`, `N = σ n`. -/
theorem Cy.abc (h : Cy b u a T n l) {σ W N Z U : ℝ} (hσ : σ = 1 ∨ σ = -1) (hW : W = σ * (u - b ^ 2 * T)) (hN : N = σ * n) (hZ : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2) (hU : U = 1 + u ^ 2 - b ^ 2 * (n * T))
    (u0 : 0 < u) (W0 : 0 < W) (N0 : 0 < N) (lu : 0 < l + u) (c0 : 0 < σ + u * W) (c1 : 0 < W * (l + u) - σ * (l * u - 1)) (c2 : 0 < 1 + (1 + b ^ 2) * (u ^ 2 + (u - n) * l)) (c3 : 0 < N * Z - N - σ * T)
    (p1 : 0 < N * Z * u - σ * (T * U * l)) (p2 : 0 < (1 - (u - b ^ 2 * T) * l) * (σ * (U + u * (T + n))) + (l + u) * (W * Z - σ * (u + T)))
    (p3 : 0 < (1 - l * u) * (1 - (u - b ^ 2 * T) * l) + (1 + b ^ 2) * (l + u) ^ 2) (p4 : 0 < σ * (u * (T + n)) * (1 - (u - b ^ 2 * T) * l) + (l + u) * (W * Z - σ * (u + T)))
    (p5 : 0 < (1 - l * u) * (σ * (U + u * (T + n))) + (l + u) * (W * Z - σ * (u + T)))
    (p6 : 0 < Z * ((1 - l * u) * (1 - (u - b ^ 2 * T) * l) + (1 + b ^ 2) * (l + u) ^ 2) - l * (1 + u ^ 2) * ((1 + b ^ 2) * (l + u) - (u - b ^ 2 * T) * (1 - (u - b ^ 2 * T) * l))) : False := by
  obtain ⟨hb, -, -, hn, -, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -⟩ := h
  have b2 : 0 < b ^ 2 := by positivity
  have s2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> ring
  have sn : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have eW : (1 + b ^ 2) * N = W := by rw [hN, hW, ← hn]; ring
  have hn' : b ^ 2 * T = u - (1 + b ^ 2) * n := by linarith
  have sW : σ * W = u - b ^ 2 * T := by rw [hW, ← mul_assoc, s2, one_mul]
  have sN : σ * N = n := by rw [hN, ← mul_assoc, s2, one_mul]
  have Z0 : 0 < Z := by rw [hZ]; positivity
  obtain ⟨w', k', w5, -⟩ := FirstTypes.rescale k (fun n => if n = 1 then -1 else if n = 2 ∨ n = 4 then 1 else σ) (fun n => by split_ifs <;> first | exact sn | norm_num)
  have k2 := k'.perm (pat' := single) (σ := ![2, 0, 1, 4, 3]) (τ := ![2, 0, 1]) (by decide) (by decide) (by decide) (by decide)
  have w0 : w' (q' 0) = !₂[σ, 0, 0] := by rw [w5, y0]; simp only [show ¬(0 : Fin 5) = 1 by decide, show ¬((0 : Fin 5) = 2 ∨ (0 : Fin 5) = 4) by decide, ite_false, smv]; exact v3 (by ring) (by ring) (by ring)
  have w1 : w' (q' 1) = !₂[-1, -b, 0] := by rw [w5, y1]; simp only [ite_true, smv]; exact v3 (by ring) (by ring) (by ring)
  have w2 : w' (q' 2) = !₂[b * T, u, 1] := by rw [w5, y2]; simp
  have w3 : w' (q' 3) = !₂[σ, 0, b * N] := by rw [w5, y3]; simp only [show ¬(3 : Fin 5) = 1 by decide, show ¬((3 : Fin 5) = 2 ∨ (3 : Fin 5) = 4) by decide, ite_false, smv]; exact v3 (by ring) (by ring) (by rw [hN]; ring)
  have w4 : w' (q' 4) = !₂[b * (l * T), l * u - 1, l + u] := by rw [w5, y4]; simp
  have pA : ∀ p r s : ℝ, pj (!₂[σ, 0, 0] : E) !₂[p, r, s] = !₂[0, r, s] := fun p r s => by rw [pj3]; exact v3 (by ring) (by linear_combination r * s2) (by linear_combination s * s2)
  have pB : ∀ p r s : ℝ, pj (!₂[-1, -b, 0] : E) !₂[p, r, s] = !₂[b ^ 2 * p - b * r, r - b * p, (1 + b ^ 2) * s] := fun p r s => by rw [pj3]; exact v3 (by ring) (by ring) (by ring)
  have pC : ∀ p r s : ℝ, pj (!₂[b * T, u, 1] : E) !₂[p, r, s] = !₂[Z * p - b * T * (b * T * p + u * r + s), Z * r - u * (b * T * p + u * r + s), Z * s - (b * T * p + u * r + s)] := fun p r s => by rw [pj3, hZ]; exact v3 (by ring) (by ring) (by ring)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 - (u - b ^ 2 * T) * l := ⟨_, rfl⟩
  rw [← hQ] at p2 p3 p4 p6
  have DC : pj (!₂[b * T, u, 1] : E) !₂[σ, 0, b * N] = !₂[σ * U, -(σ * (b * u * (T + n))), b * (N * Z - σ * (T + n))] := by rw [pC]; exact v3 (by rw [hZ, hU, hN]; ring) (by rw [hN]; ring) (by rw [hN]; ring)
  have EA : pj (!₂[σ, 0, 0] : E) !₂[b * (l * T), l * u - 1, l + u] = !₂[0, l * u - 1, l + u] := pA _ _ _
  have EB : pj (!₂[-1, -b, 0] : E) !₂[b * (l * T), l * u - 1, l + u] = !₂[b * Q, -Q, (1 + b ^ 2) * (l + u)] := by rw [pB, hQ]; exact v3 (by ring) (by ring) (by ring)
  have NS : (1 + b ^ 2) * (N * Z - σ * (T + n)) = W * Z - σ * (u + T) := by rw [← eW]; linear_combination (-σ) * hn
  refine three_blockers k2 (c := ![!₂[b * T, u, 1], !₂[σ, 0, 0], !₂[-1, -b, 0]]) (H := ![!₂[0, 0, 1], !₂[σ * b, -σ, W], !₂[0, -1, u]]) (X := !₂[b * (l * T), l * u - 1, l + u]) (Y := !₂[σ, 0, b * N]) (ε := 1) (ε' := 1) ?_ ?_ ?_ ?_ one_ne_zero one_ne_zero (by change _ = (1 : ℝ) • w' (q' 4); rw [w4, one_smul]) (by change _ = (1 : ℝ) • w' (q' 3); rw [w3, one_smul]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i; exacts [w2, w0, w1]
  · intro i j n'; fin_cases i <;> fin_cases j
    · exact (n' rfl).elim
    · change ⟪(!₂[b * T, u, 1] : E), !₂[σ * b, -σ, W]⟫_ℝ = 0; rw [ip3, hW]; ring
    · change ⟪(!₂[b * T, u, 1] : E), !₂[0, -1, u]⟫_ℝ = 0; rw [ip3]; ring
    · change ⟪(!₂[σ, 0, 0] : E), !₂[0, 0, 1]⟫_ℝ = 0; rw [ip3]; ring
    · exact (n' rfl).elim
    · change ⟪(!₂[σ, 0, 0] : E), !₂[0, -1, u]⟫_ℝ = 0; rw [ip3]; ring
    · change ⟪(!₂[-1, -b, 0] : E), !₂[0, 0, 1]⟫_ℝ = 0; rw [ip3]; ring
    · change ⟪(!₂[-1, -b, 0] : E), !₂[σ * b, -σ, W]⟫_ℝ = 0; rw [ip3]; ring
    · exact (n' rfl).elim
  · intro i; fin_cases i
    · change 0 < ⟪(!₂[b * T, u, 1] : E), !₂[0, 0, 1]⟫_ℝ; rw [ip3]; linarith
    · change 0 < ⟪(!₂[σ, 0, 0] : E), !₂[σ * b, -σ, W]⟫_ℝ; rw [ip3]; have : σ * (σ * b) = b := by rw [← mul_assoc, s2, one_mul]
      linarith
    · change 0 < ⟪(!₂[-1, -b, 0] : E), !₂[0, -1, u]⟫_ℝ; rw [ip3]; linarith
  · have a1 : 0 < ⟪(!₂[0, 0, 1] : E), !₂[σ * b, -σ, W]⟫_ℝ := by rw [ip3]; linarith
    have a2 : 0 < ⟪(!₂[0, 0, 1] : E), !₂[0, -1, u]⟫_ℝ := by rw [ip3]; linarith
    have a3 : 0 < ⟪(!₂[σ * b, -σ, W] : E), !₂[0, -1, u]⟫_ℝ := by rw [ip3]; linarith
    intro i j n'; fin_cases i <;> fin_cases j
    exacts [(n' rfl).elim, a1, a2, by rw [real_inner_comm]; exact a1, (n' rfl).elim, a3, by rw [real_inner_comm]; exact a2, by rw [real_inner_comm]; exact a3, (n' rfl).elim]
  · intro i; fin_cases i
    · change 0 < ⟪(!₂[b * (l * T), l * u - 1, l + u] : E), !₂[0, 0, 1]⟫_ℝ ∧ 0 < ⟪(!₂[b * (l * T), l * u - 1, l + u] : E), pj !₂[b * T, u, 1] !₂[0, 0, 1]⟫_ℝ
      rw [pC, ip3, ip3]; refine ⟨by linarith, lt_of_lt_of_eq (mul_pos Z0 u0) ?_⟩; rw [hZ]; ring
    · change 0 < ⟪(!₂[b * (l * T), l * u - 1, l + u] : E), !₂[σ * b, -σ, W]⟫_ℝ ∧ 0 < ⟪(!₂[b * (l * T), l * u - 1, l + u] : E), pj !₂[σ, 0, 0] !₂[σ * b, -σ, W]⟫_ℝ
      rw [pA, ip3, ip3]; refine ⟨lt_of_lt_of_eq c0 ?_, by linarith⟩; rw [hW]; ring
    · change 0 < ⟪(!₂[b * (l * T), l * u - 1, l + u] : E), !₂[0, -1, u]⟫_ℝ ∧ 0 < ⟪(!₂[b * (l * T), l * u - 1, l + u] : E), pj !₂[-1, -b, 0] !₂[0, -1, u]⟫_ℝ
      rw [pB, ip3, ip3]; have : 0 < 1 + u ^ 2 := by positivity
      refine ⟨by linarith, lt_of_lt_of_eq c2 ?_⟩; linear_combination (-l) * hn
  · intro i; fin_cases i
    · change 0 < ⟪(!₂[σ, 0, b * N] : E), !₂[0, 0, 1]⟫_ℝ ∧ 0 < ⟪(!₂[σ, 0, b * N] : E), pj !₂[b * T, u, 1] !₂[0, 0, 1]⟫_ℝ
      rw [pC, ip3, ip3]; have := mul_pos hb N0; have := mul_pos hb c3
      exact ⟨by linarith, by linarith⟩
    · change 0 < ⟪(!₂[σ, 0, b * N] : E), !₂[σ * b, -σ, W]⟫_ℝ ∧ 0 < ⟪(!₂[σ, 0, b * N] : E), pj !₂[σ, 0, 0] !₂[σ * b, -σ, W]⟫_ℝ
      rw [pA, ip3, ip3]; have : 0 < b * N * W := by positivity
      have : σ * (σ * b) = b := by rw [← mul_assoc, s2, one_mul]
      exact ⟨by linarith, by linarith⟩
    · change 0 < ⟪(!₂[σ, 0, b * N] : E), !₂[0, -1, u]⟫_ℝ ∧ 0 < ⟪(!₂[σ, 0, b * N] : E), pj !₂[-1, -b, 0] !₂[0, -1, u]⟫_ℝ
      rw [pB, ip3, ip3]; have : 0 < b * N * u := by positivity
      have := mul_pos hb c0
      refine ⟨by linarith, lt_of_lt_of_eq this ?_⟩; rw [← eW]; ring
  · exact ⟨Z, 2, Z0, by change pj !₂[b * T, u, 1] !₂[b * (l * T), l * u - 1, l + u] = Z • !₂[0, -1, u]; rw [pC, smv, hZ]; exact v3 (by ring) (by ring) (by ring)⟩
  · intro i i0; fin_cases i
    · exact (i0 rfl).elim
    · exact ⟨b * N, 0, by positivity, by change pj !₂[σ, 0, 0] !₂[σ, 0, b * N] = (b * N) • !₂[0, 0, 1]; rw [pA, smv]; exact v3 (by ring) (by ring) (by ring)⟩
    · exact ⟨b, 1, hb, by change pj !₂[-1, -b, 0] !₂[σ, 0, b * N] = b • !₂[σ * b, -σ, W]; rw [pB, smv, ← eW]; exact v3 (by ring) (by ring) (by ring)⟩
  · change 0 < ⟪pj !₂[b * T, u, 1] !₂[σ, 0, b * N], pj !₂[σ, 0, 0] !₂[b * (l * T), l * u - 1, l + u]⟫_ℝ
    rw [DC, EA, ip3]; refine lt_of_lt_of_eq (mul_pos hb p1) ?_; rw [hU, hN, hZ]; ring
  · change 0 < ⟪pj !₂[b * T, u, 1] !₂[σ, 0, b * N], pj !₂[-1, -b, 0] !₂[b * (l * T), l * u - 1, l + u]⟫_ℝ
    rw [DC, EB, ip3]; refine lt_of_lt_of_eq (mul_pos hb p2) ?_; rw [← NS]; ring
  · change 0 < ⟪pj !₂[σ, 0, 0] !₂[b * (l * T), l * u - 1, l + u], pj !₂[-1, -b, 0] !₂[b * (l * T), l * u - 1, l + u]⟫_ℝ
    rw [EA, EB, ip3]; linarith
  · change 0 < ⟪pj !₂[σ, 0, 0] (pj !₂[b * T, u, 1] !₂[σ, 0, b * N]), pj !₂[-1, -b, 0] !₂[b * (l * T), l * u - 1, l + u]⟫_ℝ
    rw [DC, EB, pA, ip3]; refine lt_of_lt_of_eq (mul_pos hb p4) ?_; rw [← NS]; ring
  · change 0 < ⟪pj !₂[-1, -b, 0] (pj !₂[b * T, u, 1] !₂[σ, 0, b * N]), pj !₂[σ, 0, 0] !₂[b * (l * T), l * u - 1, l + u]⟫_ℝ
    rw [DC, EA, pB, ip3]; refine lt_of_lt_of_eq (mul_pos hb p5) ?_; rw [← NS]; ring
  · change 0 < ⟪pj !₂[σ, 0, 0] !₂[b * (l * T), l * u - 1, l + u], pj !₂[b * T, u, 1] (pj !₂[-1, -b, 0] !₂[b * (l * T), l * u - 1, l + u])⟫_ℝ
    rw [EB, EA, pC, ip3]; refine lt_of_lt_of_eq p6 ?_; ring

end CycleOfBlockers
