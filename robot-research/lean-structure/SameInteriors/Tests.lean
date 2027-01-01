import SameInteriors.Scalars

/-! # Type 7: coordinates, the two exchanges, and the test at `B, D` (064za, section 1) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace SameInteriors

/-- The coordinates of type 7: `D = ((j+pi)/k, i, 1)`, `E = ij((-1/j-p/i)/k, -1/i, 1)`. -/
def Sev (p k a r s t i j : ℝ) : Prop := i ≠ 0 ∧ j ≠ 0 ∧ ∃ (V : Type) (Y : V → E) (F : Finset (Finset V)) (t₀ : Finset V) (z : Fin 5 → V) (ax : Fin 3 → V), Five Y F t₀ single z ax ∧ Num p k a r s t ∧ Co Y z ax p k a r t ∧
  Y (z 3) = !₂[(j + p * i) / k, i, 1] ∧ Y (z 4) = !₂[-(i + p * j) / k, -j, i * j]

/-- `D`, `E` may be given up to a factor. -/
theorem Sev.of {p k a r s t i j : ℝ} (i0 : i ≠ 0) (j0 : j ≠ 0) {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k₁ : Five y F t₀ single z ax) (n : Num p k a r s t) (co : Co y z ax p k a r t)
    (c₁ c₂ : ℝ) (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) (h3 : c₁ • y (z 3) = !₂[(j + p * i) / k, i, 1]) (h4 : c₂ • y (z 4) = !₂[-(i + p * j) / k, -j, i * j]) : Sev p k a r s t i j := by
  obtain ⟨y₂, l, same, h5, h6⟩ := PairTypes.rescale k₁ ![1, 1, 1, c₁, c₂] (by intro i; fin_cases i; exacts [one_ne_zero, one_ne_zero, one_ne_zero, h1, h2])
  refine ⟨i0, j0, V, y₂, F, t₀, z, ax, k₁.same same, n, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [h5]; change (1:ℝ) • y (z 0) = _; rw [one_smul, co.yA]
  · rw [h5]; change (1:ℝ) • y (z 1) = _; rw [one_smul, co.yB]
  · rw [h5]; change (1:ℝ) • y (z 2) = _; rw [one_smul, co.yC]
  · rw [h6]; exact co.fA
  · rw [h6]; exact co.fB
  · rw [h6]; exact co.fC
  · rw [h5]; exact h3
  · rw [h5]; exact h4

/-- The exchange of `D` and `E`. -/
theorem Sev.de {p k a r s t i j : ℝ} (h : Sev p k a r s t i j) : Sev p k a r s t (-1 / i) (-1 / j) := by
  obtain ⟨i0, j0, V, y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := h
  have k0 := n.k0.ne'
  have k₂ := k₁.perm (pat' := single) (σ := ![0, 1, 2, 4, 3]) (τ := ![0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
  refine Sev.of (div_ne_zero (by norm_num) i0) (div_ne_zero (by norm_num) j0) k₂ n ⟨co.yA, co.yB, co.yC, co.fA, co.fB, co.fC⟩ (1 / (i * j)) (1 / (i * j)) (by positivity) (by positivity) ?_ ?_
  · change _ • y (z 4) = _; rw [h4, smv]; exact v3 (by field_simp; ring) (by field_simp) (by field_simp)
  · change _ • y (z 3) = _; rw [h3, smv]; exact v3 (by field_simp; ring) (by field_simp) (by field_simp)

/-- Both exchanges. -/
theorem Sev.both {p k a r s t i j : ℝ} (h : Sev p k a r s t i j) : Sev p k (a * p + r * k) s r (1 / (p * t)) (-1 / j) (-1 / i) := by
  obtain ⟨i0, j0, V, y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := h
  have k0 := n.k0.ne'
  have pk := n.pk
  obtain ⟨y', z', ax', k', co', -, hz, hy⟩ := exchange k₁ n co
  have ev : ∀ v a b c, y v = !₂[a, b, c] → y' v = !₂[p * a + k * b, k * a - p * b, c] := fun v a b c h => by rw [hy, h]; simp
  refine Sev.of (div_ne_zero (by norm_num) j0) (div_ne_zero (by norm_num) i0) k' n.swap co' (1 / (i * j)) (1 / (i * j)) (by positivity) (by positivity) ?_ ?_
  · rw [hz]; change _ • y' (z 4) = _; rw [ev _ _ _ _ h4, smv]; exact v3 (by field_simp; linear_combination (-j) * pk) (by field_simp; ring) (by field_simp)
  · rw [hz]; change _ • y' (z 3) = _; rw [ev _ _ _ _ h3, smv]; exact v3 (by field_simp; linear_combination i * pk) (by field_simp; ring) (by field_simp)

/-- The exchange of `B` and `C`. -/
theorem Sev.bc {p k a r s t i j : ℝ} (h : Sev p k a r s t i j) : Sev p k (a * p + r * k) s r (1 / (p * t)) j i := by
  have i0 := h.1; have j0 := h.2.1
  have := h.both.de
  rwa [show -1 / (-1 / j) = j by field_simp, show -1 / (-1 / i) = i by field_simp] at this

theorem Sev.num {p k a r s t i j : ℝ} (h : Sev p k a r s t i j) : Num p k a r s t := by
  obtain ⟨-, -, V, y, F, t₀, z, ax, k₁, n, -⟩ := h; exact n

/-- `D` is nonorthogonal to `B` and `C`. -/
theorem Sev.ne {p k a r s t i j : ℝ} (h : Sev p k a r s t i j) : j + p * i ≠ 0 ∧ i + p * j ≠ 0 := by
  have key : ∀ {p k a r s t i j : ℝ}, Sev p k a r s t i j → j + p * i ≠ 0 := fun h e => by
    obtain ⟨-, -, V, y, F, t₀, z, ax, k₁, n, co, h3, -⟩ := h
    refine k₁.non 1 3 (by decide) ?_
    rw [co.yB, h3, ip3, e]; ring
  exact ⟨key h, key h.bc⟩

/-- **The test `B, D`** with the axis `Z - tY`; `ε = ±1` is the sign of `d = j + pi`. -/
theorem Sev.bd {p k a r s t i j : ℝ} (h : Sev p k a r s t i j) (ri : 0 < r + i) (ε : ℝ) (e2 : ε ^ 2 = 1) (εd : 0 ≤ ε * (j + p * i)) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₁ : 0 ≤ n₁)
    (A1 : -n₁ * (r + i) ≤ r * i - 1) (A2 : r * i - 1 ≤ l₁ * (r + i)) (A3 : -n₂ * (r + i) ≤ ε * ((j + p * i) * (r * i - 1) - s * (1 + r ^ 2) * (1 + i ^ 2))) (A4 : ε * ((j + p * i) * (r * i - 1) - s * (1 + r ^ 2) * (1 + i ^ 2)) ≤ l₂ * (r + i))
    (C1 : -n₁ ≤ i) (C2 : i ≤ l₁) (C3 : -n₂ ≤ ε * (i * j - p)) (C4 : ε * (i * j - p) ≤ l₂) (E3 : -n₂ * j ^ 2 ≤ -ε * ((i + p * j) * j)) (E4 : -ε * ((i + p * j) * j) ≤ l₂ * j ^ 2)
    (f1 : -n₁ * (t + i) ≤ t * i - 1) (f2 : t * i - 1 ≤ l₁ * (t + i)) (f3 : -n₂ * (t + i) ≤ ε * ((j + p * i) * (t * i - 1))) (f4 : ε * ((j + p * i) * (t * i - 1)) ≤ l₂ * (t + i))
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < k ^ 2 * (1 + i ^ 2) + (j + p * i) ^ 2) (c12 : n₁ * l₂ * (ε * (j + p * i)) < k ^ 2 * (1 + i ^ 2) + (j + p * i) ^ 2) (c21 : n₂ * l₁ * (ε * (j + p * i)) < k ^ 2 * (1 + i ^ 2) + (j + p * i) ^ 2) : False := by
  obtain ⟨i0, j0, V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := h
  have k0 := n.k0; have r0 := n.r0; have rt := n.rt
  have pk := n.pk; have ak := n.ak
  obtain ⟨κ, κ0, hB⟩ := co.fB
  have ε0 : ε ≠ 0 := by rintro rfl; norm_num at e2
  obtain ⟨G, hG⟩ : ∃ G, G = 1 + i ^ 2 := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  obtain ⟨d, hd⟩ : ∃ d, d = j + p * i := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ D0, D0 = (j + p * i) / k := ⟨_, rfl⟩
  have kD : k * D0 = d := by rw [hD0, hd]; field_simp
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = -(i + p * j) / k := ⟨_, rfl⟩
  have kE : k * E0 = -(i + p * j) := by rw [hE0]; field_simp
  rw [← hD0] at h3; rw [← hE0] at h4
  rw [← hd] at A3 A4 f3 f4 c22 c12 c21 εd
  rw [← hG] at A3 A4 c22 c12 c21
  have ti : 0 < t + i := by linarith
  have eN : ⟪(!₂[0, 1, -i] : E), !₂[0, 1, -i]⟫_ℝ = G := by rw [ip3, hG]; ring
  have e11 : ⟪(!₂[0, i, 1] : E), !₂[0, i, 1]⟫_ℝ = G := by rw [ip3, hG]; ring
  have e22 : ⟪(!₂[ε * -(k * G), ε * (d * i), ε * d] : E), !₂[ε * -(k * G), ε * (d * i), ε * d]⟫_ℝ = G * (k ^ 2 * G + d ^ 2) := by rw [ip3, hG]; linear_combination (k ^ 2 * (1 + i ^ 2) ^ 2 + d ^ 2 * (1 + i ^ 2)) * e2
  have e12 : ⟪(!₂[0, i, 1] : E), !₂[ε * -(k * G), ε * (d * i), ε * d]⟫_ℝ = G * (ε * d) := by rw [ip3, hG]; ring
  refine drop_bounds k₁ (m := 1) (n := 3) (by decide) (G := {1}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨1, rfl⟩) (N := !₂[0, 1, -i]) (w₁ := !₂[0, i, 1]) (w₂ := !₂[ε * -(k * G), ε * (d * i), ε * d])
    (fun h => by have := congrArg (fun v : E => v 1) h; simp at this) (fun h => by have := congrArg (fun v : E => v 2) h; simp at this) (fun h => by have := congrArg (fun v : E => v 0) h; simp [ε0, k0.ne', G0.ne'] at this)
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [h3, ip3]; ring) (by rw [co.yB, ip3]; ring) (by rw [h3, ip3, hG]; linear_combination (-ε * (1 + i ^ 2)) * kD) (by rw [e12]; positivity) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [eN, e11]; have := mul_lt_mul_of_pos_right c11 G0; linarith) (by rw [eN, e22]; have := mul_lt_mul_of_pos_right c22 G0; linarith)
    (by rw [eN, e11, e22, e12]; have := mul_lt_mul_of_pos_right c12 (mul_pos G0 G0); linarith) (by rw [eN, e11, e22, e12]; have := mul_lt_mul_of_pos_right c21 (mul_pos G0 G0); linarith)
  have sc : ∀ c u v : ℝ, 0 < c → u ≤ v → c * u ≤ c * v := fun c u v h h' => mul_le_mul_of_nonneg_left h' h.le
  have k2 := pow_pos k0 2
  rintro q (⟨q, q0, q1, rfl⟩ | ⟨j', hj, rfl⟩)
  · fin_cases q
    · change Bd _ _ _ _ _ _ _ (Y (z 0)); rw [co.yA]; unfold Bd
      have x1 : ⟪(!₂[a, r, -1] : E), !₂[0, 1, -i]⟫_ℝ = r + i := by rw [ip3]; ring
      have x2 : ⟪(!₂[a, r, -1] : E), !₂[0, i, 1]⟫_ℝ = r * i - 1 := by rw [ip3]; ring
      have x3 : ⟪(!₂[a, r, -1] : E), !₂[ε * -(k * G), ε * (d * i), ε * d]⟫_ℝ = ε * (d * (r * i - 1) - s * (1 + r ^ 2) * G) := by rw [ip3]; linear_combination (-ε * G) * ak
      rw [x1, x2, x3]
      have a1 := sc _ _ _ ri A1; have a2 := sc _ _ _ ri A2; have a3 := sc _ _ _ ri A3; have a4 := sc _ _ _ ri A4
      refine ⟨ri.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (q0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (Y (z 2)); rw [co.yC]; unfold Bd
      have x1 : ⟪(!₂[p, k, 0] : E), !₂[0, 1, -i]⟫_ℝ = k := by rw [ip3]; ring
      have x2 : ⟪(!₂[p, k, 0] : E), !₂[0, i, 1]⟫_ℝ = k * i := by rw [ip3]; ring
      have x3 : ⟪(!₂[p, k, 0] : E), !₂[ε * -(k * G), ε * (d * i), ε * d]⟫_ℝ = k * (ε * (i * j - p)) := by rw [ip3, hG, hd]; ring
      rw [x1, x2, x3]
      have a1 := sc _ _ _ k2 C1; have a2 := sc _ _ _ k2 C2; have a3 := sc _ _ _ k2 C3; have a4 := sc _ _ _ k2 C4
      refine ⟨k0.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (q1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (Y (z 4)); rw [h4]; unfold Bd
      have x1 : ⟪(!₂[E0, -j, i * j] : E), !₂[0, 1, -i]⟫_ℝ = -(j * G) := by rw [ip3, hG]; ring
      have x2 : ⟪(!₂[E0, -j, i * j] : E), !₂[0, i, 1]⟫_ℝ = 0 := by rw [ip3]; ring
      have x3 : ⟪(!₂[E0, -j, i * j] : E), !₂[ε * -(k * G), ε * (d * i), ε * d]⟫_ℝ = ε * ((i + p * j) * G) := by rw [ip3]; linear_combination (-ε * G) * kE
      rw [x1, x2, x3]
      have G2 := mul_pos G0 G0
      have a3 := sc _ _ _ G2 E3; have a4 := sc _ _ _ G2 E4
      have a1 : 0 ≤ n₁ * (j * G) ^ 2 := by positivity
      have a2 : 0 ≤ l₁ * (j * G) ^ 2 := by positivity
      refine ⟨neg_ne_zero.2 (mul_ne_zero j0 G0.ne'), ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [Set.mem_singleton_iff.1 hj, hB]; unfold Bd
    have x1 : ⟪κ • (!₂[0, -t, 1] : E), !₂[0, 1, -i]⟫_ℝ = -(κ * (t + i)) := by rw [real_inner_smul_left, ip3]; ring
    have x2 : ⟪κ • (!₂[0, -t, 1] : E), !₂[0, i, 1]⟫_ℝ = -(κ * (t * i - 1)) := by rw [real_inner_smul_left, ip3]; ring
    have x3 : ⟪κ • (!₂[0, -t, 1] : E), !₂[ε * -(k * G), ε * (d * i), ε * d]⟫_ℝ = -(κ * (ε * (d * (t * i - 1)))) := by rw [real_inner_smul_left, ip3]; ring
    rw [x1, x2, x3]
    have κ2 : 0 < κ ^ 2 := by positivity
    have W := mul_pos κ2 ti
    have a1 := sc _ _ _ W f1; have a2 := sc _ _ _ W f2; have a3 := sc _ _ _ W f3; have a4 := sc _ _ _ W f4
    refine ⟨neg_ne_zero.2 (mul_ne_zero κ0 ti.ne'), ?_, ?_, ?_, ?_⟩ <;> linarith

end SameInteriors
