import RepeatedInterior.Exclude

/-! # Type 18 (064o): three blockers on one conic; coordinates and tests -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace ConicBlockers

/-- The blocker with parameter `t`. -/
noncomputable def A (e t : ℝ) : E := !₂[1 + t ^ 2, e, e * t]
/-- The axis with parameter `t` and second root `z`. -/
noncomputable def f (e t z : ℝ) : E := !₂[1, (t * z - 1) / e, -((t + z) / e)]
/-- Two axes are perpendicular (064o (2)). -/
def Rel (e t z i y : ℝ) : Prop := 1 + e ^ 2 + t * i + t * i * z * y - t * z - i * y + t * y + z * i + z * y = 0
/-- 064o (3). -/
def Tri (e t z i j : ℝ) : Prop := e ^ 2 * ((i - t) * (i - z) * ((j - t) * (j - z))) = (e ^ 2 * (1 + i * j) + (1 + i ^ 2) * (1 + j ^ 2)) * (1 + e ^ 2 + t ^ 2 + (1 + t ^ 2) * z ^ 2)

/-- The configuration of 064o, section 1. -/
def Co (e t₀ t₁ t₂ z₀ z₁ z₂ : ℝ) : Prop := (0 < e ∧ 4 ≤ e ^ 2) ∧ (t₀ ≠ 0 ∧ t₁ ≠ 0 ∧ t₂ ≠ 0) ∧ (z₀ ≠ 0 ∧ z₁ ≠ 0 ∧ z₂ ≠ 0) ∧ (t₀ ≠ t₁ ∧ t₀ ≠ t₂ ∧ t₁ ≠ t₂) ∧
  (Rel e t₀ z₀ t₁ z₁ ∧ Rel e t₀ z₀ t₂ z₂ ∧ Rel e t₁ z₁ t₂ z₂) ∧ (Tri e t₀ z₀ t₁ t₂ ∧ Tri e t₁ z₁ t₀ t₂ ∧ Tri e t₂ z₂ t₀ t₁) ∧
  ∃ (Y : Type) (y : Y → E) (F : Finset (Finset Y)) (s₀ : Finset Y) (q : Fin 5 → Y) (ax : Fin 3 → Y), Five y F s₀ single q ax ∧
  (y (q 0) = A e t₀ ∧ y (q 1) = A e t₁ ∧ y (q 2) = A e t₂ ∧ y (q 3) = !₂[1, 0, 0] ∧ y (q 4) = !₂[1, e, 0]) ∧
  (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 0) = κ • f e t₀ z₀) ∧ (∃ κ : ℝ, κ ≠ 0 ∧ y (ax 1) = κ • f e t₁ z₁) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • f e t₂ z₂

variable {e t₀ t₁ t₂ z₀ z₁ z₂ : ℝ}

theorem Rel.symm {t z i y : ℝ} (h : Rel e t z i y) : Rel e i y t z := by unfold Rel at *; linarith
theorem Tri.symm {t z i j : ℝ} (h : Tri e t z i j) : Tri e t z j i := by unfold Tri at *; linarith

theorem Co.swap01 (h : Co e t₀ t₁ t₂ z₀ z₁ z₂) : Co e t₁ t₀ t₂ z₁ z₀ z₂ := by
  obtain ⟨he, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨r0, r1, r2⟩, ⟨s0, s1, s2⟩, Y, y, F, s₀, q, ax, k, ⟨y0, y1, y2, y3, y4⟩, f0, f1, f2⟩ := h
  exact ⟨he, ⟨a1, a0, a2⟩, ⟨b1, b0, b2⟩, ⟨c0.symm, c2, c1⟩, ⟨r0.symm, r2, r1⟩, ⟨s1, s0, s2.symm⟩, Y, y, F, s₀, _, _, k.perm (pat' := single) (σ := ![1, 0, 2, 3, 4]) (τ := ![1, 0, 2]) (by decide) (by decide) (by decide) (by decide), ⟨y1, y0, y2, y3, y4⟩, f1, f0, f2⟩

theorem Co.swap12 (h : Co e t₀ t₁ t₂ z₀ z₁ z₂) : Co e t₀ t₂ t₁ z₀ z₂ z₁ := by
  obtain ⟨he, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨r0, r1, r2⟩, ⟨s0, s1, s2⟩, Y, y, F, s₀, q, ax, k, ⟨y0, y1, y2, y3, y4⟩, f0, f1, f2⟩ := h
  exact ⟨he, ⟨a0, a2, a1⟩, ⟨b0, b2, b1⟩, ⟨c1, c0, c2.symm⟩, ⟨r1, r0, r2.symm⟩, ⟨s0.symm, s2, s1⟩, Y, y, F, s₀, _, _, k.perm (pat' := single) (σ := ![0, 2, 1, 3, 4]) (τ := ![0, 2, 1]) (by decide) (by decide) (by decide) (by decide), ⟨y0, y2, y1, y3, y4⟩, f0, f2, f1⟩

/-- Reflection of the third coordinate. -/
theorem Co.mirror (h : Co e t₀ t₁ t₂ z₀ z₁ z₂) : Co e (-t₀) (-t₁) (-t₂) (-z₀) (-z₁) (-z₂) := by
  obtain ⟨he, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨r0, r1, r2⟩, ⟨s0, s1, s2⟩, Y, y, F, s₀, q, ax, k, ⟨y0, y1, y2, y3, y4⟩, f0, f1, f2⟩ := h
  let y' : Y → E := fun v => !₂[y v 0, y v 1, -y v 2]
  have i : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']⟩
  have R : ∀ {t z i y : ℝ}, Rel e t z i y → Rel e (-t) (-z) (-i) (-y) := fun h => by unfold Rel at *; linarith
  have T : ∀ {t z i j : ℝ}, Tri e t z i j → Tri e (-t) (-z) (-i) (-j) := fun h => by unfold Tri at *; linarith
  have ya : ∀ {v t}, y v = A e t → y' v = A e (-t) := fun {v t} h => by simp only [y', h, A]; exact v3 (by simp) (by simp) (by simp)
  have yf : ∀ {v t z}, (∃ κ : ℝ, κ ≠ 0 ∧ y v = κ • f e t z) → ∃ κ : ℝ, κ ≠ 0 ∧ y' v = κ • f e (-t) (-z) := fun {v t z} ⟨κ, κ0, h⟩ => ⟨κ, κ0, by simp only [y', h, f, smv]; exact v3 (by simp) (by simp) (by simp; ring)⟩
  have ng : ∀ {u v : ℝ}, u ≠ v → -u ≠ -v := fun h => fun h' => h (neg_injective h')
  exact ⟨he, ⟨neg_ne_zero.2 a0, neg_ne_zero.2 a1, neg_ne_zero.2 a2⟩, ⟨neg_ne_zero.2 b0, neg_ne_zero.2 b1, neg_ne_zero.2 b2⟩, ⟨ng c0, ng c1, ng c2⟩, ⟨R r0, R r1, R r2⟩, ⟨T s0, T s1, T s2⟩, Y, y', F, s₀, q, ax, k.same i, ⟨ya y0, ya y1, ya y2, by simp [y', y3], by simp [y', y4]⟩, yf f0, yf f1, yf f2⟩

/-- Interchange of D and E. -/
theorem Co.exch (h : Co e t₀ t₁ t₂ z₀ z₁ z₂) {L : ℝ} (L0 : 0 < L) (hL : L ^ 2 = 1 + e ^ 2) : Co e (L / t₀) (L / t₁) (L / t₂) (L / z₀) (L / z₁) (L / z₂) := by
  obtain ⟨⟨e0, e4⟩, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨r0, r1, r2⟩, ⟨s0, s1, s2⟩, Y, y, F, s₀, q, ax, k, ⟨y0, y1, y2, y3, y4⟩, f0, f1, f2⟩ := h
  let y' : Y → E := fun v => !₂[(y v 0 + e * y v 1) / L, (e * y v 0 - y v 1) / L, y v 2]
  have i : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by
    rw [inner_eq, inner_eq]; simp [y']; field_simp; rw [hL]; ring⟩
  have R : ∀ {t z i y : ℝ}, t ≠ 0 → z ≠ 0 → i ≠ 0 → y ≠ 0 → Rel e t z i y → Rel e (L / t) (L / z) (L / i) (L / y) := fun {t z i y} n1 n2 n3 n4 h => by
    unfold Rel at *
    have h' : L ^ 2 + t * i + t * i * z * y - t * z - i * y + t * y + z * i + z * y = 0 := by rw [hL]; linarith
    rw [← hL]; field_simp; linear_combination L ^ 2 * h'
  have T : ∀ {t z i j : ℝ}, t ≠ 0 → z ≠ 0 → i ≠ 0 → j ≠ 0 → Tri e t z i j → Tri e (L / t) (L / z) (L / i) (L / j) := fun {t z i j} n1 n2 n3 n4 h => by
    unfold Tri at *
    have E2 : e ^ 2 = L ^ 2 - 1 := by linarith
    rw [E2] at h ⊢; field_simp; linear_combination L ^ 4 * h
  have ya : ∀ {v t}, t ≠ 0 → y v = A e t → (L / t ^ 2) • y' v = A e (L / t) := fun {v t} n h => by
    simp only [y', h, A, smv]; refine v3 ?_ ?_ ?_ <;> simp <;> field_simp
    · linarith
    · ring
  have yf : ∀ {v t z}, t ≠ 0 → z ≠ 0 → (∃ κ : ℝ, κ ≠ 0 ∧ y v = κ • f e t z) → ∃ κ : ℝ, κ ≠ 0 ∧ y' v = κ • f e (L / t) (L / z) := fun {v t z} n1 n2 ⟨κ, κ0, h⟩ => ⟨κ * (t * z / L), mul_ne_zero κ0 (div_ne_zero (mul_ne_zero n1 n2) L0.ne'), by
    simp only [y', h, f, smv]; refine v3 ?_ ?_ ?_ <;> simp <;> field_simp
    · ring
    · linear_combination (-1 : ℝ) * hL
    · ring⟩
  have ng : ∀ {u v : ℝ}, u ≠ 0 → v ≠ 0 → u ≠ v → L / u ≠ L / v := fun {u v} n1 n2 h => fun h' => h (by field_simp at h'; linarith)
  have d : ∀ {u : ℝ}, u ≠ 0 → L / u ≠ 0 := fun h => div_ne_zero L0.ne' h
  have k1 := (k.same i).perm (pat' := single) (σ := ![0, 1, 2, 4, 3]) (τ := ![0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w, k2, w5, w3⟩ := FirstTypes.rescale k1 (![L / t₀ ^ 2, L / t₁ ^ 2, L / t₂ ^ 2, 1 / L, L]) (fun n => by fin_cases n <;> simp <;> [exact ⟨L0.ne', a0⟩; exact ⟨L0.ne', a1⟩; exact ⟨L0.ne', a2⟩; exact L0.ne'; exact L0.ne'])
  refine ⟨⟨e0, e4⟩, ⟨d a0, d a1, d a2⟩, ⟨d b0, d b1, d b2⟩, ⟨ng a0 a1 c0, ng a0 a2 c1, ng a1 a2 c2⟩, ⟨R a0 b0 a1 b1 r0, R a0 b0 a2 b2 r1, R a1 b1 a2 b2 r2⟩, ⟨T a0 b0 a1 a2 s0, T a1 b1 a0 a2 s1, T a2 b2 a0 a1 s2⟩, Y, w, F, s₀, _, _, k2, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [w5]; exact ya a0 y0
  · rw [w5]; exact ya a1 y1
  · rw [w5]; exact ya a2 y2
  · rw [w5]; change (1 / L) • y' (q 4) = _; simp only [y', y4, smv]; refine v3 ?_ ?_ ?_ <;> simp <;> field_simp
    linarith
  · rw [w5]; change L • y' (q 3) = _; simp only [y', y3, smv]; refine v3 ?_ ?_ ?_ <;> simp <;> field_simp
  · rw [w3]; exact yf a0 b0 f0
  · rw [w3]; exact yf a1 b1 f1
  · rw [w3]; exact yf a2 b2 f2

/-- **Drop D and the blocker `t₀`** and prescribe its axis (064o, section 2); the second ratio is divided by `P`. -/
theorem Co.drop (h : Co e t₀ t₁ t₂ z₀ z₁ z₂) {M : ℝ} (hM : M * (1 + t₀ ^ 2) = 1 + e ^ 2 + t₀ ^ 2) (l₁ n₁ l₂ n₂ : ℝ) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hn₂ : 0 ≤ n₂)
    (e1 : -n₁ ≤ -(1 / t₀)) (e2 : -(1 / t₀) ≤ l₁) (a1 : -n₁ ≤ (1 + t₁ * t₀) / (t₁ - t₀)) (a2 : (1 + t₁ * t₀) / (t₁ - t₀) ≤ l₁) (a3 : -n₂ ≤ -t₁) (a4 : -t₁ ≤ l₂)
    (b1 : -n₁ ≤ (1 + t₂ * t₀) / (t₂ - t₀)) (b2 : (1 + t₂ * t₀) / (t₂ - t₀) ≤ l₁) (b3 : -n₂ ≤ -t₂) (b4 : -t₂ ≤ l₂)
    (f1 : -n₁ ≤ 1 / z₀) (f2 : 1 / z₀ ≤ l₁) (f3 : -n₂ ≤ M / z₀) (f4 : M / z₀ ≤ l₂)
    (c11 : n₁ * l₁ < 1) (c22 : n₂ * l₂ < M) (c12 : n₁ * l₂ < M) (c21 : n₂ * l₁ < M) : False := by
  obtain ⟨⟨e0, e4⟩, ⟨t0, -, -⟩, ⟨z0, -, -⟩, ⟨t01, t02, -⟩, -, -, Y, y, F, s₀, q, ax, k, ⟨y0, y1, y2, y3, y4⟩, ⟨κ, κ0, fa⟩, -, -⟩ := h
  have H0 : 0 < 1 + t₀ ^ 2 := by positivity
  have hN : ⟪(!₂[0, -t₀, 1] : E), !₂[0, -t₀, 1]⟫_ℝ = 1 + t₀ ^ 2 := by rw [ip3]; ring
  have h11 : ⟪(!₂[0, 1, t₀] : E), !₂[0, 1, t₀]⟫_ℝ = 1 + t₀ ^ 2 := by rw [ip3]; ring
  have h22 : ⟪(!₂[-e, 1, t₀] : E), !₂[-e, 1, t₀]⟫_ℝ = M * (1 + t₀ ^ 2) := by rw [ip3, hM]; ring
  have h12 : ⟪(!₂[0, 1, t₀] : E), !₂[-e, 1, t₀]⟫_ℝ = 1 + t₀ ^ 2 := by rw [ip3]; ring
  have bl : ∀ {i : ℝ}, t₀ ≠ i → -n₁ ≤ (1 + i * t₀) / (i - t₀) → (1 + i * t₀) / (i - t₀) ≤ l₁ → -n₂ ≤ -i → -i ≤ l₂ → Bd (!₂[0, -t₀, 1] : E) !₂[0, 1, t₀] !₂[-e, 1, t₀] l₁ n₁ l₂ n₂ (A e i) := fun {i} ne b1 b2 b3 b4 => by
    have d0 : i - t₀ ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
    unfold A
    refine slope ((1 + i * t₀) / (i - t₀)) (-i) ?_ ?_ ?_ b1 b2 b3 b4 <;> rw [ip3]
    · have := mul_ne_zero e0.ne' d0; intro h0; apply this; linarith
    · rw [ip3]; field_simp; ring
    · rw [ip3]; ring
  refine drop_bounds k (m := 3) (n := 0) (by decide) (G := {0}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨0, rfl⟩) (N := !₂[0, -t₀, 1]) (w₁ := !₂[0, 1, t₀]) (w₂ := !₂[-e, 1, t₀])
    (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inl one_ne_zero)))
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y0, A, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y0, A, ip3]; ring) (by rw [h12]; exact H0.le) l₁ n₁ l₂ n₂ hl₁ hl₂ ?_
    (by rw [hN, h11]; have := mul_lt_mul_of_pos_right c11 H0; linarith) (by rw [hN, h22]; exact mul_lt_mul_of_pos_right c22 H0) (by rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c12 (mul_pos H0 H0); linarith) (by rw [hN, h11, h22, h12]; have := mul_lt_mul_of_pos_right c21 (mul_pos H0 H0); linarith)
  rintro v (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 1)); rw [y1]; exact bl t01 a1 a2 a3 a4
    · change Bd _ _ _ _ _ _ _ (y (q 2)); rw [y2]; exact bl t02 b1 b2 b3 b4
    · exact (p0 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (q 4)); rw [y4]
      refine slope (-(1 / t₀)) 0 ?_ ?_ ?_ e1 e2 (by linarith) hl₂ <;> rw [ip3]
      · have := mul_ne_zero e0.ne' t0; intro h0; apply this; linarith
      · rw [ip3]; field_simp; ring
      · rw [ip3]; ring
  · rw [Set.mem_singleton_iff.1 hj, fa, f, smv]
    have ez : κ * 1 * 0 + κ * ((t₀ * z₀ - 1) / e) * -t₀ + κ * -((t₀ + z₀) / e) * 1 = -(κ * z₀ * (1 + t₀ ^ 2) / e) := by field_simp; ring
    refine slope (1 / z₀) (M / z₀) ?_ ?_ ?_ f1 f2 f3 f4 <;> rw [ip3]
    · rw [ez]; exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero κ0 z0) H0.ne') e0.ne')
    · rw [ip3, ez]; field_simp; ring
    · rw [ip3, ez]; field_simp; linear_combination hM

set_option maxHeartbeats 1600000 in
/-- **Drop D and the blockers `b = t₀`, `a = t₁`** and prescribe the axis of `b`; the third blocker is `-s` (064o, sections 5, 6). -/
theorem Co.three {a b s : ℝ} (h : Co e b a (-s) z₀ z₁ z₂) {Q D₁ : ℝ} (hQ : Q * (1 + b ^ 2) = 1 + e ^ 2 + b ^ 2) (hD : D₁ = (1 + e ^ 2 + a ^ 2) * (1 + a * b) - s * (1 + a ^ 2) * (b - a)) (a0 : 0 < a) (ab : a < b) (s0 : 0 < s) (D0 : 0 < D₁)
    {α β γ δ : ℝ} (α0 : 0 ≤ α) (γ0 : 0 ≤ γ) (δ0 : 0 ≤ δ) (g1 : 1 / b ≤ γ) (g2 : (1 - b * s) / (b + s) ≤ γ) (k1 : (b * s - 1) / (b + s) ≤ α) (k2 : (b - a) / (1 + a * b) ≤ α) (k3 : ((1 + e ^ 2 + a ^ 2) * (b - a) + s * (1 + a ^ 2) * (1 + a * b)) / D₁ ≤ α)
    (l1 : s ≤ β) (l2 : (b - a) / (1 + a * b) ≤ β) (l3 : ((1 + e ^ 2 + a ^ 2) * (b - a) + s * (1 + a ^ 2) * (1 + e ^ 2 + a * b)) / D₁ ≤ β) (l4 : Q / a ≤ β) (f1 : Q / z₀ ≤ β) (f2 : -(Q / z₀) ≤ δ)
    (c1 : α * γ < 1) (c2 : α * δ < Q) (c3 : β * γ < Q) (c4 : β * δ < Q) : False := by
  obtain ⟨⟨e0, e4⟩, -, ⟨z0, -, -⟩, -, -, -, Y, y, F, s₀, q, ax, k, ⟨y0, y1, y2, y3, y4⟩, fa, -, -⟩ := h
  have b0 : 0 < b := a0.trans ab
  have B0 : 0 < 1 + b ^ 2 := by positivity
  have P0 : 0 < 1 + a * b := by positivity
  have L0 : 0 < 1 + e ^ 2 + a ^ 2 := by positivity
  have d0 : 0 < b - a := by linarith
  have bs : 0 < b + s := by linarith
  have β0 : 0 < β := s0.trans_le l1
  have E2 : ⟪(!₂[0, b, -1] : E), !₂[0, b, -1]⟫_ℝ = 1 + b ^ 2 := by rw [ip3]; ring
  have E3 : ⟪(!₂[0, 1, b] : E), !₂[0, 1, b]⟫_ℝ = 1 + b ^ 2 := by rw [ip3]; ring
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (1 + b ^ 2) / (e * (1 + a * b)) := ⟨_, rfl⟩
  have ν0 : 0 < ν := by rw [hν]; positivity
  obtain ⟨g, hg⟩ : ∃ g : E, g = ν • A e a := ⟨_, rfl⟩
  have two : ∀ p : Fin 5, p ≠ 3 → p ≠ 0 → p ≠ 1 → p = 2 ∨ p = 4 := by decide
  have pE : pj g (y (q 4)) = (ν ^ 2 * (e * a * (1 + e ^ 2 + a ^ 2))) • !₂[0, a, -1] := by
    rw [hg, UnequalIntervals.pjs, y4, A, pj3, ← smul_smul]; congr 1; rw [smv]; exact v3 (by ring) (by ring) (by ring)
  have pA : pj g (y (q 2)) = (ν ^ 2 * (e * (a + s))) • !₂[e * s * (1 + a ^ 2), (1 + e ^ 2 + a ^ 2) * a - s * (1 + a ^ 2), -(1 + e ^ 2 + a ^ 2) - s * (1 + a ^ 2) * a] := by
    rw [hg, UnequalIntervals.pjs, y2, A, A, pj3, ← smul_smul]; congr 1; rw [smv]; exact v3 (by ring) (by ring) (by ring)
  have inn : ∀ p, p ≠ 3 → p ≠ 0 → p ≠ 1 → UnequalIntervals.InF !₂[1, 0, 0] !₂[0, b, -1] !₂[0, 1, b] e α β γ δ (y (q p)) ∧ UnequalIntervals.InF !₂[1, 0, 0] !₂[0, b, -1] !₂[0, 1, b] e α β γ δ (pj g (y (q p))) := fun p h1 h2 h3 => by
    have i1 : 0 < (b - a) / (1 + a * b) := by positivity
    rcases two p h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y2, A]
        exact inF' e (b + s) (1 - b * s) ((1 + s ^ 2) / e) ((1 - b * s) / (b + s)) (-s) e0.ne' bs.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by field_simp) (by field_simp; ring) (by rw [← neg_sub, neg_div]; linarith) g2 (by linarith) (by linarith)
      · rw [pA]
        have n1 : 0 < ((1 + e ^ 2 + a ^ 2) * (b - a) + s * (1 + a ^ 2) * (1 + a * b)) / D₁ := by positivity
        have n2 : 0 < ((1 + e ^ 2 + a ^ 2) * (b - a) + s * (1 + a ^ 2) * (1 + e ^ 2 + a * b)) / D₁ := by positivity
        exact inF' (ν ^ 2 * (e * (a + s))) D₁ (-((1 + e ^ 2 + a ^ 2) * (b - a) + s * (1 + a ^ 2) * (1 + a * b))) (e * s * (1 + a ^ 2)) (-(((1 + e ^ 2 + a ^ 2) * (b - a) + s * (1 + a ^ 2) * (1 + a * b)) / D₁)) (-(((1 + e ^ 2 + a ^ 2) * (b - a) + s * (1 + a ^ 2) * (1 + e ^ 2 + a * b)) / D₁)) (by positivity) D0.ne' (by rw [smv, ip3, hD]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; ring) (by linarith) (by linarith) (by linarith) (by linarith)
    · refine ⟨?_, ?_⟩
      · rw [y4]
        exact inF' e b 1 (1 / e) (1 / b) 0 e0.ne' b0.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by field_simp) (by field_simp; ring) (by have : 0 < 1 / b := (by positivity); linarith) g1 (by linarith) δ0
      · rw [pE]
        exact inF' (ν ^ 2 * (e * a * (1 + e ^ 2 + a ^ 2))) (1 + a * b) (-(b - a)) 0 (-((b - a) / (1 + a * b))) (-((b - a) / (1 + a * b))) (by positivity) P0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; ring) (by linarith) (by linarith) (by linarith) (by linarith)
  have sgn : ∀ p s', p ≠ 3 → p ≠ 0 → p ≠ 1 → s' ≠ 3 → s' ≠ 0 → s' ≠ 1 → p < s' → 0 < ⟪pj g (y (q p)), !₂[0, b, -1]⟫_ℝ * ⟪pj g (y (q s')), !₂[0, b, -1]⟫_ℝ * ⟪pj g (y (q p)), y (q s')⟫_ℝ := fun p' s' h1 h2 h3 r1 r2 r3 pr => by
    rcases two p' h1 h2 h3 with rfl | rfl <;> rcases two s' r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pA, pE, y4]; simp only [smv, ip3]
      have i3 : 0 < (ν ^ 2) ^ 3 * (e * (a + s)) ^ 2 * (e * a * (1 + e ^ 2 + a ^ 2)) * D₁ * (1 + a * b) * (e * a * (1 + e ^ 2 + a ^ 2)) := by positivity
      rw [hD] at i3
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have sσ : 1 + e / (1 + b ^ 2) * e = Q := by field_simp; linarith
  have st : 1 - e / (1 + b ^ 2) * ((1 + a ^ 2) * ν) = a * (b - a) / (1 + a * b) := by rw [hν]; field_simp; ring
  have Q0 : 0 < Q := by rw [← sσ]; positivity
  have st0 : 0 < a * (b - a) / (1 + a * b) := by positivity
  refine UnequalIntervals.unequal k (m := 3) (n := 0) (o := 1) (by decide) (by decide) (by decide) (j := 0) (by decide) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl b0.ne'))) (nz (Or.inr (Or.inl one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1 + b ^ 2) (γ₃ := 1 / ν) one_ne_zero B0.ne' (by positivity) (s := e / (1 + b ^ 2)) (t := (1 + a ^ 2) * ν) (h := (b - a) / (1 + a * b)) (by rw [y3, one_smul]) ?_ (g := g) ?_ (by rw [y1, hg, smul_smul, one_div_mul_cancel ν0.ne', one_smul]) ?_ (by positivity) (by positivity) (by positivity) (by linarith) α0 γ0 δ0 ?_ ?_ ?_ ?_ ?_
    (f e b z₀) fa ?_ (Or.inr ⟨?_, ?_, ?_⟩) inn sgn
  · rw [y0, A, smv, ad3, smv]; refine v3 ?_ ?_ ?_
    · ring
    · field_simp; ring
    · field_simp; ring
  · rw [hg, A, smv, smv, smv, ad3, ad3, hν]; refine v3 ?_ ?_ ?_
    · ring
    · field_simp; ring
    · field_simp; ring
  · rw [E3, ip3]; field_simp; ring
  · rw [sσ, st]
    have := mul_le_mul_of_nonneg_right l4 st0.le
    have e1 : Q / a * (a * (b - a) / (1 + a * b)) = (b - a) / (1 + a * b) * Q := by field_simp
    rw [e1] at this; exact this
  · rw [E2, E3]; have := mul_lt_mul_of_pos_right c1 B0; linarith
  · rw [E2, E3, sσ]; exact mul_lt_mul_of_pos_right c2 B0
  · rw [E2, E3, sσ]; exact mul_lt_mul_of_pos_right c3 B0
  · rw [E2, E3, sσ]; exact mul_lt_mul_of_pos_right c4 B0
  · have e1 : ⟪f e b z₀, !₂[0, b, -1]⟫_ℝ = z₀ * (1 + b ^ 2) / e := by rw [f, ip3]; field_simp; ring
    rw [e1]; exact div_ne_zero (mul_ne_zero z0 B0.ne') e0.ne'
  · rw [f, ip3, ip3]; field_simp; ring
  all_goals
    have e1 : ⟪f e b z₀, !₂[0, b, -1]⟫_ℝ = z₀ * (1 + b ^ 2) / e := by rw [f, ip3]; field_simp; ring
    have e2 : (⟪f e b z₀, !₂[0, 1, b]⟫_ℝ - e * ⟪f e b z₀, !₂[1, 0, 0]⟫_ℝ) * (z₀ * (1 + b ^ 2) / e) = -(Q / z₀) * (z₀ * (1 + b ^ 2) / e) ^ 2 := by rw [f, ip3, ip3]; field_simp; linear_combination hQ
    rw [e1, e2]
  · have := mul_le_mul_of_nonneg_right f1 (sq_nonneg (z₀ * (1 + b ^ 2) / e)); linarith
  · exact mul_le_mul_of_nonneg_right f2 (sq_nonneg _)

end ConicBlockers
