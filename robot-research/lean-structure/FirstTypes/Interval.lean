import FirstTypes.One

/-! # The common interval test (064ze, section 5; 064zc, section 4) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools

namespace FirstTypes

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V}

/-- A prescribed vector `(a, b, c)` projects into both intervals, directly and over the third centre. -/
structure Ok (u v g M Q a b c : ℝ) : Prop where
  c0 : 0 < c
  i1 : -M * c ≤ b
  i2 : b ≤ Q * c
  j1 : -M * (1 + u ^ 2) * c ≤ b - u * a
  j2 : b - u * a ≤ Q * c
  t0 : 0 < (1 + v ^ 2) * c - g * a - g * v * b
  k1 : -M * ((1 + v ^ 2) * c - g * a - g * v * b) ≤ (1 + g ^ 2) * b - v * a - v * g * c
  k2 : (1 + g ^ 2) * b - v * a - v * g * c ≤ Q * ((1 + v ^ 2) * c - g * a - g * v * b)
  l1 : -M * (1 + u ^ 2) * ((1 + v ^ 2) * c - g * a - g * v * b) ≤ (1 + g ^ 2 + u * v) * b - (v + u * (v ^ 2 + g ^ 2)) * a - (v - u) * g * c
  l2 : (1 + g ^ 2 + u * v) * b - (v + u * (v ^ 2 + g ^ 2)) * a - (v - u) * g * c ≤ Q * ((1 + v ^ 2) * c - g * a - g * v * b)

theorem smv (r a b c : ℝ) : r • (!₂[a, b, c] : E) = !₂[r * a, r * b, r * c] := by ext i; fin_cases i <;> simp

theorem pj3 (a b c a' b' c' : ℝ) : pj (!₂[a, b, c] : E) !₂[a', b', c'] = !₂[(a * a + b * b + c * c) * a' - (a * a' + b * b' + c * c') * a, (a * a + b * b + c * c) * b' - (a * a' + b * b' + c * c') * b, (a * a + b * b + c * c) * c' - (a * a' + b * b' + c * c') * c] := by
  unfold pj; rw [ip3, ip3]; ext i; fin_cases i <;> simp

theorem mem1 {M Q a b c : ℝ} (a0 : a = 0) (c0 : 0 < c) (h1 : -M * c ≤ b) (h2 : b ≤ Q * c) : (!₂[a, b, c] : E) ∈ Cone !₂[0, 0, 1] !₂[0, 1, 0] (-M) Q :=
  ⟨c, b / c, c0, (le_div_iff₀ c0).2 h1, (div_le_iff₀ c0).2 h2, by ext i; fin_cases i <;> simp [a0]; field_simp⟩

theorem mem2 {u M Q a b c : ℝ} (a0 : a = -(u * b)) (c0 : 0 < c) (h1 : -M * c ≤ b) (h2 : (1 + u ^ 2) * b ≤ Q * c) : (!₂[a, b, c] : E) ∈ Cone !₂[0, 0, 1] !₂[-u, 1, 0] (-M) (Q / (1 + u ^ 2)) := by
  have H0 : 0 < 1 + u ^ 2 := by positivity
  exact ⟨c, b / c, c0, (le_div_iff₀ c0).2 h1, by rw [div_le_div_iff₀ c0 H0]; linarith, by ext i; fin_cases i <;> simp [a0]; all_goals field_simp⟩

/-- **The interval test.**  Centres `(1,0,0)`, `(1,u,0)`, `(1,v,g)`; intervals `[-M, Q]`, `[-M, Q/h]`, `h = 1+u²`. -/
theorem interval (k : Five x F t₀ single z ax) {m n o : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    {u v g M Q : ℝ} (ym : x (z m) = !₂[1, 0, 0]) (yn : x (z n) = !₂[1, u, 0]) (yo : x (z o) = !₂[1, v, g]) (M0 : 0 ≤ M) (Q0 : 0 ≤ Q) (MQ : M * Q < 1)
    (s₁ s₂ : ℝ) (e1 : s₁ * v = -g) (s11 : -M ≤ s₁) (s12 : s₁ ≤ Q) (e2 : s₂ * (v - u) = -g) (s21 : -M ≤ s₂) (s22 : (1 + u ^ 2) * s₂ ≤ Q)
    (P0 : ∀ q, -M ≤ q → q ≤ Q → 0 < 1 + v ^ 2 - v * g * q) (W0 : ∀ q, -M ≤ q → (1 + u ^ 2) * q ≤ Q → 0 < 1 + v ^ 2 - g * (v - u) * q)
    (W1 : ∀ q, -M ≤ q → (1 + u ^ 2) * q ≤ Q → -M * (1 + v ^ 2 - g * (v - u) * q) ≤ (1 + g ^ 2 + u * v) * q - v * g ∧ (1 + g ^ 2 + u * v) * q - v * g ≤ Q * (1 + v ^ 2 - g * (v - u) * q))
    (P1 : ∀ q, -M ≤ q → q ≤ Q → -M * (1 + u ^ 2) * (1 + v ^ 2 - v * g * q) ≤ (1 + g ^ 2 + u * v) * q - g * (v - u) ∧ (1 + g ^ 2 + u * v) * q - g * (v - u) ≤ Q * (1 + v ^ 2 - v * g * q))
    (r : ℝ) (r1 : -M ≤ r) (hf : (r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ x (ax j) = κ • !₂[0, r, 1]) ∨ ((1 + u ^ 2) * r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ x (ax j) = κ • !₂[-(u * r), r, 1]))
    (ε α β γ : Fin 5 → ℝ) (e0 : ∀ p, ε p ≠ 0) (ev : ∀ p, p ≠ m → p ≠ n → p ≠ o → ε p • x (z p) = !₂[α p, β p, γ p]) (ok : ∀ p, p ≠ m → p ≠ n → p ≠ o → Ok u v g M Q (α p) (β p) (γ p))
    (pos : ∀ p q, p ≠ m → p ≠ n → p ≠ o → q ≠ m → q ≠ n → q ≠ o → p < q → 0 < (1 + v ^ 2 + g ^ 2) * (α p * α q + β p * β q + γ p * γ q) - (α p + v * β p + g * γ p) * (α q + v * β q + g * γ q)) : False := by
  have H0 : 0 < 1 + u ^ 2 := by positivity
  have QH : Q / (1 + u ^ 2) ≤ Q := div_le_self Q0 (by have := sq_nonneg u; linarith)
  have lo : ∀ b c : ℝ, 0 < c → -M * (1 + u ^ 2) * c ≤ b → -M * ((1 + u ^ 2) * c) ≤ b := fun b c _ h => by linarith
  have fv : ∃ f : E, (∃ κ : ℝ, κ ≠ 0 ∧ x (ax j) = κ • f) ∧ (f ∈ Cone !₂[0, 0, 1] !₂[0, 1, 0] (-M) Q ∨ f ∈ Cone !₂[0, 0, 1] !₂[-u, 1, 0] (-M) (Q / (1 + u ^ 2))) := by
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, h2, Or.inl (mem1 rfl one_pos (by linarith) (by linarith))⟩
    · exact ⟨_, h2, Or.inr (mem2 rfl one_pos (by linarith) (by linarith))⟩
  obtain ⟨f, f1, f2⟩ := fv
  refine drop_three k mn mo no hj (Cone !₂[0, 0, 1] !₂[0, 1, 0] (-M) Q) (Cone !₂[0, 0, 1] !₂[-u, 1, 0] (-M) (Q / (1 + u ^ 2))) Cone.smul Cone.smul Cone.add Cone.add
    (by rw [ym]; exact Cone.perp (by rw [ip3]; ring) (by rw [ip3]; ring)) (by rw [yn]; exact Cone.perp (by rw [ip3]; ring) (by rw [ip3]; ring))
    (Cone.pos (by rw [ip3]; ring) (by linarith) Q0 (by rw [ip3, ip3]; linarith)) (Cone.pos (by rw [ip3]; ring) (by linarith) (by positivity) (by
      rw [ip3, ip3, show -M * (Q / (1 + u ^ 2)) * (-u * -u + 1 * 1 + 0 * 0) = -(M * Q) by field_simp; ring]; linarith))
    ?_ ?_ ?_ ?_ !₂[0, 0, 1] !₂[0, s₁, 1] !₂[-(u * s₂), s₂, 1] ⟨mem1 rfl one_pos (by linarith) (by linarith), mem2 (by ring) one_pos (by linarith) (by linarith)⟩ ⟨mem1 rfl one_pos (by linarith) (by linarith), by rw [yo, ip3]; linarith⟩
    ⟨mem2 rfl one_pos (by linarith) (by linarith), by rw [yo, ip3]; linarith⟩ f f1 f2 ε e0 (fun p p1 p2 p3 => ?_) (fun p q p1 p2 p3 q1 q2 q3 pq => ?_)
  · rintro _ ⟨κ, q, hκ, q1, q2, rfl⟩
    rw [yn, smv, show (!₂[(0:ℝ), 0, 1] : E) + !₂[q * 0, q * 1, q * 0] = !₂[0, q, 1] by ext i; fin_cases i <;> simp, smv, pj3]
    exact mem2 (by ring) (by have := mul_pos hκ H0; linarith) (by have := mul_le_mul_of_nonneg_left q1 hκ.le; have := mul_nonneg (mul_nonneg hκ.le M0) (sq_nonneg u); linarith) (by have := mul_le_mul_of_nonneg_left q2 (mul_pos hκ H0).le; linarith)
  · rintro _ ⟨κ, q, hκ, q1, q2, rfl⟩
    rw [ym, smv, show (!₂[(0:ℝ), 0, 1] : E) + !₂[q * -u, q * 1, q * 0] = !₂[-(u * q), q, 1] by ext i; fin_cases i <;> simp; ring, smv, pj3]
    exact mem1 (by ring) (by linarith) (by have := mul_le_mul_of_nonneg_left q1 hκ.le; linarith) (by have := mul_le_mul_of_nonneg_left (q2.trans QH) hκ.le; linarith)
  · rintro _ ⟨κ, q, hκ, q1, q2, rfl⟩
    have w0 := mul_pos hκ (P0 q q1 q2); obtain ⟨w1, w2⟩ := P1 q q1 q2
    have w1 := mul_le_mul_of_nonneg_left w1 hκ.le; have w2 := mul_le_mul_of_nonneg_left w2 hκ.le
    rw [yn, yo, smv, show (!₂[(0:ℝ), 0, 1] : E) + !₂[q * 0, q * 1, q * 0] = !₂[0, q, 1] by ext i; fin_cases i <;> simp, smv, pj3, pj3]
    exact mem2 (by ring) (by have := mul_pos w0 H0; linarith) (by linarith) (by have := mul_le_mul_of_nonneg_left w2 H0.le; linarith)
  · rintro _ ⟨κ, q, hκ, q1, q2, rfl⟩
    have q2 : (1 + u ^ 2) * q ≤ Q := by rw [le_div_iff₀ H0] at q2; linarith
    have w0 := mul_pos hκ (W0 q q1 q2); obtain ⟨w1, w2⟩ := W1 q q1 q2
    have w1 := mul_le_mul_of_nonneg_left w1 hκ.le; have w2 := mul_le_mul_of_nonneg_left w2 hκ.le
    rw [ym, yo, smv, show (!₂[(0:ℝ), 0, 1] : E) + !₂[q * -u, q * 1, q * 0] = !₂[-(u * q), q, 1] by ext i; fin_cases i <;> simp; ring, smv, pj3, pj3]
    exact mem1 (by ring) (by linarith) (by linarith) (by linarith)
  · obtain ⟨c0, i1, i2, j1, j2, t0, k1, k2, l1, l2⟩ := ok p p1 p2 p3
    rw [ev p p1 p2 p3, ym, yn, yo]
    simp only [pj3]
    refine ⟨mem1 (by ring) (by linarith) (by linarith) (by linarith), mem2 (by ring) (by have := mul_pos c0 H0; linarith) (by linarith) (by have := mul_le_mul_of_nonneg_left j2 H0.le; linarith), mem1 (by ring) (by linarith) (by linarith) (by linarith), mem2 (by ring) (by have := mul_pos t0 H0; linarith) (by linarith) (by have := mul_le_mul_of_nonneg_left l2 H0.le; linarith)⟩
  · have h := pos p q p1 p2 p3 q1 q2 q3 pq
    have e : ∀ w : E, ε p * ε q * (⟪w, w⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪w, x (z p)⟫_ℝ * ⟪w, x (z q)⟫_ℝ) = ⟪w, w⟫_ℝ * ⟪ε p • x (z p), ε q • x (z q)⟫_ℝ - ⟪w, ε p • x (z p)⟫_ℝ * ⟪w, ε q • x (z q)⟫_ℝ := fun w => by
      simp only [real_inner_smul_left, real_inner_smul_right]; ring
    rw [e, ev p p1 p2 p3, ev q q1 q2 q3, yo, ip3, ip3, ip3, ip3]; linarith

end FirstTypes
