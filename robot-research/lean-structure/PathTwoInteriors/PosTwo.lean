import PathTwoInteriors.PosOne

/-! # Type 14 with `T > 0`: interval tests for `n < 0` (064zy1 §1, 2) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers UnequalIntervals

namespace PathTwoInteriors

/-- 064zu with two remaining selections. -/
theorem tri {V' : Type} {y : V' → E} {F : Finset (Finset V')} {t₀ : Finset V'} {q' : Fin 5 → V'} {ax : Fin 3 → V'} (k : Five y F t₀ single q' ax) {m n o p₁ p₂ : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    (two : ∀ p, p ≠ m → p ≠ n → p ≠ o → p = p₁ ∨ p = p₂) {e₁ e₂ e₃ : E} (e10 : e₁ ≠ 0) (e20 : e₂ ≠ 0) (e30 : e₃ ≠ 0) (o12 : ⟪e₁, e₂⟫_ℝ = 0) (o13 : ⟪e₁, e₃⟫_ℝ = 0) (o23 : ⟪e₂, e₃⟫_ℝ = 0)
    {γ₁ γ₂ γ₃ s t h σ a b c d : ℝ} (g1 : γ₁ ≠ 0) (g2 : γ₂ ≠ 0) (g3 : γ₃ ≠ 0) (hA : y (q' m) = γ₁ • e₁) (hD : y (q' n) = γ₂ • (e₁ + s • e₃)) {g : E} (gd : g = t • e₁ + h • e₂ + e₃) (hG : y (q' o) = γ₃ • g)
    (hσ : σ * ⟪e₁, e₁⟫_ℝ = s * ⟪e₃, e₃⟫_ℝ) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (h0 : 0 ≤ h) (st : s * t < 1) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (hb : h * (1 + s * σ) ≤ b * (1 - s * t))
    (ac : a * c * ⟪e₂, e₂⟫_ℝ < ⟪e₃, e₃⟫_ℝ) (ad : a * d * ⟪e₂, e₂⟫_ℝ < (1 + s * σ) * ⟪e₃, e₃⟫_ℝ) (bc : b * c * ⟪e₂, e₂⟫_ℝ < (1 + s * σ) * ⟪e₃, e₃⟫_ℝ) (bd : b * d * ⟪e₂, e₂⟫_ℝ < (1 + s * σ) * ⟪e₃, e₃⟫_ℝ)
    (f : E) (hf : ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • f) (f2 : ⟪f, e₂⟫_ℝ ≠ 0)
    (fK : (⟪f, e₁⟫_ℝ = 0 ∧ -a * ⟪f, e₂⟫_ℝ ^ 2 ≤ ⟪f, e₃⟫_ℝ * ⟪f, e₂⟫_ℝ ∧ ⟪f, e₃⟫_ℝ * ⟪f, e₂⟫_ℝ ≤ c * ⟪f, e₂⟫_ℝ ^ 2) ∨
      (⟪f, e₁⟫_ℝ + s * ⟪f, e₃⟫_ℝ = 0 ∧ -b * ⟪f, e₂⟫_ℝ ^ 2 ≤ (⟪f, e₃⟫_ℝ - σ * ⟪f, e₁⟫_ℝ) * ⟪f, e₂⟫_ℝ ∧ (⟪f, e₃⟫_ℝ - σ * ⟪f, e₁⟫_ℝ) * ⟪f, e₂⟫_ℝ ≤ d * ⟪f, e₂⟫_ℝ ^ 2))
    (i1 : InF e₁ e₂ e₃ σ a b c d (y (q' p₁))) (i2 : InF e₁ e₂ e₃ σ a b c d (y (q' p₂))) (i3 : InF e₁ e₂ e₃ σ a b c d (pj g (y (q' p₁)))) (i4 : InF e₁ e₂ e₃ σ a b c d (pj g (y (q' p₂))))
    (pos : 0 < ⟪pj g (y (q' p₁)), e₂⟫_ℝ * ⟪pj g (y (q' p₂)), e₂⟫_ℝ * ⟪pj g (y (q' p₁)), y (q' p₂)⟫_ℝ) : False := by
  have sy : ∀ v w : E, ⟪pj g v, w⟫_ℝ = ⟪pj g w, v⟫_ℝ := fun v w => by
    unfold pj; rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm v w]; ring
  refine unequal k mn mo no hj e10 e20 e30 o12 o13 o23 g1 g2 g3 hA hD gd hG hσ s0 t0 h0 st a0 c0 d0 hb ac ad bc bd f hf f2 fK ?_ ?_
  · intro p h1 h2 h3
    rcases two p h1 h2 h3 with rfl | rfl
    exacts [⟨i1, i3⟩, ⟨i2, i4⟩]
  · intro p r h1 h2 h3 r1 r2 r3 pr
    rcases two p h1 h2 h3 with rfl | rfl <;> rcases two r r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · exact pos
    · rw [sy (y (q' p)) (y (q' r)), mul_comm ⟪pj g (y (q' p)), e₂⟫_ℝ]; exact pos
    · exact (lt_irrefl _ pr).elim

/-- Every slope is at most zero. -/
def Neg3 (e₁ e₂ e₃ : E) (σ : ℝ) (v : E) : Prop := ⟪v, e₂⟫_ℝ ≠ 0 ∧ ⟪v, e₃⟫_ℝ * ⟪v, e₂⟫_ℝ ≤ 0 ∧ (⟪v, e₃⟫_ℝ - σ * ⟪v, e₁⟫_ℝ) * ⟪v, e₂⟫_ℝ ≤ 0

/-- 064zu when all slopes are at most zero. -/
theorem triNeg {V' : Type} {y : V' → E} {F : Finset (Finset V')} {t₀ : Finset V'} {q' : Fin 5 → V'} {ax : Fin 3 → V'} (k : Five y F t₀ single q' ax) {m n o p₁ p₂ : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    (two : ∀ p, p ≠ m → p ≠ n → p ≠ o → p = p₁ ∨ p = p₂) {e₁ e₂ e₃ : E} (e10 : e₁ ≠ 0) (e20 : e₂ ≠ 0) (e30 : e₃ ≠ 0) (o12 : ⟪e₁, e₂⟫_ℝ = 0) (o13 : ⟪e₁, e₃⟫_ℝ = 0) (o23 : ⟪e₂, e₃⟫_ℝ = 0)
    {γ₁ γ₂ γ₃ s t h σ : ℝ} (g1 : γ₁ ≠ 0) (g2 : γ₂ ≠ 0) (g3 : γ₃ ≠ 0) (hA : y (q' m) = γ₁ • e₁) (hD : y (q' n) = γ₂ • (e₁ + s • e₃)) {g : E} (gd : g = t • e₁ + h • e₂ + e₃) (hG : y (q' o) = γ₃ • g)
    (hσ : σ * ⟪e₁, e₁⟫_ℝ = s * ⟪e₃, e₃⟫_ℝ) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (h0 : 0 ≤ h) (st : s * t < 1)
    (f : E) (hf : ∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • f) (f0 : Neg3 e₁ e₂ e₃ σ f) (fK : ⟪f, e₁⟫_ℝ = 0 ∨ ⟪f, e₁⟫_ℝ + s * ⟪f, e₃⟫_ℝ = 0)
    (i1 : Neg3 e₁ e₂ e₃ σ (y (q' p₁))) (i2 : Neg3 e₁ e₂ e₃ σ (y (q' p₂))) (i3 : Neg3 e₁ e₂ e₃ σ (pj g (y (q' p₁)))) (i4 : Neg3 e₁ e₂ e₃ σ (pj g (y (q' p₂))))
    (pos : 0 < ⟪pj g (y (q' p₁)), e₂⟫_ℝ * ⟪pj g (y (q' p₂)), e₂⟫_ℝ * ⟪pj g (y (q' p₁)), y (q' p₂)⟫_ℝ) : False := by
  have E1 : 0 < ⟪e₁, e₁⟫_ℝ := real_inner_self_pos.2 e10
  have E3 : 0 < ⟪e₃, e₃⟫_ℝ := real_inner_self_pos.2 e30
  have σ0 : 0 ≤ σ := by
    by_contra c; push Not at c
    have := mul_neg_of_neg_of_pos c E1; have := mul_nonneg s0 E3.le; linarith
  have B0 : 0 < (1 + s * σ) * ⟪e₃, e₃⟫_ℝ := by positivity
  let A : E → ℝ := fun v => |⟪v, e₃⟫_ℝ / ⟪v, e₂⟫_ℝ| + |(⟪v, e₃⟫_ℝ - σ * ⟪v, e₁⟫_ℝ) / ⟪v, e₂⟫_ℝ|
  have Ap : ∀ v, 0 ≤ A v := fun v => by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = A f + A (y (q' p₁)) + A (y (q' p₂)) + A (pj g (y (q' p₁))) + A (pj g (y (q' p₂))) + |h * (1 + s * σ) / (1 - s * t)| := ⟨_, rfl⟩
  have n1 := Ap f; have n2 := Ap (y (q' p₁)); have n3 := Ap (y (q' p₂)); have n4 := Ap (pj g (y (q' p₁))); have n5 := Ap (pj g (y (q' p₂))); have n6 := abs_nonneg (h * (1 + s * σ) / (1 - s * t))
  have lo : ∀ x β : ℝ, β ≠ 0 → |x / β| ≤ S → -S * β ^ 2 ≤ x * β := fun x β hβ hx => by
    have l1 := neg_abs_le (x / β)
    have l2 := mul_le_mul_of_nonneg_right (by linarith : -S ≤ x / β) (sq_nonneg β)
    have l3 : x / β * β ^ 2 = x * β := by field_simp
    linarith
  have mk : ∀ v, Neg3 e₁ e₂ e₃ σ v → A v ≤ S → InF e₁ e₂ e₃ σ S S 0 0 v := fun v hv hA => by
    obtain ⟨v1, v2, v3⟩ := hv
    have a1 := abs_nonneg (⟪v, e₃⟫_ℝ / ⟪v, e₂⟫_ℝ); have a2 := abs_nonneg ((⟪v, e₃⟫_ℝ - σ * ⟪v, e₁⟫_ℝ) / ⟪v, e₂⟫_ℝ)
    have hA' : |⟪v, e₃⟫_ℝ / ⟪v, e₂⟫_ℝ| + |(⟪v, e₃⟫_ℝ - σ * ⟪v, e₁⟫_ℝ) / ⟪v, e₂⟫_ℝ| ≤ S := hA
    exact ⟨v1, lo _ _ v1 (by linarith), by linarith, lo _ _ v1 (by linarith), by linarith⟩
  have If := mk f f0 (by linarith)
  have st' : 0 < 1 - s * t := by linarith
  refine tri k mn mo no hj two e10 e20 e30 o12 o13 o23 g1 g2 g3 hA hD gd hG hσ s0 t0 h0 st (a := S) (b := S) (c := 0) (d := 0) (by linarith) le_rfl le_rfl ?_ (by rw [mul_zero, zero_mul]; exact E3) (by rw [mul_zero, zero_mul]; exact B0) (by rw [mul_zero, zero_mul]; exact B0) (by rw [mul_zero, zero_mul]; exact B0) f hf f0.1 ?_ (mk _ i1 (by linarith)) (mk _ i2 (by linarith)) (mk _ i3 (by linarith)) (mk _ i4 (by linarith)) pos
  · rw [← div_le_iff₀ st']; have := le_abs_self (h * (1 + s * σ) / (1 - s * t)); linarith
  · rcases fK with c | c
    · exact Or.inl ⟨c, If.2.1, If.2.2.1⟩
    · exact Or.inr ⟨c, If.2.2.2.1, If.2.2.2.2⟩

variable {b R u a T n t M L Z w g X Δ J q j V W e : ℝ}

/-- `D` is a multiple of `A + c (0, 1, -u)`, and the projection of `A` to its plane. -/
theorem Co.proj (m : Co R u a T n t M L Z w g X Δ J q j V W e) (hR : R = b ^ 2) (Δ0 : Δ ≠ 0) {c : ℝ} (hc : c * J = M * n - w) :
    pj !₂[b * (t - n), b ^ 2 * t + n, 1] !₂[b * T, u, 1] = ((J / Δ) ^ 2 * c) • !₂[c * L * (b * T), c * L * u - Z, c * L + Z * u] := by
  obtain ⟨r, hr⟩ : ∃ r, r = J / Δ := ⟨_, rfl⟩
  have rΔ : r * Δ = J := by rw [hr]; field_simp
  have j' := m.id1.2.2.2.2.2.1; rw [← m.ht] at j'
  have hD : (!₂[b * (t - n), b ^ 2 * t + n, 1] : E) = r • !₂[b * T, u + c, 1 - c * u] := by
    rw [smv]; refine v3 ?_ ?_ ?_ <;> refine mul_right_cancel₀ Δ0 ?_
    · have h1 := m.ht; have h2 := m.hΔ; have h3 := m.hX; have h4 := m.hg; have h5 := m.hw; have h6 := m.hM; have h7 := m.hJ
      have : b * (t - n) * Δ = b * (T * J) := by rw [h7, h6]; rw [h3, h4] at h1; rw [h5] at h2; linear_combination b * h1 - b * n * h2
      rw [this]; linear_combination (-(b * T)) * rΔ
    · rw [← hR]; have : (u + c) * J = j := by
        have : (u + c) * J = u * J + c * J := by ring
        rw [this, hc, m.hJ, m.hj, m.hL, m.hw]; ring
      linear_combination j' - this - (u + c) * rΔ
    · have : (1 - c * u) * J = Δ := by
        have : (1 - c * u) * J = J - u * (c * J) := by ring
        rw [this, hc, m.hJ, m.hΔ]; ring
      linear_combination (-1 : ℝ) * this - (1 - c * u) * rΔ
  rw [hD, pjs, UnequalIntervals.pj3, ← hr, ← smul_smul]; congr 1; rw [smv, m.hZ, m.hL, hR]; exact v3 (by ring) (by ring) (by ring)

theorem pjC (b t n : ℝ) : pj !₂[b * (t - n), b ^ 2 * t + n, 1] !₂[1, b, 0] = !₂[1 + (b ^ 2 * t + n) * (1 + b ^ 2) * n, b * (1 - (1 + b ^ 2) * (t - n) * n), -(b * ((1 + b ^ 2) * t))] := by
  rw [UnequalIntervals.pj3]; exact v3 (by ring) (by ring) (by ring)

theorem ng (v : E) : pj (-v) = pj v := by funext x; have := pjs (-1) v x; rw [neg_one_smul] at this; rw [this]; norm_num

set_option maxHeartbeats 1000000 in
/-- **Drop `B, E, D`** (064zy1 §1, negative `J`). -/
theorem Pa.bed (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (n0 : n < 0) (Δ0 : 0 < Δ) (J0 : J < 0) (k1 : M * (-n * T * -J) < Δ) (k2 : R * T ^ 2 * -J < L * Δ) : False := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have Z0 : 0 < Z := by linarith
  have a0 : 0 < a := by linarith
  have p0 : 0 < -n := by linarith
  have Y0 : 0 < -J := by linarith
  have hM : M = 1 + b ^ 2 := by rw [m.hM, hR]
  obtain ⟨c, hc⟩ : ∃ c, c * J = M * n - w := ⟨_, div_mul_cancel₀ _ J0.ne⟩
  have pA := m.proj hR Δ0.ne' hc
  obtain ⟨hb, -, -, -, -, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, fB, -⟩ := h
  have uJ : u * (M * n - w) - J = -Δ := by rw [m.hJ, m.hΔ]; ring
  have i1 : 0 < c * L * u - Z := by
    refine pos_of_mul_pos_left (b := -J) ?_ Y0.le
    have e1 : (c * L * u - Z) * -J = L * Δ - (Z - L) * -J := by linear_combination (-(L * u)) * hc + (-L) * uJ
    have e2 : Z - L = R * T ^ 2 := by rw [m.hZ]; ring
    rw [e1, e2]; linarith
  have c0 : 0 < c := by
    by_contra cc; push Not at cc
    have := mul_nonneg (by linarith : 0 ≤ -c) (mul_pos L0 u0).le; linarith
  have TJ : (t - n) * Δ = T * J := by
    rw [m.hJ]; have h1 := m.ht; have h2 := m.hΔ; rw [m.hX, m.hg] at h1; rw [m.hw] at h2; have h3 := m.hM; linear_combination h1 - n * h2 - (T * n * u) * h3
  have tn : t - n < 0 := by
    by_contra cc; push Not at cc; have := mul_nonneg cc Δ0.le; have := mul_pos T0 Y0; linarith
  have jΔ : (b ^ 2 * t + n) * Δ = j := by have := m.id1.2.2.2.2.2.1; rw [← m.ht] at this; rw [← hR]; linarith
  have t0 : t < 0 := by linarith
  have h0 : b ^ 2 * t + n < 0 := by have : 0 < b ^ 2 * -t := mul_pos (by positivity) (by linarith)
                                    linarith
  have key : M * (-n * (n - t)) < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le
    have : M * (-n * (n - t)) * Δ = M * (-n * T * -J) := by linear_combination (M * n) * TJ
    rw [this]; linarith
  have key2 : 0 < 1 - M * (t - n) * n := by linarith
  have pos1 : 0 < (J / Δ) ^ 2 * c := by have : J / Δ ≠ 0 := div_ne_zero J0.ne Δ0.ne'
                                        positivity
  obtain ⟨r, hr⟩ : ∃ r, r = (J / Δ) ^ 2 * c := ⟨_, rfl⟩
  rw [← hr] at pA pos1
  have gd : -(!₂[b * (t - n), b ^ 2 * t + n, 1] : E) = (b * (n - t)) • !₂[1, 0, 0] + (-(b ^ 2 * t + n)) • !₂[0, 1, 0] + !₂[0, 0, -1] := by ext i; fin_cases i <;> simp <;> ring
  refine triNeg k (m := 1) (n := 4) (o := 3) (p₁ := 0) (p₂ := 2) (by decide) (by decide) (by decide) (j := 1) (by decide) (by decide) (e₁ := !₂[1, 0, 0]) (e₂ := !₂[0, 1, 0]) (e₃ := !₂[0, 0, -1]) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr (by norm_num)))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := -1) (s := b * -n) (t := b * (n - t)) (h := -(b ^ 2 * t + n)) (σ := b * -n) one_ne_zero one_ne_zero (by norm_num) (by rw [y1, one_smul]) ?_ gd (by rw [y3]; simp) (by rw [ip3, ip3]; ring) (by positivity) (mul_nonneg hb.le (by linarith)) (by linarith) ?_ !₂[0, a, 1] fB ?_ (Or.inl (by rw [ip3]; ring)) ?_ ?_ ?_ ?_ ?_
  · rw [y4]; ext i; fin_cases i <;> simp
  · have : b * -n * (b * (n - t)) = R * (-n * (n - t)) := by rw [hR]; ring
    have : R * (-n * (n - t)) ≤ M * (-n * (n - t)) := mul_le_mul_of_nonneg_right (by rw [m.hM]; linarith) (mul_nonneg p0.le (by linarith))
    linarith
  · refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply a0.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; linarith
  · rw [y0]; refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply u0.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; have : 0 < b * -n * (b * T) * u := by positivity
      linarith
  · rw [y2]; refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply hb.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; have : 0 < b * -n * b := by positivity
      linarith
  · rw [y0, ng, pA, smv]; have i2 : 0 < r * (c * L * u - Z) := by positivity
    have i3 : 0 < r * (c * L + Z * u) := by positivity
    have i4 : 0 < r * (c * L * (b * T)) := by positivity
    have i5 : 0 < r * (c * L + Z * u) * (r * (c * L * u - Z)) := by positivity
    have i6 : 0 < b * -n * (r * (c * L * (b * T))) * (r * (c * L * u - Z)) := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply i2.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; linarith
  · rw [y2, ng, pjC, ← hM]; have i2 : 0 < b * (1 - M * (t - n) * n) := by positivity
    have i3 : 0 < b * (M * -t) := by have : 0 < -t := by linarith
                                     positivity
    have i4 : 0 < 1 + (b ^ 2 * t + n) * M * n := by have := mul_pos (mul_pos_of_neg_of_neg h0 n0) M0; linarith
    have i5 := mul_pos i3 i2
    have i6 : 0 < b * -n * (1 + (b ^ 2 * t + n) * M * n) * (b * (1 - M * (t - n) * n)) := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> rw [ip3]
    · intro h; apply i2.ne'; linarith
    · rw [ip3]; linarith
    · rw [ip3, ip3]; linarith
  · rw [y0, y2, ng, pA, pjC, ← hM]; simp only [smv, ip3]
    have i2 : 0 < b * (1 - M * (t - n) * n) := by positivity
    have i3 : 0 < r * (c * L * u - Z) := by positivity
    have i5 : 0 < r * (c * L * (b * T)) := by positivity
    have i6 := mul_pos i3 hb
    have i4 : 0 < r * (c * L * (b * T)) * 1 + r * (c * L * u - Z) * b + r * (c * L + Z * u) * 0 := by linarith
    have := mul_pos (mul_pos i3 i2) i4
    refine lt_of_lt_of_eq this ?_; ring

end PathTwoInteriors
