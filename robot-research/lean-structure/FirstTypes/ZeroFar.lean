import FirstTypes.ZeroEnd

/-! # Type 0, the last case (064ze, section 7), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools

namespace FirstTypes

/-- **064ze, section 7** in rotated coordinates: `u = νc`, `v = -m`, `g = -k`, `k = h/c`, `J = 1 + c²`; intervals with `M = 2ν`, `Q = Jν`. -/
theorem far {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (kk : Five y F t₀ single z ax) {c ν m k : ℝ}
    (y2 : y (z 2) = !₂[1, 0, 0]) (y3 : y (z 3) = !₂[1, ν * c, 0]) (y4 : y (z 4) = !₂[1, -m, -k]) {ε₀ ε₁ : ℝ} (e0 : ε₀ ≠ 0) (e1 : ε₁ ≠ 0) (y0 : ε₀ • y (z 0) = !₂[1, 0, c]) (y1 : ε₁ • y (z 1) = !₂[1, ν * c * (1 + c ^ 2), c])
    (c0 : 0 < c) (c2 : 2 ≤ c ^ 2) (ν0 : 0 < ν) (m0 : 0 < m) (k0 : 0 < k) (h1 : k * c < 1) (lam : 2 * (ν ^ 2 * (1 + c ^ 2)) < 1) (τ1 : c ^ 2 + k * c ≤ (1 + c ^ 2) * (m * (ν * c))) (τ2 : 1 < m * (ν * c) → (ν * c) ^ 2 * (1 + c ^ 2) ≤ 1)
    {r : ℝ} (r0 : 0 < r) (r1 : r ≤ (1 + c ^ 2) * ν) (hf : ∃ κ : ℝ, κ ≠ 0 ∧ y (ax 2) = κ • !₂[0, r, 1]) : False := by
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 + c ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ν * c := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = k * c := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = m * u := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = ν ^ 2 * J := ⟨_, rfl⟩
  rw [← hu] at y3 y1 τ1 τ2
  rw [← hJ] at y1 τ1 τ2 lam r1
  rw [← hh] at h1 τ1
  rw [← hτ] at τ1 τ2
  rw [← hl] at lam
  have u0 : 0 < u := by rw [hu]; positivity
  have h0 : 0 < h := by rw [hh]; positivity
  have J3 : 3 ≤ J := by linarith
  have J0 : 0 < J := by linarith
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have l0 : 0 < l := by rw [hl]; positivity
  have U0 : 0 < u ^ 2 := by positivity
  have m2 : 0 < m ^ 2 := by positivity
  -- `h ≤ τ`, `k ≤ ν m`
  have τh : h ≤ τ := by
    refine le_of_mul_le_mul_left (?_ : J * h ≤ J * τ) J0
    have := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ c ^ 2); rw [hJ] at *; linarith
  have kν : k ≤ ν * m := by
    refine le_of_mul_le_mul_right (?_ : _ * c ≤ _ * c) c0; rw [hh, hτ, hu] at τh; linarith
  have k2 : 2 * k ^ 2 ≤ 1 := by
    have a1 : (k * c) ^ 2 ≤ 1 := by rw [← hh]; exact pow_le_one₀ h0.le h1.le
    have := mul_le_mul_of_nonneg_left c2 (sq_nonneg k); linarith
  have u2 : 2 * u ^ 2 ≤ 1 := by rw [hl, hJ] at lam; rw [hu]; have := sq_nonneg ν; linarith
  have B : u ^ 2 * J = c ^ 2 * l := by rw [hu, hl]; ring
  -- useful products
  have p1 : J * ν * k * u = l * h := by rw [hu, hl, hh]; ring
  have p2 : k * u = ν * h := by rw [hu, hh]; ring
  have kQ : 2 * (k * (J * ν)) ≤ m := by
    have a1 := mul_le_mul_of_nonneg_right kν (mul_pos J0 ν0).le
    have a2 := mul_le_mul_of_nonneg_right lam.le m0.le
    rw [hl] at a2; linarith
  have kq : ∀ q, q ≤ J * ν → 2 * (k * q) ≤ m := fun q hq => by have := mul_le_mul_of_nonneg_left hq k0.le; linarith
  have H1 : 1 ≤ 1 + u ^ 2 := by linarith
  have H0 : 0 < 1 + u ^ 2 := by linarith
  have mono : ∀ T val, 0 < T → -(2 * ν) * T ≤ val → -(2 * ν) * (1 + u ^ 2) * T ≤ val := fun T val hT hv => by
    have : 0 < 2 * ν * u ^ 2 * T := by positivity
    linarith
  have qle : ∀ q, (1 + u ^ 2) * q ≤ J * ν → q ≤ J * ν := fun q hq => by
    rcases le_total 0 q with s | s
    · have := mul_nonneg U0.le s; linarith
    · have := mul_pos J0 ν0; linarith
  have Q0 := mul_pos J0 ν0
  have P0 : ∀ q, -(2 * ν) ≤ q → q ≤ J * ν → 0 < 1 + (-m) ^ 2 - -m * -k * q := fun q _ q2 => by have := mul_le_mul_of_nonneg_left (kq q q2) m0.le; linarith
  have W0 : ∀ q, q ≤ J * ν → 0 < 1 + (-m) ^ 2 - -k * (-m - u) * q := fun q q2 => by
    have a1 := mul_le_mul_of_nonneg_left (kq q q2) (by positivity : 0 ≤ m + u)
    have := sq_nonneg (m - u); linarith
  have mkν : m * k ≤ ν * m ^ 2 := by have := mul_le_mul_of_nonneg_left kν m0.le; linarith
  have νk : 2 * (ν * k ^ 2) ≤ ν := by have := mul_le_mul_of_nonneg_left k2 ν0.le; linarith
  have νh : ν * h ≤ ν := by have := mul_le_mul_of_nonneg_left h1.le ν0.le; linarith
  have τm : 2 * τ ≤ m ^ 2 + u ^ 2 := by rw [hτ]; have := sq_nonneg (m - u); linarith
  have νm := mul_pos ν0 m2
  -- the two inequalities for `τ > 1`
  have G1 : 1 < τ → 0 ≤ 2 * (u ^ 2 + τ ^ 2 - l * h * (τ + u ^ 2)) - (τ - 1) * (u ^ 2 * J) - τ * h - h * u ^ 2 ∧ 0 ≤ 2 * (u ^ 2 + τ ^ 2 - l * h * (τ + u ^ 2)) - (τ - 1) * (u ^ 2 * J) - τ * h := fun t1 => by
    have a1 := mul_le_mul_of_nonneg_left (τ2 t1) (sub_pos.2 t1).le
    have a2 := mul_le_mul_of_nonneg_right lam.le (mul_pos h0 (by positivity : 0 < τ + u ^ 2)).le
    have a3 := mul_le_mul_of_nonneg_right h1.le (by positivity : 0 ≤ τ + u ^ 2)
    have a4 := mul_pos (sub_pos.2 t1) (by linarith : 0 < 2 * τ - 1)
    have a5 := mul_pos h0 U0
    constructor <;> linarith
  have div : ∀ X : ℝ, 0 ≤ u ^ 2 * X → 0 ≤ X := fun X hX => nonneg_of_mul_nonneg_right hX U0
  have D1 : 1 < τ → (τ - 1) * (J * ν) + m * k ≤ 2 * ν * (1 + m ^ 2 - k * (m + u) * (J * ν)) := fun t1 => by
    have a := mul_nonneg ν0.le (G1 t1).2
    refine sub_nonneg.1 (div _ (a.trans_eq ?_))
    have e1 : u ^ 2 * (m * k) = ν * (τ * h) := by rw [hτ]; linear_combination (m * u) * p2
    have e2 : u ^ 2 * (k * (m + u) * (J * ν)) = l * h * (τ + u ^ 2) := by rw [hτ]; linear_combination (m * u + u ^ 2) * p1
    have e3 : u ^ 2 * m ^ 2 = τ ^ 2 := by rw [hτ]; ring
    linear_combination (-1 : ℝ) * (-e1) + 2 * ν * e2 - 2 * ν * e3
  have D2 : 1 < τ → (τ - 1) * (J * ν) + k * (m + u) ≤ 2 * ν * (1 + m ^ 2 - m * k * (J * ν)) := fun t1 => by
    have a0 := mul_nonneg (mul_pos (mul_pos l0 h0) U0).le ν0.le
    have a := mul_nonneg ν0.le (G1 t1).1
    refine sub_nonneg.1 (div _ (le_trans ?_ (le_refl _)))
    have e1 : u ^ 2 * (m * k) = ν * (τ * h) := by rw [hτ]; linear_combination (m * u) * p2
    have e2 : u ^ 2 * (m * k * (J * ν)) = l * h * τ := by rw [hτ]; linear_combination (m * u) * p1
    have e3 : u ^ 2 * m ^ 2 = τ ^ 2 := by rw [hτ]; ring
    have e4 : u ^ 2 * (k * u) = ν * h * u ^ 2 := by rw [p2]; ring
    have : u ^ 2 * (2 * ν * (1 + m ^ 2 - m * k * (J * ν)) - ((τ - 1) * (J * ν) + k * (m + u))) = ν * (2 * (u ^ 2 + τ ^ 2 - l * h * (τ + u ^ 2)) - (τ - 1) * (u ^ 2 * J) - τ * h - h * u ^ 2) + 2 * (l * h * u ^ 2 * ν) := by
      linear_combination 2 * ν * e3 - 2 * ν * e2 - e1 - e4
    rw [this]; linarith
  have up : 1 < τ → 2 * ν * (τ - 1) ≤ J * ν * (1 + m ^ 2) := fun _ => by
    have a1 := mul_le_mul_of_nonneg_right J3 (mul_pos ν0 (by positivity : 0 < 1 + m ^ 2)).le
    have a2 := mul_le_mul_of_nonneg_left τm ν0.le
    have a3 := mul_le_mul_of_nonneg_left u2 ν0.le; linarith
  have W1 : ∀ q, -(2 * ν) ≤ q → q ≤ J * ν → -(2 * ν) * (1 + (-m) ^ 2 - -k * (-m - u) * q) ≤ (1 + (-k) ^ 2 + u * -m) * q - -m * -k ∧ (1 + (-k) ^ 2 + u * -m) * q - -m * -k ≤ J * ν * (1 + (-m) ^ 2 - -k * (-m - u) * q) := fun q q1 q2 => by
    have T0 := W0 q q2
    have mu : 0 < m + u := by positivity
    rcases le_or_gt τ 1 with t1 | t1
    · refine betw (s := -(k / (m + u))) (k₁ := 1 - τ) (k₂ := (m - k * q) * (m + u)) T0 (by rw [hτ]; field_simp; ring) (by field_simp; ring) (by linarith) (mul_nonneg (by have := kq q q2; linarith) mu.le) q1 q2 ?_ ?_
      · rw [neg_le_neg_iff, div_le_iff₀ mu]; have := mul_pos ν0 m0; have := mul_pos ν0 u0; linarith
      · have : 0 < k / (m + u) := by positivity
        linarith
    · rw [show (1 + (-k) ^ 2 + u * -m) * q - -m * -k = (1 + k ^ 2 - τ) * q - m * k by rw [hτ]; ring, show 1 + (-m) ^ 2 - -k * (-m - u) * q = 1 + m ^ 2 - k * (m + u) * q by ring] at *
      rcases le_total 0 q with s | s
      · have b1 := mul_le_mul_of_nonneg_left q2 (sub_pos.2 t1).le
        have b2 := mul_le_mul_of_nonneg_left q2 (mul_pos (mul_pos ν0 k0) mu).le
        have b3 := D1 t1
        have b4 := mul_nonneg (sq_nonneg k) s
        have b5 := mul_nonneg (sub_pos.2 t1).le s
        have b6 := mul_le_mul_of_nonneg_left (kq q q2) k0.le
        have b7 := mul_pos Q0 T0; have b8 := mul_pos k0 m0
        constructor <;> linarith
      · have s' := neg_nonneg.2 s
        have b1 := mul_nonneg (sub_pos.2 t1).le s'
        have b2 := mul_nonneg (mul_pos (mul_pos ν0 k0) mu).le s'
        have b3 := mul_le_mul_of_nonneg_left q1 (sq_nonneg k)
        have b4 := mul_le_mul_of_nonneg_left q1 (sub_pos.2 t1).le
        have b5 := up t1
        have b6 := mul_nonneg (sq_nonneg k) s'; have b8 := mul_pos k0 m0
        have b9 := mul_nonneg (mul_pos (mul_pos Q0 k0) mu).le s'
        constructor <;> linarith
  have P1 : ∀ q, -(2 * ν) ≤ q → q ≤ J * ν → -(2 * ν) * (1 + u ^ 2) * (1 + (-m) ^ 2 - -m * -k * q) ≤ (1 + (-k) ^ 2 + u * -m) * q - -k * (-m - u) ∧ (1 + (-k) ^ 2 + u * -m) * q - -k * (-m - u) ≤ J * ν * (1 + (-m) ^ 2 - -m * -k * q) := fun q q1 q2 => by
    have T0 := P0 q q1 q2
    suffices h : -(2 * ν) * (1 + (-m) ^ 2 - -m * -k * q) ≤ (1 + (-k) ^ 2 + u * -m) * q - -k * (-m - u) ∧ (1 + (-k) ^ 2 + u * -m) * q - -k * (-m - u) ≤ J * ν * (1 + (-m) ^ 2 - -m * -k * q) from ⟨mono _ _ T0 h.1, h.2⟩
    rcases le_or_gt τ 1 with t1 | t1
    · refine betw (s := -(k / m)) (k₁ := 1 - τ) (k₂ := (m + u - k * q) * m) T0 (by rw [hτ]; field_simp; ring) (by field_simp; ring) (by linarith) (mul_nonneg (by have := kq q q2; linarith) m0.le) q1 q2 ?_ ?_
      · rw [neg_le_neg_iff, div_le_iff₀ m0]; have := mul_pos ν0 m0; linarith
      · have : 0 < k / m := by positivity
        linarith
    · rw [show (1 + (-k) ^ 2 + u * -m) * q - -k * (-m - u) = (1 + k ^ 2 - τ) * q - k * (m + u) by rw [hτ]; ring, show 1 + (-m) ^ 2 - -m * -k * q = 1 + m ^ 2 - m * k * q by ring] at *
      have b0 := mul_pos k0 u0; have b8 := mul_pos k0 m0
      rcases le_total 0 q with s | s
      · have b1 := mul_le_mul_of_nonneg_left q2 (sub_pos.2 t1).le
        have b2 := mul_le_mul_of_nonneg_left q2 (mul_pos (mul_pos ν0 k0) m0).le
        have b3 := D2 t1
        have b4 := mul_nonneg (sq_nonneg k) s
        have b5 := mul_nonneg (sub_pos.2 t1).le s
        have b6 := mul_le_mul_of_nonneg_left (kq q q2) k0.le
        have b7 := mul_pos Q0 T0
        constructor <;> linarith
      · have s' := neg_nonneg.2 s
        have b1 := mul_nonneg (sub_pos.2 t1).le s'
        have b2 := mul_nonneg (mul_pos (mul_pos ν0 k0) m0).le s'
        have b3 := mul_le_mul_of_nonneg_left q1 (sq_nonneg k)
        have b4 := mul_le_mul_of_nonneg_left q1 (sub_pos.2 t1).le
        have b5 := up t1
        have b6 := mul_nonneg (sq_nonneg k) s'
        have b9 := mul_nonneg (mul_pos (mul_pos Q0 k0) m0).le s'
        constructor <;> linarith
  have Mc : 2 * ν * c = 2 * u := by rw [hu]; ring
  have Qc : J * ν * c = J * u := by rw [hu]; ring
  have Ju := mul_pos J0 u0
  have okA : Ok u (-m) (-k) (2 * ν) (J * ν) 1 0 c := by
    have T0 : 0 < (1 + m ^ 2) * c + k := by positivity
    have eT : (1 + (-m) ^ 2) * c - -k * 1 - -k * -m * 0 = (1 + m ^ 2) * c + k := by ring
    have eS : (1 + (-k) ^ 2) * 0 - -m * 1 - -m * -k * c = m * (1 - h) := by rw [hh]; ring
    have eS' : (1 + (-k) ^ 2 + u * -m) * 0 - (-m + u * ((-m) ^ 2 + (-k) ^ 2)) * 1 - (-m - u) * -k * c = m * (1 - h) - u * (m ^ 2 + k ^ 2 + h) := by rw [hh]; ring
    have b1 := mul_nonneg m0.le (sub_pos.2 h1).le
    have b2 : 0 ≤ u * (m ^ 2 + k ^ 2 + h) := by positivity
    have Jτ : 1 ≤ J * τ := by linarith
    have b3 : m * (1 - h) ≤ J * ν * ((1 + m ^ 2) * c + k) := by
      have a1 := mul_le_mul_of_nonneg_left Jτ m0.le
      have a2 : J * ν * ((1 + m ^ 2) * c + k) = J * u + m * (J * τ) + J * ν * k := by rw [hτ, hu]; ring
      have := mul_pos m0 h0; have := mul_pos Q0 k0; linarith
    have b4 : u * (m ^ 2 + k ^ 2 + h) ≤ 2 * ν * ((1 + m ^ 2) * c + k) := by
      have a2 : 2 * ν * ((1 + m ^ 2) * c + k) = 2 * u * (1 + m ^ 2) + 2 * (ν * k) := by rw [hu]; ring
      have := mul_le_mul_of_nonneg_left (by linarith : m ^ 2 + k ^ 2 + h ≤ 2 * (1 + m ^ 2)) u0.le; have := mul_pos ν0 k0; linarith
    have b5 := mul_pos (mul_pos ν0 U0) c0
    refine ⟨c0, by have := mul_pos ν0 c0; linarith, by rw [Qc]; exact Ju.le, by linarith, by rw [Qc]; linarith, by rw [eT]; exact T0, ?_, by rw [eT, eS]; exact b3, ?_, by rw [eT, eS']; linarith⟩
    · rw [eT, eS]; have : 0 < 2 * ν * ((1 + m ^ 2) * c + k) := by positivity
      linarith
    · rw [eT, eS']; exact mono _ _ T0 (by linarith)
  have okB : Ok u (-m) (-k) (2 * ν) (J * ν) 1 (u * J) c := by
    have eT : (1 + (-m) ^ 2) * c - -k * 1 - -k * -m * (u * J) = (1 + m ^ 2) * c + k - k * m * u * J := by ring
    have eS : (1 + (-k) ^ 2) * (u * J) - -m * 1 - -m * -k * c = (1 + k ^ 2) * (u * J) + m * (1 - h) := by rw [hh]; ring
    have eS' : (1 + (-k) ^ 2 + u * -m) * (u * J) - (-m + u * ((-m) ^ 2 + (-k) ^ 2)) * 1 - (-m - u) * -k * c = (1 + k ^ 2 - τ) * (u * J) + m * (1 - h) - u * (m ^ 2 + k ^ 2 + h) := by rw [hh, hτ]; ring
    obtain ⟨T, hT⟩ : ∃ T, T = (1 + m ^ 2) * c + k - k * m * u * J := ⟨_, rfl⟩
    have T0 : 0 < T := by
      have a1 := mul_le_mul_of_nonneg_right kQ (mul_pos m0 c0).le
      have a2 : k * m * u * J = k * (J * ν) * (m * c) := by rw [hu]; ring
      rw [hT, a2]; have := mul_pos m2 c0; linarith
    have b1 := mul_nonneg m0.le (sub_pos.2 h1).le
    have b3 : (1 + k ^ 2) * (u * J) + m * (1 - h) ≤ J * ν * T := by
      have a2 : J * ν * T = J * u + m * (J * (τ - l * h)) + J * (ν * k) := by rw [hT, ← p1, hτ, hu]; ring
      have a3 : k ^ 2 * (u * J) = J * (ν * k) * h := by rw [hu, hh]; ring
      have a4 := mul_le_mul_of_nonneg_left h1.le (mul_pos J0 (mul_pos ν0 k0)).le
      have a5 : 1 - h ≤ J * (τ - l * h) := by
        have := mul_le_mul_of_nonneg_right lam.le (mul_pos J0 h0).le
        have := mul_le_mul_of_nonneg_left h1.le (by positivity : 0 ≤ c ^ 2)
        have e : J * h = h + c ^ 2 * h := by rw [hJ]; ring
        linarith
      have := mul_le_mul_of_nonneg_left a5 m0.le; linarith
    have b4 : -(2 * ν) * T ≤ (1 + k ^ 2 - τ) * (u * J) + m * (1 - h) - u * (m ^ 2 + k ^ 2 + h) := by
      refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (?_ : 0 ≤ u * _) u0)
      have e : u * ((1 + k ^ 2 - τ) * (u * J) + m * (1 - h) - u * (m ^ 2 + k ^ 2 + h) - -(2 * ν) * T) = (1 - τ) * (u ^ 2 * J) + k ^ 2 * (u ^ 2 * J) + τ + τ ^ 2 - τ * h - 2 * (l * h) * τ + u ^ 2 * (2 - k ^ 2 - h) + 2 * (ν * k * u) := by
        rw [hT, ← p1, hτ, hu]; ring
      rw [e]
      have a1 : 0 < k ^ 2 * (u ^ 2 * J) := by positivity
      have a2 := mul_pos U0 (by linarith : 0 < 2 - k ^ 2 - h)
      have a3 : 0 < ν * k * u := by positivity
      have a4 := mul_le_mul_of_nonneg_right lam.le (mul_pos h0 τ0).le
      have a5 := mul_pos τ0 (sub_pos.2 h1)
      rcases le_or_gt τ 1 with t1 | t1
      · have := mul_nonneg (sub_nonneg.2 t1) (mul_pos U0 J0).le
        have := mul_le_mul_of_nonneg_left τh τ0.le; linarith
      · have := mul_le_mul_of_nonneg_left (τ2 t1) (sub_pos.2 t1).le
        have := sq_nonneg (τ - 1); linarith
    have b5 := mul_pos (mul_pos ν0 U0) c0
    have b6 : 0 < u * J := by positivity
    refine ⟨c0, by have := mul_pos ν0 c0; linarith, by rw [Qc]; linarith, ?_, by rw [Qc]; linarith, by rw [eT, ← hT]; exact T0, ?_, by rw [eT, eS, ← hT]; exact b3, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left J3 u0.le; have := mul_pos ν0 c0; linarith
    · rw [eT, eS, ← hT]; have := mul_pos ν0 T0; have : 0 < (1 + k ^ 2) * (u * J) := by positivity
      linarith
    · rw [eT, eS', ← hT]; exact mono _ _ T0 b4
    · rw [eT, eS', ← hT]; have := mul_pos τ0 b6; have : 0 ≤ u * (m ^ 2 + k ^ 2 + h) := by positivity
      linarith
  have mu : 0 < m + u := by positivity
  have three : ∀ p : Fin 5, p ≠ 2 → p ≠ 3 → p ≠ 4 → p = 0 ∨ p = 1 := by decide
  refine interval kk (m := 2) (n := 3) (o := 4) (by decide) (by decide) (by decide) (j := 2) (by decide) y2 y3 y4 (by positivity : 0 ≤ 2 * ν) Q0.le (by rw [hl] at lam; linarith) (-(k / m)) (-(k / (m + u))) (by field_simp; try ring) ?_ ?_ (by field_simp; try ring) ?_ ?_ P0
    (fun q _ q2 => W0 q (qle q q2)) (fun q q1 q2 => W1 q q1 (qle q q2)) P1 r (by linarith) (Or.inl ⟨r1, hf⟩) (fun p => if p = 1 then ε₁ else ε₀) (fun _ => 1) (fun p => if p = 1 then u * J else 0) (fun _ => c) (fun p => ?_) (fun p p0 p1 p4 => ?_) (fun p p0 p1 p4 => ?_) (fun p q p0 p1 p4 q0 q1 q4 pq => ?_)
  · rw [neg_le_neg_iff, div_le_iff₀ m0]; have := mul_pos ν0 m0; linarith
  · have : 0 < k / m := by positivity
    linarith
  · rw [neg_le_neg_iff, div_le_iff₀ mu]; have := mul_pos ν0 m0; have := mul_pos ν0 u0; linarith
  · have : 0 < (1 + u ^ 2) * (k / (m + u)) := by positivity
    linarith
  · change (if p = 1 then ε₁ else ε₀) ≠ 0; split_ifs <;> assumption
  · rcases three p p0 p1 p4 with rfl | rfl
    · rw [if_neg (by decide), if_neg (by decide), y0]
    · rw [if_pos rfl, if_pos rfl, y1]
  · rcases three p p0 p1 p4 with rfl | rfl
    · rw [if_neg (by decide)]; exact okA
    · rw [if_pos rfl]; exact okB
  · rcases three p p0 p1 p4 with rfl | rfl <;> rcases three q q0 q1 q4 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · simp only [show ¬(0 : Fin 5) = 1 by decide, if_true, if_false]
      have e : (1 + (-m) ^ 2 + (-k) ^ 2) * (1 * 1 + 0 * (u * J) + c * c) - (1 + -m * 0 + -k * c) * (1 + -m * (u * J) + -k * c) = J * (1 + m ^ 2 + k ^ 2) - (1 - h) * (1 - h) + (1 - h) * (J * τ) := by rw [hτ, hh, hJ]; ring
      rw [e]
      have a1 := mul_pos (sub_pos.2 h1) (mul_pos J0 τ0)
      have a2 := mul_pos J0 (by positivity : 0 < m ^ 2 + k ^ 2)
      have a3 := mul_pos (sub_pos.2 h1) h0; linarith
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

/-- Rescaling of the five rays; the axes stay. -/
theorem rescale {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax) (ε : Fin 5 → ℝ) (e0 : ∀ n, ε n ≠ 0) :
    ∃ y : V → E, Five y F t₀ single z ax ∧ (∀ n, y (z n) = ε n • x (z n)) ∧ ∀ j, y (ax j) = x (ax j) := by
  classical
  let l : V → ℝ := fun v => if h : ∃ n, z n = v then ε h.choose else 1
  have hl : ∀ n, l (z n) = ε n := fun n => by
    have h : ∃ m, z m = z n := ⟨n, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h]; congr 1
    by_contra e; exact k.inj _ _ e h.choose_spec
  have hl' : ∀ j, l (ax j) = 1 := fun j => by
    change dite _ _ _ = _
    rw [dif_neg]; rintro ⟨p, h⟩; exact k.off single_two p (by rw [h]; exact k.mem j)
  refine ⟨fun v => l v • x v, k.same (l := l) ⟨fun v => ?_, fun v w => by rw [real_inner_smul_left, real_inner_smul_right]; ring⟩, fun n => by change l _ • _ = _; rw [hl], fun j => by change l _ • _ = _; rw [hl', one_smul]⟩
  change dite _ _ _ ≠ 0; split_ifs; exacts [e0 _, one_ne_zero]

/-- **Case (3)**: `e < 0`, `c < f`. -/
theorem Zero.three {b c e f : ℝ} (h : Zero b c e f) (hb : 0 < b) (hc : 0 < c) (bc : b ≤ c) (e0 : e < 0) (fc : c < f) : False := by
  obtain ⟨-, -, two⟩ := h.ne hb hc
  obtain ⟨cc, bb, b4⟩ := base_facts hb hc two bc
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  obtain ⟨a, rfl⟩ : ∃ a, e = -a := ⟨-e, by ring⟩
  have a0 : 0 < a := by linarith
  have f0 : 0 < f := by linarith
  have ab0 := mul_pos hb a0
  have g : 0 < b + a := by linarith
  have cf := mul_pos hc f0
  have cf2 : c ^ 2 < c * f := by have := mul_lt_mul_of_pos_left fc hc; linarith
  -- test A, B
  have F1 : f * c ≤ b * a := by
    by_contra n; have n := not_le.1 n
    have n2 : b * (b + a) < (1 + b ^ 2) * f * c := by have := mul_lt_mul_of_pos_left (by linarith : 1 < c * f) b2; linarith
    have f2 : 0 < f ^ 2 := by positivity
    have q1 : a / f * f ^ 2 = a * f := by field_simp
    have q2 : (b + a) / ((1 + b ^ 2) * f) * ((1 + b ^ 2) * f ^ 2) = (b + a) * f := by field_simp
    have q3 : b / ((1 + b ^ 2) * c) * ((1 + b ^ 2) * c) = b := by field_simp
    have m1 := le_max_left (a / f) (max (b / ((1 + b ^ 2) * c)) ((b + a) / ((1 + b ^ 2) * f)))
    have m2 := (le_max_left (b / ((1 + b ^ 2) * c)) ((b + a) / ((1 + b ^ 2) * f))).trans (le_max_right (a / f) _)
    have m3 := (le_max_right (b / ((1 + b ^ 2) * c)) ((b + a) / ((1 + b ^ 2) * f))).trans (le_max_right (a / f) _)
    have t1 := mul_le_mul_of_nonneg_right m1 f2.le
    have t2 := mul_le_mul_of_nonneg_right m2 (mul_pos H0 hc).le
    have t3 := mul_le_mul_of_nonneg_right m3 (mul_pos H0 f2).le
    have P2 : 0 < b / c * f ^ 2 := by positivity
    have ef := mul_pos a0 f0; have bf := mul_pos hb f0
    refine h.ab hb hc f0.ne' (b / c) (max (a / f) (max (b / ((1 + b ^ 2) * c)) ((b + a) / ((1 + b ^ 2) * f)))) (by positivity) (le_max_of_le_left (by positivity)) ?_ (by linarith) (div_mul_cancel₀ _ hc.ne').ge (by linarith) (by linarith) (by linarith) (by linarith)
    rcases max_choice (a / f) (max (b / ((1 + b ^ 2) * c)) ((b + a) / ((1 + b ^ 2) * f))) with q | q <;> rw [q]
    · rw [div_mul_div_comm, div_lt_one (by positivity)]; linarith
    rcases max_choice (b / ((1 + b ^ 2) * c)) ((b + a) / ((1 + b ^ 2) * f)) with q | q <;> rw [q, div_mul_div_comm, div_lt_one (by positivity)]
    · have := mul_pos b2 c2; linarith
    · linarith
  -- test A, C
  have F2 : f * c < b * a → (1 + c ^ 2) * b ^ 2 ≤ c ^ 2 := fun s => by
    by_contra n; have n := not_le.1 n
    have a2 : 0 < a ^ 2 := by positivity
    have q1 : f / a * a ^ 2 = f * a := by field_simp
    have q2 : (f - c) / ((1 + c ^ 2) * a) * ((1 + c ^ 2) * a ^ 2) = (f - c) * a := by field_simp
    have q3 : c / ((1 + c ^ 2) * b) * ((1 + c ^ 2) * b) = c := by field_simp
    have m1 := le_max_left (f / a) (max (c / ((1 + c ^ 2) * b)) ((f - c) / ((1 + c ^ 2) * a)))
    have m2 := (le_max_left (c / ((1 + c ^ 2) * b)) ((f - c) / ((1 + c ^ 2) * a))).trans (le_max_right (f / a) _)
    have m3 := (le_max_right (c / ((1 + c ^ 2) * b)) ((f - c) / ((1 + c ^ 2) * a))).trans (le_max_right (f / a) _)
    have t1 := mul_le_mul_of_nonneg_right m1 a2.le
    have t2 := mul_le_mul_of_nonneg_right m2 (mul_pos J0 hb).le
    have t3 := mul_le_mul_of_nonneg_right m3 (mul_pos J0 a2).le
    have P2 : 0 < c / b * a ^ 2 := by positivity
    have ef := mul_pos a0 f0; have bf := mul_pos (sub_pos.2 fc) a0
    refine h.swap.ab hc hb e0.ne (c / b) (max (f / a) (max (c / ((1 + c ^ 2) * b)) ((f - c) / ((1 + c ^ 2) * a)))) (by positivity) (le_max_of_le_left (by positivity)) ?_ (by linarith) (div_mul_cancel₀ _ hb.ne').ge (by linarith) (by linarith) (by linarith) (by linarith)
    rcases max_choice (f / a) (max (c / ((1 + c ^ 2) * b)) ((f - c) / ((1 + c ^ 2) * a))) with q | q <;> rw [q]
    · rw [div_mul_div_comm, div_lt_one (by positivity)]; linarith
    rcases max_choice (c / ((1 + c ^ 2) * b)) ((f - c) / ((1 + c ^ 2) * a)) with q | q <;> rw [q, div_mul_div_comm, div_lt_one (by positivity)]
    · linarith
    · have := mul_pos c2 ab0; linarith
  -- test B, D
  have F3 : b ^ 2 * (1 + b ^ 2) ≤ c ^ 2 := by
    by_contra n; have n := not_le.1 n
    obtain ⟨w, hw⟩ : ∃ w, w = ((1 + b ^ 2) * f + c * (b * a - 1)) / (b + a) := ⟨_, rfl⟩
    have w1 : w * (b + a) = (1 + b ^ 2) * f + c * (b * a - 1) := by rw [hw]; exact div_mul_cancel₀ _ g.ne'
    have m1 := le_max_left ((1 + b ^ 2) * c / b) w; have m2 := le_max_right ((1 + b ^ 2) * c / b) w
    have n1 := (div_le_iff₀ hb).1 m1
    have n2 := mul_le_mul_of_nonneg_right m2 (by positivity : 0 ≤ (b + a) ^ 2)
    have w2 : w * (b + a) ^ 2 = ((1 + b ^ 2) * f + c * (b * a - 1)) * (b + a) := by rw [← w1]; ring
    have ca : 0 < c * (b * a - 1) := mul_pos hc (by linarith)
    have cg := mul_pos ca g; have Hg := mul_pos (mul_pos H0 f0) g
    refine h.swap.cd hc hb (by linarith) (c / b) (max ((1 + b ^ 2) * c / b) w) (by positivity) (div_mul_cancel₀ _ hb.ne').ge n1 (by linarith) (by linarith) (by linarith) ?_ ?_
    · have : 0 < c / b * (-a - b) ^ 2 := by have : -a - b ≠ 0 := by linarith
                                            positivity
      linarith
    · rw [← mul_div_assoc, div_lt_iff₀ hb]
      rcases max_choice ((1 + b ^ 2) * c / b) w with q | q <;> rw [q]
      · rw [div_mul_eq_mul_div, div_lt_iff₀ hb]; linarith
      · rw [hw, div_mul_eq_mul_div, div_lt_iff₀ g]
        have := mul_le_mul_of_nonneg_left F1 H0.le; have : 0 < (1 + b ^ 2 + c ^ 2) * (b * b) := by positivity
        linarith
  have lam : 2 * b ^ 2 < c ^ 2 := by
    rcases lt_trichotomy b 1 with s | s | s
    · have : b ^ 2 < 1 := pow_lt_one₀ hb.le s two_ne_zero
      have := mul_lt_mul_of_pos_right this c2; linarith
    · subst s; linarith
    · have := one_lt_pow₀ s two_ne_zero; have := mul_lt_mul_of_pos_left this b2; linarith
  -- rotation
  obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, -, κ, κ0, y7⟩ := axes k hb hc y0 y1 y2
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 + c ^ 2) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 J0
  have ss : s ^ 2 = 1 + c ^ 2 := by rw [hs]; exact Real.sq_sqrt J0.le
  have G0 : 0 < 1 + c * f := by positivity
  let y' : V → E := fun v => !₂[(y v 0 + c * y v 2) / s, y v 1, (c * y v 0 - y v 2) / s]
  have same : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by
    rw [inner_eq, inner_eq]; simp [y']; field_simp; rw [ss]; ring⟩
  obtain ⟨y'', k'', h5, h6⟩ := rescale (k.same same) ![1, 1, 1 / s, 1 / s, s / (1 + c * f)] (by intro n; fin_cases n; exacts [one_ne_zero, one_ne_zero, (by positivity : (1:ℝ) / s ≠ 0), (by positivity : (1:ℝ) / s ≠ 0), (by positivity : s / (1 + c * f) ≠ 0)])
  have ev : ∀ v p q r, y v = !₂[p, q, r] → y' v = !₂[(p + c * r) / s, q, (c * p - r) / s] := fun v p q r h => by change !₂[_, _, _] = _; rw [h]; simp
  have v3 : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' → (!₂[a, b, c] : E) = !₂[a', b', c'] := by rintro a b c _ _ _ rfl rfl rfl; rfl
  have cs : c * c = s ^ 2 - 1 := by rw [ss]; ring
  refine far k'' (c := c) (ν := b / (s * c)) (m := a * s / (1 + c * f)) (k := (f - c) / (1 + c * f)) (ε₀ := s) (ε₁ := s) (r := 1 / (t * s)) ?_ ?_ ?_ s0.ne' s0.ne' ?_ ?_ hc cc (by positivity) (by positivity) (div_pos (by linarith) G0) ?_ ?_ ?_ ?_ (by positivity) ?_ ?_
  · rw [h5]; change (1 / s) • y' (z 2) = _; rw [ev _ _ _ _ y2, smv]; apply v3
    · field_simp; linarith
    · ring
    · ring
  · rw [h5]; change (1 / s) • y' (z 3) = _; rw [ev _ _ _ _ y3, smv]; apply v3
    · field_simp; linarith
    · field_simp
    · ring
  · rw [h5]; change (s / (1 + c * f)) • y' (z 4) = _; rw [ev _ _ _ _ y4, smv]; apply v3
    · field_simp
    · field_simp
    · field_simp; ring
  · rw [h5]; change s • ((1:ℝ) • y' (z 0)) = _; rw [one_smul, ev _ _ _ _ y0, smv]; apply v3
    · field_simp; ring
    · ring
    · field_simp; ring
  · rw [h5]; change s • ((1:ℝ) • y' (z 1)) = _; rw [one_smul, ev _ _ _ _ y1, smv]; apply v3
    · field_simp; ring
    · rw [← ss]; field_simp
    · field_simp; ring
  · rw [div_mul_eq_mul_div, div_lt_one G0]; linarith
  · rw [← ss, show 2 * ((b / (s * c)) ^ 2 * s ^ 2) = 2 * b ^ 2 / c ^ 2 by field_simp, div_lt_one c2]; exact lam
  · rw [show a * s / (1 + c * f) * (b / (s * c) * c) = b * a / (1 + c * f) by field_simp, ← mul_div_assoc, le_div_iff₀ G0, show (c ^ 2 + (f - c) / (1 + c * f) * c) * (1 + c * f) = c ^ 2 * (1 + c * f) + (f - c) * c by field_simp]
    have := mul_le_mul_of_nonneg_left F1 J0.le; linarith
  · intro τ
    rw [show a * s / (1 + c * f) * (b / (s * c) * c) = b * a / (1 + c * f) by field_simp, one_lt_div G0] at τ
    rw [← ss, show (b / (s * c) * c) ^ 2 * s ^ 2 = b ^ 2 by field_simp]
    have := F2 (by linarith)
    refine le_of_mul_le_mul_right (?_ : _ * c ^ 2 ≤ 1 * c ^ 2) c2; linarith
  · rw [← ss, show s ^ 2 * (b / (s * c)) = b * s / c by field_simp, div_le_div_iff₀ (by positivity) hc]
    have a1 : 1 ≤ b * c * t := by rw [tt]; have := sq_nonneg t; linarith
    have a2 := mul_le_mul_of_nonneg_right a1 hc.le
    have a3 : b * s * (t * s) = b * t * (1 + c ^ 2) := by rw [← ss]; ring
    rw [a3]; have := mul_pos hb t0; linarith
  · refine ⟨κ * (t * s), by positivity, ?_⟩
    rw [h6]
    have e : y (ax 2) = !₂[κ * (c * t), κ * 1, κ * -t] := by rw [y7, smv]
    rw [ev _ _ _ _ e, smv]; apply v3
    · ring
    · field_simp
    · field_simp; rw [ss]; ring

/-- **064ze: type 0 is impossible.** -/
theorem type_zero {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 0) (z 3)) (rC : R x (z 2) (z 0) (z 3)) : False := by
  have coord : ∃ b c e f : ℝ, 0 < b ∧ 0 < c ∧ Zero b c e f := by
    obtain ⟨y, l, b, c, s, hb, hc, y0, y1, y2, one, -⟩ := normal k.sys.rays (k.non 0 1 (by decide)) (k.non 0 2 (by decide)) (k.inj 0 1 (by decide)) (k.inj 0 2 (by decide)) rA
    have rC' := s.R.2 rC
    have d0 := one _ (k.non 0 3 (by decide))
    have y3 := second_coordinate hb y0 y1 d0 (s.R.2 rB)
    have y3' : y (z 3) = !₂[1, b, c] := by
      unfold R at rC'
      rw [y0, y2, inner_eq, inner_eq, inner_eq, inner_eq] at rC'
      simp [d0] at rC'
      have q : y (z 3) 2 = c := (rC'.resolve_right hc.ne').symm
      rw [q] at y3; exact y3
    exact ⟨b, c, y (z 4) 1, y (z 4) 2, hb, hc, V, y, F, t₀, z, ax, k.same s, y0, y1, y2, y3', by conv_lhs => rw [eta (y (z 4)), one _ (k.non 0 4 (by decide))]⟩
  have main : ∀ b c e f : ℝ, 0 < b → 0 < c → b ≤ c → Zero b c e f → False := fun b c e f hb hc bc h => by
    obtain ⟨eb, fc, -⟩ := h.ne hb hc
    rcases lt_or_ge e 0 with e0 | e0
    · rcases lt_or_gt_of_ne fc with s | s
      · exact h.left hb hc bc e0 s
      · exact h.three hb hc bc e0 s
    · rcases lt_or_gt_of_ne eb with s | s
      · exact h.between hb hc bc e0 s
      · exact h.two hb hc bc s
  obtain ⟨b, c, e, f, hb, hc, h⟩ := coord
  rcases le_total b c with s | s
  · exact main b c e f hb hc s h
  · exact main c b f e hc hb s h.swap

end FirstTypes
