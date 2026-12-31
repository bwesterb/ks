import AngularCost.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! The missed sets of an odd ring: together they are where a cosine of `l` times the angle is not positive. -/

namespace AngularCost

/-- `0 ≤ cos θ ≤ sin (π/(2l))` gives `cos (l θ) ≤ 0` for `l = 3, 7, 11, ...`. -/
theorem ring_cos_le {l : ℕ} (hl : l % 4 = 3) {θ : Real.Angle} (h0 : 0 ≤ θ.cos) (h1 : θ.cos ≤ Real.sin (Real.pi / (2 * l))) : (l • θ).cos ≤ 0 := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ : ∃ n, l = 4 * n + 3 := ⟨l / 4, by omega⟩
  have hl' : (l : ℝ) = 4 * n + 3 := by exact_mod_cast hn
  have l0 : (0 : ℝ) < l := by rw [hl']; positivity
  set ω := |θ.toReal| with hω
  have c : Real.cos ω = θ.cos := by rw [hω, Real.cos_abs, Real.Angle.cos_toReal]
  have w0 : 0 ≤ ω := abs_nonneg _
  have w1 : ω ≤ Real.pi := Real.Angle.abs_toReal_le_pi θ
  have w2 : ω ≤ Real.pi / 2 := by rw [hω]; exact Real.Angle.cos_nonneg_iff_abs_toReal_le_pi_div_two.1 h0
  have dl : Real.pi / (2 * l) * l = Real.pi / 2 := by field_simp
  have d0 : 0 < Real.pi / (2 * l) := by positivity
  have w3 : Real.pi / 2 - Real.pi / (2 * l) ≤ ω := by
    by_contra! k
    have := Real.strictAntiOn_cos ⟨w0, w1⟩ ⟨by linarith, by linarith⟩ k
    rw [Real.cos_pi_div_two_sub, c] at this; linarith
  have e : (l • θ).cos = Real.cos (l * ω - n * (2 * Real.pi)) := by
    rw [Real.cos_sub_nat_mul_two_pi]
    conv_lhs => rw [← Real.Angle.coe_toReal θ, ← Real.Angle.natCast_mul_eq_nsmul, Real.Angle.cos_coe]
    rw [← Real.cos_abs, abs_mul, abs_of_pos l0]
  rw [e]
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · have := mul_le_mul_of_nonneg_left w3 l0.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left w2 l0.le
    nlinarith

/-- Conversely, where the cosine is negative one of the `l` missed sets is met; `β = π/2 + π/(2l)`. -/
theorem ring_cos_lt {l : ℕ} (hl : l % 4 = 3) {θ : Real.Angle} (h : (l • θ).cos < 0) :
    ∃ k < l, 0 ≤ (θ + (2 * k) • ((Real.pi / 2 + Real.pi / (2 * l) : ℝ) : Real.Angle)).cos ∧
      (θ + (2 * k) • ((Real.pi / 2 + Real.pi / (2 * l) : ℝ) : Real.Angle)).cos ≤ Real.sin (Real.pi / (2 * l)) := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ : ∃ n, l = 4 * n + 3 := ⟨l / 4, by omega⟩
  have hl' : (l : ℝ) = 4 * n + 3 := by exact_mod_cast hn
  have l0 : (0 : ℝ) < l := by rw [hl']; positivity
  set ω := θ.toReal with hω
  have c : Real.cos (l * ω) < 0 := by
    conv at h => rw [← Real.Angle.coe_toReal θ, ← Real.Angle.natCast_mul_eq_nsmul, Real.Angle.cos_coe]
    exact h
  obtain ⟨z, v, v0, v1, hv⟩ : ∃ (z : ℤ) (v : ℝ), Real.pi / 2 < v ∧ v < 3 * Real.pi / 2 ∧ l * ω = v + 2 * Real.pi * z := by
    set z := ⌊(l * ω - Real.pi / 2) / (2 * Real.pi)⌋ with hz
    have a := Int.floor_le ((l * ω - Real.pi / 2) / (2 * Real.pi))
    have b := Int.lt_floor_add_one ((l * ω - Real.pi / 2) / (2 * Real.pi))
    rw [← hz] at a b
    rw [le_div_iff₀ (by positivity)] at a
    rw [div_lt_iff₀ (by positivity)] at b
    have cv : Real.cos (l * ω - z * (2 * Real.pi)) < 0 := by rwa [Real.cos_sub_int_mul_two_pi]
    refine ⟨z, l * ω - z * (2 * Real.pi), ?_, ?_, by ring⟩
    · rcases (show Real.pi / 2 ≤ l * ω - z * (2 * Real.pi) by linarith).eq_or_lt with e | e
      · rw [← e, Real.cos_pi_div_two] at cv; exact absurd cv (lt_irrefl _)
      · exact e
    · by_contra! k
      have : 0 ≤ Real.cos (l * ω - z * (2 * Real.pi) - 2 * Real.pi) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      rw [Real.cos_sub_two_pi] at this; linarith
  have hit : ∀ e : ℤ, ∃ k < l, (θ + (2 * k) • ((Real.pi / 2 + Real.pi / (2 * l) : ℝ) : Real.Angle)) = (((v + 2 * Real.pi * e) / l : ℝ) : Real.Angle) := by
    intro e
    have lz : (0 : ℤ) < l := by omega
    refine ⟨((2 * (e - z)) % l).toNat, by have := Int.emod_lt_of_pos (2 * (e - z)) lz; have := Int.emod_nonneg (2 * (e - z)) lz.ne'; omega, ?_⟩
    have k0 : ((((2 * (e - z)) % l).toNat : ℕ) : ℤ) = 2 * (e - z) - l * ((2 * (e - z)) / l) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ lz.ne'), Int.emod_def]
    set k := ((2 * (e - z)) % l).toNat
    set y := (2 * (e - z)) / (l : ℤ)
    have k1 : (k : ℝ) = 2 * (e - z) - l * y := by exact_mod_cast k0
    conv_lhs => rw [← Real.Angle.coe_toReal θ, ← Real.Angle.natCast_mul_eq_nsmul, ← Real.Angle.coe_add]
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    refine ⟨(e - z) - 2 * (n + 1) * y, ?_⟩
    have hw : θ.toReal = (v + 2 * Real.pi * z) / l := by rw [← hv]; field_simp; exact hω
    rw [hw]; push_cast; rw [k1]
    field_simp
    rw [hl']; ring
  have dl : Real.pi / (2 * l) * l = Real.pi / 2 := by field_simp
  have d0 : 0 < Real.pi / (2 * l) := by positivity
  have good : ∀ y : ℝ, Real.pi / 2 - Real.pi / (2 * l) ≤ y → y ≤ Real.pi / 2 → 0 ≤ Real.cos y ∧ Real.cos y ≤ Real.sin (Real.pi / (2 * l)) := by
    intro y y1 y2
    have d1 : Real.pi / (2 * l) ≤ Real.pi / 2 := by
      have : (1 : ℝ) ≤ l := by rw [hl']; have : (0 : ℝ) ≤ n := n.cast_nonneg
                               linarith
      nlinarith
    refine ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) y2, ?_⟩
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) y1
  rcases le_total Real.pi v with c1 | c1
  · obtain ⟨k, hk, e⟩ := hit n
    refine ⟨k, hk, ?_⟩
    rw [e, Real.Angle.cos_coe]
    refine good _ ?_ ?_
    · rw [le_div_iff₀ l0]; push_cast; nlinarith
    · rw [div_le_iff₀ l0]; push_cast; nlinarith
  · obtain ⟨k, hk, e⟩ := hit (-(n + 1))
    refine ⟨k, hk, ?_⟩
    rw [e, Real.Angle.cos_coe, ← Real.cos_neg, ← neg_div]
    refine good _ ?_ ?_
    · rw [le_div_iff₀ l0]; push_cast; nlinarith
    · rw [div_le_iff₀ l0]; push_cast; nlinarith

/-- **Two cosines that are never of one sign** have the same frequency and opposite phases. -/
theorem opposite_cosines {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : ℝ} (h : ∀ t : ℝ, Real.cos (m * t + α) * Real.cos (n * t + β) ≤ 0) :
    m = n ∧ Real.cos (α - β) = -1 := by
  have hpi := Real.pi_pos
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  let P : ℝ := m + n
  let Q : ℝ := m - n
  have P0 : 0 < P := by positivity
  let f : ℝ → ℝ := fun t => Real.cos (P * t + (α + β)) + Real.cos (Q * t + (α - β))
  have f0 : ∀ t, f t ≤ 0 := fun t => by
    have := h t
    have e : f t = 2 * (Real.cos (m * t + α) * Real.cos (n * t + β)) := by
      simp only [f, P, Q]
      rw [show (m + n : ℝ) * t + (α + β) = (m * t + α) + (n * t + β) by ring, show (m - n : ℝ) * t + (α - β) = (m * t + α) - (n * t + β) by ring,
        Real.cos_add, Real.cos_sub]; ring
    rw [e]; linarith
  by_cases k : m = n
  · subst k
    refine ⟨rfl, ?_⟩
    have := f0 (-(α + β) / P)
    simp only [f, Q, sub_self, zero_mul, zero_add] at this
    rw [mul_div_cancel₀ _ P0.ne', neg_add_cancel, Real.cos_zero] at this
    have := Real.neg_one_le_cos (α - β); linarith
  · exfalso
    have Q0 : Q ≠ 0 := by simp only [Q]; rw [sub_ne_zero]; exact_mod_cast k
    have z : ∀ t, f t = 0 := fun t => by
      have h1 := f0 t
      have h2 := f0 (t + Real.pi / Q)
      have h3 := f0 (t + Real.pi / P)
      have h4 := f0 (t + Real.pi / Q + Real.pi / P)
      have a1 : ∀ s, Real.cos (Q * (s + Real.pi / Q) + (α - β)) = -Real.cos (Q * s + (α - β)) := fun s => by
        rw [← Real.cos_add_pi]; congr 1; field_simp; ring
      have a2 : ∀ s, Real.cos (P * (s + Real.pi / P) + (α + β)) = -Real.cos (P * s + (α + β)) := fun s => by
        rw [← Real.cos_add_pi]; congr 1; field_simp; ring
      have a3 : Real.cos (Q * (t + Real.pi / Q + Real.pi / P) + (α - β)) = -Real.cos (Q * (t + Real.pi / P) + (α - β)) := by
        rw [show t + Real.pi / Q + Real.pi / P = (t + Real.pi / P) + Real.pi / Q by ring]; exact a1 _
      have b1 := a1 t
      have b2 := a2 t
      have b3 := a2 (t + Real.pi / Q)
      simp only [f] at *
      linarith
    let t₀ : ℝ := -(α + β) / P
    have z1 := z t₀
    have z2 := z (t₀ + 2 * Real.pi / P)
    have e1 : P * t₀ + (α + β) = 0 := by simp only [t₀]; field_simp; ring
    have e2 : P * (t₀ + 2 * Real.pi / P) + (α + β) = 2 * Real.pi := by
      have : P * (2 * Real.pi / P) = 2 * Real.pi := by field_simp
      rw [mul_add, this]; linarith
    simp only [f] at z1 z2
    rw [e1, Real.cos_zero] at z1
    rw [e2, Real.cos_two_pi] at z2
    obtain ⟨i, hi⟩ := Real.cos_eq_neg_one_iff.1 (show Real.cos (Q * t₀ + (α - β)) = -1 by linarith)
    obtain ⟨j, hj⟩ := Real.cos_eq_neg_one_iff.1 (show Real.cos (Q * (t₀ + 2 * Real.pi / P) + (α - β)) = -1 by linarith)
    have e3 : Q = (j - i) * P := by
      have : Q * (2 * Real.pi / P) = (j - i) * (2 * Real.pi) := by linear_combination hi - hj
      field_simp at this
      linear_combination this
    have e4 : (m : ℤ) - n = (j - i) * (m + n) := by have : (m : ℝ) - n = (j - i) * (m + n) := e3
                                                    exact_mod_cast this
    have : ((m : ℤ) + n) ∣ m - n := ⟨j - i, by rw [e4]; ring⟩
    have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
    omega

end AngularCost
