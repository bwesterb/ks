import ChainOfThree.Middle

/-! # Type 6: three stars at `B, D, E` (064z, sections 3, 4); positive `y` is finished -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ChainOfThree

/-- The rays `(0,1,q)`, `-N ≤ q ≤ Q`, at `B`. -/
def KB (N Q : ℝ) : Set E := {v | v 0 = 0 ∧ 0 < v 1 ∧ -N * v 1 ≤ v 2 ∧ v 2 ≤ Q * v 1}

/-- The rays `(-dq,1,q)`, `-N ≤ q`, `(1+d²) q ≤ Q`, at `D`. -/
def KD (d N Q : ℝ) : Set E := {v | v 0 + d * v 2 = 0 ∧ 0 < v 1 ∧ -N * v 1 ≤ v 2 ∧ (1 + d ^ 2) * v 2 ≤ Q * v 1}

theorem memKB {N Q a b c : ℝ} (h0 : a = 0) (h1 : 0 < b) (h2 : -N * b ≤ c) (h3 : c ≤ Q * b) : (!₂[a, b, c] : E) ∈ KB N Q := ⟨h0, h1, h2, h3⟩

theorem memKD {d N Q a b c : ℝ} (h0 : a + d * c = 0) (h1 : 0 < b) (h2 : -N * b ≤ c) (h3 : (1 + d ^ 2) * c ≤ Q * b) : (!₂[a, b, c] : E) ∈ KD d N Q := ⟨h0, h1, h2, h3⟩

/-- Two vectors with slopes in `[-N, Q]`. -/
theorem acute' {N Q a c a' c' : ℝ} (XW : N * Q < 1) (X0 : 0 ≤ N) (W0 : 0 ≤ Q) (c0 : 0 < c) (c0' : 0 < c') (h1 : -N * c ≤ a) (h2 : a ≤ Q * c) (h1' : -N * c' ≤ a') (h2' : a' ≤ Q * c') : 0 < a * a' + c * c' := by
  have cc := mul_pos c0 c0'
  have f := mul_pos cc (sub_pos.2 XW)
  rcases le_total 0 a with p | p <;> rcases le_total 0 a' with q | q
  · have := mul_nonneg p q; linarith
  · have i1 := mul_le_mul_of_nonneg_left h1' p
    have i2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg X0 c0'.le)
    linarith
  · have i1 := mul_le_mul_of_nonneg_right h1 q
    have i2 := mul_le_mul_of_nonneg_left h2' (mul_nonneg X0 c0.le)
    linarith
  · have := mul_nonneg (neg_nonneg.2 p) (neg_nonneg.2 q); linarith

set_option maxHeartbeats 1000000 in
/-- **Section 3**: drop `B, D, E` and keep `A`, `C` and the axis blocked by `B`; the slopes in the plane of `E = (-m,h,1)` lie in `[L, Q]`. -/
theorem Bch.bde {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) {d m N Q L : ℝ} (hd : d = k * y) (km : k * m = y - p * h) (d0 : 0 < d) (m0 : 0 < m) (h0 : 0 ≤ h) (N0 : 0 ≤ N) (Q0 : 0 ≤ Q) (NQ : N * Q < 1) (NL : -N ≤ L) (hN : h ≤ N)
    (tD : ∀ q, L ≤ q → q ≤ Q → -N * ((1 + d ^ 2) * m) ≤ (m - d) * q - d * h ∧ (m - d) * q - d * h ≤ Q * m)
    (tP : ∀ q, -N ≤ q → q ≤ Q → 0 < 1 + m ^ 2 - h * q ∧ L * (1 + m ^ 2 - h * q) ≤ (m ^ 2 + h ^ 2) * q - h ∧ (m ^ 2 + h ^ 2) * q - h ≤ Q * (1 + m ^ 2 - h * q))
    (tU : ∀ q, -N ≤ q → (1 + d ^ 2) * q ≤ Q → 0 < 1 + m ^ 2 - h * (1 + m * d) * q ∧ L * (1 + m ^ 2 - h * (1 + m * d) * q) ≤ (m ^ 2 + h ^ 2 - m * d) * q - h ∧ (m ^ 2 + h ^ 2 - m * d) * q - h ≤ Q * (1 + m ^ 2 - h * (1 + m * d) * q))
    (A1 : 1 ≤ N * r) (A2 : 1 + a * d ≤ N * ((1 + d ^ 2) * r)) (C2 : p * y ≤ N * (1 + d ^ 2))
    (A3 : L * (r * (1 + m ^ 2) + h * (1 + a * m)) ≤ m * (a - m) - h * (r + h)) (A4 : m * (a - m) - h * (r + h) ≤ Q * (r * (1 + m ^ 2) + h * (1 + a * m)))
    (C3 : L * (k * (1 + m ^ 2) + p * m * h) ≤ p * m - k * h) (C4 : p * m - k * h ≤ Q * (k * (1 + m ^ 2) + p * m * h))
    (pos : 0 < (1 + m ^ 2 + h ^ 2) * (a * p + r * k) - (h * r - m * a - 1) * (h * k - m * p)) : False := by
  obtain ⟨V, Y, F, t₀, z, ax, k₁, n, co, h3, h4⟩ := H
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have t0 := n.t0; have a0 := n.a0; have pk := n.pk; have rt := n.rt
  have hm : (y - p * h) / k = m := by rw [← km]; field_simp
  rw [hm] at h4; rw [← hd] at h3
  have J0 : 0 < 1 + d ^ 2 := by positivity
  obtain ⟨κ, κ0, hB⟩ := co.fB
  have E3 : ∀ v : E, v = !₂[v 0, v 1, v 2] := eta
  have yB := co.yB
  -- from the plane of `E`
  have mE : ∀ w0 w1 w2 : ℝ, -m * w0 + h * w1 + w2 = 0 → 0 < w1 → L * w1 ≤ w2 → w2 ≤ Q * w1 → pj !₂[1, 0, 0] !₂[w0, w1, w2] ∈ KB N Q ∧ pj !₂[1, 0, d] !₂[w0, w1, w2] ∈ KD d N Q := fun w0 w1 w2 e b1 b2 b3 => by
    refine ⟨?_, ?_⟩
    · rw [pj3]; have := mul_le_mul_of_nonneg_right NL b1.le; exact memKB (by ring) (by linarith) (by linarith) (by linarith)
    · obtain ⟨c1, c2⟩ := tD (w2 / w1) (by rw [le_div_iff₀ b1]; exact b2) (by rw [div_le_iff₀ b1]; exact b3)
      have c1 := mul_le_mul_of_nonneg_right c1 b1.le; have c2 := mul_le_mul_of_nonneg_right c2 b1.le
      have e2 : ((m - d) * (w2 / w1) - d * h) * w1 = m * (w2 - d * w0) := by
        have : w2 / w1 * w1 = w2 := div_mul_cancel₀ _ b1.ne'
        linear_combination (m - d) * this - d * e
      rw [e2] at c1 c2
      have c1' : -N * ((1 + d ^ 2) * w1) ≤ w2 - d * w0 := by refine le_of_mul_le_mul_left (?_ : m * _ ≤ m * _) m0; linarith
      have c2' : w2 - d * w0 ≤ Q * w1 := by refine le_of_mul_le_mul_left (?_ : m * _ ≤ m * _) m0; linarith
      rw [pj3]
      refine memKD (by ring) (by have := mul_pos J0 b1; linarith) (by linarith) ?_
      have := mul_le_mul_of_nonneg_left c2' J0.le; linarith
  have mE' : ∀ v0 v1 v2 : ℝ, 0 < (1 + m ^ 2 + h ^ 2) * v1 - (-m * v0 + h * v1 + v2) * h → L * ((1 + m ^ 2 + h ^ 2) * v1 - (-m * v0 + h * v1 + v2) * h) ≤ (1 + m ^ 2 + h ^ 2) * v2 - (-m * v0 + h * v1 + v2) →
      (1 + m ^ 2 + h ^ 2) * v2 - (-m * v0 + h * v1 + v2) ≤ Q * ((1 + m ^ 2 + h ^ 2) * v1 - (-m * v0 + h * v1 + v2) * h) → pj !₂[1, 0, 0] (pj !₂[-m, h, 1] !₂[v0, v1, v2]) ∈ KB N Q ∧ pj !₂[1, 0, d] (pj !₂[-m, h, 1] !₂[v0, v1, v2]) ∈ KD d N Q := fun v0 v1 v2 b1 b2 b3 => by
    rw [pj3 (-m) h 1]
    exact mE _ _ _ (by ring) (by linarith) (by linarith) (by linarith)
  have two : ∀ q : Fin 5, q ≠ 1 → q ≠ 3 → q ≠ 4 → q = 0 ∨ q = 2 := by decide
  have md := mul_pos m0 d0
  obtain ⟨g, hg⟩ : ∃ g, g * (1 + m * d) = h := ⟨_, div_mul_cancel₀ _ (by positivity : (1 + m * d : ℝ) ≠ 0)⟩
  have g0 : 0 ≤ g := nonneg_of_mul_nonneg_left (by rw [hg]; exact h0) (by positivity : 0 < 1 + m * d)
  have gh : g ≤ h := by rw [← hg]; have := mul_nonneg g0 md.le; linarith
  have it : 1 / t ≤ N := by rw [div_le_iff₀ t0]; have := mul_le_mul_of_nonneg_left rt.le N0; linarith
  have it0 : 0 < 1 / t := by positivity
  refine drop_three k₁ (m := 1) (n := 3) (o := 4) (by decide) (by decide) (by decide) (j := 1) (by decide) (KB N Q) (KD d N Q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ !₂[0, 1, 0] !₂[0, 1, -h] !₂[d * g, 1, -g]
    ⟨memKB rfl one_pos (by linarith) (by linarith), memKD (by ring) one_pos (by linarith) (by linarith)⟩
    ⟨memKB rfl one_pos (by linarith) (by linarith), by rw [h4, ip3]; ring⟩
    ⟨memKD (by ring) one_pos (by linarith) (by have := mul_nonneg J0.le g0; linarith), by rw [h4, ip3]; linear_combination (-1 : ℝ) * hg⟩ !₂[0, 1, -(1 / t)]
    ⟨-(κ * t), neg_ne_zero.2 (by positivity), by rw [hB, smv, smv]; exact v3 (by ring) (by ring) (by field_simp)⟩ (Or.inl (memKB rfl one_pos (by linarith) (by linarith)))
    (fun _ => 1) (fun _ => one_ne_zero) (fun q q1 q2 q3 => ?_) (fun q q' q1 q2 q3 q1' q2' q3' lt => ?_)
  · rintro v ⟨a1, a2, a3, a4⟩ c hc
    have a3 := mul_le_mul_of_nonneg_left a3 hc.le; have a4 := mul_le_mul_of_nonneg_left a4 hc.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · rw [a1, mul_zero]
    · exact mul_pos hc a2
    · linarith
    · linarith
  · rintro v ⟨a1, a2, a3, a4⟩ c hc
    have a3 := mul_le_mul_of_nonneg_left a3 hc.le; have a4 := mul_le_mul_of_nonneg_left a4 hc.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · linear_combination c * a1
    · exact mul_pos hc a2
    · linarith
    · linarith
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply] <;> linarith
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply] <;> linarith
  · rintro v ⟨a1, -⟩; rw [yB, E3 v, ip3, a1]; ring
  · rintro v ⟨a1, -⟩; rw [h3, E3 v, ip3]; linear_combination a1
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    rw [E3 v, E3 v', ip3, a1, b1]; have := acute' NQ N0 Q0 a2 b2 a3 a4 b3 b4; linarith
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    have e1 : v 0 = -(d * v 2) := by linarith
    have e2 : v' 0 = -(d * v' 2) := by linarith
    rw [E3 v, E3 v', ip3, e1, e2]
    have := acute' (N := N * (1 + d ^ 2)) (Q := Q / (1 + d ^ 2)) (a := (1 + d ^ 2) * v 2) (a' := v' 2) (c := v 1) (c' := v' 1) (by field_simp; exact NQ) (by positivity) (by positivity) a2 b2
    have f1 := mul_le_mul_of_nonneg_left a3 J0.le
    rcases le_total 0 (v 2) with c | c <;> rcases le_total 0 (v' 2) with c' | c'
    · have := mul_nonneg c c'; have := mul_nonneg (sq_nonneg d) this; have := mul_pos a2 b2; linarith
    · have i1 := mul_le_mul_of_nonneg_left b3 (mul_nonneg J0.le c)
      have i2 := mul_le_mul_of_nonneg_right a4 (mul_nonneg N0 b2.le)
      have i3 := mul_lt_mul_of_pos_right NQ (mul_pos a2 b2)
      linarith
    · have i1 := mul_le_mul_of_nonneg_left a3 (mul_nonneg J0.le c')
      have i2 := mul_le_mul_of_nonneg_right b4 (mul_nonneg N0 a2.le)
      have i3 := mul_lt_mul_of_pos_right NQ (mul_pos a2 b2)
      linarith
    · have := mul_nonneg (neg_nonneg.2 c) (neg_nonneg.2 c'); have := mul_nonneg (sq_nonneg d) this; have := mul_pos a2 b2; linarith
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [h3, E3 v, pj3, a1]
    have i1 := mul_nonneg N0 (mul_nonneg (sq_nonneg d) a2.le)
    exact memKD (by ring) (by have := mul_pos J0 a2; linarith) (by linarith) (by have := mul_le_mul_of_nonneg_left a4 J0.le; linarith)
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yB, E3 v, pj3]
    have a4' : v 2 ≤ Q * v 1 := by
      rcases le_total 0 (v 2) with c | c
      · have := mul_nonneg (sq_nonneg d) c; linarith
      · have := mul_nonneg Q0 a2.le; linarith
    exact memKB (by ring) (by linarith) (by linarith) (by linarith)
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [h3, h4, E3 v, a1]
    obtain ⟨b1, b2, b3⟩ := tP (v 2 / v 1) (by rw [le_div_iff₀ a2]; exact a3) (by rw [div_le_iff₀ a2]; exact a4)
    obtain ⟨q, hq⟩ : ∃ q, q = v 2 / v 1 := ⟨_, rfl⟩
    have e : v 2 = q * v 1 := by rw [hq]; field_simp
    rw [← hq] at b1 b2 b3
    have b1 := mul_pos b1 a2; have b2 := mul_le_mul_of_nonneg_right b2 a2.le; have b3 := mul_le_mul_of_nonneg_right b3 a2.le
    rw [e]
    exact (mE' _ _ _ (by linarith) (by linarith) (by linarith)).2
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yB, h4, E3 v, show v 0 = -(d * v 2) by linarith]
    obtain ⟨b1, b2, b3⟩ := tU (v 2 / v 1) (by rw [le_div_iff₀ a2]; exact a3) (by rw [← mul_div_assoc, div_le_iff₀ a2]; exact a4)
    obtain ⟨q, hq⟩ : ∃ q, q = v 2 / v 1 := ⟨_, rfl⟩
    have e : v 2 = q * v 1 := by rw [hq]; field_simp
    rw [← hq] at b1 b2 b3
    have b1 := mul_pos b1 a2; have b2 := mul_le_mul_of_nonneg_right b2 a2.le; have b3 := mul_le_mul_of_nonneg_right b3 a2.le
    rw [e]
    exact (mE' _ _ _ (by linarith) (by linarith) (by linarith)).1
  · rcases two q q1 q2 q3 with rfl | rfl
    · rw [one_smul, co.yA, yB, h3, h4]
      have am := mul_pos a0 m0
      have q5 : 0 < r * (1 + m ^ 2) + h * (1 + a * m) := by positivity
      obtain ⟨u1, u2⟩ := mE' a r (-1) (by linarith) (by linarith) (by linarith)
      refine ⟨?_, ?_, u1, u2⟩
      · rw [pj3]; exact memKB (by ring) (by linarith) (by linarith) (by have := mul_nonneg Q0 r0.le; linarith)
      · rw [pj3]; refine memKD (by ring) (by have := mul_pos J0 r0; linarith) (by linarith) ?_
        have i1 := mul_nonneg Q0 (mul_pos J0 r0).le; have i2 := mul_pos J0 (by positivity : 0 < 1 + a * d); linarith
    · rw [one_smul, co.yC, yB, h3, h4]
      have q5 : 0 < k * (1 + m ^ 2) + p * m * h := by positivity
      obtain ⟨u1, u2⟩ := mE' p k 0 (by linarith) (by linarith) (by linarith)
      refine ⟨?_, ?_, u1, u2⟩
      · rw [pj3]; exact memKB (by ring) (by linarith) (by have := mul_nonneg N0 k0.le; linarith) (by have := mul_nonneg Q0 k0.le; linarith)
      · rw [pj3]; refine memKD (by ring) (by have := mul_pos J0 k0; linarith) ?_ ?_
        · have := mul_le_mul_of_nonneg_right C2 k0.le
          have e : p * y * k = d * p := by rw [hd]; ring
          rw [e] at this; linarith
        · have i1 := mul_nonneg Q0 (mul_pos J0 k0).le; have i2 := mul_pos J0 (mul_pos d0 p0); linarith
  · rcases two q q1 q2 q3 with rfl | rfl <;> rcases two q' q1' q2' q3' with rfl | rfl
    · exact (lt_irrefl _ lt).elim
    · rw [co.yA, co.yC, h4]; simp only [ip3]; linarith
    · exact absurd lt (by decide)
    · exact (lt_irrefl _ lt).elim

/-- **Section 3**: the equality case. -/
theorem Bch.equal {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : 0 < y) (e0 : p * y < h) (da : s * (1 + r ^ 2) < k ^ 2 * y)
    (eq : (1 + s * y) * (1 + (k * y) ^ 2) = (h - p * y) * (r * (1 + y ^ 2) + p * y * (1 + s * y))) : False := by
  have n := H.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have ak := n.ak; have rs := n.rs; have a0 := n.a0; have pk := n.pk
  have py := mul_pos p0 y0
  have h0 : 0 < h := by linarith
  have k21 : k ^ 2 < 1 := by have := pow_pos p0 2; linarith
  have sy : s < y := by have := mul_lt_mul_of_pos_right k21 y0; have : 0 < s * r ^ 2 := by positivity
                        linarith
  obtain ⟨A, hA⟩ : ∃ A, A = 1 + s * y + p * r * y := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨v, hv⟩ : ∃ v, v = r * (1 + y ^ 2) + p * y * (1 + s * y) := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  rw [← hv] at eq
  have q' : (1 + y ^ 2) * A = h * v := by
    have : (1 + y ^ 2) * A = (1 + s * y) * (1 + (k * y) ^ 2) + p * y * v := by rw [hv, hA]; linear_combination (-(y ^ 2 * (1 + s * y))) * pk
    linarith
  have hr : 1 < h * r := by
    have i1 : v < r * ((1 + y ^ 2) * A) := by
      have : 0 < p * y * (r ^ 2 + (1 + r ^ 2) * y ^ 2 - s * y) := by
        have := mul_lt_mul_of_pos_right sy y0; have : 0 < r ^ 2 + r ^ 2 * y ^ 2 := by positivity
        exact mul_pos py (by linarith)
      have e : r * ((1 + y ^ 2) * A) - v = p * y * (r ^ 2 + (1 + r ^ 2) * y ^ 2 - s * y) := by rw [hv, hA, ← rs]; ring
      linarith
    rw [q'] at i1
    refine lt_of_mul_lt_mul_right (?_ : _ * v < _ * v) v0.le; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = k * y := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have ad : a < d := by refine lt_of_mul_lt_mul_right (?_ : _ * k < _ * k) k0.le; rw [ak, hd]; linarith
  obtain ⟨m, km⟩ : ∃ m, k * m = y - p * h := ⟨(y - p * h) / k, by field_simp⟩
  have yph : p * h < y := by
    refine lt_of_mul_lt_mul_right (?_ : _ * v < _ * v) v0.le
    have e : p * h * v = p * ((1 + y ^ 2) * A) := by rw [q']; ring
    have e2 : y * v - p * ((1 + y ^ 2) * A) = r * (k ^ 2 * y * (1 + y ^ 2) - s ^ 2 * y - s) := by
      have : k ^ 2 = 1 - p ^ 2 := by linarith
      rw [hv, hA, this, ← rs]; ring
    have i1 := mul_lt_mul_of_pos_right da (by positivity : 0 < 1 + y ^ 2)
    have i2 := mul_lt_mul_of_pos_left sy (mul_pos s0 y0)
    have i3 : 0 < s * r ^ 2 * (1 + y ^ 2) := by positivity
    have := mul_pos r0 (by linarith : 0 < k ^ 2 * y * (1 + y ^ 2) - s ^ 2 * y - s)
    rw [e]; linarith
  have m0 : 0 < m := (mul_pos_iff_of_pos_left k0).1 (by rw [km]; linarith)
  have kdm : k * (d - m) = p * (h - p * y) := by rw [mul_sub, km, hd]; linear_combination y * pk
  have dm : 0 < d - m := (mul_pos_iff_of_pos_left k0).1 (by rw [kdm]; exact mul_pos p0 (by linarith))
  have mdm : m * (d - m) < h ^ 2 := by
    refine lt_of_mul_lt_mul_left (?_ : k * _ < k * _) k0.le
    have e : k * (m * (d - m)) = m * (p * (h - p * y)) := by rw [← kdm]; ring
    have i1 := mul_lt_mul_of_pos_right (by linarith : m < d) (mul_pos p0 (by linarith : 0 < h - p * y))
    have i2 := mul_lt_mul_of_pos_left e0 (mul_pos k0 h0)
    have i3 : 0 < k * y * (p * (p * y)) := by positivity
    rw [e]; rw [hd] at i1; linarith
  obtain ⟨B, hB, B0⟩ : ∃ B : ℝ, B * h = m ^ 2 + h ^ 2 ∧ 0 < B := ⟨_, div_mul_cancel₀ _ h0.ne', by positivity⟩
  have hB' : h ≤ B := by refine le_of_mul_le_mul_right (?_ : _ * h ≤ _ * h) h0; rw [hB]; have := pow_pos m0 2; linarith
  have Jm : 0 < (1 + d ^ 2) * m := by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = max B (d * h / ((1 + d ^ 2) * m)) := ⟨_, rfl⟩
  have NB : B ≤ N := by rw [hN]; exact le_max_left _ _
  have ND : d * h ≤ N * ((1 + d ^ 2) * m) := by rw [← div_le_iff₀ Jm, hN]; exact le_max_right _ _
  have Nr : 1 ≤ N * r := by have := mul_le_mul_of_nonneg_right (hB'.trans NB) r0.le; linarith
  have m2 := pow_pos m0 2
  have h2 := pow_pos h0 2
  have md := mul_pos m0 d0
  have am := mul_pos a0 m0
  have Bm : h ≤ B * (1 + m ^ 2) := by have := mul_pos B0 m2; linarith
  have J1 : 0 < 1 + d ^ 2 := by positivity
  refine H.bde (N := N) (Q := 0) (L := -B) hd km d0 m0 h0.le (by linarith) le_rfl (by rw [mul_zero]; exact one_pos) (by linarith) (by linarith) (fun q q1 q2 => ⟨?_, ?_⟩) (fun q q1 q2 => ⟨?_, ?_, ?_⟩) (fun q q1 q2 => ?_) Nr ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := mul_nonneg dm.le (neg_nonneg.2 q2); linarith
  · have i1 := mul_le_mul_of_nonneg_left q1 dm.le
    have i2 : (d - m) * B ≤ d * h := by
      refine le_of_mul_le_mul_right (?_ : _ * h ≤ _ * h) h0
      have e : (d - m) * B * h = (d - m) * (m ^ 2 + h ^ 2) := by rw [← hB]; ring
      have := mul_lt_mul_of_pos_left mdm m0
      rw [e]; linarith
    linarith
  · have := mul_nonneg h0.le (neg_nonneg.2 q2); linarith
  · have e : B * (h * q) = (m ^ 2 + h ^ 2) * q := by rw [← hB]; ring
    linarith
  · have := mul_nonneg (by positivity : 0 ≤ m ^ 2 + h ^ 2) (neg_nonneg.2 q2); linarith
  · have q3 : q ≤ 0 := by by_contra c; have := mul_pos J1 (not_le.1 c); linarith
    have q4 := neg_nonneg.2 q3
    have i1 : 0 ≤ h * (1 + m * d) * -q := by positivity
    have e : B * (h * (1 + m * d) * q) = (m ^ 2 + h ^ 2) * (1 + m * d) * q := by rw [← hB]; ring
    have i2 : 0 ≤ m * d * (1 + m ^ 2 + h ^ 2) * -q := by positivity
    have i3 := mul_nonneg (by linarith : 0 ≤ m ^ 2 + h ^ 2 - m * d) q4
    exact ⟨by linarith, by linarith, by linarith⟩
  · have i1 := mul_le_mul_of_nonneg_right Nr J1.le; have i2 := mul_lt_mul_of_pos_right ad d0; linarith
  · have := mul_nonneg (by linarith : 0 ≤ N) (sq_nonneg d); linarith
  · have i1 : 0 < r * (1 + m ^ 2) + h * (1 + a * m) := by positivity
    have i2 := mul_le_mul_of_nonneg_right hB' i1.le
    have i3 := mul_lt_mul_of_pos_right hr m2
    have i4 : 0 < h ^ 2 * (a * m) := by positivity
    linarith
  · have := mul_lt_mul_of_pos_left ad m0; have := mul_pos h0 r0; linarith
  · have i1 : 0 < k * (1 + m ^ 2) + p * m * h := by positivity
    have i2 := mul_le_mul_of_nonneg_right hB' i1.le
    have i3 : 0 < h * (k * m ^ 2 + p * m * h) := by positivity
    have := mul_pos p0 m0; linarith
  · have e : k * (p * m - k * h) = -(h - p * y) := by linear_combination p * km - h * pk
    have : p * m - k * h < 0 := by by_contra c; have := mul_nonneg k0.le (not_lt.1 c); linarith
    linarith
  · have e : k * (h * k - m * p) = h - p * y := by linear_combination (-p) * km + h * pk
    have i0 : 0 < h * k - m * p := (mul_pos_iff_of_pos_left k0).1 (by rw [e]; linarith)
    have i1 := mul_pos am i0
    have i2 := mul_pos (mul_pos h0 r0) (mul_pos m0 p0)
    have i3 : 0 < (1 + m ^ 2 + h ^ 2) * (a * p) + (1 + m ^ 2) * (r * k) := by positivity
    linarith

/-- **Section 4, `s < 2/3`.** -/
theorem Bch.narrow {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : 0 < y) (h0 : 0 ≤ h) (e0 : h < p * y) (s2 : s < 2 / 3) (two : k ^ 2 * (y * (1 + s * y)) ≤ p * r) : False := by
  have n := H.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have ak := n.ak; have rs := n.rs; have a0 := n.a0; have pk := n.pk; have p3 := n.p3; have h4 := n.h4
  have py := mul_pos p0 y0
  have k20 := pow_pos k0 2
  have p2 : p ^ 2 ≤ 1 / 9 := by have := mul_le_mul p3 p3 (by linarith) zero_le_one; linarith
  have k2 : 8 / 9 ≤ k ^ 2 := by linarith
  have k89 : 8 / 9 ≤ k := by have := n.k1; have := mul_lt_mul_of_pos_left this k0; linarith
  have H0 : 0 < 1 + r ^ 2 := by positivity
  have ky : k ^ 2 * y ≤ p * r := by have : 0 < k ^ 2 * (y * (s * y)) := by positivity
                                    linarith
  obtain ⟨lam, hl⟩ : ∃ lam, lam = s * (1 + r ^ 2) * y := ⟨_, rfl⟩
  have lam0 : 0 < lam := by rw [hl]; positivity
  have kl : k ^ 2 * lam ≤ p ^ 2 * (1 + r ^ 2) := by
    have := mul_le_mul_of_nonneg_left ky (mul_pos s0 H0).le
    have e : s * (1 + r ^ 2) * (p * r) = p ^ 2 * (1 + r ^ 2) := by rw [← rs]; ring
    rw [e] at this; rw [hl]; linarith
  have l4 : lam ≤ 1 / 4 := by refine le_of_mul_le_mul_left (?_ : k ^ 2 * _ ≤ k ^ 2 * _) k20; linarith
  have sy4 : s * y ≤ 1 / 4 := by have : 0 < s * r ^ 2 * y := by positivity
                                 linarith
  have pry : p * y * r ≤ 1 / 4 := by have : p * y * r = s * r ^ 2 * y := by rw [← rs]; ring
                                     have := mul_pos s0 y0; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = k * y := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have al : a * d = lam := by rw [hd, hl, ← ak]; ring
  have da : d ≤ a := by
    refine le_of_mul_le_mul_right (?_ : _ * k ≤ _ * k) k0
    have : p * r = s * r ^ 2 := by rw [← rs]; ring
    rw [ak, hd]; linarith
  obtain ⟨m, km⟩ : ∃ m, k * m = y - p * h := ⟨(y - p * h) / k, by field_simp⟩
  have dm : d ≤ m := by
    refine le_of_mul_le_mul_left (?_ : k * _ ≤ k * _) k0
    have := mul_lt_mul_of_pos_left e0 p0
    have e5 : k * (k * y) = y - p * (p * y) := by linear_combination y * pk
    rw [km, hd, e5]; linarith
  have m0 : 0 < m := by linarith
  have kmy : k * m ≤ y := by rw [km]; have := mul_nonneg p0.le h0; linarith
  have J0 : 0 < 1 + d ^ 2 := by positivity
  obtain ⟨M, hM, M0⟩ : ∃ M : ℝ, M * ((1 + d ^ 2) * r) = 1 + a * d ∧ 0 < M := ⟨_, div_mul_cancel₀ _ (by positivity : ((1 + d ^ 2) * r : ℝ) ≠ 0), by positivity⟩
  have Mr1 : 1 ≤ M * r := by
    refine le_of_mul_le_mul_right (?_ : _ * (1 + d ^ 2) ≤ _ * (1 + d ^ 2)) J0
    have := mul_le_mul_of_nonneg_right da d0.le; linarith
  have Mr2 : M * r ≤ 5 / 4 := by
    have : 0 ≤ M * r * d ^ 2 := by positivity
    rw [al] at hM; linarith
  have hM' : h ≤ M := by refine le_of_mul_le_mul_right (?_ : _ * r ≤ _ * r) r0; have := mul_lt_mul_of_pos_right e0 r0; linarith
  have am := mul_pos a0 m0
  have m2 := pow_pos m0 2
  have dA : 0 < r * (1 + m ^ 2) + h * (1 + a * m) := by positivity
  have dC : 0 < k * (1 + m ^ 2) + p * m * h := by positivity
  obtain ⟨qA, hA⟩ : ∃ qA, qA * (r * (1 + m ^ 2) + h * (1 + a * m)) = m * (a - m) - h * (r + h) := ⟨_, div_mul_cancel₀ _ dA.ne'⟩
  obtain ⟨qC, hC⟩ : ∃ qC, qC * (k * (1 + m ^ 2) + p * m * h) = p * m - k * h := ⟨_, div_mul_cancel₀ _ dC.ne'⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max 0 (max qA qC) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; exact le_max_left _ _
  have QA : qA ≤ Q := by rw [hQ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have QC : qC ≤ Q := by rw [hQ]; exact (le_max_right _ _).trans (le_max_right _ _)
  have MQ : M * Q < 1 := by
    have pass : ∀ q c : ℝ, 0 < q → 0 < c → q * r ≤ c → c < 4 / 5 * (r * r) → M * q < 1 := fun q c q0 c0 h1 h2 => by
      refine lt_of_mul_lt_mul_right (?_ : _ * (r * r) < _ * (r * r)) (by positivity)
      have i1 := mul_le_mul Mr2 h1 (by positivity) (by norm_num); linarith
    rw [hQ]; rcases max_choice 0 (max qA qC) with w | w <;> rw [w]
    · rw [mul_zero]; exact one_pos
    · rcases max_choice qA qC with w | w <;> rw [w]
      · rcases le_or_gt qA 0 with c | c
        · have := mul_nonneg M0.le (neg_nonneg.2 c); linarith
        · refine pass _ (a * m) c am ?_ ?_
          · have i1 : 0 ≤ qA * (r * m ^ 2 + h * (1 + a * m)) := by positivity
            have i2 := mul_nonneg h0 r0.le; have := sq_nonneg h; linarith
          · refine lt_of_mul_lt_mul_left (?_ : k ^ 4 * _ < k ^ 4 * _) (by positivity)
            have i1 : k ^ 2 * (a * m) ≤ lam := by
              have e : k ^ 2 * (a * m) = (a * k) * (k * m) := by ring
              rw [e, ak, hl]; exact mul_le_mul_of_nonneg_left kmy (by positivity)
            have i2 := mul_le_mul_of_nonneg_left i1 k20.le
            have i3 : p ^ 2 * (1 + r ^ 2) = (s ^ 2 + p ^ 2) * (r * r) := by rw [← rs]; ring
            have i4 : s ^ 2 ≤ 4 / 9 := by have := mul_le_mul s2.le s2.le s0.le (by norm_num); linarith
            have i5 := mul_le_mul k2 k2 (by norm_num) k20.le
            have i6 : s ^ 2 + p ^ 2 < 4 / 5 * k ^ 4 := by linarith
            have i7 := mul_lt_mul_of_pos_right i6 (mul_pos r0 r0)
            rw [i3] at kl; linarith
      · rcases le_or_gt qC 0 with c | c
        · have := mul_nonneg M0.le (neg_nonneg.2 c); linarith
        · have i1 : qC * k ≤ p * m := by
            have i1 : 0 ≤ qC * (k * m ^ 2 + p * m * h) := by positivity
            have i2 := mul_nonneg k0.le h0; linarith
          refine lt_of_mul_lt_mul_right (?_ : _ * (r * k ^ 2) < _ * (r * k ^ 2)) (by positivity)
          have i2 := mul_le_mul_of_nonneg_right i1 k0.le
          have i3 := mul_le_mul_of_nonneg_left kmy p0.le
          have i4 := mul_le_mul Mr2 (by linarith : qC * k * k ≤ p * y) (by positivity) (by norm_num)
          have i5 : p * y = r * (s * y) := by rw [← rs]; ring
          have i6 := mul_le_mul_of_nonneg_left sy4 r0.le
          have i7 := mul_le_mul_of_nonneg_left k2 r0.le
          rw [i5] at i4; linarith
  have hQ1 : h * Q < 1 := by have := mul_le_mul_of_nonneg_right hM' Q0; linarith
  have tP : ∀ q, -M ≤ q → q ≤ Q → 0 < 1 + m ^ 2 - h * q ∧ -M * (1 + m ^ 2 - h * q) ≤ (m ^ 2 + h ^ 2) * q - h ∧ (m ^ 2 + h ^ 2) * q - h ≤ Q * (1 + m ^ 2 - h * q) := fun q q1 q2 => by
    have hq : h * q < 1 := by have := mul_le_mul_of_nonneg_left q2 h0; linarith
    have w : 0 < 1 + m ^ 2 - h * q := by linarith
    have a1 := mul_le_mul_of_nonneg_right q1 w.le; have a2 := mul_le_mul_of_nonneg_right q2 w.le; have a3 := mul_le_mul_of_nonneg_right hM' w.le
    have a4 := mul_nonneg h0 w.le; have a5 := mul_nonneg Q0 w.le
    rcases le_total 0 (q + h) with c | c
    · have b1 := mul_nonneg m2.le c; have b2 := mul_nonneg (by linarith : 0 ≤ 1 - h * q) c
      exact ⟨w, by linarith, by linarith⟩
    · have b1 := mul_nonneg m2.le (neg_nonneg.2 c); have b2 := mul_nonneg (by linarith : 0 ≤ 1 - h * q) (neg_nonneg.2 c)
      exact ⟨w, by linarith, by linarith⟩
  have md := mul_pos m0 d0
  have mdm : m * d ≤ m ^ 2 := by have := mul_le_mul_of_nonneg_left dm m0.le; linarith
  refine H.bde (N := M) (Q := Q) (L := -M) hd km d0 m0 h0 M0.le Q0 MQ le_rfl hM' (fun q q1 q2 => ⟨?_, ?_⟩) tP (fun q q1 q2 => ?_) Mr1 hM.ge ?_ ?_ ?_ ?_ ?_ ?_
  · have i1 := mul_le_mul_of_nonneg_left q1 (sub_nonneg.2 dm); have i2 := mul_le_mul_of_nonneg_left hM' d0.le
    have i3 : 0 < M * (d ^ 2 * m) := by positivity
    linarith
  · have i1 := mul_le_mul_of_nonneg_left q2 (sub_nonneg.2 dm); have i2 := mul_nonneg d0.le h0; have i3 := mul_nonneg d0.le Q0; linarith
  · rcases le_total 0 q with c | c
    · have qQ : q ≤ Q := by have := mul_nonneg (sq_nonneg d) c; linarith
      obtain ⟨b1, b2, b3⟩ := tP q q1 qQ
      have hq : h * q < 1 := by have := mul_le_mul_of_nonneg_left qQ h0; linarith
      have hq0 := mul_nonneg h0 c
      have w : 0 < 1 + m ^ 2 - h * (1 + m * d) * q := by
        have := mul_lt_mul_of_pos_right hq md; linarith
      refine ⟨w, ?_, ?_⟩
      · have i1 : -(h * (1 + m ^ 2 - h * (1 + m * d) * q)) ≤ ((m ^ 2 + h ^ 2 - m * d) * q - h) * (1 + m ^ 2) := by
          have : 0 ≤ q * (m * (m - d)) * (1 + m ^ 2 + h ^ 2) := mul_nonneg (mul_nonneg c (mul_nonneg m0.le (sub_nonneg.2 dm))) (by positivity)
          linarith
        have i2 := mul_nonneg h0 w.le
        have i3 : -(h * (1 + m ^ 2 - h * (1 + m * d) * q)) ≤ (m ^ 2 + h ^ 2 - m * d) * q - h := by
          refine le_of_mul_le_mul_right (?_ : _ * (1 + m ^ 2) ≤ _ * (1 + m ^ 2)) (by positivity)
          have := mul_nonneg i2 m2.le; linarith
        have := mul_le_mul_of_nonneg_right hM' w.le; linarith
      · have i1 := mul_nonneg (sub_nonneg.2 qQ) b1.le
        have i2 := mul_nonneg (mul_nonneg md.le c) (by linarith : 0 ≤ 1 - h * Q)
        have i3 := mul_nonneg (by linarith : 0 ≤ 1 - h * q) (by linarith : 0 ≤ q + h)
        linarith
    · have c' := neg_nonneg.2 c
      obtain ⟨b1, b2, b3⟩ := tP q q1 (c.trans Q0)
      have i1 := mul_nonneg h0 c'
      have i2 := mul_nonneg md.le i1
      have w : 0 < 1 + m ^ 2 - h * (1 + m * d) * q := by linarith
      have i3 := mul_nonneg md.le c'
      have i4 := mul_nonneg M0.le i2
      have i5 := mul_nonneg (by have := sq_nonneg h; linarith : 0 ≤ m ^ 2 + h ^ 2 - m * d) c'
      have i6 := mul_nonneg Q0 w.le
      exact ⟨w, by linarith, by linarith⟩
  · have i1 : p * y ≤ M := by refine le_of_mul_le_mul_right (?_ : _ * r ≤ _ * r) r0; linarith
    have := mul_nonneg M0.le (sq_nonneg d); linarith
  · refine le_of_mul_le_mul_right (?_ : _ * r ≤ _ * r) r0
    have hr : h * r ≤ 1 := by have := mul_lt_mul_of_pos_right e0 r0; linarith
    have i1 := mul_le_mul_of_nonneg_right Mr1 dA.le
    have i2 := mul_nonneg r0.le (by linarith : 0 ≤ 1 - h * r); have i3 := mul_nonneg h0 (by linarith : 0 ≤ 1 - h * r)
    have i4 := mul_pos r0 am; have i5 := mul_nonneg h0 am.le
    linarith
  · rw [← hA]; exact mul_le_mul_of_nonneg_right QA dA.le
  · have i1 := mul_le_mul_of_nonneg_right hM' k0.le
    have i2 : 0 ≤ M * (k * m ^ 2 + p * m * h) := by positivity
    have := mul_pos p0 m0; linarith
  · rw [← hC]; exact mul_le_mul_of_nonneg_right QC dC.le
  · have e : k * (h * k - m * p) = h - p * y := by linear_combination (-p) * km + h * pk
    have i0 : 0 < m * p - h * k := (mul_pos_iff_of_pos_left k0).1 (by linarith)
    have i1 := mul_nonneg (mul_nonneg h0 r0.le) i0.le
    have i2 := mul_nonneg (mul_nonneg h0 k0.le) (by positivity : 0 ≤ m * a + 1)
    have i3 : 2 * m * (r * k) ≤ (1 + m ^ 2) * (r * k) := mul_le_mul_of_nonneg_right (by have := sq_nonneg (m - 1); linarith) (by positivity)
    have i4 : m * p < 2 * m * (r * k) := by
      rw [← rs]; have := mul_lt_mul_of_pos_left (by linarith : s < 2 * k) (mul_pos m0 r0); linarith
    have i5 : 0 ≤ h ^ 2 * (a * p + r * k) := by positivity
    have i6 := mul_pos a0 p0
    linarith

/-- **Type 6 with `y > 0` is impossible.** -/
theorem Bch.positive {p k a r s t y h : ℝ} (H : Bch p k a r s t y h) (y0 : 0 < y) (e0 : h ≠ p * y) : False := by
  rcases H.remaining y0.ne' e0 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, -⟩
  · exact H.equal a1 a2 a3 a4
  · exact H.narrow a1 a2 a3 a4 a5
  · linarith

/-- **Type 6, as far as proved**: in the coordinates of the `B` chart `y = -u` is negative and (4), (5), (6) of section 5 hold. -/
theorem type_six_negative {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 2) (z 3)) (rC : R x (z 2) (z 3) (z 4)) :
    ∃ p k' a r s t u h : ℝ, Bch p k' a r s t (-u) h ∧ 0 < u ∧ -(p * u) < h ∧ s * h < r * u ∧ s < (1 + s ^ 2) * u ∧ (1 / 2 < r → s * (1 + s ^ 2) < k' ^ 2 * u ∧ h * (r * (1 + (k' * u) ^ 2) - p * u) ≤ 1 + u ^ 2) := by
  obtain ⟨p, k', a, r, s, t, y, h, H, y0, e0, -⟩ := type_six_partial k rA rB rC
  have yn : y < 0 := by rcases lt_or_gt_of_ne y0 with q | q; exacts [q, (H.positive q e0).elim]
  have H' : Bch p k' a r s t (-(-y)) h := by rw [_root_.neg_neg]; exact H
  have e1 : -(p * -y) < h := by
    rcases lt_or_gt_of_ne e0 with v | v
    · exact (H'.neg_neg (by linarith) (by linarith)).elim
    · linarith
  exact ⟨p, k', a, r, s, t, -y, h, H', by linarith, e1, H'.left (by linarith) e1⟩

end ChainOfThree
