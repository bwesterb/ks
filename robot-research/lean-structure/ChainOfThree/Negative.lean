import ChainOfThree.Sectors

/-! # Type 6: three stars at `A, C, D` for negative `y = -u` (064z, section 6), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ChainOfThree

/-- The rays `((q-s)/b,1,q)`, `m ≤ q ≤ Q`, at `A = (b,s,-1)`. -/
def KA (b s m Q : ℝ) : Set E := {v | b * v 0 + s * v 1 - v 2 = 0 ∧ 0 < v 1 ∧ m * v 1 ≤ v 2 ∧ v 2 ≤ Q * v 1}

/-- The rays `(0,1,q)`, `l ≤ q ≤ Q`, at `C`. -/
def KC (l Q : ℝ) : Set E := {v | v 0 = 0 ∧ 0 < v 1 ∧ l * v 1 ≤ v 2 ∧ v 2 ≤ Q * v 1}

theorem memKA {b s m Q v0 v1 v2 : ℝ} (h0 : b * v0 + s * v1 - v2 = 0) (h1 : 0 < v1) (h2 : m * v1 ≤ v2) (h3 : v2 ≤ Q * v1) : (!₂[v0, v1, v2] : E) ∈ KA b s m Q := ⟨h0, h1, h2, h3⟩

theorem memKC {l Q v0 v1 v2 : ℝ} (h0 : v0 = 0) (h1 : 0 < v1) (h2 : l * v1 ≤ v2) (h3 : v2 ≤ Q * v1) : (!₂[v0, v1, v2] : E) ∈ KC l Q := ⟨h0, h1, h2, h3⟩

set_option maxHeartbeats 1000000 in
/-- **Section 6**: drop `A, C, D`, keep `B`, `E` and one axis.  Slopes in `[m,Q]` at `A`, `[l,Q]` at `C`, `[Dl,Dh]` at `D`. -/
theorem Cch.acd {p k b s r T h : ℝ} {u : ℝ} (H : Cch p k b s r T (-u) h) {e z m Q l Dl Dh : ℝ} (ke : k * e = h + p * u) (u0 : 0 < u) (e0 : 0 < e) (hz : z * ((1 + s ^ 2) * u - s) = 1)
    (l0 : l ≤ 0) (uQ : 1 ≤ Q * u) (lQ : 0 < 1 + l * Q) (ml : l ≤ m) (ms : m ≤ s) (sQ : s ≤ Q) (mz : m ≤ z) (zQ : z ≤ Q) (wA : 0 < (m - s) * (Q - s) + b ^ 2 * (1 + m * Q))
    (tD : ∀ q, Dl ≤ q → q ≤ Dh → l ≤ q ∧ q ≤ Q ∧ 0 < s * (1 + b ^ 2 + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * q ∧
      m * (s * (1 + b ^ 2 + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * q) ≤ -1 + (s * b ^ 2 + s ^ 3 + (1 + s ^ 2) * u) * q ∧ -1 + (s * b ^ 2 + s ^ 3 + (1 + s ^ 2) * u) * q ≤ Q * (s * (1 + b ^ 2 + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * q))
    (tA : ∀ q, m ≤ q → q ≤ Q → 0 < (1 + s ^ 2) * (p ^ 2 + k ^ 2 * u ^ 2 + k ^ 2 * u * q) - s * k ^ 2 * (q - s) ∧
      Dl * ((1 + s ^ 2) * (p ^ 2 + k ^ 2 * u ^ 2 + k ^ 2 * u * q) - s * k ^ 2 * (q - s)) ≤ (1 + s ^ 2) * (q + k ^ 2 * u) + s * k ^ 2 * u * (q - s) ∧
      (1 + s ^ 2) * (q + k ^ 2 * u) + s * k ^ 2 * u * (q - s) ≤ Dh * ((1 + s ^ 2) * (p ^ 2 + k ^ 2 * u ^ 2 + k ^ 2 * u * q) - s * k ^ 2 * (q - s)))
    (tC : ∀ q, l ≤ q → q ≤ Q → (0 < 1 + b ^ 2 + s * q ∧ m * (1 + b ^ 2 + s * q) ≤ (b ^ 2 + s ^ 2) * q + s ∧ (b ^ 2 + s ^ 2) * q + s ≤ Q * (1 + b ^ 2 + s * q)) ∧
      0 < p ^ 2 + k ^ 2 * u ^ 2 + k ^ 2 * u * q ∧ Dl * (p ^ 2 + k ^ 2 * u ^ 2 + k ^ 2 * u * q) ≤ q + k ^ 2 * u ∧ q + k ^ 2 * u ≤ Dh * (p ^ 2 + k ^ 2 * u ^ 2 + k ^ 2 * u * q))
    (B1 : Dl * (k ^ 2 * u) ≤ 1) (B2 : 1 ≤ Dh * (k ^ 2 * u))
    (E0 : 0 < u * (1 + b ^ 2) + s - s * b * e) (E1 : m * (u * (1 + b ^ 2) + s - s * b * e) ≤ b ^ 2 + s ^ 2 + b * e + s * u) (E2 : b ^ 2 + s ^ 2 + b * e + s * u ≤ Q * (u * (1 + b ^ 2) + s - s * b * e))
    (E3 : 0 < (1 + k ^ 2 * u ^ 2) * u - p * (k * e)) (E4 : Dl * ((1 + k ^ 2 * u ^ 2) * u - p * (k * e)) ≤ 1 + k ^ 2 * u ^ 2 + p * (k * e) * u) (E5 : 1 + k ^ 2 * u ^ 2 + p * (k * e) * u ≤ Dh * ((1 + k ^ 2 * u ^ 2) * u - p * (k * e)))
    (hf : T ≤ Q ∨ l ≤ -(1 / T)) : False := by
  obtain ⟨V, Y, F, t₀, z', ax, k₁, n, co, h3, h4⟩ := H
  have p0 := n.p0; have k0 := n.k0; have b0 := n.a0; have s0 := n.r0; have r0 := n.s0; have T0 := n.t0; have pk := n.pk; have sT := n.rt; have rs := n.rs; have bk := n.ak
  have he : (h - p * -u) / k = e := by rw [div_eq_iff k0.ne']; linarith
  rw [he, _root_.neg_neg] at h3
  have hku : k * -u = -(k * u) := by ring
  rw [hku] at h4
  have yA := co.yA; have yC := co.yB
  have E3' : ∀ v : E, v = !₂[v 0, v 1, v 2] := eta
  have V0 : 0 < 1 + s ^ 2 := by positivity
  have b2 := pow_pos b0 2
  have pV : p * (1 + s ^ 2) = s * (b * k) := by rw [bk, ← rs]; ring
  have iu : 1 / u * u = 1 := by field_simp
  have iu0 : 0 < 1 / u := by positivity
  have iQ : 1 / u ≤ Q := by rw [div_le_iff₀ u0]; exact uQ
  -- from the plane of `D`
  have mD : ∀ w0 w1 w2 : ℝ, p * w0 + k * w1 - k * u * w2 = 0 → 0 < w1 → Dl * w1 ≤ w2 → w2 ≤ Dh * w1 → pj !₂[b, s, -1] !₂[w0, w1, w2] ∈ KA b s m Q ∧ pj !₂[1, 0, 0] !₂[w0, w1, w2] ∈ KC l Q := fun w0 w1 w2 e1 a1 a2 a3 => by
    obtain ⟨q, hq⟩ : ∃ q, q = w2 / w1 := ⟨_, rfl⟩
    have eq : w2 = q * w1 := by rw [hq]; field_simp
    obtain ⟨c1, c2, c3, c4, c5⟩ := tD q (by rw [hq, le_div_iff₀ a1]; exact a2) (by rw [hq, div_le_iff₀ a1]; exact a3)
    have c1 := mul_le_mul_of_nonneg_right c1 a1.le; have c2 := mul_le_mul_of_nonneg_right c2 a1.le
    have c3 := mul_pos c3 a1; have c4 := mul_le_mul_of_nonneg_right c4 a1.le; have c5 := mul_le_mul_of_nonneg_right c5 a1.le
    -- `s b w0 = V (u w2 - w1)`
    have bw : s * (b * w0) = (1 + s ^ 2) * (u * w2 - w1) := by
      refine mul_left_cancel₀ k0.ne' ?_
      have : k * (s * (b * w0)) = (s * (b * k)) * w0 := by ring
      rw [this, ← pV]; linear_combination (1 + s ^ 2) * e1
    obtain ⟨L, hL⟩ : ∃ L, L = b * w0 + s * w1 + -1 * w2 := ⟨_, rfl⟩
    have sL : s * L = (1 + s ^ 2) * (u * (q * w1) - w1) + s ^ 2 * w1 - s * (q * w1) := by rw [hL, ← eq]; linear_combination bw
    have f1 : s * ((b * b + s * s + -1 * -1) * w1 - L * s) = (s * (1 + b ^ 2 + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * q) * w1 := by linear_combination (-s) * sL
    have f2 : s * ((b * b + s * s + -1 * -1) * w2 - L * -1) = (-1 + (s * b ^ 2 + s ^ 3 + (1 + s ^ 2) * u) * q) * w1 := by rw [eq]; linear_combination sL
    refine ⟨?_, ?_⟩
    · rw [pj3, ← hL]
      refine memKA (by rw [hL]; ring) ((mul_pos_iff_of_pos_left s0).1 (by rw [f1]; exact c3)) ?_ ?_
      · refine le_of_mul_le_mul_left (?_ : s * _ ≤ s * _) s0
        have e2 : s * (m * ((b * b + s * s + -1 * -1) * w1 - L * s)) = m * (s * ((b * b + s * s + -1 * -1) * w1 - L * s)) := by ring
        rw [e2, f1, f2]; linarith
      · refine le_of_mul_le_mul_left (?_ : s * _ ≤ s * _) s0
        have e2 : s * (Q * ((b * b + s * s + -1 * -1) * w1 - L * s)) = Q * (s * ((b * b + s * s + -1 * -1) * w1 - L * s)) := by ring
        rw [e2, f1, f2]; linarith
    · rw [pj3]; rw [← eq] at c1 c2; exact memKC (by ring) (by linarith) (by linarith) (by linarith)
  have ND : ∀ L w : ℝ, (p * p + k * k + -(k * u) * -(k * u)) * w - L = (1 + k ^ 2 * u ^ 2) * w - L := fun L w => by linear_combination w * pk
  have mD' : ∀ v0 v1 v2 : ℝ, 0 < (1 + k ^ 2 * u ^ 2) * v1 - (p * v0 + k * v1 + -(k * u) * v2) * k → Dl * ((1 + k ^ 2 * u ^ 2) * v1 - (p * v0 + k * v1 + -(k * u) * v2) * k) ≤ (1 + k ^ 2 * u ^ 2) * v2 - (p * v0 + k * v1 + -(k * u) * v2) * -(k * u) →
      (1 + k ^ 2 * u ^ 2) * v2 - (p * v0 + k * v1 + -(k * u) * v2) * -(k * u) ≤ Dh * ((1 + k ^ 2 * u ^ 2) * v1 - (p * v0 + k * v1 + -(k * u) * v2) * k) → pj !₂[b, s, -1] (pj !₂[p, k, -(k * u)] !₂[v0, v1, v2]) ∈ KA b s m Q ∧ pj !₂[1, 0, 0] (pj !₂[p, k, -(k * u)] !₂[v0, v1, v2]) ∈ KC l Q := fun v0 v1 v2 a1 a2 a3 => by
    rw [pj3 p k (-(k * u)), ND, ND, ND]
    exact mD _ _ _ (by linear_combination (-(p * v0 + k * v1 + -(k * u) * v2)) * pk) a1 a2 a3
  have sub : ∀ v ∈ KA b s m Q, ∀ v' ∈ KA b s m Q, 0 < ⟪v, v'⟫_ℝ := by
    rintro v ⟨a1, a2, a3, a4⟩ v' ⟨c1, c2, c3, c4⟩
    have dg : ∀ q : ℝ, 0 < (s ^ 2 + b ^ 2) + -s * (q + q) + (1 + b ^ 2) * (q * q) := fun q => by
      have : 0 ≤ (q - s) ^ 2 + b ^ 2 * q ^ 2 := by positivity
      linarith
    have co := corners (A := s ^ 2 + b ^ 2) (B := -s) (C := 1 + b ^ 2) (lo := m) (hi := Q) (q := v 2 / v 1) (q' := v' 2 / v' 1) (by linarith) (dg m) (dg Q) (by rw [le_div_iff₀ a2]; exact a3) (by rw [div_le_iff₀ a2]; exact a4) (by rw [le_div_iff₀ c2]; exact c3) (by rw [div_le_iff₀ c2]; exact c4)
    have co := mul_pos co (mul_pos a2 c2)
    have i1 : v 2 / v 1 * v 1 = v 2 := div_mul_cancel₀ _ a2.ne'
    have i2 : v' 2 / v' 1 * v' 1 = v' 2 := div_mul_cancel₀ _ c2.ne'
    obtain ⟨q, hq⟩ : ∃ q, q = v 2 / v 1 := ⟨_, rfl⟩
    obtain ⟨q', hq'⟩ : ∃ q, q = v' 2 / v' 1 := ⟨_, rfl⟩
    rw [← hq] at co i1; rw [← hq'] at co i2
    have j1 : b * v 0 = (q - s) * v 1 := by linear_combination a1 - i1
    have j2 : b * v' 0 = (q' - s) * v' 1 := by linear_combination c1 - i2
    rw [E3' v, E3' v', ip3]
    refine (mul_pos_iff_of_pos_left b2).1 ?_
    have e1 : b ^ 2 * (v 0 * v' 0 + v 1 * v' 1 + v 2 * v' 2) = (b * v 0) * (b * v' 0) + b ^ 2 * (v 1 * v' 1 + v 2 * v' 2) := by ring
    rw [e1, j1, j2, ← i1, ← i2]; linarith
  have two : ∀ q : Fin 5, q ≠ 0 → q ≠ 1 → q ≠ 4 → q = 2 ∨ q = 3 := by decide
  have ax' : ∃ j' : Fin 3, (∀ q : Fin 5, q ≠ 0 → q ≠ 1 → q ≠ 4 → single q ≠ some j') ∧ ∃ f : E, (∃ κ : ℝ, κ ≠ 0 ∧ Y (ax j') = κ • f) ∧ (f ∈ KA b s m Q ∨ f ∈ KC l Q) := by
    rcases hf with hf | hf
    · obtain ⟨κ, f, κ0, f0, -, af, hA⟩ := co.fA
      exact ⟨0, by decide, _, ⟨κ, κ0, hA⟩, Or.inl (memKA (by rw [af]; ring) one_pos (by linarith) (by linarith))⟩
    · obtain ⟨κ, κ0, hB⟩ := co.fB
      have : 0 < 1 / T := by positivity
      exact ⟨1, by decide, !₂[0, 1, -(1 / T)], ⟨-(κ * T), neg_ne_zero.2 (by positivity), by rw [hB, smv, smv]; exact v3 (by ring) (by ring) (by field_simp)⟩, Or.inr (memKC rfl one_pos (by linarith) (by linarith))⟩
  obtain ⟨j', hj', f, f1, f2⟩ := ax'
  have bz : b * ((z - s) / b) = z - s := by field_simp
  refine drop_three k₁ (m := 0) (n := 1) (o := 4) (by decide) (by decide) (by decide) hj' (KA b s m Q) (KC l Q) ?_ ?_ ?_ ?_ ?_ ?_ sub ?_ ?_ ?_ ?_ ?_ !₂[0, 1, s] !₂[(z - s) / b, 1, z] !₂[0, 1, 1 / u]
    ⟨memKA (by ring) one_pos (by linarith) (by linarith), memKC rfl one_pos (by linarith) (by linarith)⟩
    ⟨memKA (by rw [bz]; ring) one_pos (by linarith) (by linarith), by
      rw [h4, ip3]
      refine mul_left_cancel₀ b0.ne' ?_
      have : b * (p * ((z - s) / b) + k * 1 + -(k * u) * z) = p * (b * ((z - s) / b)) + (b * k) * (1 - u * z) := by ring
      rw [this, bz, bk, ← rs]; linear_combination (-r) * hz⟩
    ⟨memKC rfl one_pos (by linarith) (by linarith), by rw [h4, ip3]; linear_combination (-k) * iu⟩ f f1 f2
    (fun _ => 1) (fun _ => one_ne_zero) (fun q q1 q2 q3 => ?_) (fun q q' q1 q2 q3 q1' q2' q3' lt => ?_)
  · rintro v ⟨a1, a2, a3, a4⟩ c hc
    have a3 := mul_le_mul_of_nonneg_left a3 hc.le; have a4 := mul_le_mul_of_nonneg_left a4 hc.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · linear_combination c * a1
    · exact mul_pos hc a2
    · linarith
    · linarith
  · rintro v ⟨a1, a2, a3, a4⟩ c hc
    have a3 := mul_le_mul_of_nonneg_left a3 hc.le; have a4 := mul_le_mul_of_nonneg_left a4 hc.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, smul_eq_mul]
    · rw [a1, mul_zero]
    · exact mul_pos hc a2
    · linarith
    · linarith
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply] <;> linarith
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply] <;> linarith
  · rintro v ⟨a1, -⟩; rw [yA, E3' v, ip3]; linear_combination a1
  · rintro v ⟨a1, -⟩; rw [yC, E3' v, ip3, a1]; ring
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨c1, c2, c3, c4⟩
    rw [E3' v, E3' v', ip3, a1, c1]
    have := acute' (N := -l) (Q := Q) (a := v 2) (a' := v' 2) (c := v 1) (c' := v' 1) (by linarith) (by linarith) (by linarith) a2 c2 (by linarith) a4 (by linarith) c4; linarith
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yC, E3' v, pj3]; have := mul_le_mul_of_nonneg_right ml a2.le
    exact memKC (by ring) (by linarith) (by linarith) (by linarith)
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yA, E3' v, a1, pj3]
    obtain ⟨⟨c1, c2, c3⟩, -⟩ := tC (v 2 / v 1) (by rw [le_div_iff₀ a2]; exact a3) (by rw [div_le_iff₀ a2]; exact a4)
    obtain ⟨q, hq⟩ : ∃ q, q = v 2 / v 1 := ⟨_, rfl⟩
    have eq : v 2 = q * v 1 := by rw [hq]; field_simp
    rw [← hq] at c1 c2 c3
    have c1 := mul_pos c1 a2; have c2 := mul_le_mul_of_nonneg_right c2 a2.le; have c3 := mul_le_mul_of_nonneg_right c3 a2.le
    rw [eq]; exact memKA (by ring) (by linarith) (by linarith) (by linarith)
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yC, h4, E3' v]
    obtain ⟨c1, c2, c3⟩ := tA (v 2 / v 1) (by rw [le_div_iff₀ a2]; exact a3) (by rw [div_le_iff₀ a2]; exact a4)
    obtain ⟨q, hq⟩ : ∃ q, q = v 2 / v 1 := ⟨_, rfl⟩
    have eq : v 2 = q * v 1 := by rw [hq]; field_simp
    rw [← hq] at c1 c2 c3
    have c1 := mul_pos c1 a2; have c2 := mul_le_mul_of_nonneg_right c2 a2.le; have c3 := mul_le_mul_of_nonneg_right c3 a2.le
    have g0 : (1 + s ^ 2) * (p * v 0) = s * k * ((q - s) * v 1) := by
      have : (1 + s ^ 2) * (p * v 0) = (p * (1 + s ^ 2)) * v 0 := by ring
      rw [this, pV]; linear_combination (s * k) * a1 + (s * k) * eq
    have g1 : (1 + s ^ 2) * ((1 + k ^ 2 * u ^ 2) * v 1 - (p * v 0 + k * v 1 + -(k * u) * v 2) * k) = ((1 + s ^ 2) * (p ^ 2 + k ^ 2 * u ^ 2 + k ^ 2 * u * q) - s * k ^ 2 * (q - s)) * v 1 := by
      rw [eq]; linear_combination (-k) * g0 - (1 + s ^ 2) * v 1 * pk
    have g2 : (1 + s ^ 2) * ((1 + k ^ 2 * u ^ 2) * v 2 - (p * v 0 + k * v 1 + -(k * u) * v 2) * -(k * u)) = ((1 + s ^ 2) * (q + k ^ 2 * u) + s * k ^ 2 * u * (q - s)) * v 1 := by
      rw [eq]; linear_combination (k * u) * g0
    refine (mD' _ _ _ ((mul_pos_iff_of_pos_left V0).1 (by rw [g1]; exact c1)) ?_ ?_).2
    · refine le_of_mul_le_mul_left (?_ : (1 + s ^ 2) * _ ≤ (1 + s ^ 2) * _) V0
      rw [g2, mul_left_comm, g1]; linarith
    · refine le_of_mul_le_mul_left (?_ : (1 + s ^ 2) * _ ≤ (1 + s ^ 2) * _) V0
      rw [g2, mul_left_comm, g1]; linarith
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yA, h4, E3' v, a1]
    obtain ⟨-, c1, c2, c3⟩ := tC (v 2 / v 1) (by rw [le_div_iff₀ a2]; exact a3) (by rw [div_le_iff₀ a2]; exact a4)
    obtain ⟨q, hq⟩ : ∃ q, q = v 2 / v 1 := ⟨_, rfl⟩
    have eq : v 2 = q * v 1 := by rw [hq]; field_simp
    rw [← hq] at c1 c2 c3
    have c1 := mul_pos c1 a2; have c2 := mul_le_mul_of_nonneg_right c2 a2.le; have c3 := mul_le_mul_of_nonneg_right c3 a2.le
    have g1 : (1 + k ^ 2 * u ^ 2) * v 1 - (p * 0 + k * v 1 + -(k * u) * v 2) * k = (p ^ 2 + k ^ 2 * u ^ 2 + k ^ 2 * u * q) * v 1 := by rw [eq]; linear_combination (-(v 1)) * pk
    have g2 : (1 + k ^ 2 * u ^ 2) * v 2 - (p * 0 + k * v 1 + -(k * u) * v 2) * -(k * u) = (q + k ^ 2 * u) * v 1 := by rw [eq]; ring
    exact (mD' _ _ _ (by rw [g1]; exact c1) (by rw [g1, g2]; linarith) (by rw [g1, g2]; linarith)).1
  · rcases two q q1 q2 q3 with rfl | rfl
    · rw [one_smul, co.yC, yA, yC, h4]
      have k2 := pow_pos k0 2
      have g1 : (1 + k ^ 2 * u ^ 2) * k - (p * p + k * k + -(k * u) * 0) * k = k * (k ^ 2 * u ^ 2) := by linear_combination (-k) * pk
      have g2 : (1 + k ^ 2 * u ^ 2) * 0 - (p * p + k * k + -(k * u) * 0) * -(k * u) = k * u := by linear_combination (k * u) * pk
      have ku := mul_pos k0 u0
      have B1' := mul_le_mul_of_nonneg_right B1 ku.le; have B2' := mul_le_mul_of_nonneg_right B2 ku.le
      obtain ⟨u1, u2⟩ := mD' p k 0 (by rw [g1]; positivity) (by rw [g1, g2]; linarith) (by rw [g1, g2]; linarith)
      have bp : p * b + k * s = s * ((b * b + s * s + -1 * -1) * k - (b * p + s * k + -1 * 0) * s) := by
        refine mul_left_cancel₀ k0.ne' ?_
        have e1 : k * (p * b + k * s) = p * (b * k) + k ^ 2 * s := by ring
        have e2 : k * (s * ((b * b + s * s + -1 * -1) * k - (b * p + s * k + -1 * 0) * s)) = s * ((b * k) ^ 2 + k ^ 2 - s * p * (b * k)) := by ring
        have e3 : k ^ 2 = 1 - p ^ 2 := by linarith
        rw [e1, e2, bk, e3, ← rs]; ring
      have g0 : 0 < (b * b + s * s + -1 * -1) * k - (b * p + s * k + -1 * 0) * s := (mul_pos_iff_of_pos_left s0).1 (by rw [← bp]; positivity)
      have c1 := mul_le_mul_of_nonneg_right ms g0.le; have c2 := mul_le_mul_of_nonneg_right sQ g0.le
      refine ⟨?_, ?_, u1, u2⟩
      · rw [pj3]; exact memKA (by ring) g0 (by linarith) (by linarith)
      · rw [pj3]; exact memKC (by ring) (by linarith) (by have := mul_nonneg (neg_nonneg.2 l0) k0.le; linarith) (by have := mul_pos (by linarith : 0 < Q) k0; linarith)
    · rw [one_smul, h3, yA, yC, h4]
      obtain ⟨u1, u2⟩ := mD' e u 1 (by linarith) (by linarith) (by linarith)
      refine ⟨?_, ?_, u1, u2⟩
      · rw [pj3]; exact memKA (by ring) (by linarith) (by linarith) (by linarith)
      · rw [pj3]; exact memKC (by ring) (by linarith) (by have := mul_nonneg (neg_nonneg.2 l0) u0.le; linarith) (by linarith)
  · rcases two q q1 q2 q3 with rfl | rfl <;> rcases two q' q1' q2' q3' with rfl | rfl
    · exact (lt_irrefl _ lt).elim
    · rw [co.yC, h3, h4]; simp only [ip3]
      have e1 : 1 * 1 * ((p * p + k * k + -(k * u) * -(k * u)) * (p * e + k * u + 0 * 1) - (p * p + k * k + -(k * u) * 0) * (p * e + k * u + -(k * u) * 1)) = (1 + k ^ 2 * u ^ 2) * (k * u) + k ^ 2 * u ^ 2 * (p * e) := by linear_combination (k * u) * pk
      rw [e1]; positivity
    · exact absurd lt (by decide)
    · exact (lt_irrefl _ lt).elim

/-- A linear function that is nonnegative at both ends. -/
theorem ends {α β x y q : ℝ} (h1 : 0 ≤ α * x + β) (h2 : 0 ≤ α * y + β) (a : x ≤ q) (b : q ≤ y) : 0 ≤ α * q + β := by
  rcases le_total 0 α with c | c
  · have := mul_le_mul_of_nonneg_left a c; linarith
  · have := mul_le_mul_of_nonpos_left b c; linarith

/-- The return `A → D → A` of section 6: the coefficient along `A(z)` stays, the other one shrinks. -/
theorem back {r s u B K p2 z q : ℝ} (s0 : 0 < s) (K0 : 0 < K) (hK : K = 1 - r ^ 2 * s ^ 2) (hp : p2 = r ^ 2 * s ^ 2) (hB : B * K = r ^ 2 * (1 + s ^ 2) ^ 2) (i0 : 0 < (1 + s ^ 2) * u - s) (hz : z * ((1 + s ^ 2) * u - s) = 1) :
    (s * (1 + B + (1 + s ^ 2)) * ((1 + s ^ 2) * (p2 + K * u ^ 2 + K * u * q) - s * K * (q - s)) + s * (s - (1 + s ^ 2) * u) * ((1 + s ^ 2) * (q + K * u) + s * K * u * (q - s)) =
      s * (1 + s ^ 2) * (K * u + s * (1 + r ^ 2)) ^ 2 / K + s * K * ((1 + s ^ 2) * u - s) ^ 2 / (1 + s ^ 2) * ((z - s) * (q - s) + B * (1 + z * q))) ∧
    (-((1 + s ^ 2) * (p2 + K * u ^ 2 + K * u * q) - s * K * (q - s)) + (s * B + s ^ 3 + (1 + s ^ 2) * u) * ((1 + s ^ 2) * (q + K * u) + s * K * u * (q - s)) =
      z * (s * (1 + B + (1 + s ^ 2)) * ((1 + s ^ 2) * (p2 + K * u ^ 2 + K * u * q) - s * K * (q - s)) + s * (s - (1 + s ^ 2) * u) * ((1 + s ^ 2) * (q + K * u) + s * K * u * (q - s))) + s * (1 + s ^ 2) * (K * u + s * (1 + r ^ 2)) ^ 2 / K * (q - z)) := by
  have V0 : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  have eB : B = r ^ 2 * (1 + s ^ 2) ^ 2 / K := by field_simp; linarith
  have ez : z = 1 / ((1 + s ^ 2) * u - s) := by field_simp; linarith
  have i0' := i0.ne'
  have K0' := K0.ne'
  subst hp
  constructor
  · rw [eB, ez]; field_simp; rw [hK]; ring
  · rw [eB, ez]; field_simp; rw [hK]; ring

end ChainOfThree
