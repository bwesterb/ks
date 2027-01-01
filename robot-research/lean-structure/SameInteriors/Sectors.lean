import SameInteriors.Signs

/-! # Type 7: three intervals (064za, section 5), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace SameInteriors

/-- The rays `Z - xY`, `X ≤ x ≤ w`, at `B`. -/
def SB (X w : ℝ) : Set E := {v | v 0 = 0 ∧ 0 < v 2 ∧ X * v 2 ≤ -v 1 ∧ -v 1 ≤ w * v 2}

/-- The rays `Z - yY'`, `Y₁ ≤ y ≤ S`, at `C`. -/
def SC (p k Y₁ S : ℝ) : Set E := {v | p * v 0 + k * v 1 = 0 ∧ 0 < v 2 ∧ Y₁ * v 2 ≤ p * v 1 - k * v 0 ∧ p * v 1 - k * v 0 ≤ S * v 2}

theorem memSB {X w a b c : ℝ} (h0 : a = 0) (h1 : 0 < c) (h2 : X * c ≤ -b) (h3 : -b ≤ w * c) : (!₂[a, b, c] : E) ∈ SB X w := ⟨h0, h1, h2, h3⟩

theorem memSC {p k Y₁ S a b c : ℝ} (h0 : p * a + k * b = 0) (h1 : 0 < c) (h2 : Y₁ * c ≤ p * b - k * a) (h3 : p * b - k * a ≤ S * c) : (!₂[a, b, c] : E) ∈ SC p k Y₁ S := ⟨h0, h1, h2, h3⟩

theorem acute {X W a c a' c' : ℝ} (XW : 0 < 1 + X * W) (X0 : X ≤ 0) (W0 : 0 ≤ W) (c0 : 0 < c) (c0' : 0 < c') (h1 : X * c ≤ a) (h2 : a ≤ W * c) (h1' : X * c' ≤ a') (h2' : a' ≤ W * c') : 0 < a * a' + c * c' := by
  have cc := mul_pos c0 c0'
  have f := mul_pos cc XW
  rcases le_total 0 a with p | p <;> rcases le_total 0 a' with q | q
  · have := mul_nonneg p q; linarith
  · have i1 := mul_le_mul_of_nonneg_left h1' p
    have i2 := mul_le_mul_of_nonneg_right h2 (by have := mul_nonneg (neg_nonneg.2 X0) c0'.le; linarith : 0 ≤ -(X * c'))
    linarith
  · have i1 := mul_le_mul_of_nonneg_right h1 q
    have i2 := mul_le_mul_of_nonneg_left h2' (by have := mul_nonneg (neg_nonneg.2 X0) c0.le; linarith : 0 ≤ -(X * c))
    linarith
  · have := mul_nonneg (neg_nonneg.2 p) (neg_nonneg.2 q); linarith

set_option maxHeartbeats 1000000 in
/-- **Section 5**: `w = 1/i`, `h = 1/j`; `S` is the upper slope at `C`. -/
theorem sectors {p k a r s t i j w h S : ℝ} {V : Type} {Y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k₁ : Five Y F t₀ single z ax) (n : Num p k a r s t) (co : Co Y z ax p k a r t)
    (h3 : Y (z 3) = !₂[(j + p * i) / k, i, 1]) (h4 : Y (z 4) = !₂[-(i + p * j) / k, -j, i * j]) (i0 : 0 < i) (ij : i ≤ j) (wi : w * i = 1) (hj : h * j = 1) (rw' : r ≤ w) (sS : s ≤ S) (hS : h < S) (pwS : p * w * S < 1)
    (hf : (t ≤ w ∧ ∃ κ : ℝ, κ ≠ 0 ∧ Y (ax 1) = κ • !₂[0, -t, 1]) ∨ ∃ κ : ℝ, κ ≠ 0 ∧ Y (ax 2) = κ • !₂[-(k * S), p * S, 1]) : False := by
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have t0 := n.t0; have a0 := n.a0; have rs := n.rs; have pk := n.pk; have ak := n.ak
  have j0 : 0 < j := by linarith
  have w0 : 0 < w := (mul_pos_iff_of_pos_right i0).1 (by rw [wi]; exact one_pos)
  have hh0 : 0 < h := (mul_pos_iff_of_pos_right j0).1 (by rw [hj]; exact one_pos)
  have S0 : 0 < S := by linarith
  have k2 := pow_pos k0 2
  have ek : k ^ 2 = 1 - p ^ 2 := by linarith
  have k21 : k ^ 2 < 1 := by have := pow_pos p0 2; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = j + p * i := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have jd : j < d := by rw [hd]; have := mul_pos p0 i0; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (j + p * i) / k := ⟨_, rfl⟩
  have kδ : k * δ = d := by rw [hδ, hd]; field_simp
  have δ0 : 0 < δ := by rw [hδ]; positivity
  rw [← hδ] at h3
  obtain ⟨P, hP⟩ : ∃ P, P = i + p * j := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have δj : j ^ 2 < δ ^ 2 := by
    refine lt_of_mul_lt_mul_left (?_ : k ^ 2 * _ < k ^ 2 * _) k2.le
    have e : k ^ 2 * δ ^ 2 = d ^ 2 := by rw [← kδ]; ring
    have i1 := mul_lt_mul_of_pos_right k21 (pow_pos j0 2)
    have i2 := pow_lt_pow_left₀ jd j0.le two_ne_zero
    rw [e]; linarith
  obtain ⟨N, hN⟩ : ∃ N, N = δ * δ + i * i + 1 * 1 := ⟨_, rfl⟩
  have kN : k ^ 2 * N = k ^ 2 * (1 + i ^ 2) + d ^ 2 := by rw [hN, ← kδ]; ring
  have i2 := pow_pos i0 2
  have j2 := pow_pos j0 2
  have Ni : 0 < N - 1 - i ^ 2 := by rw [hN]; have : 0 < δ * δ := by positivity
                                    linarith
  have Nj : 0 < N - 1 - j ^ 2 := by rw [hN]; linarith
  have N1 : 0 < N - 1 := by linarith
  have N0 : 0 < N := by linarith
  have jS : 1 < j * S := by rw [← hj]; have := mul_lt_mul_of_pos_left hS j0; linarith
  have pS : p * S < i := by
    have := mul_lt_mul_of_pos_right pwS i0
    have e : p * w * S * i = p * S * (w * i) := by ring
    rw [e, wi] at this; linarith
  have pij : p < i * j := by
    have e1 : p * w * h < 1 := by have := mul_lt_mul_of_pos_left hS (mul_pos p0 w0); linarith
    have := mul_lt_mul_of_pos_right e1 (mul_pos i0 j0)
    have e : p * w * h * (i * j) = p * (w * i) * (h * j) := by ring
    rw [e, wi, hj] at this; linarith
  have M0 : 0 < N - 1 + j * S := by have := mul_pos j0 S0; linarith
  obtain ⟨X, hX⟩ : ∃ X, X = (i - p * S * N - i * j * S) / (N - 1 + j * S) := ⟨_, rfl⟩
  have XM : X * (N - 1 + j * S) = i - p * S * N - i * j * S := by rw [hX]; exact div_mul_cancel₀ _ M0.ne'
  have XpS : X ≤ -(p * S) := by
    refine le_of_mul_le_mul_right (?_ : _ * (N - 1 + j * S) ≤ _ * (N - 1 + j * S)) M0
    rw [XM]; have := mul_pos (by linarith : 0 < j * S - 1) (by linarith : 0 < i - p * S); linarith
  have X0 : X ≤ 0 := by have := mul_pos p0 S0; linarith
  have iX : 0 < i + X := by
    refine (mul_pos_iff_of_pos_right M0).1 ?_
    have := mul_pos N0 (by linarith : 0 < i - p * S)
    rw [add_mul, XM]; linarith
  have XB : 0 < 1 + X * w := by have := mul_pos w0 iX; linarith
  have pXS : -(p * X) ≤ S := by
    refine le_of_mul_le_mul_right (?_ : _ * (N - 1 + j * S) ≤ _ * (N - 1 + j * S)) M0
    have e : -(p * X) * (N - 1 + j * S) = -p * (i - p * S * N - i * j * S) := by rw [← XM]; ring
    rw [e]
    have i1 : 0 < S * (k ^ 2 * N - 1 - p * (i * j)) := by
      rw [kN, hd, ek]
      refine mul_pos S0 ?_
      have i3 := mul_pos p0 (sub_pos.2 pij)
      linarith
    have i3 : 0 < j * S ^ 2 := by positivity
    have i4 := mul_pos p0 i0
    have e2 : S * (k ^ 2 * N - 1 - p * (i * j)) = S * N - p ^ 2 * S * N - S - p * i * j * S := by rw [ek]; ring
    linarith
  -- the lower denominators
  have NX : 0 < N - 1 + i * X := by
    refine (mul_pos_iff_of_pos_right M0).1 ?_
    have e : (N - 1 + i * X) * (N - 1 + j * S) = (N - 1) * (N - 1 + j * S) + i * (i - p * S * N - i * j * S) := by rw [← XM]; ring
    have i1 := mul_pos N1 Ni
    have i3 := mul_pos (mul_pos i0 N0) (by linarith : 0 < i - p * S)
    have i4 := mul_pos (mul_pos j0 S0) Ni
    rw [e]; linarith
  -- the slope at `C` of the lower end
  have wP : w * P - p * w * d = k ^ 2 := by rw [hP, hd, ek]; linear_combination (1 - p ^ 2) * wi
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, Y₀ = (k ^ 2 - X * P) / d := ⟨_, rfl⟩
  have dY : d * Y₀ = k ^ 2 - X * P := by rw [hY₀]; field_simp
  have YM : Y₀ * (N - 1 + j * S) = S * N + j - j ^ 2 * S := by
    refine mul_left_cancel₀ d0.ne' ?_
    have e : d * (Y₀ * (N - 1 + j * S)) = k ^ 2 * (N - 1 + j * S) - P * (i - p * S * N - i * j * S) := by rw [← XM, ← mul_assoc, dY]; ring
    rw [e]
    have e3 : P * p - d = -(k ^ 2 * j) := by rw [hP, hd, ek]; ring
    have e4 : k ^ 2 * (N - 1 + j * S) - P * (i - p * S * N - i * j * S) - d * (S * N + j - j ^ 2 * S) = k ^ 2 * N * (1 - j * S) + (P * p - d + k ^ 2 * j) * (S * N) - k ^ 2 + k ^ 2 * j * S - P * i + P * i * j * S - d * j + d * j ^ 2 * S := by ring
    refine sub_eq_zero.1 ?_
    rw [e4, e3, kN, hP, hd, ek]; ring
  have YS : Y₀ ≤ S := by
    refine le_of_mul_le_mul_right (?_ : _ * (N - 1 + j * S) ≤ _ * (N - 1 + j * S)) M0
    rw [YM]; have := mul_pos (by linarith : 0 < j * S - 1) (by linarith : 0 < S + j); linarith
  have hY : h ≤ Y₀ := by
    refine le_of_mul_le_mul_right (?_ : _ * (N - 1 + j * S) ≤ _ * (N - 1 + j * S)) M0
    rw [YM]
    refine le_of_mul_le_mul_left (?_ : j * _ ≤ j * _) j0
    have e : j * (h * (N - 1 + j * S)) = (h * j) * (N - 1 + j * S) := by ring
    rw [e, hj]; have := mul_pos (by linarith : 0 < j * S - 1) Nj; linarith
  have pp : p * p + k * k + 0 * 0 = 1 := by linarith
  -- from the plane of `D` to those of `B` and `C`
  have mD : ∀ v0 v1 v2 : ℝ, 0 < N * v2 - (δ * v0 + i * v1 + 1 * v2) → X * (N * v2 - (δ * v0 + i * v1 + 1 * v2)) ≤ -(N * v1 - (δ * v0 + i * v1 + 1 * v2) * i) → -(N * v1 - (δ * v0 + i * v1 + 1 * v2) * i) ≤ w * (N * v2 - (δ * v0 + i * v1 + 1 * v2)) →
      pj !₂[1, 0, 0] (pj !₂[δ, i, 1] !₂[v0, v1, v2]) ∈ SB X w ∧ pj !₂[p, k, 0] (pj !₂[δ, i, 1] !₂[v0, v1, v2]) ∈ SC p k (-(p * w)) S := fun v0 v1 v2 a1 a2 a3 => by
    rw [pj3 δ i 1, ← hN]
    obtain ⟨L, hL⟩ : ∃ L, L = δ * v0 + i * v1 + 1 * v2 := ⟨_, rfl⟩
    rw [← hL] at a1 a2 a3 ⊢
    obtain ⟨q0, e0⟩ : ∃ q, q = N * v0 - L * δ := ⟨_, rfl⟩
    obtain ⟨q1, e1⟩ : ∃ q, q = N * v1 - L * i := ⟨_, rfl⟩
    obtain ⟨q2, e2⟩ : ∃ q, q = N * v2 - L * 1 := ⟨_, rfl⟩
    have pl : δ * q0 + i * q1 + q2 = 0 := by rw [e0, e1, e2]; linear_combination (-N) * hL + L * hN
    rw [← e0, ← e1, ← e2]
    rw [← e1] at a2 a3
    have e2' : N * v2 - L = q2 := by rw [e2]; ring
    rw [e2'] at a1 a2 a3
    refine ⟨?_, ?_⟩
    · rw [pj3]; exact memSB (by ring) (by linarith) (by linarith) (by linarith)
    · have f : d * (p * q1 - k * q0) = k ^ 2 * q2 + q1 * P := by
        have : d * (k * q0) = k ^ 2 * (δ * q0) := by rw [← kδ]; ring
        rw [mul_sub, this, hP, hd]; linear_combination (-(k ^ 2)) * pl + i * q1 * pk
      have lo : -(p * w) * q2 ≤ p * q1 - k * q0 := by
        refine le_of_mul_le_mul_left (?_ : d * _ ≤ d * _) d0
        rw [f]; have := mul_le_mul_of_nonneg_right a3 P0.le
        rw [← wP]; linarith
      have hi : p * q1 - k * q0 ≤ S * q2 := by
        refine le_of_mul_le_mul_left (?_ : d * _ ≤ d * _) d0
        rw [f]; have i1 := mul_le_mul_of_nonneg_right a2 P0.le
        have i2 := mul_le_mul_of_nonneg_left YS (mul_pos d0 a1).le
        have e : d * q2 * Y₀ = (k ^ 2 - X * P) * q2 := by rw [← dY]; ring
        rw [e] at i2; linarith
      rw [pj3, pp]
      have e : p * (1 * q1 - (p * q0 + k * q1 + 0 * q2) * k) - k * (1 * q0 - (p * q0 + k * q1 + 0 * q2) * p) = p * q1 - k * q0 := by ring
      refine memSC (by linear_combination (-(p * q0 + k * q1)) * pk) (by linarith) ?_ ?_
      · rw [e]; linarith
      · rw [e]; linarith
  -- the axis
  have ax' : ∃ j' : Fin 3, (∀ q : Fin 5, q ≠ 1 → q ≠ 2 → q ≠ 3 → single q ≠ some j') ∧ ∃ f : E, (∃ κ : ℝ, κ ≠ 0 ∧ Y (ax j') = κ • f) ∧ (f ∈ SB X w ∨ f ∈ SC p k (-(p * w)) S) := by
    have pw := mul_pos p0 w0
    rcases hf with ⟨tw, hf⟩ | hf
    · exact ⟨1, by decide, _, hf, Or.inl (memSB rfl one_pos (by linarith) (by linarith))⟩
    · have e : p * (p * S) - k * -(k * S) = S := by linear_combination S * pk
      exact ⟨2, by decide, _, hf, Or.inr (memSC (by ring) one_pos (by rw [e]; linarith) (by rw [e]; linarith))⟩
  obtain ⟨j', hj', f, f1, f2⟩ := ax'
  have yB := co.yB; have yC := co.yC
  have E3 : ∀ v : E, v = !₂[v 0, v 1, v 2] := eta
  have hE : ∃ E0, E0 = -(h + p * w) / k := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ := hE
  have kE : k * E0 = -(h + p * w) := by rw [hE0]; field_simp
  have yE : (w * h) • Y (z 4) = !₂[E0, -w, 1] := by
    rw [h4, smv, hE0]
    exact v3 (by field_simp; linear_combination (-h) * wi + (-(p * w)) * hj) (by linear_combination (-w) * hj) (by linear_combination (h * j) * wi + hj)
  have yA : (-1 : ℝ) • Y (z 0) = !₂[-a, -r, 1] := by rw [co.yA, smv]; exact v3 (by ring) (by ring) (by ring)
  have two : ∀ q : Fin 5, q ≠ 1 → q ≠ 2 → q ≠ 3 → q = 0 ∨ q = 4 := by decide
  -- `A`
  have aδ : k ^ 2 * (a * δ) = s * (1 + r ^ 2) * d := by rw [← ak, ← kδ]; ring
  have LA : δ * -a + i * -r + 1 * 1 ≤ 1 - j * s := by
    refine le_of_mul_le_mul_left (?_ : k ^ 2 * _ ≤ k ^ 2 * _) k2
    have e : k ^ 2 * (δ * -a + i * -r + 1 * 1) = -(k ^ 2 * (a * δ)) - k ^ 2 * (i * r) + k ^ 2 := by ring
    have i1 : s * j ≤ s * d := mul_le_mul_of_nonneg_left jd.le s0.le
    have i3 := mul_le_mul_of_nonneg_right k21.le (mul_pos s0 j0).le
    have i4 : 0 < s * r ^ 2 * d := by positivity
    have i5 : 0 < k ^ 2 * (i * r) := by positivity
    rw [e, aδ]; linarith
  have aδ0 := mul_pos a0 δ0
  have inA : pj !₂[1, 0, 0] (pj !₂[δ, i, 1] !₂[-a, -r, 1]) ∈ SB X w ∧ pj !₂[p, k, 0] (pj !₂[δ, i, 1] !₂[-a, -r, 1]) ∈ SC p k (-(p * w)) S := by
    have ir := mul_pos i0 r0
    refine mD _ _ _ (by linarith) ?_ ?_
    · obtain ⟨L, hL⟩ : ∃ L, L = δ * -a + i * -r + 1 * 1 := ⟨_, rfl⟩
      rw [← hL] at LA ⊢
      -- at `C`: `sN + jL ≤ Y₀ (N-L)`
      have L1 : 0 < N - L := by have := mul_pos j0 s0; linarith
      have c1 : 0 ≤ N - j ^ 2 - j * Y₀ := by
        refine nonneg_of_mul_nonneg_left (?_ : 0 ≤ _ * (N - 1 + j * S)) M0
        have e : (N - j ^ 2 - j * Y₀) * (N - 1 + j * S) = (N - j ^ 2) * (N - 1 + j * S) - j * (S * N + j - j ^ 2 * S) := by rw [← YM]; ring
        rw [e]; have := mul_pos N0 Nj; linarith
      have c2 := mul_nonneg c1 (sub_nonneg.2 sS)
      have c3 := mul_le_mul_of_nonneg_right LA (by linarith : 0 ≤ j + Y₀)
      have c4 : s * N + j * L ≤ Y₀ * (N - L) := by linarith
      -- back to `B`
      have f : P * (N * r + L * i) = k ^ 2 * (N - L) - d * (s * N + j * L) := by
        have t1 : N * (P * r + d * s - k ^ 2) = -(k ^ 2 * L) - d * j * L - P * L * i := by
          have e1 : d * j + P * i + k ^ 2 = k ^ 2 * N := by rw [kN, hP, hd, ek]; ring
          have e2 : k ^ 2 * L = k ^ 2 - P * r - d * s := by
            have : k ^ 2 * L = -(k ^ 2 * (a * δ)) - k ^ 2 * (i * r) + k ^ 2 := by rw [hL]; ring
            rw [this, aδ, hP, hd, ek, ← rs]; ring
          linear_combination N * e2 + L * e1
        linarith
      refine le_of_mul_le_mul_left (?_ : P * _ ≤ P * _) P0
      have c5 := mul_le_mul_of_nonneg_left c4 d0.le
      have e5 : d * (Y₀ * (N - L)) = (k ^ 2 - X * P) * (N - L) := by rw [← dY]; ring
      rw [e5] at c5
      have e6 : P * -(N * -r - L * i) = P * (N * r + L * i) := by ring
      rw [e6, f, mul_one]; linarith
    · have i1 := mul_nonneg (sub_nonneg.2 rw') Ni.le
      have i3 := mul_pos aδ0 (by linarith : 0 < i + w)
      have e : w * (N * 1 - (δ * -a + i * -r + 1 * 1)) - -(N * -r - (δ * -a + i * -r + 1 * 1) * i) = (w - r) * (N - 1 - i ^ 2) + a * δ * (i + w) + (w * i - 1) * (r + i) := by ring
      rw [wi, sub_self, zero_mul, add_zero] at e
      linarith
  have inE : pj !₂[1, 0, 0] (pj !₂[δ, i, 1] !₂[E0, -w, 1]) ∈ SB X w ∧ pj !₂[p, k, 0] (pj !₂[δ, i, 1] !₂[E0, -w, 1]) ∈ SC p k (-(p * w)) S := by
    have le : 0 < -(δ * E0) := by rw [hE0]; have : 0 < δ * ((h + p * w) / k) := by positivity
                                  have e : -(δ * (-(h + p * w) / k)) = δ * ((h + p * w) / k) := by ring
                                  rw [e]; exact this
    obtain ⟨g, hg⟩ : ∃ g, g = -(δ * E0) := ⟨_, rfl⟩
    have eL : δ * E0 + i * -w + 1 * 1 = -g := by rw [hg]; linear_combination (-1 : ℝ) * wi
    rw [← hg] at le
    refine mD _ _ _ (by rw [eL]; linarith) ?_ ?_
    · rw [eL]
      have c4 : h * N - j * g ≤ Y₀ * (N + g) := by
        have i1 := mul_le_mul_of_nonneg_right hY (by linarith : 0 ≤ N + g)
        have := mul_pos j0 le; have := mul_pos hh0 le; linarith
      have kg : k ^ 2 * g = d * (h + p * w) := by rw [hg, ← kδ]; linear_combination (-(k * δ)) * kE
      have f : P * (N * w - g * i) = k ^ 2 * (N + g) - d * (h * N - j * g) := by
        have e1 : d * j + P * i + k ^ 2 = k ^ 2 * N := by rw [kN, hP, hd, ek]; ring
        have e2 : P * w - k ^ 2 + d * h = k ^ 2 * g := by rw [kg]; linear_combination wP
        linear_combination N * e2 - g * e1
      refine le_of_mul_le_mul_left (?_ : P * _ ≤ P * _) P0
      have c5 := mul_le_mul_of_nonneg_left c4 d0.le
      have e5 : d * (Y₀ * (N + g)) = (k ^ 2 - X * P) * (N + g) := by rw [← dY]; ring
      rw [e5] at c5
      have e6 : P * -(N * -w - -g * i) = P * (N * w - g * i) := by ring
      rw [e6, f]; linarith
    · rw [eL]; have := mul_pos le (by linarith : 0 < i + w); linarith
  have pw := mul_pos p0 w0
  have pS0 := mul_pos p0 S0
  refine drop_three k₁ (m := 1) (n := 2) (o := 3) (by decide) (by decide) (by decide) hj' (SB X w) (SC p k (-(p * w)) S) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ !₂[0, 0, 1] !₂[0, -w, 1] !₂[-(k * h), p * h, 1]
    ⟨memSB rfl one_pos (by linarith) (by linarith), memSC (by ring) one_pos (by linarith) (by linarith)⟩
    ⟨memSB rfl one_pos (by linarith) (by linarith), by rw [h3, ip3]; linear_combination (-1 : ℝ) * wi⟩
    ⟨memSC (by ring) one_pos (by have : p * (p * h) - k * -(k * h) = h := by linear_combination h * pk
                                 rw [this]; linarith) (by have : p * (p * h) - k * -(k * h) = h := by linear_combination h * pk
                                                          rw [this]; linarith), by rw [h3, ip3]; linear_combination (-h) * kδ - h * hd - hj⟩ f f1 f2
    ![-1, 1, 1, 1, w * h] (by intro q; fin_cases q; exacts [by norm_num, one_ne_zero, one_ne_zero, one_ne_zero, (mul_pos w0 hh0).ne']) (fun q q1 q2 q3 => ?_) (fun q q' q1 q2 q3 q1' q2' q3' lt => ?_)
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
  · rintro v ⟨a1, -⟩; rw [yC, E3 v, ip3]; linear_combination a1
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    rw [E3 v, E3 v', ip3, a1, b1]; have := acute XB X0 w0.le a2 b2 a3 a4 b3 b4; linarith
  · rintro v ⟨a1, a2, a3, a4⟩ v' ⟨b1, b2, b3, b4⟩
    have := acute (X := -(p * w)) (W := S) (by linarith) (by linarith) S0.le a2 b2 a3 a4 b3 b4
    have e : v 0 * v' 0 + v 1 * v' 1 = (p * v 1 - k * v 0) * (p * v' 1 - k * v' 0) := by linear_combination (-(v 0 * v' 0 + v 1 * v' 1)) * pk + (p * v' 0 + k * v' 1) * a1
    rw [E3 v, E3 v', ip3, e]; exact this
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yC, E3 v, pj3, pp, a1]
    have a3 := mul_le_mul_of_nonneg_left a3 p0.le; have a4 := mul_le_mul_of_nonneg_left a4 p0.le
    have i1 := mul_le_mul_of_nonneg_right pXS a2.le
    have e : p * (1 * v 1 - (p * 0 + k * v 1 + 0 * v 2) * k) - k * (1 * 0 - (p * 0 + k * v 1 + 0 * v 2) * p) = p * v 1 := by ring
    refine memSC (by linear_combination (-(k * v 1)) * pk) (by linarith) ?_ ?_
    · rw [e]; linarith
    · rw [e]; linarith
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yB, E3 v, pj3]
    have b : v 1 = p * (p * v 1 - k * v 0) := by linear_combination (-(v 1)) * pk + k * a1
    have a3 := mul_le_mul_of_nonneg_left a3 p0.le; have a4 := mul_le_mul_of_nonneg_left a4 p0.le
    rw [← b] at a3 a4
    have i1 := mul_le_mul_of_nonneg_right XpS a2.le
    have i3 : p * p * (w * v 2) ≤ 1 * (w * v 2) := mul_le_mul_of_nonneg_right (by have := mul_pos k0 k0; linarith) (by positivity)
    exact memSB (by ring) (by linarith) (by linarith) (by linarith)
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yC, h3, E3 v, a1]
    have b1 : 0 < N * v 2 - (δ * 0 + i * v 1 + 1 * v 2) := by have := mul_pos NX a2; have := mul_le_mul_of_nonneg_left a3 i0.le; linarith
    refine (mD _ _ _ b1 ?_ ?_).2
    · have i1 : 0 ≤ (-v 1 - X * v 2) * (N - 1 + i * X) := mul_nonneg (by linarith) NX.le
      -- `(x - X)(N-1+iX) + (1-ix)(x+i) + ...`
      have i3 : 0 ≤ (w * v 2 - -v 1) * (-v 1 + i * v 2) := mul_nonneg (by linarith) (by have := mul_pos iX a2; linarith)
      have i4 := mul_nonneg i0.le i3
      refine le_of_mul_le_mul_right (?_ : _ * v 2 ≤ _ * v 2) a2
      have i5 : 0 ≤ (-v 1 - X * v 2) * (N * v 2 - (δ * 0 + i * v 1 + 1 * v 2)) := mul_nonneg (by linarith) b1.le
      have e : i * ((w * v 2 - -v 1) * (-v 1 + i * v 2)) = (v 2 + i * v 1) * (-v 1 + i * v 2) := by linear_combination (v 2 * (-v 1 + i * v 2)) * wi
      rw [e] at i4; linarith
    · have i1 := mul_nonneg (by linarith : 0 ≤ w * v 2 - -v 1) Ni.le
      have e : w * (N * v 2 - (δ * 0 + i * v 1 + 1 * v 2)) - -(N * v 1 - (δ * 0 + i * v 1 + 1 * v 2) * i) = (w * v 2 - -v 1) * (N - 1 - i ^ 2) + (w * i - 1) * (i * v 2 - v 1) := by ring
      rw [wi, sub_self, zero_mul, add_zero] at e
      linarith
  · rintro v ⟨a1, a2, a3, a4⟩
    rw [yB, h3, E3 v]
    obtain ⟨y, hy⟩ : ∃ y, y = p * v 1 - k * v 0 := ⟨_, rfl⟩
    rw [← hy] at a3 a4
    have b : v 1 = p * y := by rw [hy]; linear_combination (-(v 1)) * pk + k * a1
    have b0 : v 0 = -(k * y) := by rw [hy]; linear_combination (-(v 0)) * pk + p * a1
    have eL : δ * v 0 + i * v 1 + 1 * v 2 = v 2 - j * y := by rw [b, b0]; linear_combination (-y) * kδ - y * hd
    have pwj : p * w * j < j ^ 2 := by
      have := mul_lt_mul_of_pos_right pij (mul_pos w0 j0)
      have e : i * j * (w * j) = (w * i) * j ^ 2 := by ring
      rw [e, wi] at this; linarith
    have b1 : 0 < N * v 2 - (v 2 - j * y) := by
      have i1 := mul_le_mul_of_nonneg_left a3 j0.le
      have i3 := mul_pos (by linarith : 0 < N - 1 - p * w * j) a2; linarith
    refine (mD _ _ _ (by rw [eL]; exact b1) ?_ ?_).1
    · rw [eL, b]
      have i1 : 0 ≤ (S * v 2 - y) * (p * N + j * (i + X)) := mul_nonneg (by linarith) (by positivity)
      have e : -(N * (p * y) - (v 2 - j * y) * i) - X * (N * v 2 - (v 2 - j * y)) = (S * v 2 - y) * (p * N + j * (i + X)) + v 2 * (i - p * S * N - i * j * S - X * (N - 1 + j * S)) := by ring
      rw [XM, sub_self, mul_zero, add_zero] at e
      linarith
    · rw [eL, b]
      have i1 : 0 ≤ (y - -(p * w) * v 2) * (w * j + p * N + i * j) := mul_nonneg (by linarith) (by positivity)
      have i3 : 0 ≤ i * (w * (N - 1) - i - p * w * (w * j + p * N + i * j)) := by
        have e : i * (w * (N - 1) - i - p * w * (w * j + p * N + i * j)) = (w * i) * (k ^ 2 * N - 1 - p * (w * j) - p * (i * j)) - i ^ 2 := by rw [ek]; ring
        rw [e, wi, kN, hd, ek]
        have i5 := mul_pos p0 (sub_pos.2 pij)
        have i6 : p * (w * j) < j ^ 2 := by linarith
        linarith
      have i4 := mul_nonneg (nonneg_of_mul_nonneg_right i3 i0) a2.le
      linarith
  · rcases two q q1 q2 q3 with rfl | rfl
    · change pj (Y (z 1)) ((-1 : ℝ) • Y (z 0)) ∈ _ ∧ pj (Y (z 2)) ((-1 : ℝ) • Y (z 0)) ∈ _ ∧ pj (Y (z 1)) (pj (Y (z 3)) ((-1 : ℝ) • Y (z 0))) ∈ _ ∧ pj (Y (z 2)) (pj (Y (z 3)) ((-1 : ℝ) • Y (z 0))) ∈ _
      rw [yA, yB, yC, h3]
      refine ⟨?_, ?_, inA.1, inA.2⟩
      · rw [pj3]; exact memSB (by ring) (by norm_num) (by linarith) (by linarith)
      · rw [pj3, pp]
        have e : p * (1 * -r - (p * -a + k * -r + 0 * 1) * k) - k * (1 * -a - (p * -a + k * -r + 0 * 1) * p) = s := by linear_combination ak + r * rs
        refine memSC (by linear_combination (p * a + k * r) * pk) (by norm_num) ?_ ?_
        · rw [e]; linarith
        · rw [e]; linarith
    · change pj (Y (z 1)) ((w * h) • Y (z 4)) ∈ _ ∧ pj (Y (z 2)) ((w * h) • Y (z 4)) ∈ _ ∧ pj (Y (z 1)) (pj (Y (z 3)) ((w * h) • Y (z 4))) ∈ _ ∧ pj (Y (z 2)) (pj (Y (z 3)) ((w * h) • Y (z 4))) ∈ _
      rw [yE, yB, yC, h3]
      refine ⟨?_, ?_, inE.1, inE.2⟩
      · rw [pj3]; exact memSB (by ring) (by norm_num) (by linarith) (by linarith)
      · rw [pj3, pp]
        have e : p * (1 * -w - (p * E0 + k * -w + 0 * 1) * k) - k * (1 * E0 - (p * E0 + k * -w + 0 * 1) * p) = h := by linear_combination (-1 : ℝ) * kE
        refine memSC (by linear_combination (-(p * E0 - k * w)) * pk) (by norm_num) ?_ ?_
        · rw [e]; linarith
        · rw [e]; linarith
  · rcases two q q1 q2 q3 with rfl | rfl <;> rcases two q' q1' q2' q3' with rfl | rfl
    · exact (lt_irrefl _ lt).elim
    · change 0 < (-1 : ℝ) * (w * h) * _
      have e : (-1 : ℝ) * (w * h) * (⟪Y (z 3), Y (z 3)⟫_ℝ * ⟪Y (z 0), Y (z 4)⟫_ℝ - ⟪Y (z 3), Y (z 0)⟫_ℝ * ⟪Y (z 3), Y (z 4)⟫_ℝ) = ⟪Y (z 3), Y (z 3)⟫_ℝ * ⟪(-1 : ℝ) • Y (z 0), (w * h) • Y (z 4)⟫_ℝ - ⟪Y (z 3), (-1 : ℝ) • Y (z 0)⟫_ℝ * ⟪Y (z 3), (w * h) • Y (z 4)⟫_ℝ := by
        simp only [real_inner_smul_left, real_inner_smul_right]; ring
      rw [e, yA, yE, h3]; simp only [ip3]
      obtain ⟨g, hg⟩ : ∃ g, g = -(δ * E0) := ⟨_, rfl⟩
      have kg : k ^ 2 * g = d * (h + p * w) := by rw [hg, ← kδ]; linear_combination (-(k * δ)) * kE
      have e0 : 0 < -E0 := by rw [hE0]; have : 0 < (h + p * w) / k := by positivity
                              have e : -(-(h + p * w) / k) = (h + p * w) / k := by ring
                              rw [e]; exact this
      have e1 : (δ * δ + i * i + 1 * 1) * (-a * E0 + -r * -w + 1 * 1) - (δ * -a + i * -r + 1 * 1) * (δ * E0 + i * -w + 1 * 1) = (1 + i ^ 2) * (a * -E0) + (1 + i ^ 2) * (r * w + 1) + δ ^ 2 * (r * w + 1) - (r * i - 1) * g + (w * i - 1) * (1 - i * r - δ * a) := by rw [hg]; ring
      rw [e1, wi, sub_self, zero_mul, add_zero]
      have i1 : r * i * g ≤ δ ^ 2 * (r * w) := by
        refine le_of_mul_le_mul_left (?_ : k ^ 2 * _ ≤ k ^ 2 * _) k2
        have e3 : k ^ 2 * (r * i * g) = r * d * (i * (h + p * w)) := by rw [show k ^ 2 * (r * i * g) = r * i * (k ^ 2 * g) by ring, kg]; ring
        have e4 : k ^ 2 * (δ ^ 2 * (r * w)) = r * d * (d * w) := by rw [← kδ]; ring
        rw [e3, e4]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have i5 : i * h ≤ 1 := by rw [← hj]; have := mul_le_mul_of_nonneg_left ij hh0.le; linarith
        have i6 : 1 ≤ j * w := by rw [← wi]; have := mul_le_mul_of_nonneg_left ij w0.le; linarith
        have e5 : d * w = j * w + p * (w * i) := by rw [hd]; ring
        have e6 : i * (h + p * w) = i * h + p * (w * i) := by ring
        rw [e5, e6]; linarith
      have g0 : 0 < g := by rw [hg]; have := mul_pos δ0 e0; linarith
      have : 0 < (1 + i ^ 2) * (a * -E0) := by positivity
      have : 0 < (1 + i ^ 2) * (r * w + 1) := by positivity
      have : 0 < δ ^ 2 := by positivity
      linarith
    · exact absurd lt (by decide)
    · exact (lt_irrefl _ lt).elim

/-- **Like signs, `i ≤ j`.** -/
theorem Sev.same {p k a r s t i j : ℝ} (H : Sev p k a r s t i j) (i0 : 0 < i) (ij : i ≤ j) : False := by
  have n := H.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have t0 := n.t0; have rs := n.rs; have pk := n.pk; have p3 := n.p3
  have j0 : 0 < j := by linarith
  have k2 := pow_pos k0 2
  have ek : k ^ 2 = 1 - p ^ 2 := by linarith
  have p21 : p ^ 2 < 1 := by linarith
  have ii := mul_self_le_mul_self i0.le ij
  have d0 : 0 < j + p * i := by positivity
  -- the first test
  have t1 : k ^ 2 * (r + i) + (r * j - s * i) * (j + p * i) ≤ 0 := by
    rcases H.like i0 j0 with q | q
    · exfalso
      rw [ek] at q
      have i1 := mul_pos j0 (sub_pos.2 p21)
      have i3 := mul_nonneg (mul_pos p0 i0).le (sub_nonneg.2 ii)
      have i4 : 0 < j * (j * j - p ^ 2 * (i * i)) := mul_pos j0 (by have := mul_lt_mul_of_pos_right p21 (mul_pos i0 i0); linarith)
      linarith
    · exact q
  have sr : r * j < s * i := by
    by_contra q; have := mul_nonneg (by linarith : 0 ≤ r * j - s * i) d0.le; have := mul_pos k2 (by linarith : 0 < r + i); linarith
  -- the second test
  have t2 : (k ^ 2 * (1 + j ^ 2) + (i + p * j) ^ 2) * i ≤ (i + p * j) * j * (j + p * i) := by
    rcases H.bc.like j0 i0 with q | q
    · exact q
    · exfalso; have := mul_pos (by linarith : 0 < s * i - r * j) (by positivity : 0 < i + p * j); have := mul_pos k2 (by linarith : 0 < s + j); linarith
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / i := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have wi : w * i = 1 := by rw [hw]; field_simp
  obtain ⟨q, hq⟩ : ∃ q, q = i / j := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q ≤ 1 := by rw [hq, div_le_one j0]; exact ij
  have hj : q * w * j = 1 := by rw [hq, hw]; field_simp
  have sq : r < s * q := by rw [hq, ← mul_div_assoc, lt_div_iff₀ j0]; exact sr
  have ei : i = 1 / w := by rw [hw]; field_simp
  have ej : j = 1 / (q * w) := by rw [hq, hw]; field_simp
  have three : k ^ 2 * (q ^ 2 * w * (r * w + 1)) ≤ (s * q - r) * (1 + p * q) := by
    have := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ q ^ 2 * w ^ 2)
    have e : q ^ 2 * w ^ 2 * (k ^ 2 * (r + i) + (r * j - s * i) * (j + p * i)) = k ^ 2 * (q ^ 2 * w * (r * w + 1)) - (s * q - r) * (1 + p * q) := by rw [ei, ej]; field_simp; ring
    rw [e] at this; linarith
  have four : k ^ 2 * q ^ 3 * w ^ 2 + q ^ 3 + p * q ^ 2 ≤ p + p ^ 2 * q := by
    have := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ q ^ 3 * w ^ 3)
    have e : q ^ 3 * w ^ 3 * ((i + p * j) * j * (j + p * i)) - q ^ 3 * w ^ 3 * ((k ^ 2 * (1 + j ^ 2) + (i + p * j) ^ 2) * i) = p + p ^ 2 * q - (k ^ 2 * q ^ 3 * w ^ 2 + q ^ 3 + p * q ^ 2) := by rw [ek, ei, ej]; field_simp; ring
    linarith
  have q2 := q_lt p0 p3 k0 q0 w0 q1 four
  have hs := h_lt p0 p3 pk k0 q0 w0 r0 s0 rs q2 three
  -- the third test
  have five := (show Sev p k (a * p + r * k) s r (1 / (p * t)) (-(q * w)) (-w) by
    have := H.both
    rwa [show -1 / j = -(q * w) by rw [hq, hw]; field_simp, show -1 / i = -w by rw [hw]; ring] at this).ce (U := q + p) (by positivity) hs (by have := mul_le_mul_of_nonneg_right q1 w0.le; linarith) (by have := mul_lt_mul_of_pos_right sq w0; linarith) (by ring)
  have five' : (k ^ 2 * (1 + (q * w) ^ 2) + (w * (1 + p * q)) ^ 2) * (s - q * w) ≤ w * (1 + p * q) * (q + p) * (1 + s * (q * w)) := by
    have e : w + p * (q * w) = w * (1 + p * q) := by ring
    rw [e] at five; exact five
  have rw' := r_le p0 p3 pk k0 q0 w0 r0 s0 rs q2 hs sq three five'
  have one : 4 * (p ^ 2 * (1 + r ^ 2) * (1 + s ^ 2)) ≤ k ^ 4 := by
    refine le_of_mul_le_mul_right (?_ : _ * r ^ 2 ≤ _ * r ^ 2) (by positivity)
    have := n.am
    have e : 4 * (p ^ 2 * (1 + r ^ 2) * (1 + s ^ 2)) * r ^ 2 = 4 * (r ^ 2 + (r * s) ^ 2) * (p ^ 2 * (1 + r ^ 2)) := by ring
    rw [e, rs]; linarith
  have six := pws_lt p0 pk k0 q0 w0 r0 s0 rs hs one three four five'
  obtain ⟨-, -, V, Y, F, t₀, z, ax, k₁, -, co, h3, h4⟩ := H
  rcases le_or_gt t w with tw | tw
  · exact sectors k₁ n co h3 h4 i0 ij wi hj rw' le_rfl hs (by linarith) (Or.inl ⟨tw, co.fB⟩)
  · obtain ⟨κ, κ0, hC⟩ := co.fC
    have pst := n.pst
    have pt := mul_pos p0 t0
    have sT : s < 1 / (p * t) := by rw [lt_div_iff₀ pt]; linarith
    refine sectors k₁ n co h3 h4 i0 ij wi hj rw' sT.le (by linarith) (by rw [mul_one_div, div_lt_one pt]; exact mul_lt_mul_of_pos_left tw p0) (Or.inr ⟨-(κ * (p * t)), neg_ne_zero.2 (by positivity), ?_⟩)
    rw [hC, smv, smv]; exact v3 (by field_simp) (by field_simp) (by ring)

/-- All signs. -/
theorem Sev.false {p k a r s t i j : ℝ} (H : Sev p k a r s t i j) : False := by
  have like : ∀ {p k a r s t i j : ℝ}, Sev p k a r s t i j → 0 < i → 0 < j → False := fun {p k a r s t i j} H i0 j0 => by
    rcases le_total i j with q | q
    · exact H.same i0 q
    · exact H.bc.same j0 q
  have opp : ∀ {p k a r s t i j : ℝ}, Sev p k a r s t i j → 0 < i → j < 0 → False := fun {p k a r s t i j} H i0 j0 => by
    have H' : Sev p k a r s t i (-(-j)) := by rw [neg_neg]; exact H
    exact H'.opposite i0 (by linarith)
  have m : ∀ u : ℝ, u < 0 → 0 < -1 / u := fun u h => div_pos_of_neg_of_neg (by norm_num) h
  have m' : ∀ u : ℝ, 0 < u → -1 / u < 0 := fun u h => div_neg_of_neg_of_pos (by norm_num) h
  rcases lt_or_gt_of_ne H.1 with p1 | p1 <;> rcases lt_or_gt_of_ne H.2.1 with p2 | p2
  · exact like H.de (m _ p1) (m _ p2)
  · exact opp H.de (m _ p1) (m' _ p2)
  · exact opp H p1 p2
  · exact like H p1 p2

/-- **064za: type 7 is impossible.** -/
theorem type_seven {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 3) (z 4)) (rC : R x (z 2) (z 3) (z 4)) : False := by
  obtain ⟨y, p, k', a, r, s, t, k₁, rr, n, co⟩ := coordinates k rA
  have rB := (rr _ _ _).2 rB
  have rC := (rr _ _ _).2 rC
  have k0 := n.k0; have p0 := n.p0; have pk := n.pk
  obtain ⟨d0, d1, d2, hd⟩ : ∃ d0 d1 d2, y (z 3) = !₂[d0, d1, d2] := ⟨_, _, _, eta _⟩
  obtain ⟨e0, e1, e2, he⟩ : ∃ e0 e1 e2, y (z 4) = !₂[e0, e1, e2] := ⟨_, _, _, eta _⟩
  have par := k₁.sys.rays.not_parallel
  have nB : ∀ q : Fin 5, q ≠ 1 → ∀ c : ℝ, y (z q) ≠ !₂[c, 0, 0] := fun q hq c h => par (z 1) (z q) (k₁.inj _ _ hq.symm) c (by rw [co.yB, h, smv]; exact v3 (by ring) (by ring) (by ring))
  have nC : ∀ q : Fin 5, q ≠ 2 → ∀ c : ℝ, y (z q) ≠ !₂[c * p, c * k', 0] := fun q hq c h => par (z 2) (z q) (k₁.inj _ _ hq.symm) c (by rw [co.yC, h, smv]; exact v3 rfl rfl (by ring))
  have DB := k₁.non 1 3 (by decide); have EB := k₁.non 1 4 (by decide)
  unfold R at rB rC
  rw [co.yB, hd, he, ip3, ip3, ip3, ip3] at rB
  rw [co.yC, hd, he, ip3, ip3, ip3, ip3] at rC
  rw [co.yB, hd, ip3] at DB; rw [co.yB, he, ip3] at EB
  have DB : d0 ≠ 0 := fun q => DB (by rw [q]; ring)
  have EB : e0 ≠ 0 := fun q => EB (by rw [q]; ring)
  have qB : d1 * e1 + d2 * e2 = 0 := by linarith
  have qC : (k' * d0 - p * d1) * (k' * e0 - p * e1) + d2 * e2 = 0 := by linear_combination rC + (-(d2 * e2)) * pk
  -- the third components are not 0
  have third : ∀ d0 d1 d2 e0 e1 e2 : ℝ, d1 * e1 + d2 * e2 = 0 → (k' * d0 - p * d1) * (k' * e0 - p * e1) + d2 * e2 = 0 → d0 ≠ 0 → e0 ≠ 0 → (∀ c : ℝ, (!₂[d0, d1, d2] : E) ≠ !₂[c, 0, 0]) → (∀ c : ℝ, (!₂[d0, d1, d2] : E) ≠ !₂[c * p, c * k', 0]) → d2 ≠ 0 := by
    intro d0 d1 d2 e0 e1 e2 q1 q2 D0 E0 nb nc z0
    rw [z0, zero_mul, add_zero] at q1 q2
    rcases mul_eq_zero.1 q1 with u | u
    · exact nb d0 (v3 rfl u z0)
    · rcases mul_eq_zero.1 q2 with v | v
      · refine nc (d1 / k') (v3 ?_ (by field_simp) z0)
        field_simp; linarith
      · rw [u, mul_zero, sub_zero] at v
        exact (mul_ne_zero k0.ne' E0) v
  have D2 := third d0 d1 d2 e0 e1 e2 qB qC DB EB (by rw [← hd]; exact nB 3 (by decide)) (by rw [← hd]; exact nC 3 (by decide))
  have E2 := third e0 e1 e2 d0 d1 d2 (by linarith) (by linarith) EB DB (by rw [← he]; exact nB 4 (by decide)) (by rw [← he]; exact nC 4 (by decide))
  have de : d2 * e2 ≠ 0 := mul_ne_zero D2 E2
  have D1 : d1 ≠ 0 := fun q => de (by rw [q] at qB; linarith)
  obtain ⟨g, hg⟩ : ∃ g, g = k' * d0 - p * d1 := ⟨_, rfl⟩
  rw [← hg] at qC
  have g0 : g ≠ 0 := fun q => de (by rw [q] at qC; linarith)
  have q1 : e1 = -(d2 * e2) / d1 := by field_simp; linarith
  have q0 : k' * e0 - p * e1 = -(d2 * e2) / g := by field_simp; linarith
  have q3 : e0 = (-(d2 * e2) / g + p * (-(d2 * e2) / d1)) / k' := by rw [← q0, ← q1]; field_simp; ring
  have q4 : d0 = (g + p * d1) / k' := by rw [hg]; field_simp; ring
  refine Sev.false (Sev.of (i := d1 / d2) (j := g / d2) (by positivity) (by positivity) k₁ n co (1 / d2) (d1 * g / (d2 ^ 2 * e2)) (by positivity) (by positivity) ?_ ?_)
  · rw [hd, smv, q4]; exact v3 (by field_simp) (by field_simp) (by field_simp)
  · rw [he, smv, q3, q1]; exact v3 (by field_simp; ring) (by field_simp) (by field_simp)

end SameInteriors
