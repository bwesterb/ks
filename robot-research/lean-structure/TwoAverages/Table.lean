import TwoAverages.Data
import TwoAverages.Shape
import TwoAverages.Gaps

/-! # The numbers: a table of `K`, checked by the kernel -/

namespace TwoAverages

open Real TenRequired SharedWinner

set_option maxRecDepth 100000

/-! ### Arctangents -/

lemma atan_near {P : ℤ} (p0 : 0 ≤ P) (p1 : P ≤ 6 * 10 ^ 11) {α : ℤ}
    (h : |P * horner P 20 * 10 ^ 12 - α * (scale : ℤ)| ≤ (scale : ℤ) * 3) :
    |arctan ((P:ℝ) / 10 ^ 12) - α / 10 ^ 12| ≤ 14 / 10 ^ 12 := by
  have hs := scale_pos
  have e := horner_atan P
  have h : |(P:ℝ) * horner P 20 * 10 ^ 12 - α * (scale : ℝ)| ≤ (scale : ℝ) * 3 := by exact_mod_cast h
  rw [e, show (scale:ℝ) * atanSum 21 ((P:ℝ) / 10 ^ 12) * 10 ^ 12 - α * scale =
    scale * (10 ^ 12 * (atanSum 21 ((P:ℝ) / 10 ^ 12) - α / 10 ^ 12)) by ring, abs_mul, abs_of_pos hs] at h
  have h := le_of_mul_le_mul_left h hs
  rw [abs_mul, abs_of_pos (by positivity)] at h
  have x0 : (0:ℝ) ≤ (P:ℝ) / 10 ^ 12 := by have : (0:ℝ) ≤ P := by exact_mod_cast p0
                                          positivity
  have x1 : (P:ℝ) / 10 ^ 12 ≤ 3 / 5 := by
    have : (P:ℝ) ≤ 6 * 10 ^ 11 := by exact_mod_cast p1
    rw [div_le_iff₀ (by norm_num)]; linarith
  have up := (atan_series x0 10).2
  have lo := (atan_series x0 11).1
  rw [show 2 * 10 + 1 = 21 by norm_num] at up
  rw [show 2 * 11 = 22 by norm_num] at lo
  generalize (P:ℝ) / 10 ^ 12 = x at *
  have s : atanSum 22 x = atanSum 21 x - x ^ 43 / 43 := by
    unfold atanSum; rw [Finset.sum_range_succ]; norm_num; ring
  have pw : x ^ 43 ≤ 1 / 10 ^ 9 * (43 / 100) := (pow_le_pow_left₀ x0 x1 43).trans (by norm_num)
  rw [s] at lo
  have := abs_le.1 (show |atanSum 21 x - α / 10 ^ 12| ≤ 3 / 10 ^ 12 by
    rw [le_div_iff₀ (by norm_num)]; linarith)
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma sin_two_atan {x : ℝ} : sin (2 * arctan x) = 2 * x / (1 + x ^ 2) := by
  have p : (0:ℝ) < 1 + x ^ 2 := by positivity
  have := sqrt_pos.2 p
  have q := sq_sqrt p.le
  rw [sin_two_mul, sin_arctan, cos_arctan]
  field_simp
  rw [q]

/-- `arcsin y` from the tangent of its half. -/
lemma asin_half {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) :
    ((2 * x) ^ 2 ≤ y ^ 2 * (1 + x ^ 2) ^ 2 → 2 * arctan x ≤ arcsin y ∨ 1 < y) ∧
      (y ^ 2 * (1 + x ^ 2) ^ 2 ≤ (2 * x) ^ 2 → arcsin y ≤ 2 * arctan x) := by
  have p : (0:ℝ) < 1 + x ^ 2 := by positivity
  have a0 : 0 ≤ arctan x := arctan_nonneg.2 x0
  have a1 : arctan x ≤ π / 4 := by rw [← arctan_one]; exact arctan_strictMono.monotone x1
  have hπ := pi_pos
  have m : 2 * arctan x ∈ Set.Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  constructor
  · intro h
    by_cases y1 : 1 < y
    · exact Or.inr y1
    · left
      rw [le_arcsin_iff_sin_le m ⟨by linarith, not_lt.1 y1⟩, sin_two_atan, div_le_iff₀ p]
      rw [← mul_pow] at h
      exact le_of_sq_le_sq h (by positivity)
  · intro h
    rw [← arcsin_sin m.1 m.2]
    refine monotone_arcsin ?_
    rw [sin_two_atan, le_div_iff₀ p]
    rw [← mul_pow] at h
    exact le_of_sq_le_sq h (by positivity)

lemma tan_two_atan {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) : arctan (2 * x / (1 - x ^ 2)) = 2 * arctan x :=
  (two_mul_arctan (by linarith) x1).symm

/-! ### The check -/

/-- One entry: `c` the cosine of `2v`. -/
def kOne (j : ℕ) (c p r a b k : ℤ) : Bool :=
  decide (0 ≤ p ∧ p ≤ 6 * 10 ^ 11 - 10 ^ 4 ∧ 0 ≤ r ∧ r ≤ 6 * 10 ^ 11 - 10 ^ 4) &&
  decide (4 * (4 * p ^ 2 * 10 ^ 24) * 10 ^ 15 ≤ 3 * (10 ^ 15 - c - 2000) * (10 ^ 24 + p ^ 2) ^ 2) &&
  decide (3 * (10 ^ 15 - c + 2000) * (10 ^ 24 + (p + 10 ^ 4) ^ 2) ^ 2 ≤ 4 * (4 * (p + 10 ^ 4) ^ 2 * 10 ^ 24) * 10 ^ 15) &&
  decide (4 * r ^ 2 * 10 ^ 24 * (10 ^ 15 + 3 * (c + 2000)) ≤ (10 ^ 15 - c - 2000) * (10 ^ 24 - r ^ 2) ^ 2) &&
  decide ((10 ^ 15 - c + 2000) * (10 ^ 24 - (r + 10 ^ 4) ^ 2) ^ 2 ≤ 4 * (r + 10 ^ 4) ^ 2 * 10 ^ 24 * (10 ^ 15 + 3 * (c - 2000))) &&
  decide (|p * horner p 20 * 10 ^ 12 - a * (scale : ℤ)| ≤ (scale : ℤ) * 3) &&
  decide (|r * horner r 20 * 10 ^ 12 - b * (scale : ℤ)| ≤ (scale : ℤ) * 3) &&
  decide (|320 * 10 ^ 36 - 480 * 577350269189 * 10 ^ 24 + 577350269189 * j * 10 ^ 24 - 1920 * 318309886184 * a * 10 ^ 12 +
    1920 * 577350269189 * 318309886184 * b - 960 * 10 ^ 24 * k| ≤ 960 * 10 ^ 24)

theorem k_checked : ∀ j < 241, j = 0 ∨
    kOne j (cosI j) (pT.getD j 0) (rT.getD j 0) (aT.getD j 0) (bT.getD j 0) (kT.getD j 0) = true := by decide +kernel

lemma z1_num : |z1 - 577350269189 / 10 ^ 12| ≤ 1 / 10 ^ 12 := by
  have s := z1_sq; have p := z1_pos
  rw [abs_le]; constructor <;> norm_num <;> nlinarith

lemma pi_inv_num : |1 / π - 318309886184 / 10 ^ 12| ≤ 1 / 10 ^ 12 := by
  have p := pi_pos
  have a := pi_gt_d20; have b := pi_lt_d20
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ p]; norm_num at a b ⊢; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ p]; norm_num at a b ⊢; linarith

noncomputable def kv (j : ℕ) : ℝ := (kT.getD j 0 : ℤ) / 10 ^ 12

lemma h0_num : |h0 - 893163974770 / 10 ^ 13| ≤ 2 / 10 ^ 12 := by
  have s : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have p := sqrt_nonneg (3:ℝ)
  unfold h0
  rw [abs_le]; constructor <;> norm_num <;> nlinarith

set_option maxHeartbeats 1600000 in
/-- **The table of `K/π`.** -/
theorem K_table {j : ℕ} (hj : j ≤ 240) : |K (j * (hD / 2)) / π - kv j| ≤ 2 / 10 ^ 8 := by
  have hπ := pi_pos
  rcases k_checked j (by omega) with rfl | h
  · have : kv 0 = 44658198738 / 10 ^ 12 := by
      unfold kv; rw [show kT.getD 0 0 = 44658198738 by decide +kernel]; norm_num
    rw [Nat.cast_zero, zero_mul, K_zero, this, show π / 2 * h0 / π = h0 / 2 by field_simp]
    have := abs_le.1 h0_num
    rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith [this.1, this.2]
  set v := (j:ℝ) * (hD / 2) with hv
  have v0 : 0 ≤ v := by have := hD_pos; positivity
  have v1 : v ≤ π / 4 := by
    have : (j:ℝ) ≤ 240 := by exact_mod_cast hj
    rw [hv]; unfold hD; nlinarith only [this, hπ]
  have hc := cosI_ok j
  rw [show (j:ℝ) * hD = 2 * v by rw [hv]; ring] at hc
  unfold kv
  simp only [kOne, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p0, p1, r0, r1⟩, p2⟩, p3⟩, r2⟩, r3⟩, ha⟩, hb⟩, hk⟩ := h
  generalize cosI j = c at *
  generalize pT.getD j 0 = p at *
  generalize rT.getD j 0 = r at *
  generalize aT.getD j 0 = α at *
  generalize bT.getD j 0 = β at *
  generalize kT.getD j 0 = k at *
  have A := abs_le.1 (atan_near p0 (by linarith) ha)
  have B := abs_le.1 (atan_near r0 (by linarith) hb)
  have p0 : (0:ℝ) ≤ p := by exact_mod_cast p0
  have p1 : (p:ℝ) ≤ 6 * 10 ^ 11 - 10 ^ 4 := by exact_mod_cast p1
  have r0 : (0:ℝ) ≤ r := by exact_mod_cast r0
  have r1 : (r:ℝ) ≤ 6 * 10 ^ 11 - 10 ^ 4 := by exact_mod_cast r1
  have p2 : 4 * (4 * (p:ℝ) ^ 2 * 10 ^ 24) * 10 ^ 15 ≤ 3 * (10 ^ 15 - c - 2000) * (10 ^ 24 + p ^ 2) ^ 2 := by exact_mod_cast p2
  have p3 : 3 * (10 ^ 15 - (c:ℝ) + 2000) * (10 ^ 24 + (p + 10 ^ 4) ^ 2) ^ 2 ≤ 4 * (4 * (p + 10 ^ 4) ^ 2 * 10 ^ 24) * 10 ^ 15 := by
    exact_mod_cast p3
  have r2 : 4 * (r:ℝ) ^ 2 * 10 ^ 24 * (10 ^ 15 + 3 * (c + 2000)) ≤ (10 ^ 15 - c - 2000) * (10 ^ 24 - r ^ 2) ^ 2 := by
    exact_mod_cast r2
  have r3 : (10 ^ 15 - (c:ℝ) + 2000) * (10 ^ 24 - (r + 10 ^ 4) ^ 2) ^ 2 ≤
      4 * (r + 10 ^ 4) ^ 2 * 10 ^ 24 * (10 ^ 15 + 3 * (c - 2000)) := by exact_mod_cast r3
  have hk : |320 * 10 ^ 36 - 480 * 577350269189 * 10 ^ 24 + 577350269189 * j * 10 ^ 24 - 1920 * 318309886184 * α * 10 ^ 12 +
    1920 * 577350269189 * 318309886184 * β - 960 * 10 ^ 24 * (k:ℝ)| ≤ 960 * 10 ^ 24 := by exact_mod_cast hk
  -- the sines and cosines
  obtain ⟨s0, s1⟩ := sin_sq_le v0 v1
  have q2 : √(3 / 2 : ℝ) ^ 2 = 3 / 2 := sq_sqrt (by norm_num)
  have cs : cos (2 * v) = 1 - 2 * sin v ^ 2 := by rw [cos_two_mul]; linarith [sin_sq_add_cos_sq v]
  rw [cs] at hc
  set y := √(3 / 2) * sin v with hy
  have y0 : 0 ≤ y := by positivity
  have y2 : y ^ 2 = 3 / 2 * sin v ^ 2 := by rw [hy, mul_pow, q2]
  have ys : sin v ^ 2 = 2 / 3 * y ^ 2 := by linarith
  rw [ys] at hc s1
  have hc := abs_le.1 hc
  have y3 : y ^ 2 ≤ 3 / 4 := by linarith
  have y1 : ¬1 < y := fun h => by nlinarith only [h, y3]
  generalize sin v = S at *
  -- the angle `θ`
  set P := (p:ℝ) / 10 ^ 12 with hP
  have ep : (p:ℝ) = P * 10 ^ 12 := by rw [hP]; field_simp
  have P0 : 0 ≤ P := by positivity
  set R := (r:ℝ) / 10 ^ 12 with hR
  have er : (r:ℝ) = R * 10 ^ 12 := by rw [hR]; field_simp
  have R0 : 0 ≤ R := by positivity
  rw [ep] at p1 p2 p3
  rw [er] at r1 r2 r3
  have sh : ∀ X : ℝ, 0 ≤ X → arctan (X + 1 / 10 ^ 8) ≤ arctan X + 1 / 10 ^ 8 := by
    intro X hX
    have m : AntitoneOn (fun x => arctan x - x) (Set.Ici 0) := by
      have d : ∀ x, HasDerivAt (fun x => arctan x - x) (1 / (1 + x ^ 2) - 1) x := fun x => (hasDerivAt_arctan x).sub (hasDerivAt_id x)
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ => (d x).continuousAt.continuousWithinAt)
        (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x _ => ?_
      rw [(d x).deriv, sub_nonpos]
      exact (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg x])
    have := m (Set.mem_Ici.2 hX) (Set.mem_Ici.2 (by positivity : (0:ℝ) ≤ X + 1 / 10 ^ 8)) (by norm_num)
    simp only at this; linarith
  have t1 : 2 * arctan P ≤ θf v := by
    refine ((asin_half P0 (by linarith) y0).1 ?_).resolve_right y1
    have : 3 * (10 ^ 15 - (c:ℝ) - 2000) ≤ 4 * 10 ^ 15 * y ^ 2 := by linarith [hc.1]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg (10 ^ 24 + (P * 10 ^ 12) ^ 2))
    refine le_of_mul_le_mul_left (a := 4 * 10 ^ 63) ?_ (by norm_num)
    calc _ = 4 * (4 * (P * 10 ^ 12) ^ 2 * 10 ^ 24) * 10 ^ 15 := by ring
      _ ≤ _ := p2.trans this
      _ = _ := by ring
  have t2 : θf v ≤ 2 * (arctan P + 1 / 10 ^ 8) := by
    refine le_trans ((asin_half (x := P + 1 / 10 ^ 8) (by positivity) (by linarith) y0).2 ?_)
      (mul_le_mul_of_nonneg_left (sh P P0) two_pos.le)
    have : 4 * 10 ^ 15 * y ^ 2 ≤ 3 * (10 ^ 15 - (c:ℝ) + 2000) := by linarith [hc.2]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg (10 ^ 24 + (P * 10 ^ 12 + 10 ^ 4) ^ 2))
    have e : P * 10 ^ 12 + 10 ^ 4 = (P + 1 / 10 ^ 8) * 10 ^ 12 := by ring
    rw [e] at this p3
    refine le_of_mul_le_mul_left (a := 4 * 10 ^ 63) ?_ (by norm_num)
    calc _ = 4 * 10 ^ 15 * y ^ 2 * (10 ^ 24 + ((P + 1 / 10 ^ 8) * 10 ^ 12) ^ 2) ^ 2 := by ring
      _ ≤ _ := this.trans p3
      _ = _ := by ring
  -- the angle `ψ`
  have pos : 0 < 1 - y ^ 2 := by linarith
  have X2 : (z1 * (y / √(1 - y ^ 2))) ^ 2 * (3 * (1 - y ^ 2)) = y ^ 2 := by
    rw [mul_pow, div_pow, sq_sqrt pos.le, z1_sq]; field_simp
  have X0 : 0 ≤ z1 * (y / √(1 - y ^ 2)) := by have := z1_pos; positivity
  have hψ : ψf v = arctan (z1 * (y / √(1 - y ^ 2))) := rfl
  generalize z1 * (y / √(1 - y ^ 2)) = X at *
  have u1 : 2 * arctan R ≤ ψf v := by
    rw [hψ, ← tan_two_atan R0 (by linarith)]
    refine arctan_strictMono.monotone ?_
    have d : 0 < 1 - R ^ 2 := by nlinarith only [R0, r1]
    rw [div_le_iff₀ d]
    refine le_of_sq_le_sq ?_ (by positivity)
    have a1 : (10 ^ 15 - (c:ℝ) - 2000) * (10 ^ 24 - (R * 10 ^ 12) ^ 2) ^ 2 ≤ 10 ^ 15 * (4 / 3 * y ^ 2) * (10 ^ 24 - (R * 10 ^ 12) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hc.1]) (sq_nonneg _)
    have a2 : 4 * (R * 10 ^ 12) ^ 2 * 10 ^ 24 * (10 ^ 15 * (4 - 4 * y ^ 2)) ≤ 4 * (R * 10 ^ 12) ^ 2 * 10 ^ 24 * (10 ^ 15 + 3 * (c + 2000)) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.2]) (by positivity)
    have a3 := (a2.trans r2).trans a1
    have a4 : (2 * R) ^ 2 * (3 * (1 - y ^ 2)) ≤ (X * (1 - R ^ 2)) ^ 2 * (3 * (1 - y ^ 2)) := by
      rw [mul_pow X, mul_right_comm (X ^ 2), X2]
      refine le_of_mul_le_mul_left (a := 4 / 3 * 10 ^ 63) ?_ (by norm_num)
      calc _ = 4 * (R * 10 ^ 12) ^ 2 * 10 ^ 24 * (10 ^ 15 * (4 - 4 * y ^ 2)) := by ring
        _ ≤ _ := a3
        _ = _ := by ring
    exact le_of_mul_le_mul_right a4 (by linarith)
  have u2 : ψf v ≤ 2 * (arctan R + 1 / 10 ^ 8) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sh R R0) two_pos.le)
    have e : R * 10 ^ 12 + 10 ^ 4 = (R + 1 / 10 ^ 8) * 10 ^ 12 := by ring
    rw [e] at r3
    have R1 : 0 ≤ R + 1 / 10 ^ 8 := by positivity
    have R2 : R + 1 / 10 ^ 8 < 1 := by linarith
    rw [hψ, ← tan_two_atan R1 R2]
    generalize R + 1 / 10 ^ 8 = R at *
    refine arctan_strictMono.monotone ?_
    have d : 0 < 1 - R ^ 2 := by nlinarith only [R1, R2]
    rw [le_div_iff₀ d]
    refine le_of_sq_le_sq ?_ (by positivity)
    have a1 : 10 ^ 15 * (4 / 3 * y ^ 2) * (10 ^ 24 - (R * 10 ^ 12) ^ 2) ^ 2 ≤ (10 ^ 15 - (c:ℝ) + 2000) * (10 ^ 24 - (R * 10 ^ 12) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hc.2]) (sq_nonneg _)
    have a2 : 4 * (R * 10 ^ 12) ^ 2 * 10 ^ 24 * (10 ^ 15 + 3 * (c - 2000)) ≤ 4 * (R * 10 ^ 12) ^ 2 * 10 ^ 24 * (10 ^ 15 * (4 - 4 * y ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.1]) (by positivity)
    have a3 := (a1.trans r3).trans a2
    have a4 : (X * (1 - R ^ 2)) ^ 2 * (3 * (1 - y ^ 2)) ≤ (2 * R) ^ 2 * (3 * (1 - y ^ 2)) := by
      rw [mul_pow X, mul_right_comm (X ^ 2), X2]
      refine le_of_mul_le_mul_left (a := 4 / 3 * 10 ^ 63) ?_ (by norm_num)
      calc _ = 10 ^ 15 * (4 / 3 * y ^ 2) * (10 ^ 24 - (R * 10 ^ 12) ^ 2) ^ 2 := by ring
        _ ≤ _ := a3
        _ = _ := by ring
    exact le_of_mul_le_mul_right a4 (by linarith)
  clear p2 p3 r2 r3 hc X2 hψ
  -- together
  have hK := K_eq v0 v1
  have hK' : K v / π = 1 / 3 - z1 / 2 + z1 * j / 960 - θf v * (1 / π) + z1 * (ψf v * (1 / π)) := by
    have e : v = π * (j / 960) := by rw [hv]; unfold hD; ring
    rw [hK]
    generalize θf v = T
    generalize ψf v = U
    rw [e]; field_simp
  rw [hK']
  have z := abs_le.1 z1_num
  have i := abs_le.1 pi_inv_num
  have hk := abs_le.1 hk
  have i0 : 0 ≤ 1 / π := by positivity
  have j1 : (j:ℝ) ≤ 240 := by exact_mod_cast hj
  have j0 : (0:ℝ) ≤ j := by positivity
  have a0 : 0 ≤ arctan P := arctan_nonneg.2 P0
  have a1 : arctan P ≤ 0.7854 := (arctan_strictMono.monotone (show P ≤ 1 by linarith)).trans (by rw [arctan_one]; have := pi_lt_d4; linarith)
  have b0 : 0 ≤ arctan R := arctan_nonneg.2 R0
  have b1 : arctan R ≤ 0.7854 := (arctan_strictMono.monotone (show R ≤ 1 by linarith)).trans (by rw [arctan_one]; have := pi_lt_d4; linarith)
  generalize 1 / π = I at *
  generalize z1 = Z at *
  generalize θf v = T at *
  generalize ψf v = U at *
  generalize arctan P = a at *
  generalize arctan R = b at *
  obtain ⟨T', rfl⟩ : ∃ T', T = 2 * T' := ⟨T / 2, by ring⟩
  obtain ⟨U', rfl⟩ : ∃ U', U = 2 * U' := ⟨U / 2, by ring⟩
  have z' : |Z - 577350269189 / 10 ^ 12| ≤ 1 / 10 ^ 12 := abs_le.2 z
  have i' : |I - 318309886184 / 10 ^ 12| ≤ 1 / 10 ^ 12 := abs_le.2 i
  have T1 : |T' - α / 10 ^ 12| ≤ 1.1 / 10 ^ 8 := abs_le.2 ⟨by linarith [A.1], by linarith [A.2]⟩
  have U1 : |U' - β / 10 ^ 12| ≤ 1.1 / 10 ^ 8 := abs_le.2 ⟨by linarith [B.1], by linarith [B.2]⟩
  have T0 : |T'| ≤ 0.8 := abs_le.2 ⟨by linarith, by linarith⟩
  have U0 : |U'| ≤ 0.8 := abs_le.2 ⟨by linarith, by linarith⟩
  have pr : ∀ a b a' b' x y A B : ℝ, |a - a'| ≤ x → |b - b'| ≤ y → |a'| ≤ A → |b| ≤ B → |a * b - a' * b'| ≤ x * B + A * y := by
    intro a b a' b' x y A B h1 h2 h3 h4
    have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul h1 h4 (abs_nonneg _) ((abs_nonneg _).trans h1)
    · exact mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3)
  have e1 := pr I T' _ _ _ _ (1 / 3) (0.8) i' T1 (by norm_num) T0
  have e2 := pr I U' _ _ _ _ (1 / 3) (0.8) i' U1 (by norm_num) U0
  have IU : |I * U'| ≤ 0.3 := by
    rw [abs_mul, abs_of_nonneg i0]
    have : I ≤ 0.32 := by norm_num at i ⊢; linarith [i.2]
    exact (mul_le_mul this U0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e3 := pr Z (I * U') _ _ _ _ (0.6) (0.3) z' e2 (by norm_num) IU
  have e4 : |Z * j - 577350269189 / 10 ^ 12 * j| ≤ 1 / 10 ^ 12 * 240 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg j0]
    exact mul_le_mul z' j1 j0 (by norm_num)
  have e1 := abs_le.1 e1; have e3 := abs_le.1 e3; have e4 := abs_le.1 e4
  rw [abs_le]
  norm_num at z e1 e3 e4 hk ⊢
  constructor <;> linarith [z.1, z.2, e1.1, e1.2, e3.1, e3.2, e4.1, e4.2, hk.1, hk.2]

end TwoAverages
