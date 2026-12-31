import Pentagons.BoxCheck
import Pentagons.Formula

/-! # The directed check is correct -/

namespace Pentagons.Box
open Real

/-- `d/√(d² + 2Δ/c)`. -/
noncomputable def rho (d c Δ : ℝ) : ℝ := d / √(d ^ 2 + 2 * Δ / c)

/-- The sum of (8) with the four numbers `1 ± a ± b`. -/
lemma walls_eq (a b : ℝ) : walls a b = 1 / 2 * ((4 - (rho (1 + a + b) 1 (1 - a ^ 2 - b ^ 2) + rho (1 + a - b) 1 (1 - a ^ 2 - b ^ 2) +
      rho (1 + b - a) 1 (1 - a ^ 2 - b ^ 2) + rho (1 - a - b) 1 (1 - a ^ 2 - b ^ 2))) +
    √(1 - a ^ 2) * (4 - (rho (1 + a + b) (1 - a) (1 - a ^ 2 - b ^ 2) + rho (1 + a - b) (1 - a) (1 - a ^ 2 - b ^ 2) +
      rho (1 + b - a) (1 + a) (1 - a ^ 2 - b ^ 2) + rho (1 - a - b) (1 + a) (1 - a ^ 2 - b ^ 2))) +
    √(1 - b ^ 2) * (4 - (rho (1 + a + b) (1 - b) (1 - a ^ 2 - b ^ 2) + rho (1 + a - b) (1 + b) (1 - a ^ 2 - b ^ 2) +
      rho (1 + b - a) (1 - b) (1 - a ^ 2 - b ^ 2) + rho (1 - a - b) (1 + b) (1 - a ^ 2 - b ^ 2)))) := by
  have h : (-1 : ℝ) ≠ 1 := by norm_num
  simp only [walls, wall, HH, Finset.sum_pair h, rho]
  norm_num
  ring_nf

lemma nw_ub (X : ℕ) {y : ℕ} (hy : 0 < y) : √((U : ℝ) * X) ≤ nw X y := by
  have y0 : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 : (U : ℝ) * X / y ≤ (U * X / y : ℕ) + 1 := by
    have := (Nat.lt_floor_add_one ((U * X : ℕ) / (y : ℝ))).le
    rw [Nat.floor_div_eq_div] at this
    push_cast at this ⊢; exact this
  have h2 : ((y + U * X / y : ℕ) : ℝ) / 2 ≤ ((y + U * X / y) / 2 : ℕ) + 1 / 2 := by
    have : y + U * X / y ≤ 2 * ((y + U * X / y) / 2) + 1 := by omega
    have : ((y + U * X / y : ℕ) : ℝ) ≤ 2 * ((y + U * X / y) / 2 : ℕ) + 1 := by exact_mod_cast this
    linarith
  have h3 : √((U : ℝ) * X) ≤ (y + (U : ℝ) * X / y) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (U : ℝ) * X = y * (U * X / y) := by field_simp
    nlinarith [sq_nonneg ((y : ℝ) - U * X / y)]
  rw [nw]; push_cast at h2 ⊢; linarith

lemma nw_pos (X y : ℕ) : 0 < nw X y := Nat.succ_pos _

lemma up_ub (X : ℕ) : √((U : ℝ) * X) ≤ up X := nw_ub X (nw_pos _ _)

lemma up_pos (X : ℕ) : 0 < up X := nw_pos _ _

lemma dn_lb (X : ℕ) : (dn X : ℝ) ≤ √((U : ℝ) * X) := by
  have h1 : (dn X : ℝ) ≤ ((U * X : ℕ) : ℝ) / up X := Nat.cast_div_le
  have h2 := up_ub X
  have h3 : (0 : ℝ) < up X := by exact_mod_cast up_pos X
  refine h1.trans ?_
  rw [div_le_iff₀ h3]; push_cast
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ U * X by positivity), Real.sqrt_nonneg ((U : ℝ) * X)]

lemma S0 : (S : ℝ) = 65536 := by norm_num [S]
lemma U0 : (U : ℝ) = 16777216 := by norm_num [U]

lemma rho_eq {d c Δ : ℝ} (d0 : 0 ≤ d) (c0 : 0 < c) : rho d c Δ = √(d ^ 2 * c / (d ^ 2 * c + 2 * Δ)) := by
  rw [rho]
  nth_rewrite 1 [← Real.sqrt_sq d0]
  rw [← Real.sqrt_div (sq_nonneg _)]
  congr 1
  rw [show d ^ 2 + 2 * Δ / c = (d ^ 2 * c + 2 * Δ) / c by field_simp, div_div_eq_mul_div]

lemma rho_neg (d c Δ : ℝ) : rho (-d) c Δ = -rho d c Δ := by simp [rho, neg_div]

lemma rho_le_one {d c Δ : ℝ} (c0 : 0 < c) (D0 : 0 ≤ Δ) : rho d c Δ ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  have h : 0 ≤ 2 * Δ / c := by positivity
  refine (le_abs_self d).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Upper bound for a term.** -/
lemma rp_key {d c Δ : ℝ} {D C l : ℕ} (c0 : 0 < c) (D0 : 0 ≤ Δ) (hD : 0 < D) (hC : 0 < C)
    (h : 0 < d → d ^ 2 * c * (l / S ^ 2) ≤ (D / S) ^ 2 * (C / S) * Δ) : U * rho d c Δ ≤ rp D C l := by
  have hr : (0 : ℝ) ≤ rp D C l := Nat.cast_nonneg _
  rcases le_or_gt d 0 with d0 | d0
  · have : rho d c Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg d0 (Real.sqrt_nonneg _)
    have : (U : ℝ) * rho d c Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    linarith
  have h := h d0
  have D1 : (0 : ℝ) < D := by exact_mod_cast hD
  have C1 : (0 : ℝ) < C := by exact_mod_cast hC
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  have u0 : (0 : ℝ) < U := by rw [U0]; norm_num
  refine le_trans ?_ (up_ub _)
  have e1 : d ^ 2 * c / (d ^ 2 * c + 2 * Δ) ≤ (D : ℝ) * D * C / (D * D * C + 2 * l * S) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : d ^ 2 * c * l * S ≤ (D : ℝ) * D * C * Δ := by
      have := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ S ^ 3 by positivity)
      have k1 : d ^ 2 * c * (l / S ^ 2) * S ^ 3 = d ^ 2 * c * l * S := by field_simp
      have k2 : ((D : ℝ) / S) ^ 2 * (C / S) * Δ * S ^ 3 = D * D * C * Δ := by field_simp
      rwa [k1, k2] at this
    nlinarith
  have e2 : (U : ℝ) * (D * D * C / (D * D * C + 2 * l * S)) ≤ (U * (D * D * C) / (D * D * C + 2 * l * S) + 1 : ℕ) := by
    have := (Nat.lt_floor_add_one ((U * (D * D * C) : ℕ) / ((D * D * C + 2 * l * S : ℕ) : ℝ))).le
    rw [Nat.floor_div_eq_div] at this
    rw [← mul_div_assoc]
    push_cast at this ⊢; exact this
  rw [rho_eq d0.le c0]
  calc (U : ℝ) * √(d ^ 2 * c / (d ^ 2 * c + 2 * Δ)) = √(U * (U * (d ^ 2 * c / (d ^ 2 * c + 2 * Δ)))) := by
        rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self u0.le]
    _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left e1 u0.le).trans e2) u0.le)

/-- **Lower bound for a term.** -/
lemma rm_key {d c Δ : ℝ} {D C h : ℕ} (D0 : 0 ≤ Δ) (hC : 0 < C) (hd : D / S ≤ d) (hc : C / S ≤ c) (hh : Δ ≤ h / S ^ 2) :
    (rm D C h : ℝ) ≤ U * rho d c Δ := by
  have C1 : (0 : ℝ) < C := by exact_mod_cast hC
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  have u0 : (0 : ℝ) < U := by rw [U0]; norm_num
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have d0 : 0 ≤ d := le_trans (by positivity) hd
  refine (dn_lb _).trans ?_
  have e2 : ((U * (D * D * C) / (D * D * C + 2 * h * S) : ℕ) : ℝ) ≤ U * (D * D * C / (D * D * C + 2 * h * S)) := by
    have := @Nat.cast_div_le ℝ _ _ _ (U * (D * D * C)) (D * D * C + 2 * h * S)
    rw [← mul_div_assoc]
    push_cast at this ⊢; exact this
  have e1 : (D : ℝ) * D * C / (D * D * C + 2 * h * S) ≤ d ^ 2 * c / (d ^ 2 * c + 2 * Δ) := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp; positivity
    have D1 : (0 : ℝ) < D := by exact_mod_cast hD
    have dp : 0 < d := lt_of_lt_of_le (by positivity) hd
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : (D : ℝ) * D * C ≤ d ^ 2 * c * S ^ 3 := by
      have := mul_le_mul (pow_le_pow_left₀ (by positivity) hd 2) hc (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ S ^ 3 by positivity)
      have k2 : ((D : ℝ) / S) ^ 2 * (C / S) * S ^ 3 = D * D * C := by field_simp
      rwa [k2] at this
    have k3 : Δ * S ^ 2 ≤ h := by rwa [le_div_iff₀ (by positivity)] at hh
    have k5 := mul_le_mul k1 k3 (by positivity) (by positivity)
    have k6 : (D : ℝ) * D * C * Δ ≤ d ^ 2 * c * (h * S) := by
      have : (D : ℝ) * D * C * Δ * S ^ 2 ≤ d ^ 2 * c * (h * S) * S ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    nlinarith
  rw [rho_eq d0 c0]
  calc _ ≤ √(U * (U * (d ^ 2 * c / (d ^ 2 * c + 2 * Δ)))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_left e1 u0.le)) u0.le)
    _ = _ := by rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self u0.le]

lemma wd_key {x : ℝ} {A : ℕ} (x0 : 0 ≤ x) (hA : A ≤ S) (h : x ≤ A / S) : (wd A : ℝ) ≤ U * √(1 - x ^ 2) := by
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  have u0 : (0 : ℝ) < U := by rw [U0]; norm_num
  have hA' : A * A ≤ S * S := Nat.mul_le_mul hA hA
  have e2 : ((U * (S * S - A * A) / (S * S) : ℕ) : ℝ) ≤ U * (1 - x ^ 2) := by
    refine (@Nat.cast_div_le ℝ _ _ _ _ _).trans ?_
    rw [div_le_iff₀ (by push_cast; positivity)]
    push_cast [Nat.cast_sub hA']
    have : (x * S) ^ 2 ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by rwa [le_div_iff₀ s0] at h) 2
    nlinarith
  calc (wd A : ℝ) ≤ _ := dn_lb _
    _ ≤ √(U * (U * (1 - x ^ 2))) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left e2 u0.le)
    _ = _ := by rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self u0.le]

/-! ### One box -/

/-- The bound in the form that is checked. -/
def Big (x y : ℝ) : Prop := 19 / 25 * (355 / 113) ≤ walls x y

/-- The last step, from bounds for the three groups. -/
lemma finish {x y wa wb R1 R2 R3 : ℝ} {W1 W2 r1 r2 r3 : ℕ} (e : walls x y = 1 / 2 * (R1 + wa * R2 + wb * R3))
    (h1 : (r1 : ℝ) ≤ U * R1) (h2 : (r2 : ℝ) ≤ U * R2) (h3 : (r3 : ℝ) ≤ U * R3) (w1 : (W1 : ℝ) ≤ U * wa) (w2 : (W2 : ℝ) ≤ U * wb)
    (wa0 : 0 ≤ wa) (wb0 : 0 ≤ wb) (h : Nat.ble (2 * 6745 * U * U) (2825 * (U * r1 + W1 * r2 + W2 * r3)) = true) : Big x y := by
  have h := Nat.le_of_ble_eq_true h
  have h : ((2 * 6745 * U * U : ℕ) : ℝ) ≤ ((2825 * (U * r1 + W1 * r2 + W2 * r3) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h
  have u0 : (0 : ℝ) < U := by rw [U0]; norm_num
  have k1 := mul_le_mul_of_nonneg_left h1 u0.le
  have k2 := mul_le_mul w1 h2 (Nat.cast_nonneg _) (by positivity)
  have k3 := mul_le_mul w2 h3 (Nat.cast_nonneg _) (by positivity)
  have k : 2 * 6745 * ((U : ℝ) * U) ≤ 2825 * (R1 + wa * R2 + wb * R3) * (U * U) := by nlinarith
  have := le_of_mul_le_mul_right k (by positivity)
  rw [Big, e]; linarith

/-- A group: four terms at most 1. -/
lemma group {P N : ℕ} {t1 t2 t3 t4 p1 p2 p3 p4 n : ℝ} (hP : (P : ℝ) = p1 + p2 + p3 + p4) (hN : (N : ℝ) = n) (h1 : U * t1 ≤ p1) (h2 : U * t2 ≤ p2) (h3 : U * t3 ≤ p3)
    (h4 : U * t4 ≤ p4 - n) (l1 : t1 ≤ 1) (l2 : t2 ≤ 1) (l3 : t3 ≤ 1) (l4 : t4 ≤ 1) :
    ((4 * U + N - P : ℕ) : ℝ) ≤ U * (4 - (t1 + t2 + t3 + t4)) := by
  have u0 : (0 : ℝ) < U := by rw [U0]; norm_num
  rcases le_total P (4 * U + N) with h | h
  · rw [Nat.cast_sub h]; push_cast; rw [hP, hN]; linarith
  · rw [Nat.sub_eq_zero_of_le h]; push_cast
    exact mul_nonneg u0.le (by linarith)

/-- A box: `x, y` between the borders, and the conditions on the borders. -/
structure In (a A b B : ℕ) (x y : ℝ) : Prop where
  a1 : (a : ℝ) / S ≤ x
  a2 : x ≤ A / S
  b1 : (b : ℝ) / S ≤ y
  b2 : y ≤ B / S
  aM : A ≤ M
  bM : B ≤ M
  D : x ^ 2 + y ^ 2 ≤ 1

lemma In.nat {a A b B : ℕ} {x y : ℝ} (h : In a A b B x y) : a ≤ A ∧ b ≤ B := by
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  exact ⟨by exact_mod_cast (div_le_div_iff_of_pos_right s0).1 (h.a1.trans h.a2), by exact_mod_cast (div_le_div_iff_of_pos_right s0).1 (h.b1.trans h.b2)⟩

/-- `Δ` between the two whole numbers. -/
lemma In.det {a A b B : ℕ} {x y : ℝ} (h : In a A b B x y) (D1 : 0 ≤ 1 - x ^ 2 - y ^ 2) :
    ((S * S - A * A - B * B : ℕ) : ℝ) / S ^ 2 ≤ 1 - x ^ 2 - y ^ 2 ∧ 1 - x ^ 2 - y ^ 2 ≤ ((S * S - a * a - b * b : ℕ) : ℝ) / S ^ 2 := by
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  obtain ⟨a1, a2, b1, b2, -, -, -⟩ := h
  have x0 : 0 ≤ x := le_trans (by positivity) a1
  have y0 : 0 ≤ y := le_trans (by positivity) b1
  rw [div_le_iff₀ s0] at a1 b1
  rw [le_div_iff₀ s0] at a2 b2
  have q1 : (x * S) ^ 2 ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) a2 2
  have q2 : (y * S) ^ 2 ≤ (B : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) b2 2
  have q3 : (a : ℝ) ^ 2 ≤ (x * S) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
  have q4 : (b : ℝ) ^ 2 ≤ (y * S) ^ 2 := pow_le_pow_left₀ (by positivity) b1 2
  have ex : (1 - x ^ 2 - y ^ 2) * (S : ℝ) ^ 2 = S ^ 2 - (x * S) ^ 2 - (y * S) ^ 2 := by ring
  constructor
  · rw [div_le_iff₀ (by positivity), ex]
    rcases le_total (A * A + B * B) (S * S) with k | k
    · rw [Nat.sub_sub, Nat.cast_sub k]; push_cast; linarith
    · rw [Nat.sub_sub, Nat.sub_eq_zero_of_le k, ← ex]; push_cast; positivity
  · rw [le_div_iff₀ (by positivity), ex]
    have : (S * S : ℕ) ≤ (S * S - a * a - b * b) + a * a + b * b := by omega
    have : ((S * S : ℕ) : ℝ) ≤ ((S * S - a * a - b * b : ℕ) : ℝ) + a * a + b * b := by exact_mod_cast this
    push_cast at this; linarith

lemma MS : M < S := by decide

/-- Upper bound from the borders one by one. -/
lemma rp_box {d c Δ : ℝ} {D C l : ℕ} (c0 : 0 < c) (D0 : 0 ≤ Δ) (hC : 0 < C) (hd : d ≤ D / S) (hc : c ≤ C / S) (hl : l / S ^ 2 ≤ Δ) :
    U * rho d c Δ ≤ rp D C l := by
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  rcases le_or_gt d 0 with d0 | d0
  · have : rho d c Δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg d0 (Real.sqrt_nonneg _)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) this).trans (Nat.cast_nonneg _)
  · have hD : 0 < D := by
      rcases Nat.eq_zero_or_pos D with rfl | h
      · simp at hd; linarith
      · exact h
    exact rp_key c0 D0 hD hC fun _ => mul_le_mul (mul_le_mul (pow_le_pow_left₀ d0.le hd 2) hc c0.le (by positivity)) hl (by positivity) (by positivity)

lemma rm_zero (C h : ℕ) : rm 0 C h = 0 := by simp [rm, dn]

/-- The fourth term, `d = 1 - x - y`, of either sign. -/
lemma fourth {x y c Δ : ℝ} {a b C C' l h : ℕ} (c0 : 0 < c) (D0 : 0 ≤ Δ) (hC : 0 < C) (hC' : 0 < C') (ha : a / S ≤ x) (hb : b / S ≤ y)
    (h1 : c ≤ C / S) (h2 : C' / S ≤ c) (hl : l / S ^ 2 ≤ Δ) (hh : Δ ≤ h / S ^ 2) :
    U * rho (1 - x - y) c Δ ≤ rp (S - a - b) C l - rm (a + b - S) C' h := by
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  have one : (1 : ℝ) = S / S := by field_simp
  rcases le_total (a + b) S with k | k
  · rw [Nat.sub_eq_zero_of_le k, rm_zero, Nat.cast_zero, sub_zero]
    refine rp_box c0 D0 hC ?_ h1 hl
    rw [Nat.sub_sub, Nat.cast_sub k, sub_div, ← one]; push_cast; rw [add_div]; linarith
  · have : (rm (a + b - S) C' h : ℝ) ≤ U * rho (x + y - 1) c Δ := by
      refine rm_key D0 hC' ?_ h2 hh
      rw [Nat.cast_sub k, sub_div, ← one]; push_cast; rw [add_div]; linarith
    rw [show 1 - x - y = -(x + y - 1) by ring, rho_neg]
    have : (0 : ℝ) ≤ rp (S - a - b) C l := Nat.cast_nonneg _
    linarith

theorem ok_sound {a A b B : ℕ} {x y : ℝ} (I : In a A b B x y) (h : ok a A b B = true) : Big x y := by
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  have one : (1 : ℝ) = S / S := by field_simp
  have D1 : 0 ≤ 1 - x ^ 2 - y ^ 2 := by linarith [I.D]
  obtain ⟨dl, dh⟩ := I.det D1
  obtain ⟨nA, nB⟩ := I.nat
  obtain ⟨a1, a2, b1, b2, aM, bM, -⟩ := I
  have ms := MS
  have x0 : 0 ≤ x := le_trans (by positivity) a1
  have y0 : 0 ≤ y := le_trans (by positivity) b1
  have A1 : (A : ℝ) / S < 1 := by rw [div_lt_one s0]; exact_mod_cast (by omega : A < S)
  have B1 : (B : ℝ) / S < 1 := by rw [div_lt_one s0]; exact_mod_cast (by omega : B < S)
  have cS : ∀ k : ℕ, k ≤ S → ((S - k : ℕ) : ℝ) / S = 1 - k / S := fun k hk => by rw [Nat.cast_sub hk, sub_div, ← one]
  have cP : ∀ k : ℕ, ((S + k : ℕ) : ℝ) / S = 1 + k / S := fun k => by push_cast; rw [add_div, ← one]
  have e1 : 1 + x + y ≤ ((S + A + B : ℕ) : ℝ) / S := by push_cast; rw [add_div, add_div, ← one]; linarith
  have e2 : 1 + x - y ≤ ((S + A - b : ℕ) : ℝ) / S := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [sub_div, add_div, ← one]; linarith
  have e3 : 1 + y - x ≤ ((S + B - a : ℕ) : ℝ) / S := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [sub_div, add_div, ← one]; linarith
  have c1 : (1 : ℝ) ≤ ((S : ℕ) : ℝ) / S := one.le
  have c1' : ((S : ℕ) : ℝ) / S ≤ 1 := one.ge
  have ca : 1 - x ≤ ((S - a : ℕ) : ℝ) / S := by rw [cS a (by omega)]; linarith
  have cb : 1 - y ≤ ((S - b : ℕ) : ℝ) / S := by rw [cS b (by omega)]; linarith
  have cA : 1 + x ≤ ((S + A : ℕ) : ℝ) / S := by rw [cP]; linarith
  have cB : 1 + y ≤ ((S + B : ℕ) : ℝ) / S := by rw [cP]; linarith
  have la : ((S + a : ℕ) : ℝ) / S ≤ 1 + x := by rw [cP]; linarith
  have lb : ((S + b : ℕ) : ℝ) / S ≤ 1 + y := by rw [cP]; linarith
  have px : 0 < 1 - x := by linarith
  have py : 0 < 1 - y := by linarith
  have qx : 0 < 1 + x := by linarith
  have qy : 0 < 1 + y := by linarith
  have Sp : 0 < S := by omega
  refine finish (walls_eq x y) (group (by push_cast; rfl) rfl (rp_box one_pos D1 Sp e1 c1 dl) (rp_box one_pos D1 Sp e2 c1 dl) (rp_box one_pos D1 Sp e3 c1 dl)
      (fourth one_pos D1 Sp Sp a1 b1 c1 c1' dl dh) (rho_le_one one_pos D1) (rho_le_one one_pos D1) (rho_le_one one_pos D1) (rho_le_one one_pos D1))
    (group (by push_cast; rfl) rfl (rp_box px D1 (by omega) e1 ca dl) (rp_box px D1 (by omega) e2 ca dl) (rp_box qx D1 (by omega) e3 cA dl)
      (fourth qx D1 (by omega) (by omega) a1 b1 cA la dl dh) (rho_le_one px D1) (rho_le_one px D1) (rho_le_one qx D1) (rho_le_one qx D1))
    (group (by push_cast; rfl) rfl (rp_box py D1 (by omega) e1 cb dl) (rp_box qy D1 (by omega) e2 cB dl) (rp_box py D1 (by omega) e3 cb dl)
      (fourth qy D1 (by omega) (by omega) a1 b1 cB lb dl dh) (rho_le_one py D1) (rho_le_one qy D1) (rho_le_one py D1) (rho_le_one qy D1))
    (wd_key x0 (by omega) a2) (wd_key y0 (by omega) b2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h

/-! ### Boxes with `a + b ≥ 1`: all positive terms at one corner -/

lemma corner_c {x y P Q : ℝ} (xP : x ≤ P) (yQ : y ≤ Q) (P1 : P ≤ 1) (y0 : 0 ≤ y) (s : 1 ≤ x + y) :
    (1 - x) * (1 - P ^ 2 - Q ^ 2) ≤ (1 - P) * (1 - x ^ 2 - y ^ 2) := by
  have h1 : (1 - P) * (1 - x) ≤ Q ^ 2 := by nlinarith
  have h2 : (1 - x) * (1 - P ^ 2 - Q ^ 2) ≤ (1 - P) * (1 - x ^ 2 - Q ^ 2) := by nlinarith [mul_nonneg (sub_nonneg.2 xP) (sub_nonneg.2 h1)]
  have h3 : (1 - P) * (1 - x ^ 2 - Q ^ 2) ≤ (1 - P) * (1 - x ^ 2 - y ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  exact h2.trans h3

/-- `d = 1 + x - y`. -/
lemma corner_d {x y P Q c c' : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (xP : x ≤ P) (yQ : y ≤ Q) (Q1 : Q ≤ 1) (s : 1 ≤ x + y) (c0 : 0 ≤ c)
    (L : 0 < 1 - P ^ 2 - Q ^ 2) (hc : c * (1 - P ^ 2 - Q ^ 2) ≤ c' * (1 - x ^ 2 - Q ^ 2)) :
    (1 + x - y) ^ 2 * c * (1 - P ^ 2 - Q ^ 2) ≤ (1 + P - Q) ^ 2 * c' * (1 - x ^ 2 - y ^ 2) := by
  have L1 : 0 < 1 - x ^ 2 - Q ^ 2 := by nlinarith
  have h1 : (1 + x - y) ^ 2 * (1 - x ^ 2 - Q ^ 2) ≤ (1 + x - Q) ^ 2 * (1 - x ^ 2 - y ^ 2) := by
    have k : (1 - y) * (1 - Q) ≤ x ^ 2 := by nlinarith
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * (1 + x)) (sub_nonneg.2 yQ)) (sub_nonneg.2 k)
    nlinarith
  have D0 : 0 ≤ 1 - x ^ 2 - y ^ 2 := by nlinarith
  have h2 : (1 + x - Q) ^ 2 ≤ (1 + P - Q) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : (1 + x - Q) ^ 2 * (c * (1 - P ^ 2 - Q ^ 2)) ≤ (1 + P - Q) ^ 2 * (c' * (1 - x ^ 2 - Q ^ 2)) :=
    mul_le_mul h2 hc (mul_nonneg c0 L.le) (by positivity)
  refine le_of_mul_le_mul_right ?_ L1
  calc _ = (1 + x - y) ^ 2 * (1 - x ^ 2 - Q ^ 2) * (c * (1 - P ^ 2 - Q ^ 2)) := by ring
    _ ≤ (1 + x - Q) ^ 2 * (1 - x ^ 2 - y ^ 2) * (c * (1 - P ^ 2 - Q ^ 2)) := mul_le_mul_of_nonneg_right h1 (mul_nonneg c0 L.le)
    _ = (1 + x - Q) ^ 2 * (c * (1 - P ^ 2 - Q ^ 2)) * (1 - x ^ 2 - y ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 D0
    _ = _ := by ring

theorem okHi_sound {a A b B : ℕ} {x y : ℝ} (I : In a A b B x y) (hs : S ≤ a + b) (h : okHi a A b B = true) : Big x y := by
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  have one : (1 : ℝ) = S / S := by field_simp
  have D1 : 0 ≤ 1 - x ^ 2 - y ^ 2 := by linarith [I.D]
  obtain ⟨-, dh⟩ := I.det D1
  obtain ⟨nA, nB⟩ := I.nat
  obtain ⟨a1, a2, b1, b2, aM, bM, -⟩ := I
  have ms := MS
  have x0 : 0 ≤ x := le_trans (by positivity) a1
  have y0 : 0 ≤ y := le_trans (by positivity) b1
  have s : 1 ≤ x + y := by
    have : (S : ℝ) / S ≤ ((a + b : ℕ) : ℝ) / S := div_le_div_of_nonneg_right (by exact_mod_cast hs) s0.le
    rw [← one] at this; push_cast at this; rw [add_div] at this; linarith
  have A1 : (A : ℝ) / S < 1 := by rw [div_lt_one s0]; exact_mod_cast (by omega : A < S)
  have B1 : (B : ℝ) / S < 1 := by rw [div_lt_one s0]; exact_mod_cast (by omega : B < S)
  have cS : ∀ k : ℕ, k ≤ S → ((S - k : ℕ) : ℝ) / S = 1 - k / S := fun k hk => by rw [Nat.cast_sub hk, sub_div, ← one]
  have cP : ∀ k : ℕ, ((S + k : ℕ) : ℝ) / S = 1 + k / S := fun k => by push_cast; rw [add_div, ← one]
  have c1 : (1 : ℝ) ≤ ((S : ℕ) : ℝ) / S := one.le
  have c1' : ((S : ℕ) : ℝ) / S ≤ 1 := one.ge
  have px : 0 < 1 - x := by linarith
  have py : 0 < 1 - y := by linarith
  have qx : 0 < 1 + x := by linarith
  have qy : 0 < 1 + y := by linarith
  have la : ((S + a : ℕ) : ℝ) / S ≤ 1 + x := by rw [cP]; linarith
  have lb : ((S + b : ℕ) : ℝ) / S ≤ 1 + y := by rw [cP]; linarith
  have Sp : 0 < S := by omega
  have E1 : ((S + A + B : ℕ) : ℝ) / S = 1 + A / S + B / S := by push_cast; rw [add_div, add_div, ← one]
  have E2 : ((S + A - B : ℕ) : ℝ) / S = 1 + A / S - B / S := by rw [Nat.cast_sub (by omega)]; push_cast; rw [sub_div, add_div, ← one]
  have E3 : ((S + B - A : ℕ) : ℝ) / S = 1 + B / S - A / S := by rw [Nat.cast_sub (by omega)]; push_cast; rw [sub_div, add_div, ← one]
  have CS : ((S : ℕ) : ℝ) / S = 1 := one.symm
  have CA := cS A (by omega)
  have CB := cS B (by omega)
  have CA' := cP A
  have CB' := cP B
  -- the terms at the corner
  have T : ∀ {d c : ℝ} {D C : ℕ}, 0 < c → 0 < D → 0 < C → (0 < 1 - ((A : ℝ) / S) ^ 2 - ((B : ℝ) / S) ^ 2 →
      d ^ 2 * c * (1 - ((A : ℝ) / S) ^ 2 - ((B : ℝ) / S) ^ 2) ≤ ((D : ℝ) / S) ^ 2 * (C / S) * (1 - x ^ 2 - y ^ 2)) →
      U * rho d c (1 - x ^ 2 - y ^ 2) ≤ rp D C (S * S - A * A - B * B) := by
    intro d c D C c0 hD hC k
    refine rp_key c0 D1 hD hC fun _ => ?_
    rcases le_total (S * S) (A * A + B * B) with q | q
    · rw [Nat.sub_sub, Nat.sub_eq_zero_of_le q]; push_cast; rw [zero_div, mul_zero]; positivity
    · have e : ((S * S - A * A - B * B : ℕ) : ℝ) / S ^ 2 = 1 - ((A : ℝ) / S) ^ 2 - ((B : ℝ) / S) ^ 2 := by
        rw [Nat.sub_sub, Nat.cast_sub q]; push_cast; field_simp; ring
      rw [e]
      rcases le_or_gt (1 - ((A : ℝ) / S) ^ 2 - ((B : ℝ) / S) ^ 2) 0 with z | z
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) z).trans (by positivity)
      · exact k z
  set P : ℝ := A / S with hP
  set Q : ℝ := B / S with hQ
  have sP : y + x ≥ 1 := by linarith
  have LD : 1 - P ^ 2 - Q ^ 2 ≤ 1 - x ^ 2 - y ^ 2 := by
    have := pow_le_pow_left₀ x0 a2 2; have := pow_le_pow_left₀ y0 b2 2; linarith
  have LX : 1 - P ^ 2 - Q ^ 2 ≤ 1 - x ^ 2 - Q ^ 2 := by have := pow_le_pow_left₀ x0 a2 2; linarith
  have LY : 1 - Q ^ 2 - P ^ 2 ≤ 1 - y ^ 2 - P ^ 2 := by have := pow_le_pow_left₀ y0 b2 2; linarith
  have q1 : (1 + x + y) ^ 2 ≤ (1 + P + Q) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have first : ∀ {c c' : ℝ}, 0 ≤ c → 0 < 1 - P ^ 2 - Q ^ 2 → c * (1 - P ^ 2 - Q ^ 2) ≤ c' * (1 - x ^ 2 - y ^ 2) →
      (1 + x + y) ^ 2 * c * (1 - P ^ 2 - Q ^ 2) ≤ (1 + P + Q) ^ 2 * c' * (1 - x ^ 2 - y ^ 2) := fun c0 L k => by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul q1 k (mul_nonneg c0 L.le) (by positivity)
  have kx := corner_c a2 b2 A1.le y0 s
  have ky : (1 - y) * (1 - P ^ 2 - Q ^ 2) ≤ (1 - Q) * (1 - x ^ 2 - y ^ 2) := by have := corner_c b2 a2 B1.le x0 sP; linarith
  have second : ∀ {c c' : ℝ}, 0 ≤ c → 0 ≤ c' → c * (1 - P ^ 2 - Q ^ 2) ≤ c' * (1 - x ^ 2 - Q ^ 2) → 0 < 1 - P ^ 2 - Q ^ 2 →
      (1 + x - y) ^ 2 * c * (1 - P ^ 2 - Q ^ 2) ≤ (1 + P - Q) ^ 2 * c' * (1 - x ^ 2 - y ^ 2) :=
    fun c0 c0' k L => corner_d x0 y0 a2 b2 B1.le s c0 L k
  have thirdT : ∀ {c c' : ℝ}, 0 ≤ c → 0 ≤ c' → c * (1 - Q ^ 2 - P ^ 2) ≤ c' * (1 - y ^ 2 - P ^ 2) → 0 < 1 - P ^ 2 - Q ^ 2 →
      (1 + y - x) ^ 2 * c * (1 - P ^ 2 - Q ^ 2) ≤ (1 + Q - P) ^ 2 * c' * (1 - x ^ 2 - y ^ 2) :=
    fun c0 c0' k L => by have := corner_d y0 x0 b2 a2 A1.le sP c0 (by linarith) k; linarith
  have p1 : 0 ≤ 1 - P := by linarith
  have p2 : 0 ≤ 1 - Q := by linarith
  have P0 : 0 ≤ P := x0.trans a2
  have Q0 : 0 ≤ Q := y0.trans b2
  have n1 : 0 < S + A + B := by omega
  have n2 : 0 < S + A - B := by omega
  have n3 : 0 < S + B - A := by omega
  -- the fourth term without its positive part
  have F : ∀ {c : ℝ} {C : ℕ}, 0 < c → 0 < C → (C : ℝ) / S ≤ c → U * rho (1 - x - y) c (1 - x ^ 2 - y ^ 2) ≤ 0 - rm (a + b - S) C (S * S - a * a - b * b) := by
    intro c C c0 hC hc
    have : (rm (a + b - S) C (S * S - a * a - b * b) : ℝ) ≤ U * rho (x + y - 1) c (1 - x ^ 2 - y ^ 2) := by
      refine rm_key D1 hC ?_ hc dh
      rw [Nat.cast_sub hs, sub_div, ← one]; push_cast; rw [add_div]; linarith
    rw [show 1 - x - y = -(x + y - 1) by ring, rho_neg]; linarith
  refine finish (walls_eq x y) (group (by push_cast; rw [add_zero]) rfl (T one_pos n1 Sp ?_) (T one_pos n2 Sp ?_) (T one_pos n3 Sp ?_)
      (F one_pos Sp c1') (rho_le_one one_pos D1) (rho_le_one one_pos D1) (rho_le_one one_pos D1) (rho_le_one one_pos D1))
    (group (by push_cast; rw [add_zero]) rfl (T px n1 (by omega) ?_) (T px n2 (by omega) ?_) (T qx n3 (by omega) ?_)
      (F qx (by omega) la) (rho_le_one px D1) (rho_le_one px D1) (rho_le_one qx D1) (rho_le_one qx D1))
    (group (by push_cast; rw [add_zero]) rfl (T py n1 (by omega) ?_) (T qy n2 (by omega) ?_) (T py n3 (by omega) ?_)
      (F qy (by omega) lb) (rho_le_one py D1) (rho_le_one qy D1) (rho_le_one py D1) (rho_le_one qy D1))
    (wd_key x0 (by omega) a2) (wd_key y0 (by omega) b2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h
  · rw [E1, CS]; exact fun L => first zero_le_one L (by linarith)
  · rw [E2, CS]; exact second zero_le_one zero_le_one (by linarith)
  · rw [E3, CS]; exact thirdT zero_le_one zero_le_one (by linarith)
  · rw [E1, CA]; exact fun L => first px.le L kx
  · rw [E2, CA]; exact fun L => second px.le p1 (corner_c a2 le_rfl A1.le Q0 (by linarith)) L
  · rw [E3, CA']; exact fun L => thirdT qx.le (by linarith) (mul_le_mul (by linarith) LY (by linarith) (by linarith)) L
  · rw [E1, CB]; exact fun L => first py.le L ky
  · rw [E2, CB']; exact fun L => second qy.le (by linarith) (mul_le_mul (by linarith) LX L.le (by linarith)) L
  · rw [E3, CB]; exact fun L => thirdT py.le p2 (corner_c b2 le_rfl B1.le P0 (by linarith)) L

/-! ### The certificate -/

/-- The region: `0 ≤ y ≤ x ≤ 1/√2`. -/
structure Reg (x y : ℝ) : Prop where
  y0 : 0 ≤ y
  yx : y ≤ x
  x1 : x ≤ 1 / √2

lemma Reg.lt {x y : ℝ} (r : Reg x y) : x < M / S := by
  refine r.x1.trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by rw [S0]; norm_num), S0]
  have : (1.41421356 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have : (M : ℝ) = 46341 := by norm_num [M]
  rw [this]; linarith

lemma Reg.sq {x y : ℝ} (r : Reg x y) : x ^ 2 + y ^ 2 ≤ 1 := by
  have h : x ^ 2 ≤ (1 / √2) ^ 2 := pow_le_pow_left₀ (r.y0.trans r.yx) r.x1 2
  have h2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ r.y0 r.yx 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at h; linarith

theorem go_sound : ∀ (f n a A b B m : ℕ), go f n a A b B = some m → ∀ x y : ℝ, Reg x y → (a : ℝ) / S ≤ x → x ≤ A / S → (b : ℝ) / S ≤ y → y ≤ B / S → Big x y := by
  have s0 : (0 : ℝ) < S := by rw [S0]; norm_num
  intro f
  induction f with
  | zero => intro n a A b B m h; simp [go] at h
  | succ f ih =>
    intro n a A b B m h x y r a1 a2 b1 b2
    rw [go] at h
    have hx := r.lt
    have hy : y < M / S := r.yx.trans_lt hx
    have I : In a (min A M) b (min B M) x y := by
      refine ⟨a1, ?_, b1, ?_, min_le_right _ _, min_le_right _ _, r.sq⟩
      · rcases min_choice A M with e | e <;> rw [e]; exacts [a2, hx.le]
      · rcases min_choice B M with e | e <;> rw [e]; exacts [b2, hy.le]
    split_ifs at h with h1 h2 h3 h4
    · exfalso
      simp only [Bool.or_eq_true] at h1
      rcases h1 with (h1 | h1) | h1
      · have h1 := Nat.le_of_ble_eq_true h1
        have : (A : ℝ) / S < b / S := div_lt_div_of_pos_right (by exact_mod_cast h1) s0
        linarith [r.yx]
      · have h1 := Nat.le_of_ble_eq_true h1
        have : (M : ℝ) / S ≤ b / S := div_le_div_of_nonneg_right (by exact_mod_cast h1) s0.le
        linarith [r.yx, r.lt]
      · have h1 := Nat.le_of_ble_eq_true h1
        have : (M : ℝ) / S ≤ a / S := div_le_div_of_nonneg_right (by exact_mod_cast h1) s0.le
        linarith [r.lt]
    · exact okHi_sound I (Nat.le_of_ble_eq_true h3) h4
    · exact ok_sound I ‹_›
    · split at h
      · simp at h
      · rename_i m' h'
        rcases le_total x (((a + A) / 2 : ℕ) / S) with q | q
        · exact ih _ _ _ _ _ _ h' x y r a1 q b1 b2
        · exact ih _ _ _ _ _ _ h x y r q a2 b1 b2
    · split at h
      · simp at h
      · rename_i m' h'
        rcases le_total y (((b + B) / 2 : ℕ) / S) with q | q
        · exact ih _ _ _ _ _ _ h' x y r a1 a2 b1 q
        · exact ih _ _ _ _ _ _ h x y r a1 a2 q b2

end Pentagons.Box
