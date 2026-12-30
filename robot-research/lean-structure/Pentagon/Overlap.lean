import Pentagon.Hull
import Pentagon.Sign

/-! 010 and 010b: two rings with a common diagonal. -/

namespace Pentagon

theorem H_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : H x ≤ x * (1 - x) ∧ 4 * H x ≤ 1 - x := by
  have hs := Real.sq_sqrt h0
  have s0 := Real.sqrt_nonneg x
  have s1 : √x ≤ 1 := Real.sqrt_le_one.2 h1
  unfold H
  generalize √x = s at *
  subst hs
  have p : 0 < 1 + s := by linarith
  constructor
  · rw [div_le_iff₀ p]
    have : 0 ≤ s ^ 2 * (1 - s) * (s * (2 + s)) := by have := sub_nonneg.2 s1; positivity
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ p]
    have : 0 ≤ (1 - s) * ((1 - s) * (1 + 3 * s)) := by have := sub_nonneg.2 s1; positivity
    linarith

/-- 010 on tuples. -/
theorem overlap_tup {a b : Fin 5 → ℝ} (ha : Tup a) (hb : Tup b) (h : a 0 = b 0) :
    defect a + wt b 0 + wt b 2 ≤ 1 := by
  have k := (ha.defect_le 0).trans (H_le (ha.nonneg 0) (ha.le_one 0)).1
  rw [h] at k
  have m := mass b
  rw [Fin.sum_univ_five] at m
  have i0 : b 0 = defect b + wt b 2 + wt b 3 := inverse b 0
  have w02 : wt b 0 * wt b 2 = defect b * (defect b + wt b 1) := hb.ww 0
  have D := hb.defect_nonneg
  have w0 := hb.wt_nonneg 0; have w1 := hb.wt_nonneg 1; have w2 := hb.wt_nonneg 2
  have w3 := hb.wt_nonneg 3; have w4 := hb.wt_nonneg 4
  have x0 := hb.nonneg 0
  -- the text's expansion of x (1 - x)
  have e : b 0 * (1 - b 0) = (defect b + wt b 3) * (1 - b 0)
      + wt b 2 * (2 * defect b + wt b 1 + wt b 4) + defect b * (defect b + wt b 1) := by
    rw [← w02]
    have : 1 - b 0 = 2 * defect b + wt b 0 + wt b 1 + wt b 4 := by linarith
    calc _ = (defect b + wt b 2 + wt b 3) * (1 - b 0) := by rw [← i0]
      _ = (defect b + wt b 3) * (1 - b 0) + wt b 2 * (1 - b 0) := by ring
      _ = _ := by nth_rw 2 [this]; ring
  have t1 := mul_nonneg (add_nonneg D w3) x0
  have t2 : 0 ≤ (1 - wt b 2) * (wt b 1 + wt b 4) := mul_nonneg (by linarith) (by linarith)
  have t3 : 0 ≤ defect b * (2 - (2 * wt b 2 + defect b + wt b 1)) := mul_nonneg D (by linarith)
  nlinarith

/-- The heart of 010b, with `s = 1/√x`. -/
theorem core_010b {s q : ℝ} (hs : 1 < s) (hq : 0 < q) :
    0 ≤ (s - 1) * (s ^ 2 - 1) * (s + 3) * q ^ 2
      - ((37 / 8 * (s + 1) ^ 2 - 8 * s) * (s ^ 2 - 1) - (s + 1) ^ 2) * q
      + s ^ 2 * (s + 1) * (s ^ 3 + s ^ 2 - 4 * s + 4) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 < t ∧ s = 1 + t := ⟨s - 1, by linarith, by ring⟩
  set A := (1 + t - 1) * ((1 + t) ^ 2 - 1) * (1 + t + 3) with hA
  set R := (37 / 8 * (1 + t + 1) ^ 2 - 8 * (1 + t)) * ((1 + t) ^ 2 - 1) - (1 + t + 1) ^ 2 with hR
  set C := (1 + t) ^ 2 * (1 + t + 1) * ((1 + t) ^ 3 + (1 + t) ^ 2 - 4 * (1 + t) + 4) with hC
  have A0 : 0 < A := by
    have : A = t ^ 2 * (2 + t) * (4 + t) := by rw [hA]; ring
    rw [this]; positivity
  have C0 : 0 < C := by
    have : C = (1 + t) ^ 2 * (2 + t) * (t ^ 3 + 4 * t ^ 2 + t + 2) := by rw [hC]; ring
    rw [this]; positivity
  rcases le_total t (1 / 6) with c | c
  · have R0 : R ≤ 0 := by
      have : R = 37 / 8 * t ^ 4 + 79 / 4 * t ^ 3 + 61 / 2 * t ^ 2 + 17 * t - 4 := by rw [hR]; ring
      have a2 : t ^ 2 ≤ (1 / 6) ^ 2 := pow_le_pow_left₀ ht.le c 2
      have a3 : t ^ 3 ≤ (1 / 6) ^ 3 := pow_le_pow_left₀ ht.le c 3
      have a4 : t ^ 4 ≤ (1 / 6) ^ 4 := pow_le_pow_left₀ ht.le c 4
      rw [this]; linarith
    have := mul_nonneg (neg_nonneg.2 R0) hq.le
    have : 0 ≤ A * q ^ 2 := by positivity
    linarith
  · have g := G64_nonneg c
    have e : 64 * (4 * A * C - R ^ 2) = G64 t := by rw [hA, hR, hC]; unfold G64; ring
    have : 0 ≤ 4 * A * (A * q ^ 2 - R * q + C) := by nlinarith [sq_nonneg (2 * A * q - R)]
    exact nonneg_of_mul_nonneg_right this (by linarith)

theorem H_inv {s : ℝ} (hs : 1 < s) : H (1 / (1 + (s ^ 2 - 1))) = (s - 1) / (s ^ 2 * (s + 1)) := by
  have : (1 : ℝ) / (1 + (s ^ 2 - 1)) = (1 / s) ^ 2 := by field_simp; ring
  rw [this, H, Real.sqrt_sq (by positivity)]
  field_simp

/-- 010b on tuples. -/
theorem strong_tup {a b : Fin 5 → ℝ} (ha : Tup a) (hb : Tup b) (h : a 0 = b 0) :
    4 * defect a + 29 / 8 * defect b + wt b 0 + wt b 2 ≤ 1 := by
  have k := ha.defect_le 0
  rw [h] at k
  have m := mass b
  rw [Fin.sum_univ_five] at m
  have w0 := hb.wt_nonneg 0; have w1 := hb.wt_nonneg 1; have w2 := hb.wt_nonneg 2
  have w3 := hb.wt_nonneg 3; have w4 := hb.wt_nonneg 4
  have i0 : b 0 = defect b + wt b 2 + wt b 3 := inverse b 0
  have k1 := (H_le (hb.nonneg 0) (hb.le_one 0)).2
  rcases hb.defect_nonneg.eq_or_lt with e | hD
  · -- coinciding rays
    have w02 : wt b 0 * wt b 2 = defect b * (defect b + wt b 1) := hb.ww 0
    have w30 : wt b 3 * wt b 0 = defect b * (defect b + wt b 4) := hb.ww 3
    rw [← e] at w02 w30 i0 m ⊢
    rcases w0.eq_or_lt with c | c
    · rw [← c] at m ⊢; linarith
    · have c2 : wt b 2 = 0 := by
        rw [zero_mul] at w02; exact (mul_eq_zero.1 w02).resolve_left c.ne'
      have c3 : wt b 3 = 0 := by
        rw [zero_mul] at w30; exact (mul_eq_zero.1 w30).resolve_right c.ne'
      have x0 : b 0 = 0 := by rw [i0, c2, c3]; norm_num
      rw [x0] at k
      have : H 0 = 0 := by simp [H]
      rw [this] at k
      rw [c2]; linarith
  · have p0 := div_pos (hb.wt_pos hD 0) hD
    have q0 := div_pos (hb.wt_pos hD 1) hD
    have E := hb.eq_pt hD
    generalize wt b 0 / defect b = p at *
    generalize wt b 1 / defect b = q at *
    subst E
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 1 < s ∧ p = s ^ 2 - 1 :=
      ⟨√(1 + p), by rw [Real.lt_sqrt (by norm_num)]; linarith, by rw [Real.sq_sqrt (by linarith)]; ring⟩
    have x0 : pt (s ^ 2 - 1) q 0 = 1 / (1 + (s ^ 2 - 1)) := rfl
    rw [x0, H_inv hs] at k
    rw [pt_wt p0 q0, pt_wt p0 q0]
    have d := pt_defect p0 q0
    rw [Fin.sum_univ_five] at d
    change defect (pt (s ^ 2 - 1) q) * (3 + ((s ^ 2 - 1) + q + (1 + q) / (s ^ 2 - 1)
      + (1 + (s ^ 2 - 1) + q) / ((s ^ 2 - 1) * q) + (1 + (s ^ 2 - 1)) / q)) = 1 at d
    change 4 * defect a + 29 / 8 * defect (pt (s ^ 2 - 1) q) + (s ^ 2 - 1) * defect (pt (s ^ 2 - 1) q)
      + (1 + q) / (s ^ 2 - 1) * defect (pt (s ^ 2 - 1) q) ≤ 1
    generalize defect (pt (s ^ 2 - 1) q) = D at *
    have c := core_010b hs q0
    have L : 0 ≤ (1 - 4 * ((s - 1) / (s ^ 2 * (s + 1)))) * (3 + ((s ^ 2 - 1) + q + (1 + q) / (s ^ 2 - 1)
        + (1 + (s ^ 2 - 1) + q) / ((s ^ 2 - 1) * q) + (1 + (s ^ 2 - 1)) / q))
        - (29 / 8 + (s ^ 2 - 1) + (1 + q) / (s ^ 2 - 1)) := by
      have : (1 - 4 * ((s - 1) / (s ^ 2 * (s + 1)))) * (3 + ((s ^ 2 - 1) + q + (1 + q) / (s ^ 2 - 1)
        + (1 + (s ^ 2 - 1) + q) / ((s ^ 2 - 1) * q) + (1 + (s ^ 2 - 1)) / q))
        - (29 / 8 + (s ^ 2 - 1) + (1 + q) / (s ^ 2 - 1)) =
        ((s - 1) * (s ^ 2 - 1) * (s + 3) * q ^ 2
          - ((37 / 8 * (s + 1) ^ 2 - 8 * s) * (s ^ 2 - 1) - (s + 1) ^ 2) * q
          + s ^ 2 * (s + 1) * (s ^ 3 + s ^ 2 - 4 * s + 4)) / ((s ^ 2 - 1) * (s + 1) ^ 2 * q) := by
        have := p0.ne'
        field_simp; ring
      rw [this]; positivity
    have := mul_nonneg L hD.le
    have e : (1 - 4 * ((s - 1) / (s ^ 2 * (s + 1)))) * (3 + ((s ^ 2 - 1) + q + (1 + q) / (s ^ 2 - 1)
        + (1 + (s ^ 2 - 1) + q) / ((s ^ 2 - 1) * q) + (1 + (s ^ 2 - 1)) / q)) * D
        = 1 - 4 * ((s - 1) / (s ^ 2 * (s + 1))) := by rw [mul_assoc, mul_comm _ D, d, mul_one]
    rw [sub_mul, e] at this
    linarith

theorem overlap : Overlap := fun _ _ ha hb h => overlap_tup ha.tup hb.tup h

theorem strongOverlap : StrongOverlap := fun _ _ ha hb h => strong_tup ha.tup hb.tup h

theorem strongOverlapAll : StrongOverlapAll := by
  intro a b ha hb i j h
  have A := ha.tup.rot i
  have B := hb.tup.rot j
  have e : rot i (diag a) 0 = rot j (diag b) 0 := by simpa only [rot, add_zero] using h
  have h1 := strong_tup A B e
  have h2 := strong_tup A B.rev (by exact e)
  rw [defect_rev, wt_rev] at h2
  change 4 * defect (rot i (diag a)) + 29 / 8 * defect (rot j (diag b)) + wt (rot j (diag b)) 0
    + wt (rot j (diag b)) 3 ≤ 1 at h2
  simp only [defect_rot, wt_rot, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- the defect of a point of the surface -/
theorem pt_defect' {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : defect (pt p q) =
    1 / (3 + (p + q + (1 + q) / p + (1 + p + q) / (p * q) + (1 + p) / q)) := by
  have d := pt_defect hp hq
  rw [Fin.sum_univ_five] at d
  change defect (pt p q) * (3 + (p + q + (1 + q) / p + (1 + p + q) / (p * q) + (1 + p) / q)) = 1 at d
  rw [eq_div_iff (by positivity)]; exact d

theorem strongOverlapSharp : StrongOverlapSharp := by
  constructor
  · have p0 : (0 : ℝ) < (319 / 200) ^ 2 - 1 := by norm_num
    obtain ⟨a, a1, a2, a3⟩ := exists_ring p0 (by norm_num : (0 : ℝ) < 319 / 200)
    obtain ⟨b, b1, b2, b3⟩ := exists_ring p0 (by norm_num : (0 : ℝ) < 257 / 100)
    refine ⟨a, b, a1, a2, b1, b2, by rw [a3, b3]; rfl, ?_⟩
    rw [a3, b3, pt_wt p0 (by norm_num), pt_wt p0 (by norm_num), pt_defect' p0 (by norm_num),
      pt_defect' p0 (by norm_num)]
    simp only [surf, Matrix.cons_val]
    norm_num
  · intro c hc
    have r2 : 2 < √c := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have rc := Real.sq_sqrt (by linarith : 0 ≤ c)
    obtain ⟨s, hs, hsc⟩ : ∃ s : ℝ, 1 < s ∧ (s + 1) ^ 2 < c :=
      ⟨√c / 2, by linarith, by nlinarith⟩
    have p0 : 0 < s ^ 2 - 1 := by nlinarith
    set p := s ^ 2 - 1 with hp
    set K := 3 + 2 / p + (1 + p) / p + (1 + p) with hK
    have K0 : 0 < K := by positivity
    have α0 : 0 < c / (s + 1) ^ 2 - 1 := by rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
    set α := c / (s + 1) ^ 2 - 1 with hα
    have q0 : 0 < 1 + K / α := by positivity
    have q1 : 1 ≤ 1 + K / α := by have := div_pos K0 α0; linarith
    have qK : K < α * (1 + K / α) := by rw [mul_add, mul_div_cancel₀ _ α0.ne']; linarith
    generalize 1 + K / α = q at *
    have s0 : 0 < s := by linarith
    obtain ⟨a, a1, a2, a3⟩ := exists_ring p0 s0
    obtain ⟨b, b1, b2, b3⟩ := exists_ring p0 q0
    refine ⟨a, b, a1, a2, b1, b2, by rw [a3, b3]; rfl, ?_⟩
    rw [a3, b3, pt_wt p0 q0, pt_wt p0 q0]
    have da : defect (pt p s) = (s - 1) / (s ^ 2 * (s + 1)) := by
      rw [pt_defect' p0 s0]
      have hp1 : p = (s - 1) * (s + 1) := by rw [hp]; ring
      have : 0 < s - 1 := by linarith
      rw [hp1]; field_simp; ring
    rw [da]
    have d := pt_defect' p0 q0
    set Z := 3 + (p + q + (1 + q) / p + (1 + p + q) / (p * q) + (1 + p) / q) with hZ
    have Z0 : 0 < Z := by positivity
    rw [d]
    change 1 < c * ((s - 1) / (s ^ 2 * (s + 1))) + p * (1 / Z) + (1 + q) / p * (1 / Z)
    have h1 : (1 + p) / q ≤ 1 + p := div_le_self (by linarith) q1
    have h2 : (1 + p) / (p * q) ≤ (1 + p) / p := by
      rw [← div_div]; exact div_le_self (by positivity) q1
    have h3 : (1 + p + q) / (p * q) = (1 + p) / (p * q) + 1 / p := by field_simp
    have h4 : (1 + q) / p = 1 / p + q / p := add_div _ _ _
    have h5 : c * ((s - 1) / (s ^ 2 * (s + 1))) * (q + q / p) = (α + 1) * q := by
      have hp1 : p = (s - 1) * (s + 1) := by rw [hp]; ring
      have : 0 < s - 1 := by linarith
      rw [hα, hp1]; field_simp; ring
    have h6 : c * ((s - 1) / (s ^ 2 * (s + 1))) * (q + q / p) ≤ c * ((s - 1) / (s ^ 2 * (s + 1))) * Z := by
      refine mul_le_mul_of_nonneg_left ?_ ?_
      · have : 0 < 1 / p := by positivity
        have : 0 < (1 + p + q) / (p * q) := by positivity
        have : 0 < (1 + p) / q := by positivity
        rw [hZ, h4]; linarith
      · have : 0 < s - 1 := by linarith
        positivity
    have h7 : 2 / p = 1 / p + 1 / p := by ring
    have main : Z < c * ((s - 1) / (s ^ 2 * (s + 1))) * Z + p + (1 + q) / p := by
      rw [h4]
      have : Z = 3 + p + q + 1 / p + q / p + (1 + p) / (p * q) + 1 / p + (1 + p) / q := by
        rw [hZ, h3, h4]; ring
      have : 0 < 1 / p := by positivity
      linarith
    have : c * ((s - 1) / (s ^ 2 * (s + 1))) + p * (1 / Z) + (1 + q) / p * (1 / Z)
        = (c * ((s - 1) / (s ^ 2 * (s + 1))) * Z + p + (1 + q) / p) / Z := by field_simp
    rw [this, lt_div_iff₀ Z0]; linarith

end Pentagon
