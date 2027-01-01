import TwoUses.Statement

/-! # The constant (088d, section 2) -/

namespace TwoUses

/-- The numbers of section 2 from bounds of `l`. -/
structure Par (l z u p D : ℝ) : Prop where
  l1 : 1.34932 ≤ l
  l2 : l ≤ 1.34933
  hz : z * (2 * l - 1) = l - 1
  hu : u ^ 2 - (2 - z ^ 2) * u + z ^ 2 * l ^ 2 = 0
  hp : p * (u + l) = u + l ^ 2
  hD : D * (u + l ^ 2 + 2 * (u + l) ^ 2) = u + l ^ 2
  z1 : 0.2056468 < z
  z2 : z < 0.2056504
  u1 : 1.91755 < u
  u2 : u < 1.91756
  D1 : 0.14903 < D
  D2 : D < 0.14904
  p1 : 1.1442 < p
  p2 : p < 1.1443

/-- Interval arithmetic: bounds of `z`, `u`, `p`, `D` from bounds `a ≤ l ≤ b` and rational numbers that pass the tests. -/
theorem bounds {l a b z1 z2 s1 s2 : ℝ} (ha : a ≤ l) (hb : l ≤ b) (a1 : 1.3 ≤ a) (b1 : b ≤ 1.4) (hz1 : z1 * (2 * a - 1) ≤ a - 1) (hz2 : b - 1 ≤ z2 * (2 * b - 1))
    (z0 : 0 < z1) (z4 : z2 ≤ 0.3) (s0 : 0 < s1) (t1 : s1 ^ 2 ≤ (2 - z2 ^ 2) ^ 2 - 4 * z2 ^ 2 * b ^ 2) (t2 : (2 - z1 ^ 2) ^ 2 - 4 * z1 ^ 2 * a ^ 2 ≤ s2 ^ 2) (s3 : 0 < s2) :
    z1 ≤ z l ∧ z l ≤ z2 ∧ (2 - z2 ^ 2 + s1) / 2 ≤ u l ∧ u l ≤ (2 - z1 ^ 2 + s2) / 2 ∧ u l ^ 2 - (2 - z l ^ 2) * u l + z l ^ 2 * l ^ 2 = 0 := by
  have pos : 0 < 2 * l - 1 := by linarith
  have h1 : z1 ≤ z l := by
    unfold z; rw [le_div_iff₀ pos]
    have : z1 ≤ 1 / 2 := by nlinarith
    nlinarith
  have h2 : z l ≤ z2 := by
    unfold z; rw [div_le_iff₀ pos]
    nlinarith
  have q1 : z1 ^ 2 ≤ z l ^ 2 := pow_le_pow_left₀ z0.le h1 2
  have q2 : z l ^ 2 ≤ z2 ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have q3 : z2 ^ 2 ≤ 0.3 ^ 2 := pow_le_pow_left₀ (by linarith) z4 2
  have r1 : z1 ^ 2 * a ^ 2 ≤ z l ^ 2 * l ^ 2 := mul_le_mul q1 (pow_le_pow_left₀ (by linarith) ha 2) (by positivity) (by positivity)
  have r2 : z l ^ 2 * l ^ 2 ≤ z2 ^ 2 * b ^ 2 := mul_le_mul q2 (pow_le_pow_left₀ (by linarith) hb 2) (by positivity) (by positivity)
  have w1 : (2 - z l ^ 2) ^ 2 ≤ (2 - z1 ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num at q3; linarith) (by linarith) 2
  have w2 : (2 - z2 ^ 2) ^ 2 ≤ (2 - z l ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num at q3; linarith) (by linarith) 2
  have d1 : s1 ^ 2 ≤ (2 - z l ^ 2) ^ 2 - 4 * z l ^ 2 * l ^ 2 := by linarith
  have d2 : (2 - z l ^ 2) ^ 2 - 4 * z l ^ 2 * l ^ 2 ≤ s2 ^ 2 := by linarith
  have e1 := Real.le_sqrt_of_sq_le d1
  have e2 := (Real.sqrt_le_left s3.le).2 d2
  have e3 := Real.sq_sqrt (le_trans (sq_nonneg s1) d1)
  refine ⟨h1, h2, by unfold u; linarith, by unfold u; linarith, ?_⟩
  unfold u
  linear_combination e3 / 4

theorem par {l : ℝ} (l1 : 1.34932 ≤ l) (l2 : l ≤ 1.34933) : Par l (z l) (u l) (p l) (D l) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := bounds (z1 := 0.20564687) (z2 := 0.20565034) (s1 := 1.87739638) (s2 := 1.87740186) l1 l2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a1 a2 a3 a4
  have u1 : 1.91755 < u l := by norm_num; linarith
  have u2 : u l < 1.91756 := by norm_num; linarith
  have n1 : 0 < u l + l := by norm_num at *; linarith
  have n2 : 0 < u l + l ^ 2 := by norm_num at *; nlinarith
  have n3 : 0 < u l + l ^ 2 + 2 * (u l + l) ^ 2 := by positivity
  have sl1 : 1.34932 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) l1 2
  have sl2 : l ^ 2 ≤ 1.34933 ^ 2 := pow_le_pow_left₀ (by norm_num at *; linarith) l2 2
  have su1 : (1.91755 + 1.34932) ^ 2 ≤ (u l + l) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have su2 : (u l + l) ^ 2 ≤ (1.91756 + 1.34933) ^ 2 := pow_le_pow_left₀ n1.le (by linarith) 2
  norm_num at sl1 sl2 su1 su2
  refine ⟨l1, l2, ?_, a5, ?_, ?_, by norm_num; linarith, by norm_num; linarith, u1, u2, ?_, ?_, ?_, ?_⟩
  · unfold z; rw [div_mul_cancel₀]; norm_num at *; linarith
  · unfold p; rw [div_mul_cancel₀ _ n1.ne']
  · unfold D; rw [div_mul_cancel₀ _ n3.ne']
  · unfold D; rw [lt_div_iff₀ n3]; norm_num at *; linarith
  · unfold D; rw [div_lt_iff₀ n3]; norm_num at *; linarith
  · unfold p; rw [lt_div_iff₀ n1]; norm_num at *; linarith
  · unfold p; rw [div_lt_iff₀ n1]; norm_num at *; linarith

/-- The difference of the two sides of (3). -/
noncomputable def gap (l : ℝ) : ℝ := 2 / p l - 1 + D l - z l * (u l + l) / u l - √((1 - D l) * (1 - 2 * D l) / 2)

/-- Point bounds for `p`, `D` and the quotient in (3), from bounds of `u` and `z` at a rational `l`. -/
theorem gap_bounds {l z1 z2 u1 u2 : ℝ} (l1 : 1.34932 ≤ l) (l2 : l ≤ 1.34933) (hz1 : z1 ≤ z l) (hz2 : z l ≤ z2) (hu1 : u1 ≤ u l) (hu2 : u l ≤ u2) (u0 : 1 < u1) (z0 : 0 < z1) :
    2 * (u1 + l) / (u1 + l ^ 2) - 1 + (u2 + l ^ 2) / (u2 + l ^ 2 + 2 * (u2 + l) ^ 2) - z2 * (1 + l / u1) ≤ 2 / p l - 1 + D l - z l * (u l + l) / u l ∧
    2 / p l - 1 + D l - z l * (u l + l) / u l ≤ 2 * (u2 + l) / (u2 + l ^ 2) - 1 + (u1 + l ^ 2) / (u1 + l ^ 2 + 2 * (u1 + l) ^ 2) - z1 * (1 + l / u2) ∧
    (u2 + l ^ 2) / (u2 + l ^ 2 + 2 * (u2 + l) ^ 2) ≤ D l ∧ D l ≤ (u1 + l ^ 2) / (u1 + l ^ 2 + 2 * (u1 + l) ^ 2) := by
  have l0 : 1 < l := by norm_num at l1; linarith
  have l00 : 0 < l := by linarith
  have u0' : 1 < u l := by linarith
  have u3 : 0 < u1 := by linarith
  have u4 : 0 < u l := by linarith
  have u5 : 0 < u2 := by linarith
  have zz : 0 < z l := by linarith
  have z5 : 0 < z2 := by linarith
  -- `2/p` is increasing and `D` decreasing in `u`
  have mp : ∀ s t : ℝ, 1 < s → s ≤ t → 2 * (s + l) / (s + l ^ 2) ≤ 2 * (t + l) / (t + l ^ 2) := by
    intro s t hs st
    have s0 : 0 < s := by linarith
    have t0 : 0 < t := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 st) (mul_pos (by linarith : (0:ℝ) < l) (sub_pos.2 l0)).le]
  have mD : ∀ s t : ℝ, 1 < s → s ≤ t → (t + l ^ 2) / (t + l ^ 2 + 2 * (t + l) ^ 2) ≤ (s + l ^ 2) / (s + l ^ 2 + 2 * (s + l) ^ 2) := by
    intro s t hs st
    have s0 : 0 < s := by linarith
    have t0 : 0 < t := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have l3 : l ≤ 2 := by norm_num at l2; linarith
    have : 0 ≤ (t - s) * (s * t + l ^ 2 * (s + t) + 2 * l ^ 3 - l ^ 2) := mul_nonneg (by linarith) (by nlinarith [mul_pos (by linarith : (0:ℝ) < s) (by linarith : (0:ℝ) < t), pow_pos (by linarith : (0:ℝ) < l) 2, pow_pos (by linarith : (0:ℝ) < l) 3])
    nlinarith
  have ep : 2 / p l = 2 * (u l + l) / (u l + l ^ 2) := by unfold p; rw [div_div_eq_mul_div]
  have eq : z l * (u l + l) / u l = z l * (1 + l / u l) := by field_simp
  have q1 : z l * (1 + l / u l) ≤ z2 * (1 + l / u1) := mul_le_mul hz2 (by gcongr) (by positivity) (by linarith)
  have q2 : z1 * (1 + l / u2) ≤ z l * (1 + l / u l) := mul_le_mul hz1 (by gcongr) (by positivity) (by linarith)
  have a1 := mp _ _ u0 hu1; have a2 := mp _ _ u0' hu2
  have b1 := mD _ _ u0 hu1; have b2 := mD _ _ u0' hu2
  rw [ep, eq]
  refine ⟨?_, ?_, b2, b1⟩
  · have : (u2 + l ^ 2) / (u2 + l ^ 2 + 2 * (u2 + l) ^ 2) ≤ D l := b2
    linarith
  · have : D l ≤ (u1 + l ^ 2) / (u1 + l ^ 2 + 2 * (u1 + l) ^ 2) := b1
    linarith

theorem gap_left : 0 < gap 1.349322976798 := by
  have l1 : (1.34932 : ℝ) ≤ 1.349322976798 := by norm_num
  have l2 : (1.349322976798 : ℝ) ≤ 1.34933 := by norm_num
  have l12 : (1.349322976798 : ℝ) ≤ 1.349322976798 := le_rfl
  obtain ⟨a1, a2, a3, a4, -⟩ := bounds (z1 := 0.2056479021178546) (z2 := 0.2056479021178547) (s1 := 1.87740022869376) (s2 := 1.87740022869377) l12 l12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, -, b3, b4⟩ := gap_bounds (u1 := 1.9175545845241) (u2 := 1.9175545845242) l1 l2 a1 a2 (by norm_num at a3 ⊢; linarith) (by norm_num at a4 ⊢; linarith) (by norm_num) (by norm_num)
  have B3 : 0.14903307085681 ≤ D 1.349322976798 := le_trans (by norm_num) b3
  have s : √((1 - D 1.349322976798) * (1 - 2 * D 1.349322976798) / 2) ≤ 0.54649908501644 := by
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    have B4 : D 1.349322976798 ≤ 0.1491 := le_trans b4 (by norm_num)
    have : (1 - D 1.349322976798) * (1 - 2 * D 1.349322976798) ≤ (1 - 0.14903307085681) * (1 - 2 * 0.14903307085681) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num at B4 ⊢; linarith) (by norm_num)
    refine le_trans (div_le_div_of_nonneg_right this two_pos.le) (by norm_num)
  unfold gap
  refine sub_pos.2 (s.trans_lt (lt_of_lt_of_le ?_ b1))
  norm_num

theorem gap_right : gap 1.3493229768 < 0 := by
  have l1 : (1.34932 : ℝ) ≤ 1.3493229768 := by norm_num
  have l2 : (1.3493229768 : ℝ) ≤ 1.34933 := by norm_num
  have l12 : (1.3493229768 : ℝ) ≤ 1.3493229768 := le_rfl
  obtain ⟨a1, a2, a3, a4, -⟩ := bounds (z1 := 0.2056479021185477) (z2 := 0.2056479021185478) (s1 := 1.87740022869267) (s2 := 1.87740022869268) l12 l12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, b2, b3, b4⟩ := gap_bounds (u1 := 1.9175545845234) (u2 := 1.9175545845235) l1 l2 a1 a2 (by norm_num at a3 ⊢; linarith) (by norm_num at a4 ⊢; linarith) (by norm_num) (by norm_num)
  have B4 : D 1.3493229768 ≤ 0.14903307085689 := le_trans b4 (by norm_num)
  have s : 0.54649908501634 ≤ √((1 - D 1.3493229768) * (1 - 2 * D 1.3493229768) / 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (1 - 0.14903307085689) * (1 - 2 * 0.14903307085689) ≤ (1 - D 1.3493229768) * (1 - 2 * D 1.3493229768) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by norm_num at B4 ⊢; linarith)
    refine le_trans (by norm_num) (div_le_div_of_nonneg_right this two_pos.le)
  unfold gap
  refine sub_neg.2 ((lt_of_le_of_lt b2 ?_).trans_le s)
  norm_num

/-- **Equation (3) has a solution** between 1.349322976798 and 1.3493229768, and there `0.149033070856 < D < 0.149033070857`. -/
theorem exists_l : ∃ l, IsL l ∧ 1.349322976798 ≤ l ∧ l ≤ 1.3493229768 ∧ 0.149033070856 < D l ∧ D l < 0.149033070857 := by
  have c : ContinuousOn gap (Set.Icc 1.349322976798 1.3493229768) := by
    have P : ∀ l ∈ Set.Icc (1.349322976798 : ℝ) 1.3493229768, Par l (z l) (u l) (p l) (D l) := fun l hl =>
      par (le_trans (by norm_num) hl.1) (le_trans hl.2 (by norm_num))
    have L : ∀ l ∈ Set.Icc (1.349322976798 : ℝ) 1.3493229768, 1 < l := fun l hl => lt_of_lt_of_le (by norm_num) hl.1
    have U : ∀ l ∈ Set.Icc (1.349322976798 : ℝ) 1.3493229768, 1 < u l := fun l hl => lt_trans (by norm_num) (P l hl).u1
    have cz : ContinuousOn z (Set.Icc 1.349322976798 1.3493229768) := by
      unfold z; exact ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl => by have := L l hl; linarith
    have cu : ContinuousOn u (Set.Icc 1.349322976798 1.3493229768) := by unfold u; fun_prop
    have cp : ContinuousOn p (Set.Icc 1.349322976798 1.3493229768) := by
      unfold p; exact ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl => by have := L l hl; have := U l hl; linarith
    have cD : ContinuousOn D (Set.Icc 1.349322976798 1.3493229768) := by
      unfold D; exact ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl => by have := L l hl; have := U l hl; positivity
    have c1 : ContinuousOn (fun l => 2 / p l) (Set.Icc 1.349322976798 1.3493229768) :=
      ContinuousOn.div (by fun_prop) cp fun l hl => by have := (P l hl).p1; norm_num at this; linarith
    have c2 : ContinuousOn (fun l => z l * (u l + l) / u l) (Set.Icc 1.349322976798 1.3493229768) :=
      ContinuousOn.div (by fun_prop) cu fun l hl => by have := U l hl; linarith
    unfold gap; fun_prop
  obtain ⟨l, hl, e⟩ := intermediate_value_Icc' (by norm_num) c ⟨gap_right.le, gap_left.le⟩
  have l1 : (1.34932 : ℝ) ≤ l := le_trans (by norm_num) hl.1
  have l2 : l ≤ (1.34933 : ℝ) := le_trans hl.2 (by norm_num)
  refine ⟨l, ⟨l1, l2, sub_eq_zero.1 e⟩, hl.1, hl.2, ?_⟩
  obtain ⟨-, -, a3, a4, -⟩ := bounds (z1 := 0.2056479021178546) (z2 := 0.2056479021185478) (s1 := 1.87740022869267) (s2 := 1.87740022869377) hl.1 hl.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have U1 : 1.9175545845234 ≤ u l := by norm_num at a3 ⊢; linarith
  have U2 : u l ≤ 1.9175545845242 := by norm_num at a4 ⊢; linarith
  have h1 := hl.1; have h2 := hl.2
  have l0 : 0 < l := by norm_num at l1; linarith
  have sl1 : 1.349322976798 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have sl2 : l ^ 2 ≤ 1.3493229768 ^ 2 := pow_le_pow_left₀ l0.le h2 2
  have su1 : (1.9175545845234 + 1.349322976798) ^ 2 ≤ (u l + l) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have su2 : (u l + l) ^ 2 ≤ (1.9175545845242 + 1.3493229768) ^ 2 := pow_le_pow_left₀ (by norm_num at U1; linarith) (by linarith) 2
  have n3 : 0 < u l + l ^ 2 + 2 * (u l + l) ^ 2 := by have : 0 < u l := by norm_num at U1; linarith
                                                      positivity
  have tan : (1.9175545845234 + 1.349322976798) ^ 2 + 2 * (1.9175545845234 + 1.349322976798) * (u l + l - (1.9175545845234 + 1.349322976798)) ≤ (u l + l) ^ 2 := by
    linarith [sq_nonneg (u l + l - (1.9175545845234 + 1.349322976798))]
  have sec : l ^ 2 ≤ (1.349322976798 + 1.3493229768) * l - 1.349322976798 * 1.3493229768 := by linarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  norm_num at sl1 sl2 su1 su2 U1 U2 tan sec h1 h2
  constructor
  · unfold D; rw [lt_div_iff₀ n3]; norm_num; linarith
  · unfold D; rw [div_lt_iff₀ n3]; norm_num; linarith

end TwoUses
