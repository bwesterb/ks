import WeightedWinners.Grid

/-! # One blocker: the numbers

`PolyH ≤ 0` is the inequality between cosines after squaring; the coefficients in the basis of Bernstein are
all negative (`num/gensingle.py`). -/

namespace WeightedWinners

noncomputable def PolyH (r P Q s : ℝ) : ℝ :=
  r ^ 2 - 2 * r * s + 2 * (1 + r * s + r ^ 2 * ((s ^ 2 - 1) / 2)) * (P + Q * (s ^ 2 * (2 - s ^ 2)))
    - 2 * (1 + r ^ 2) * (P ^ 2 + 2 * P * Q * (s ^ 2 * (2 - s ^ 2)))

/-- `cos (π/3 + π S/10⁷ - x) ≤ P + Q F` for `x = π K F/10⁷`. -/
def AngleOK (S K P Q : ℝ) : Prop :=
  ∀ F, 0 ≤ F → Real.cos (Real.pi / 3 + Real.pi * (S - K * F) / 10 ^ 7) ≤ P + Q * F

lemma angle_ok {S K P Q x₀ x₁ : ℝ} (h0 : 0 ≤ x₀) (h1 : x₁ ≤ 0.1) (e0 : x₀ ≤ Real.pi * S / 10 ^ 7 / 2)
    (e1 : Real.pi * S / 10 ^ 7 / 2 ≤ x₁) (K0 : 0 ≤ K)
    (hP : (2 * (1 - x₀ ^ 2 / 2 + x₁ ^ 4 * (5 / 96)) ^ 2 - 1) / 2 -
      1.7320508 * (x₀ - x₁ ^ 3 / 6 - x₁ ^ 4 * (5 / 96)) * (1 - x₁ ^ 2 / 2 - x₁ ^ 4 * (5 / 96)) ≤ P)
    (hp : 0 ≤ x₀ - x₁ ^ 3 / 6 - x₁ ^ 4 * (5 / 96))
    (hQ : 3.141593 * K / 10 ^ 7 * (1.7320509 / 2 + x₁) ≤ Q) : AngleOK S K P Q := by
  intro F F0
  have hπ := Real.pi_pos
  set x := Real.pi * S / 10 ^ 7 / 2 with hx
  have x0 : 0 ≤ x := h0.trans e0
  have xa : |x| ≤ 1 := by rw [abs_of_nonneg x0]; linarith
  have c := abs_le.1 (Real.cos_bound xa)
  have s := abs_le.1 (Real.sin_bound xa)
  rw [abs_of_nonneg x0] at c s
  have p2 := pow_le_pow_left₀ x0 e1 2
  have p3 := pow_le_pow_left₀ x0 e1 3
  have p4 := pow_le_pow_left₀ x0 e1 4
  have q2 := pow_le_pow_left₀ h0 e0 2
  have q4 := pow_le_pow_left₀ h0 e0 4
  have c1 : Real.cos x ≤ 1 - x₀ ^ 2 / 2 + x₁ ^ 4 * (5 / 96) := by linarith [c.2]
  have c2 : 1 - x₁ ^ 2 / 2 - x₁ ^ 4 * (5 / 96) ≤ Real.cos x := by linarith [c.1]
  have s1 : x₀ - x₁ ^ 3 / 6 - x₁ ^ 4 * (5 / 96) ≤ Real.sin x := by
    have : x ^ 5 / 100 ≤ x ^ 4 * (5 / 96) := by
      have := pow_nonneg x0 4
      rw [pow_succ]; nlinarith
    linarith [s.1]
  have x1 : 0 ≤ x₁ := x0.trans e1
  have cp : 0 ≤ 1 - x₁ ^ 2 / 2 - x₁ ^ 4 * (5 / 96) := by
    have := pow_le_pow_left₀ x1 h1 2
    have := pow_le_pow_left₀ x1 h1 4
    norm_num at *; linarith
  have r3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r3a : 1.7320508 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have r3b : √3 ≤ 1.7320509 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  -- the angle without F
  have C : Real.cos (Real.pi / 3 + 2 * x) ≤ P := by
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_two_mul, Real.sin_two_mul]
    have a1 := pow_le_pow_left₀ (cp.trans c2) c1 2
    have a2 : (x₀ - x₁ ^ 3 / 6 - x₁ ^ 4 * (5 / 96)) * (1 - x₁ ^ 2 / 2 - x₁ ^ 4 * (5 / 96)) ≤
        Real.sin x * Real.cos x := mul_le_mul s1 c2 cp (hp.trans s1)
    have a3 := mul_le_mul r3a a2 (mul_nonneg hp cp) (by positivity)
    linarith
  have Cp : 0 ≤ Real.cos (Real.pi / 3 + 2 * x) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [Real.pi_gt_three]
  have Sb : Real.sin (Real.pi / 3 + 2 * x) ≤ 1.7320509 / 2 + x₁ := by
    rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have b1 := Real.cos_le_one (2 * x)
    have b2 := Real.sin_le (show 0 ≤ 2 * x by linarith)
    have b3 : √3 / 2 * Real.cos (2 * x) ≤ √3 / 2 * 1 := mul_le_mul_of_nonneg_left b1 (by positivity)
    linarith
  have Sp : 0 ≤ Real.sin (Real.pi / 3 + 2 * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
  set y := Real.pi * K * F / 10 ^ 7 with hy
  have y0 : 0 ≤ y := by positivity
  have e : Real.pi / 3 + Real.pi * (S - K * F) / 10 ^ 7 = Real.pi / 3 + 2 * x - y := by rw [hx, hy]; ring
  rw [e, Real.cos_sub]
  have d1 : Real.cos (Real.pi / 3 + 2 * x) * Real.cos y ≤ Real.cos (Real.pi / 3 + 2 * x) * 1 :=
    mul_le_mul_of_nonneg_left (Real.cos_le_one y) Cp
  have d2 : Real.sin (Real.pi / 3 + 2 * x) * Real.sin y ≤ (1.7320509 / 2 + x₁) * y :=
    (mul_le_mul_of_nonneg_left (Real.sin_le y0) Sp).trans (mul_le_mul_of_nonneg_right Sb y0)
  have d3 : (1.7320509 / 2 + x₁) * y ≤ Q * F := by
    have g : Real.pi * K / 10 ^ 7 * (1.7320509 / 2 + x₁) ≤ Q := by
      refine le_trans ?_ hQ
      have := Real.pi_lt_d6
      gcongr
    calc _ = Real.pi * K / 10 ^ 7 * (1.7320509 / 2 + x₁) * F := by rw [hy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right g F0
  linarith

lemma poly_one {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 141422 / 100000) :
    PolyH 1 (228553297 / 500000000) (41123 / 2500000) s ≤ 0 := by
  have a : 0 ≤ s - 1 := by linarith
  have b : 0 ≤ 141422 / 100000 - s := by linarith
  have e : PolyH 1 (228553297 / 500000000) (41123 / 2500000) s = 0 - (26794990645652250000000000 / 78923513710687682995655761) * ((s - 1) ^ 0 * (141422 / 100000 - s) ^ 6) - (845377381956413500000000000 / 78923513710687682995655761) * ((s - 1) ^ 1 * (141422 / 100000 - s) ^ 5) - (2615931370517218166515840000 / 78923513710687682995655761) * ((s - 1) ^ 2 * (141422 / 100000 - s) ^ 4) - (14315949075331356450621506224 / 394617568553438414978278805) * ((s - 1) ^ 3 * (141422 / 100000 - s) ^ 3) - (68734655561974902384648906562829 / 4932719606917980187228485062500) * ((s - 1) ^ 4 * (141422 / 100000 - s) ^ 2) - (1019414662489043055062418727829 / 2466359803458990093614242531250) * ((s - 1) ^ 5 * (141422 / 100000 - s) ^ 1) - (14611823987892628020699572763 / 197308784276719207489139402500000) * ((s - 1) ^ 6 * (141422 / 100000 - s) ^ 0) := by
    unfold PolyH; ring
  rw [e]
  have p : ∀ i j : ℕ, 0 ≤ (s - 1) ^ i * (141422 / 100000 - s) ^ j := fun i j => by positivity
  linarith [p 0 6, p 1 5, p 2 4, p 3 3, p 4 2, p 5 1, p 6 0]

lemma angle_one : AngleOK 155525 58800 (228553297 / 500000000) (41123 / 2500000) :=
  angle_ok (x₀ := (1526863117 / 62500000000)) (x₁ := (24429809873 / 1000000000000)) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d20])
    (by linarith [Real.pi_lt_d20]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma poly_high {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 141422 / 100000) :
    PolyH (1037 / 1000) (8951189 / 20000000) (165481 / 10000000) s ≤ 0 := by
  have a : 0 ≤ s - 1 := by linarith
  have b : 0 ≤ 141422 / 100000 - s := by linarith
  have e : PolyH (1037 / 1000) (8951189 / 20000000) (165481 / 10000000) s = 0 - (12059554478182479140625000 / 78923513710687682995655761) * ((s - 1) ^ 0 * (141422 / 100000 - s) ^ 6) - (805443866223275843593750000 / 78923513710687682995655761) * ((s - 1) ^ 1 * (141422 / 100000 - s) ^ 5) - (5143908442215318738154806659 / 157847027421375365991311522) * ((s - 1) ^ 2 * (141422 / 100000 - s) ^ 4) - (281147073876805709282302896889549 / 7892351371068768299565576100000) * ((s - 1) ^ 3 * (141422 / 100000 - s) ^ 3) - (20806742441255262245265983640749049339 / 1578470274213753659913115220000000000) * ((s - 1) ^ 4 * (141422 / 100000 - s) ^ 2) - (61000306374899397731378574092781039 / 789235137106876829956557610000000000) * ((s - 1) ^ 5 * (141422 / 100000 - s) ^ 1) - (682066688652138906757924700104293629 / 789235137106876829956557610000000000000) * ((s - 1) ^ 6 * (141422 / 100000 - s) ^ 0) := by
    unfold PolyH; ring
  rw [e]
  have p : ∀ i j : ℕ, 0 ≤ (s - 1) ^ i * (141422 / 100000 - s) ^ j := fun i j => by positivity
  linarith [p 0 6, p 1 5, p 2 4, p 3 3, p 4 2, p 5 1, p 6 0]

lemma angle_high : AngleOK 189600 58800 (8951189 / 20000000) (165481 / 10000000) :=
  angle_ok (x₀ := (7445574589 / 250000000000)) (x₁ := (29782298357 / 1000000000000)) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d20])
    (by linarith [Real.pi_lt_d20]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma poly_low {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 141422 / 100000) :
    PolyH (39 / 40) (231597039 / 500000000) (163859 / 10000000) s ≤ 0 := by
  have a : 0 ≤ s - 1 := by linarith
  have b : 0 ≤ 141422 / 100000 - s := by linarith
  have e : PolyH (39 / 40) (231597039 / 500000000) (163859 / 10000000) s = 0 - (19722375510773057890625000 / 78923513710687682995655761) * ((s - 1) ^ 0 * (141422 / 100000 - s) ^ 6) - (785083539022842253593750000 / 78923513710687682995655761) * ((s - 1) ^ 1 * (141422 / 100000 - s) ^ 5) - (4932763225598833761260011475 / 157847027421375365991311522) * ((s - 1) ^ 2 * (141422 / 100000 - s) ^ 4) - (10855613906603850752805766331349 / 315694054842750731982623044000) * ((s - 1) ^ 3 * (141422 / 100000 - s) ^ 3) - (836579823223737858592446557778169139 / 63138810968550146396524608800000000) * ((s - 1) ^ 4 * (141422 / 100000 - s) ^ 2) - (12831138488657316946127837118486639 / 31569405484275073198262304400000000) * ((s - 1) ^ 5 * (141422 / 100000 - s) ^ 1) - (7447583827750428995141278888806959 / 1262776219371002927930492176000000000) * ((s - 1) ^ 6 * (141422 / 100000 - s) ^ 0) := by
    unfold PolyH; ring
  rw [e]
  have p : ∀ i j : ℕ, 0 ≤ (s - 1) ^ i * (141422 / 100000 - s) ^ j := fun i j => by positivity
  linarith [p 0 6, p 1 5, p 2 4, p 3 3, p 4 2, p 5 1, p 6 0]

lemma angle_low : AngleOK 133700 58800 (231597039 / 500000000) (163859 / 10000000) :=
  angle_ok (x₀ := (21001546889 / 1000000000000)) (x₁ := (2100154689 / 100000000000)) (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d20])
    (by linarith [Real.pi_lt_d20]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end WeightedWinners
