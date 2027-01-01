import ReturnTypes.EightEnd

/-! # Type 8 (064zl): `t < 0`, the reflection, and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ReturnTypes

variable {b u a t m z : ℝ}

/-- Three numbers and a bound for their magnitudes. -/
theorem three_abs (p q r : ℝ) : ∃ n : ℝ, 0 ≤ n ∧ -n ≤ p ∧ -n ≤ q ∧ -n ≤ r := by
  refine ⟨|p| + |q| + |r|, by positivity, ?_, ?_, ?_⟩
  · have := neg_abs_le p; have := abs_nonneg q; have := abs_nonneg r; linarith
  · have := neg_abs_le q; have := abs_nonneg p; have := abs_nonneg r; linarith
  · have := neg_abs_le r; have := abs_nonneg q; have := abs_nonneg p; linarith

/-- **`t < 0` is impossible** (064zl, section 4). -/
theorem Ret.negative (h : Ret b u a t m z) (u0 : 0 < u) (t0 : t < 0) : False := by
  have ht := h.2.2.1
  have hm := h.2.2.2.1
  have a0 := h.2.1
  have z0 := h.ne.2.2.1
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have L0 : 0 < 1 + u ^ 2 := by positivity
  obtain ⟨hb, hH, hJ, hU⟩ := h.hj
  have b2 : 0 < b ^ 2 := by positivity
  have T0 : 0 < -t := neg_pos.2 t0
  have m0 : m < 0 := by
    by_contra n
    have := mul_nonneg (mul_nonneg b2.le T0.le) (not_lt.1 n); linarith
  have M0 : 0 < -m := neg_pos.2 m0
  have mt := mul_pos_of_neg_of_neg m0 t0
  obtain ⟨-, -, t4⟩ := at_le ht
  have uT : u * -t ≤ 1 / 4 := by have := mul_pos T0 T0; linarith
  have au : u < a := by have := mul_pos T0 A0; linarith
  have ha : 0 < a := u0.trans au
  have aT : a * -t < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + a ^ 2) < _ * (1 + a ^ 2)) A0.le
    have e : a * -t * (1 + a ^ 2) = a ^ 2 - a * u := by linear_combination (-a) * ht
    have := mul_pos ha u0; rw [e]; linarith
  obtain ⟨H, eH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, eJ⟩ : ∃ J, J = b ^ 2 * t + u := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [eH]; positivity
  have H1 : 1 < H := by rw [eH]; linarith
  rw [← eH] at hH
  rw [← eJ] at hJ
  have Ju : J ≤ u := by have := mul_pos b2 T0; rw [eJ]; linarith
  have JH : -(H * -t) ≤ J := by rw [eJ, eH]; linarith
  have HT : 0 < H * -t := by positivity
  have im : 1 / m < 0 := div_neg_of_pos_of_neg one_pos m0
  have im' : -(H * -t) ≤ 1 / m := by rw [le_div_iff_of_neg m0]; have := sq_nonneg u; linarith
  have HTu : H * -t * u < H := by have := mul_le_mul_of_nonneg_left uT H0.le; linarith
  obtain ⟨U, eU⟩ : ∃ U, U = 1 + b ^ 2 * m ^ 2 := ⟨_, rfl⟩
  have U1 : 1 < U := by have := mul_pos b2 (mul_pos M0 M0)
                        rw [eU]; linarith
  have V0 : 0 < U + u ^ 2 := by positivity
  obtain ⟨f, hf⟩ : ∃ f, f = (1 + u * a) / (u - a) := ⟨_, rfl⟩
  have f0 : f < 0 := by rw [hf]; exact div_neg_of_pos_of_neg (by positivity) (by linarith)
  have ff : f * (u - a) = 1 + u * a := by rw [hf]; exact div_mul_cancel₀ _ (by linarith)
  have mtn : m + t < 0 := by linarith
  have F1 : f * t / (m + t) < 0 := div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg f0 t0) mtn
  -- the stars C, D
  have cd : m + u < 0 → m + u - z < 0 → 0 < 1 + u * z → 0 < U - m * u + z * u → False := fun h1 h2 h3 h4 => by
    have mu : 0 < -(m * u) := by have := mul_pos M0 u0; linarith
    have B1 : 1 / (m + u) < 0 := div_neg_of_pos_of_neg one_pos h1
    have B2 : (U - m * u) / (m + u) < 0 := div_neg_of_pos_of_neg (by linarith) h1
    have E1 := div_neg_of_pos_of_neg h3 h2
    have E2 := div_neg_of_pos_of_neg h4 h2
    obtain ⟨n₁, n10, p1, p2, p3⟩ := three_abs (1 / (m + u)) ((1 + u * z) / (m + u - z)) (f * t / (m + t))
    obtain ⟨n₂, n20, r1, r2, r3⟩ := three_abs ((U - m * u) / (m + u)) ((U - m * u + z * u) / (m + u - z)) f
    exact h.cd U f eU ff mtn.ne h1.ne h2.ne 0 n₁ 0 (n₂ + u) le_rfl le_rfl n10 (by linarith) (by linarith) p1 B1.le (by linarith) B2.le p2 E1.le (by linarith) E2.le p3 F1.le (by linarith) f0.le
      (by rw [mul_zero, zero_mul]; exact L0) (by rw [mul_zero]; linarith) (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity)
  have Jneg : 0 < 1 + u ^ 2 + m * u → J < 0 := fun q => by
    by_contra n; have := mul_nonneg (not_lt.1 n) M0.le; linarith
  have aH : -a / H < 0 := div_neg_of_neg_of_pos (by linarith) H0
  rcases lt_or_gt_of_ne z0 with zn | zp
  · -- `z < 0`
    have Y0 : 0 < -z := neg_pos.2 zn
    by_cases q : z < t
    · have iz : 0 < -1 / z := div_pos_of_neg_of_neg (by norm_num) zn
      refine h.ab (max u (-1 / z)) 0 u (H * -t) (u0.le.trans (le_max_left _ _)) u0.le le_rfl HT.le (by linarith) (le_max_left _ _) (by rw [← eJ]; exact JH) (by rw [← eJ]; exact Ju) im' (by linarith) (by linarith) (le_max_right _ _)
        (by rw [zero_mul]; norm_num) (by rw [← eH]; exact HTu) (by rw [zero_mul]; positivity) ?_
      rw [← eH]; refine lt_max' HTu ?_
      rw [mul_div_assoc', div_lt_iff_of_neg zn]; have := mul_lt_mul_of_pos_left q H0; linarith
    have q := not_lt.1 q
    have uz : u * -z ≤ 1 / 4 := by have := mul_le_mul_of_nonneg_left q u0.le; linarith
    by_cases r : m + u - z < 0
    · exact cd (by linarith) r (by linarith) (by have := mul_pos M0 u0; linarith)
    have r := not_lt.1 r
    have my : m * z ≤ 1 / 4 := by
      have i1 := mul_le_mul_of_nonneg_right (by linarith : -m ≤ u - z) Y0.le
      have i2 := mul_le_mul (by linarith : u - z ≤ u - t) (by linarith : -z ≤ -t) Y0.le (by linarith)
      linarith
    have mu : -(m * u) ≤ u ^ 2 + 1 / 4 := by have := mul_le_mul_of_nonneg_right (by linarith : -m ≤ u - z) u0.le; linarith
    have J1 := Jneg (by linarith)
    have J1' : 0 < -J := neg_pos.2 J1
    have iJ : 1 / J < 0 := div_neg_of_pos_of_neg one_pos J1
    have num2 : b ^ 2 * z * (u - t) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg b2 zn) (by linarith)
    have num1 : 0 < H + b ^ 2 * z * (u - t) := by
      have : -z * (u - t) ≤ 1 / 4 := by have := mul_le_mul_of_nonneg_right (by linarith : -z ≤ -t) (by linarith : 0 ≤ u - t); linarith
      have := mul_le_mul_of_nonneg_left this b2.le; rw [eH]; linarith
    have q0 : (H + b ^ 2 * z * (u - t)) / J < 0 := div_neg_of_pos_of_neg num1 J1
    have iJ' : 0 < 1 / -J := by positivity
    have iJe : 1 / J = -(1 / -J) := by rw [one_div_neg_eq_neg_one_div, neg_neg]
    have iHe : -a / H = -(a / H) := neg_div _ _
    obtain ⟨n, hn⟩ : ∃ n, n = max (max (1 / -J) (-m)) (a / H) := ⟨_, rfl⟩
    have n1 : 1 / -J ≤ n := by rw [hn]; exact (le_max_left _ _).trans (le_max_left _ _)
    have n2 : -m ≤ n := by rw [hn]; exact (le_max_right _ _).trans (le_max_left _ _)
    have n3 : a / H ≤ n := by rw [hn]; exact le_max_right _ _
    have n0 : 0 < n := iJ'.trans_le n1
    have n3' : a ≤ n * H := by rwa [div_le_iff₀ H0] at n3
    have n2' := mul_le_mul_of_nonneg_right n2 H0.le
    have nz : n * -z < 1 := by
      rw [hn]; refine max_lt' (max_lt' ?_ ?_) ?_
      · rw [div_mul_eq_mul_div, div_lt_one J1', one_mul]
        refine lt_of_mul_lt_mul_right (?_ : _ * -m < _ * -m) M0.le; linarith
      · linarith
      · rw [div_mul_eq_mul_div, div_lt_one H0]; have := mul_le_mul_of_nonneg_left (by linarith : -z ≤ -t) ha.le; linarith
    have nzH := mul_lt_mul_of_pos_right nz H0
    have bz : 0 < b ^ 2 * z ^ 2 := by positivity
    refine h.be (eJ ▸ J1.ne) 0 n (-z) (n * H) le_rfl Y0.le n0.le ?_ le_rfl ?_ ?_ ?_ ?_ ?_ m0.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try rw [← eH]
    all_goals try rw [← eJ]
    · have := mul_pos n0 H0; linarith
    · rw [iJe]; linarith
    · exact iJ.le
    · have i := mul_le_mul_of_nonneg_right n1 H0.le
      have e : (H + b ^ 2 * z * (u - t)) / J = -((H + b ^ 2 * z * (u - t)) / -J) := by rw [div_neg, neg_neg]
      have : (H + b ^ 2 * z * (u - t)) / -J ≤ 1 / -J * H := by rw [div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right (by linarith) J1'.le
      rw [e]; linarith
    · linarith
    · linarith
    · linarith
    · have := mul_pos M0 H0; linarith
    · rw [iHe]; linarith
    · exact aH.le
    · linarith
    · linarith
    · rw [mul_zero, zero_mul]; norm_num
    · linarith
    · linarith
    · rw [mul_zero, zero_mul]; linarith
  · -- `z > 0`
    have iz : 0 < 1 / z := by positivity
    by_cases q : u < z
    · refine h.ab u (1 / z) u (H * -t) u0.le u0.le iz.le HT.le (by linarith) le_rfl (by rw [← eJ]; exact JH) (by rw [← eJ]; exact Ju) im' (by linarith) (by rw [neg_div]) (by rw [neg_div]; linarith) ?_ (by rw [← eH]; exact HTu) ?_ (by rw [← eH]; exact HTu)
      · rw [one_div_mul_eq_div, div_lt_one zp]; exact q
      · rw [← eH, one_div_mul_eq_div]; exact ((div_lt_one zp).2 q).trans H1
    have q := not_lt.1 q
    by_cases r : m + u < 0
    · exact cd r (by linarith) (by positivity) (by have := mul_pos M0 u0; have := mul_pos zp u0; linarith)
    have r := not_lt.1 r
    have J1 := Jneg (by have := mul_le_mul_of_nonneg_right (by linarith : -m ≤ u) u0.le; linarith)
    have iJ : 1 / J < 0 := div_neg_of_pos_of_neg one_pos J1
    have num1 : 0 < H + b ^ 2 * z * (u - t) := by have : 0 < u - t := by linarith
                                                  positivity
    have q0 : (H + b ^ 2 * z * (u - t)) / J < 0 := div_neg_of_pos_of_neg num1 J1
    have mH := mul_pos M0 H0
    obtain ⟨n₁, n10, p1, p2, p3⟩ := three_abs (1 / J) m (-a / H)
    obtain ⟨n₂, n20, r1, r2, r3⟩ := three_abs ((H + b ^ 2 * z * (u - t)) / J) (m * H - z) (-a)
    refine h.be (eJ ▸ J1.ne) 0 n₁ 0 (n₂ + z) le_rfl le_rfl n10 (by linarith) (by linarith) ?_ ?_ ?_ ?_ p2 m0.le ?_ ?_ ?_ ?_ (by linarith) (by linarith) ?_ ?_ ?_ ?_
    all_goals try rw [← eH]
    all_goals try rw [← eJ]
    · exact p1
    · exact iJ.le
    · linarith
    · exact q0.le
    · linarith
    · linarith
    · exact p3
    · exact aH.le
    · rw [mul_zero, zero_mul]; norm_num
    · rw [mul_zero]; positivity
    · rw [mul_zero, zero_mul]; positivity
    · rw [mul_zero, zero_mul]; positivity

/-- Reflection in the plane of `A` and `B`. -/
theorem Ret.mirror (h : Ret b u a t m z) : Ret b (-u) (-a) (-t) (-m) (-z) := by
  obtain ⟨hb, a0, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, ⟨κ, κ0, fA⟩, ⟨κ', κ0', fB⟩, κ'', κ0'', fC⟩ := h
  let y' : Y → E := fun v => !₂[y v 0, y v 1, -y v 2]
  have s : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']⟩
  obtain ⟨w, k', w5, w3⟩ := FirstTypes.rescale (k.same s) (fun n => if n = 2 then -1 else 1) (fun n => by split_ifs <;> norm_num)
  refine ⟨hb, neg_ne_zero.2 a0, by linear_combination (-1 : ℝ) * ht, by linear_combination hm, Y, w, F, t₀, q, ax, k', ?_, ?_, ?_, ?_, ?_, ⟨-κ, neg_ne_zero.2 κ0, ?_⟩, ⟨κ', κ0', ?_⟩, ⟨κ'', κ0'', ?_⟩⟩
  · rw [w5]; simp [y', y0]
  · rw [w5]; simp [y', y1]
  · rw [w5]; simp only [ite_true, y', y2, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w5]; simp [y', y3]
  · rw [w5]; simp [y', y4]
  · rw [w3]; simp only [y', fA, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fB, smv]; exact v3 (by simp) (by simp) (by simp)
  · rw [w3]; simp only [y', fC, smv]; exact v3 (by simp) (by simp) (by simp)

/-- **064zl: type 8 is impossible.** -/
theorem type_eight {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 3)) (rB : R x (z 1) (z 0) (z 4)) (rC : R x (z 2) (z 0) (z 3)) : False := by
  obtain ⟨y, b, p, q, d, e, f, a, same, k', hb, hd, a0, eq, y0, y1, y2, y3, y4, fA, fB, fC⟩ := front k rA
  have rB' := (same _ _ _).2 rB
  have rC' := (same _ _ _).2 rC
  unfold R at rB' rC'
  rw [y0, y1, y4, ip3, ip3, ip3, ip3] at rB'
  rw [y0, y2, y3, ip3, ip3, ip3, ip3] at rC'
  have eb : e = b := by refine mul_left_cancel₀ hb.ne' ?_; linarith
  have pq : p ^ 2 + q ^ 2 = q * d := by linarith
  have q0 : q ≠ 0 := by
    rintro rfl
    have : p = 0 := by have : p ^ 2 = 0 := by linarith
                       exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [this] at y2
    exact k'.sys.rays.not_parallel (z 0) (z 2) (k'.inj _ _ (by decide)) 1 (by rw [y0, y2, one_smul])
  by_cases p0 : p = 0
  · -- the word `R(A,B,C)`: type 1
    have k2 := k.perm (pat' := single) (σ := ![0, 1, 2, 4, 3]) (τ := ![0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
    refine type_one k2 ?_ rB rC
    change R x (z 0) (z 1) (z 2)
    rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3, p0]; ring
  obtain ⟨w, k2, w5, w3⟩ := FirstTypes.rescale k' (fun n => if n = 2 then 1 / q else 1) (fun n => by split_ifs; exacts [one_div_ne_zero q0, one_ne_zero])
  have h : Ret b (p / q) a (-1 / (b * q)) (-(d / b)) (-(f / b)) := by
    refine ⟨hb, a0, by field_simp; linarith, by field_simp; linarith, V, w, F, t₀, z, ax, k2, ?_, ?_, ?_, ?_, ?_, by rw [w3]; exact fA, by rw [w3]; exact fB, by rw [w3]; exact fC⟩
    · rw [w5]; simp [y0]
    · rw [w5]; simp [y1]
    · rw [w5]; simp only [ite_true, y2, smv]; exact v3 (by field_simp) (by field_simp) (by field_simp)
    · rw [w5, y3]; simp only [show ¬(3 : Fin 5) = 2 by decide, ite_false, one_smul]; exact v3 rfl rfl (by field_simp)
    · rw [w5, y4, eb]; simp only [show ¬(4 : Fin 5) = 2 by decide, ite_false, one_smul]; exact v3 rfl rfl (by field_simp)
  have fin : ∀ {b u a t m z : ℝ}, Ret b u a t m z → 0 < u → False := fun h u0 => by
    rcases lt_or_gt_of_ne h.ne.1 with s | s
    exacts [h.negative u0 s, h.positive u0 s]
  rcases lt_or_gt_of_ne (div_ne_zero p0 q0) with s | s
  · exact fin h.mirror (neg_pos.2 s)
  · exact fin h s

end ReturnTypes
