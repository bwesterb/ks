import StrictOrder.Plane

/-!
# Three roots at mutual inner product -1, at most eight low points (math-model 006)

`wt r = 1 / (1 + |r|²)` is the squared cosine to `v`.  `chain_bound` gives the four numbers of the text;
`no21`, `no11` are its merge bound (one of the two orders is enough); `three_roots` is the case analysis.
-/

open scoped InnerProductSpace

namespace StrictOrder

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

noncomputable def wt (r : P) : ℝ := 1 / (1 + ‖r‖ ^ 2)

/-! ### The four numbers -/

theorem cos_six : Real.cos (Real.pi / 6) ^ 6 = 27 / 64 := by
  rw [Real.cos_pi_div_six, div_pow, show (√3 : ℝ) ^ 6 = (√3 ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

theorem cos_seven : Real.cos (Real.pi / 7) ≤ 90097 / 100000 := by
  set t := Real.pi / 7 with ht
  have h4 : Real.cos (4 * t) = -Real.cos (3 * t) := by
    rw [← Real.cos_pi_sub]; congr 1; rw [ht]; ring
  rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul] at h4
  set x := Real.cos t
  by_contra h
  push Not at h
  have h1 : (x + 1) * (8 * x ^ 3 - 4 * x ^ 2 - 4 * x + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h), sq_nonneg x]

theorem cos_eight : Real.cos (Real.pi / 8) ^ 8 ≤ 5309 / 10000 := by
  have h2 : (√2 : ℝ) ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 := Real.sqrt_nonneg 2
  rw [Real.cos_pi_div_eight, div_pow, show (√(2 + √2) : ℝ) ^ 8 = (√(2 + √2) ^ 2) ^ 4 by ring,
    Real.sq_sqrt (by positivity)]
  have : (2 + √2) ^ 4 ≤ (2 + 14143 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [div_le_iff₀ (by norm_num)]
  refine this.trans (by norm_num)

theorem cos_nine : Real.cos (Real.pi / 9) ≤ 9397 / 10000 := by
  set t := Real.pi / 9 with ht
  have h3 : Real.cos (3 * t) = 1 / 2 := by
    rw [← Real.cos_pi_div_three]; congr 1; rw [ht]; ring
  rw [Real.cos_three_mul] at h3
  set x := Real.cos t
  by_contra h
  push Not at h
  nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h), sq_nonneg x]

omit [InnerProductSpace ℝ P] in
theorem wt_lt {r : P} {h W : ℝ} (_ : 0 < W) (hh : h * (1 - W) < W) (h1 : 1 ≤ ‖r‖ ^ 2 * h) :
    wt r < W := by
  have h2 : 0 ≤ ‖r‖ ^ 2 := by positivity
  have hp : 0 < h := by
    by_contra hn; push Not at hn; nlinarith
  unfold wt
  rw [div_lt_iff₀ (by positivity)]
  by_contra hc
  push Not at hc
  have : ‖r‖ ^ 2 * W ≤ 1 - W := by linarith
  nlinarith

section
variable {n : ℕ} {L : Fin n → P} (hL : Lows L) {r : P}
include hL

theorem few5 (hr : r ≠ 0) (hf : Fails L r) (hk : cnt L r n ≤ 5) : wt r < 297 / 1000 := by
  have h := chain_bound hL hr hf hk
  rw [show ((5:ℕ):ℝ) + 1 = 6 by norm_num, cos_six] at h
  exact wt_lt (by norm_num) (by norm_num) h

theorem few6 (hr : r ≠ 0) (hf : Fails L r) (hk : cnt L r n ≤ 6) : wt r < 3253 / 10000 := by
  have h := chain_bound hL hr hf hk
  rw [show ((6:ℕ):ℝ) + 1 = 7 by norm_num] at h
  refine wt_lt (h := (90097 / 100000 : ℝ) ^ 7) (by norm_num) (by norm_num) (h.trans ?_)
  have := Real.cos_nonneg_of_mem_Icc (x := Real.pi / 7) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  gcongr
  exact cos_seven

theorem few7 (hr : r ≠ 0) (hf : Fails L r) (hk : cnt L r n ≤ 7) : wt r < 347 / 1000 := by
  have h := chain_bound hL hr hf hk
  rw [show ((7:ℕ):ℝ) + 1 = 8 by norm_num] at h
  refine wt_lt (h := (5309 / 10000 : ℝ)) (by norm_num) (by norm_num) (h.trans ?_)
  gcongr
  exact cos_eight

theorem few8 (hr : r ≠ 0) (hf : Fails L r) (hk : cnt L r n ≤ 8) : wt r < 364 / 1000 := by
  have h := chain_bound hL hr hf hk
  rw [show ((8:ℕ):ℝ) + 1 = 9 by norm_num] at h
  refine wt_lt (h := (9397 / 10000 : ℝ) ^ 9) (by norm_num) (by norm_num) (h.trans ?_)
  have := Real.cos_nonneg_of_mem_Icc (x := Real.pi / 9) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  gcongr
  exact cos_nine

end

omit [InnerProductSpace ℝ P] in
theorem norm_le_of_wt {r : P} {W A : ℝ} (hA : 0 ≤ A) (hW : 1 ≤ W * (1 + A ^ 2)) (h : W ≤ wt r) :
    ‖r‖ ≤ A := by
  unfold wt at h
  rw [le_div_iff₀ (by positivity)] at h
  have W0 : 0 < W := by by_contra hn; push Not at hn; nlinarith [sq_nonneg A]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) hA two_ne_zero |>.1 (by nlinarith)

/-! ### Merging -/

/-- Two vectors near `y` cannot have inner product -1. -/
theorem merge {r s y : P} {c d M : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hy : y ≠ 0) (hM : ‖r‖ * ‖s‖ ≤ M)
    (M0 : 0 < M) (hr : c * (‖r‖ * ‖y‖) ≤ ⟪r, y⟫_ℝ) (hs : d * (‖s‖ * ‖y‖) ≤ ⟪s, y⟫_ℝ) (h : ⟪r, s⟫_ℝ = -1)
    (hn : (1 - c ^ 2) * (1 - d ^ 2) < (1 / M + c * d) ^ 2) (hd1 : d ≤ 1) : False := by
  have ny := norm_pos_iff.2 hy
  have nr : 0 < ‖r‖ := norm_pos_iff.2 (by rintro rfl; simp at h)
  have ns : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h)
  set C := ⟪r, y⟫_ℝ / (‖r‖ * ‖y‖) with hC
  set D := ⟪s, y⟫_ℝ / (‖s‖ * ‖y‖) with hD
  have eC : ⟪r, y⟫_ℝ = C * (‖r‖ * ‖y‖) := by rw [hC]; field_simp
  have eD : ⟪s, y⟫_ℝ = D * (‖s‖ * ‖y‖) := by rw [hD]; field_simp
  have cC : c ≤ C := by rw [hC, le_div_iff₀ (by positivity)]; exact hr
  have dD : d ≤ D := by rw [hD, le_div_iff₀ (by positivity)]; exact hs
  have C1 : C ≤ 1 := by rw [hC, div_le_one (by positivity)]; exact real_inner_le_norm _ _
  have eC' : ⟪y, r⟫_ℝ = C * (‖r‖ * ‖y‖) := by rw [real_inner_comm]; exact eC
  have eD' : ⟪y, s⟫_ℝ = D * (‖s‖ * ‖y‖) := by rw [real_inner_comm]; exact eD
  -- the parts orthogonal to `y`
  set g := r - (C * ‖r‖ / ‖y‖) • y
  set k := s - (D * ‖s‖ / ‖y‖) • y
  have ey := real_inner_self_eq_norm_sq y
  have e1 : ⟪g, k⟫_ℝ = -1 - C * D * (‖r‖ * ‖s‖) := by
    simp only [g, k, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h, eC, eD', ey]
    field_simp; ring
  have e2 : ⟪g, g⟫_ℝ = ‖r‖ ^ 2 * (1 - C ^ 2) := by
    simp only [g, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ey, eC, eC']
    rw [real_inner_self_eq_norm_sq]
    field_simp; ring
  have e3 : ⟪k, k⟫_ℝ = ‖s‖ ^ 2 * (1 - D ^ 2) := by
    simp only [k, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ey, eD, eD']
    rw [real_inner_self_eq_norm_sq]
    field_simp; ring
  have cs := real_inner_mul_inner_self_le g k
  rw [e1, e2, e3] at cs
  have m0 : 0 < ‖r‖ * ‖s‖ := by positivity
  have h1 : 1 / M ≤ 1 / (‖r‖ * ‖s‖) := one_div_le_one_div_of_le m0 hM
  have h2 : c * d ≤ C * D := mul_le_mul cC dD hd (hc.trans cC)
  have h3 : (1 / M + c * d) ^ 2 ≤ (1 / (‖r‖ * ‖s‖) + C * D) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h4 : (1 / (‖r‖ * ‖s‖) + C * D) ^ 2 ≤ (1 - C ^ 2) * (1 - D ^ 2) := by
    have : (1 / (‖r‖ * ‖s‖) + C * D) ^ 2 * (‖r‖ * ‖s‖) ^ 2 ≤ (1 - C ^ 2) * (1 - D ^ 2) * (‖r‖ * ‖s‖) ^ 2 := by
      have : (1 / (‖r‖ * ‖s‖) + C * D) ^ 2 * (‖r‖ * ‖s‖) ^ 2 = (1 + C * D * (‖r‖ * ‖s‖)) ^ 2 := by
        field_simp
      rw [this, mul_pow]; linear_combination cs
    exact le_of_mul_le_mul_right this (by positivity)
  have c2 : c ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hc cC 2
  have d2 : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hd dD 2
  have C2 : C ^ 2 ≤ 1 := pow_le_one₀ (hc.trans cC) C1
  have d3 : d ^ 2 ≤ 1 := pow_le_one₀ hd hd1
  have h5 : (1 - C ^ 2) * (1 - D ^ 2) ≤ (1 - c ^ 2) * (1 - d ^ 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  linarith

/-- One projection from length at most `A` to length at least 1. -/
theorem one_step {r y : P} {A : ℝ} (hA : 0 < A) (hr : ‖r‖ ≤ A) (hy : 1 ≤ ‖y‖) (h : ⟪r, y⟫_ℝ = ‖y‖ ^ 2) :
    1 / A * (‖r‖ * ‖y‖) ≤ ⟪r, y⟫_ℝ := by
  rw [h, one_div_mul_eq_div, div_le_iff₀ hA]
  nlinarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ ‖y‖), mul_nonneg hA.le (by positivity : 0 ≤ ‖y‖)]

/-- Two projections, `r` to `u` to `y`. -/
theorem two_steps {r u y : P} {A : ℝ} (hA : 0 < A) (hr : ‖r‖ ≤ A) (hy : 1 ≤ ‖y‖)
    (h1 : ⟪r, u⟫_ℝ = ‖u‖ ^ 2) (h2 : ⟪u, y⟫_ℝ = ‖y‖ ^ 2) : (2 / A - 1) * (‖r‖ * ‖y‖) ≤ ⟪r, y⟫_ℝ := by
  have ny : 0 < ‖y‖ := by linarith
  have nu : 0 < ‖u‖ := norm_pos_iff.2 (by
    rintro rfl; rw [inner_zero_left] at h2; exact ny.ne' (pow_eq_zero_iff two_ne_zero |>.1 h2.symm))
  have uy : ‖y‖ ≤ ‖u‖ := by
    have := real_inner_le_norm u y
    rw [h2, sq] at this
    exact le_of_mul_le_mul_right this ny
  have ru : ‖u‖ ≤ ‖r‖ := by
    have := real_inner_le_norm r u
    rw [h1, sq] at this
    exact le_of_mul_le_mul_right this nu
  have key : 2 * ‖y‖ ^ 2 - ‖r‖ * ‖y‖ ≤ ⟪r, y⟫_ℝ := by
    set g := y - (‖y‖ ^ 2 / ‖u‖ ^ 2) • u
    have h2' : ⟪y, u⟫_ℝ = ‖y‖ ^ 2 := by rw [real_inner_comm]; exact h2
    have h1' : ⟪u, r⟫_ℝ = ‖u‖ ^ 2 := by rw [real_inner_comm]; exact h1
    have e1 : ⟪r - u, g⟫_ℝ = ⟪r, y⟫_ℝ - ‖y‖ ^ 2 := by
      simp only [g, inner_sub_left, inner_sub_right, real_inner_smul_right, h1, h2,
        real_inner_self_eq_norm_sq]
      ring
    have e2 : ⟪r - u, r - u⟫_ℝ = ‖r‖ ^ 2 - ‖u‖ ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, h1, h1', real_inner_self_eq_norm_sq]; ring
    have e3 : ⟪g, g⟫_ℝ = ‖y‖ ^ 2 - ‖y‖ ^ 4 / ‖u‖ ^ 2 := by
      simp only [g, inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_smul_left, h2, h2']
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      field_simp; ring
    have cs := real_inner_mul_inner_self_le (r - u) g
    rw [e1, e2, e3] at cs
    have b : (‖r‖ ^ 2 - ‖u‖ ^ 2) * (‖y‖ ^ 2 - ‖y‖ ^ 4 / ‖u‖ ^ 2) ≤ (‖r‖ * ‖y‖ - ‖y‖ ^ 2) ^ 2 := by
      have : (‖r‖ * ‖y‖ - ‖y‖ ^ 2) ^ 2 - (‖r‖ ^ 2 - ‖u‖ ^ 2) * (‖y‖ ^ 2 - ‖y‖ ^ 4 / ‖u‖ ^ 2) =
          (‖y‖ * (‖u‖ ^ 2 - ‖r‖ * ‖y‖) / ‖u‖) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (‖y‖ * (‖u‖ ^ 2 - ‖r‖ * ‖y‖) / ‖u‖)]
    have := abs_le_of_sq_le_sq (a := ⟪r, y⟫_ℝ - ‖y‖ ^ 2) (b := ‖r‖ * ‖y‖ - ‖y‖ ^ 2) (by nlinarith) (by nlinarith)
    linarith [(abs_le.1 this).1]
  refine le_trans ?_ key
  have : 2 / A * (‖r‖ * ‖y‖) ≤ 2 * ‖y‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    nlinarith [mul_le_mul_of_nonneg_right hr ny.le, mul_nonneg hA.le ny.le]
  linarith

section
variable {n : ℕ} {L : Fin n → P} (hL : Lows L)

/-- Reached; reached directly; reached in at most two steps.  Places counted from 0. -/
def R (L : Fin n → P) (r : P) (m : ℕ) : Prop := ∃ h : m < n, Reach L r ⟨m, h⟩
def Near1 (L : Fin n → P) (r : P) (m : ℕ) : Prop := ∃ h : m < n, ⟪r, L ⟨m, h⟩⟫_ℝ = ‖L ⟨m, h⟩‖ ^ 2
def Near2 (L : Fin n → P) (r : P) (m : ℕ) : Prop :=
  Near1 L r m ∨ ∃ (h : m < n) (i : Fin n), ⟪r, L i⟫_ℝ = ‖L i‖ ^ 2 ∧ ⟪L i, L ⟨m, h⟩⟫_ℝ = ‖L ⟨m, h⟩‖ ^ 2

theorem miss {r : P} (hn : n ≤ 8) (S : Finset ℕ) (hS : S ⊆ Finset.range 8) (h : ∀ m ∈ S, ¬R L r m) :
    cnt L r n + S.card ≤ 8 := by
  classical
  have h1 : cnt L r n = ((Finset.univ.filter fun j : Fin n => Reach L r j ∧ j.val < n).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [h1, ← Finset.card_union_of_disjoint]
  · refine (Finset.card_le_card (Finset.union_subset ?_ hS)).trans (Finset.card_range 8).le
    intro m hm
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hm
    exact Finset.mem_range.2 (by omega)
  · rw [Finset.disjoint_left]
    intro m hm hm'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    exact h _ hm' ⟨j.isLt, (Finset.mem_filter.1 hj).2.1⟩

theorem cnt_le {r : P} (hn : n ≤ 8) : cnt L r n ≤ 8 := by
  simpa using miss (L := L) (r := r) hn ∅ (by simp) (by simp)

include hL

theorem R.zero {r : P} (h : R L r 0) : Near1 L r 0 := by
  obtain ⟨h0, h⟩ := h
  rcases h.last hL with h | ⟨i, hi, -⟩
  · exact ⟨h0, h⟩
  · exact absurd (show i.val < 0 from hi) (by omega)

theorem R.one {r : P} (h : R L r 1) (h' : ¬R L r 0) : Near1 L r 1 := by
  obtain ⟨h0, h⟩ := h
  rcases h.last hL with h | ⟨i, hi, hr, -⟩
  · exact ⟨h0, h⟩
  · have hi : i.val < 1 := hi
    exact absurd ⟨by omega, by convert hr; omega⟩ h'

theorem R.one' {r : P} (h : R L r 1) : Near2 L r 1 := by
  obtain ⟨h0, h⟩ := h
  rcases h.last hL with h | ⟨i, hi, hr, h⟩
  · exact Or.inl ⟨h0, h⟩
  · have hi : i.val < 1 := hi
    rcases hr.last hL with h1 | ⟨k, hk, -⟩
    · exact Or.inr ⟨h0, i, h1, h⟩
    · have hk : k.val < i.val := hk
      omega

theorem R.two {r : P} (h : R L r 2) (h' : ¬R L r 0) (h'' : ¬R L r 1) : Near1 L r 2 := by
  obtain ⟨h0, h⟩ := h
  rcases h.last hL with h | ⟨i, hi, hr, -⟩
  · exact ⟨h0, h⟩
  · have hi : i.val < 2 := hi
    rcases (by omega : i.val = 0 ∨ i.val = 1) with e | e
    · exact absurd ⟨by omega, by convert hr; exact e.symm⟩ h'
    · exact absurd ⟨by omega, by convert hr; exact e.symm⟩ h''

theorem R.two' {r : P} (h : R L r 2) (h' : ¬R L r 0 ∨ ¬R L r 1) : Near2 L r 2 := by
  obtain ⟨h0, h⟩ := h
  rcases h.last hL with h | ⟨i, hi, hr, h⟩
  · exact Or.inl ⟨h0, h⟩
  · have hi : i.val < 2 := hi
    rcases hr.last hL with h1 | ⟨k, hk, hkr, -⟩
    · exact Or.inr ⟨h0, i, h1, h⟩
    · have hk : k.val < i.val := hk
      have e0 : k.val = 0 := by omega
      have e1 : i.val = 1 := by omega
      rcases h' with h' | h'
      · exact absurd ⟨by omega, by convert hkr; exact e0.symm⟩ h'
      · exact absurd ⟨by omega, by convert hr; exact e1.symm⟩ h'

/-- At most two steps from length at most 1.44 and one step from length at most 1.51 do not meet. -/
theorem no21 {r s : P} {m : ℕ} (hr : ‖r‖ ≤ 144 / 100) (hs : ‖s‖ ≤ 151 / 100) (h : ⟪r, s⟫_ℝ = -1)
    (h1 : Near2 L r m) (h2 : Near1 L s m) : False := by
  obtain ⟨hm, h2⟩ := h2
  have y1 := hL.one ⟨m, hm⟩
  have hM : ‖r‖ * ‖s‖ ≤ 144 / 100 * (151 / 100) := mul_le_mul hr hs (norm_nonneg _) (by norm_num)
  have hy := norm_pos_iff.1 (hL.pos ⟨m, hm⟩)
  refine merge (c := 2 / (144 / 100) - 1) (d := 1 / (151 / 100)) (by norm_num) (by norm_num) hy hM (by norm_num)
    ?_ (one_step (by norm_num) hs y1 h2) h (by norm_num) (by norm_num)
  rcases h1 with ⟨_, h1⟩ | ⟨_, i, h1, h1'⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans (one_step (by norm_num) hr y1 h1)
  · exact two_steps (by norm_num) hr y1 h1 h1'

/-- One step each from length at most 1.51. -/
theorem no11 {r s : P} {m : ℕ} (hr : ‖r‖ ≤ 151 / 100) (hs : ‖s‖ ≤ 151 / 100) (h : ⟪r, s⟫_ℝ = -1)
    (h1 : Near1 L r m) (h2 : Near1 L s m) : False := by
  obtain ⟨hm, h2⟩ := h2
  obtain ⟨_, h1⟩ := h1
  have y1 := hL.one ⟨m, hm⟩
  have hM : ‖r‖ * ‖s‖ ≤ 151 / 100 * (151 / 100) := mul_le_mul hr hs (norm_nonneg _) (by norm_num)
  exact merge (by norm_num) (by norm_num) (norm_pos_iff.1 (hL.pos ⟨m, hm⟩)) hM (by norm_num)
    (one_step (by norm_num) hr y1 h1) (one_step (by norm_num) hs y1 h2) h (by norm_num) (by norm_num)

/-- **The case analysis**, roots sorted by squared cosine. -/
theorem three_roots {a b c : P} (hn : n ≤ 8) (ab : ⟪a, b⟫_ℝ = -1) (ac : ⟪a, c⟫_ℝ = -1) (bc : ⟪b, c⟫_ℝ = -1)
    (hs : wt a + wt b + wt c = 1) (hab : wt b ≤ wt a) (hbc : wt c ≤ wt b)
    (fa : Fails L a) (fb : Fails L b) (fc : Fails L c) : False := by
  have a0 : a ≠ 0 := by rintro rfl; simp at ab
  have b0 : b ≠ 0 := by rintro rfl; simp at ab
  have c0 : c ≠ 0 := by rintro rfl; simp at ac
  have a7 : 7 ≤ cnt L a n := by
    by_contra h
    have := few6 hL a0 fa (by omega)
    linarith
  have a8 := few8 hL a0 fa (cnt_le hn)
  have na : ‖a‖ ≤ 144 / 100 := norm_le_of_wt (W := 1 / 3) (by norm_num) (by norm_num) (by linarith)
  -- the first three places
  have first : ∀ {s : P}, 6 ≤ cnt L s n → R L s 0 ∨ R L s 1 ∨ R L s 2 := by
    intro s h
    by_contra hn'
    simp only [not_or] at hn'
    have := miss (L := L) (r := s) hn {0, 1, 2} (by decide) (by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      exacts [hn'.1, hn'.2.1, hn'.2.2])
    simp at this; omega
  have most : ∀ {s : P}, 7 ≤ cnt L s n → ∀ i j, i < 8 → j < 8 → i ≠ j → R L s i ∨ R L s j := by
    intro s h i j hi hj hij
    by_contra hn'
    simp only [not_or] at hn'
    have := miss (L := L) (r := s) hn {i, j} (by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact Finset.mem_range.2 (by omega)) (by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      exacts [hn'.1, hn'.2])
    rw [Finset.card_pair hij] at this; omega
  by_cases ha : cnt L a n ≤ 7
  · have := few7 hL a0 fa ha
    have nb : ‖b‖ ≤ 144 / 100 := norm_le_of_wt (W := 3265 / 10000) (by norm_num) (by norm_num) (by linarith)
    have nc : ‖c‖ ≤ 151 / 100 := norm_le_of_wt (W := 306 / 1000) (by norm_num) (by norm_num) (by linarith)
    have b7 : 7 ≤ cnt L b n := by
      by_contra h
      have := few6 hL b0 fb (by omega)
      linarith
    have c6 : 6 ≤ cnt L c n := by
      by_contra h
      have := few5 hL c0 fc (by omega)
      linarith
    have nb' : ‖b‖ ≤ 151 / 100 := by linarith
    have na' : ‖a‖ ≤ 151 / 100 := by linarith
    have ba : ⟪b, a⟫_ℝ = -1 := by rw [real_inner_comm]; exact ab
    have n0 : ¬(R L a 0 ∧ R L b 0) := fun ⟨h1, h2⟩ => no21 hL na nb' ab (Or.inl (h1.zero hL)) (h2.zero hL)
    have n1 : ¬(R L a 1 ∧ R L b 1) := by
      rintro ⟨h1, h2⟩
      by_cases h : R L a 0
      · exact no21 hL na nb' ab (h1.one' hL) (h2.one hL fun h' => n0 ⟨h, h'⟩)
      · exact no21 hL nb na' ba (h2.one' hL) (h1.one hL h)
    have a01 := most a7 0 1 (by omega) (by omega) (by omega)
    have b01 := most b7 0 1 (by omega) (by omega) (by omega)
    by_cases c0 : R L c 0
    · by_cases h : R L a 0
      · exact no21 hL na nc ac (Or.inl (h.zero hL)) (c0.zero hL)
      · by_cases h' : R L b 0
        · exact no21 hL nb nc bc (Or.inl (h'.zero hL)) (c0.zero hL)
        · exact n1 ⟨a01.resolve_left h, b01.resolve_left h'⟩
    by_cases c1 : R L c 1
    · by_cases h : R L a 1
      · exact no21 hL na nc ac (h.one' hL) (c1.one hL c0)
      · by_cases h' : R L b 1
        · exact no21 hL nb nc bc (h'.one' hL) (c1.one hL c0)
        · exact n0 ⟨a01.resolve_right h, b01.resolve_right h'⟩
    have c2 := ((first c6).resolve_left c0).resolve_left c1
    have a01' : ¬R L a 0 ∨ ¬R L a 1 := by
      by_contra h
      simp only [not_or, not_not] at h
      rcases b01 with h' | h'
      · exact n0 ⟨h.1, h'⟩
      · exact n1 ⟨h.2, h'⟩
    have a2 : R L a 2 := by
      rcases a01' with h | h
      · exact (most a7 0 2 (by omega) (by omega) (by omega)).resolve_left h
      · exact (most a7 1 2 (by omega) (by omega) (by omega)).resolve_left h
    exact no21 hL na nc ac (a2.two' hL a01') (c2.two hL c0 c1)
  · have all : ∀ i < 8, R L a i := by
      intro i hi
      by_contra h
      have := miss (L := L) (r := a) hn {i} (by simpa using hi) (by simpa using h)
      simp at this; omega
    have hb : 318 / 1000 ≤ wt b := by linarith
    have nb : ‖b‖ ≤ 151 / 100 := norm_le_of_wt (W := 318 / 1000) (by norm_num) (by norm_num) hb
    have no : ∀ {s : P}, ‖s‖ ≤ 151 / 100 → ⟪a, s⟫_ℝ = -1 → ¬R L s 0 ∧ ¬R L s 1 := by
      intro s hs h
      have h0 : ¬R L s 0 := fun h' => no21 hL na hs h (Or.inl ((all 0 (by omega)).zero hL)) (h'.zero hL)
      exact ⟨h0, fun h' => no21 hL na hs h ((all 1 (by omega)).one' hL) (h'.one hL h0)⟩
    obtain ⟨b0', b1⟩ := no nb ab
    have b6 : cnt L b n ≤ 6 := by
      by_contra h
      exact (most (by omega : 7 ≤ cnt L b n) 0 1 (by omega) (by omega) (by omega)).elim b0' b1
    have := few6 hL b0 fb b6
    have nc : ‖c‖ ≤ 151 / 100 := norm_le_of_wt (W := 3107 / 10000) (by norm_num) (by norm_num) (by linarith)
    obtain ⟨c0', c1⟩ := no nc ac
    have b6' : 6 ≤ cnt L b n := by
      by_contra h
      have := few5 hL b0 fb (by omega)
      linarith
    have c6 : 6 ≤ cnt L c n := by
      by_contra h
      have := few5 hL c0 fc (by omega)
      linarith
    exact no11 hL nb nc bc ((((first b6').resolve_left b0').resolve_left b1).two hL b0' b1)
      ((((first c6).resolve_left c0').resolve_left c1).two hL c0' c1)

/-- **At most eight low points are not enough** (roots in any order). -/
theorem three_roots' {r : Fin 3 → P} (hn : n ≤ 8) (h : ∀ i j, i ≠ j → ⟪r i, r j⟫_ℝ = -1)
    (hs : ∑ i, wt (r i) = 1) (hf : ∀ i, Fails L (r i)) : False := by
  rw [Fin.sum_univ_three] at hs
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → wt (r i) + wt (r j) + wt (r k) = 1 →
      wt (r j) ≤ wt (r i) → wt (r k) ≤ wt (r j) → False := fun i j k ij ik jk hs h1 h2 =>
    three_roots hL hn (h _ _ ij) (h _ _ ik) (h _ _ jk) hs h1 h2 (hf _) (hf _) (hf _)
  rcases le_total (wt (r 0)) (wt (r 1)) with h1 | h1 <;> rcases le_total (wt (r 0)) (wt (r 2)) with h2 | h2 <;>
    rcases le_total (wt (r 1)) (wt (r 2)) with h3 | h3
  · exact key 2 1 0 (by decide) (by decide) (by decide) (by linarith) h3 h1
  · exact key 1 2 0 (by decide) (by decide) (by decide) (by linarith) h3 h2
  · exact key 2 1 0 (by decide) (by decide) (by decide) (by linarith) h3 h1
  · exact key 1 0 2 (by decide) (by decide) (by decide) (by linarith) h1 h2
  · exact key 2 0 1 (by decide) (by decide) (by decide) (by linarith) h2 h1
  · exact key 1 2 0 (by decide) (by decide) (by decide) (by linarith) h3 h2
  · exact key 0 2 1 (by decide) (by decide) (by decide) (by linarith) h2 h3
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by linarith) h1 h3

end

end StrictOrder
