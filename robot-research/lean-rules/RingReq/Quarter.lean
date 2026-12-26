import TriangleRules.Rules

/-! Quarters of a frame: the frame lemma read from the first axis.

`a` is the axis one looks along; `b`, `c` span the plane.  A vector `v` with `⟪v, a⟫ ≠ 0` has
the arrow `⟪v, a⟫ • (⟪v, b⟫, ⟪v, c⟫)`.  `quarter_closed`: if no listed triple is the frame,
some listed triple has no arrow in the closed quarter between `b` and `c` (R4).
`quarter_half`: for every frame, also one that is a listed triple, some listed triple has
no arrow in the quarter without its first point `b` (R5). -/

open scoped InnerProductSpace

namespace TriangleRules

variable {V : Type}

theorem sg00 (i : Fin 3) : sg 0 i = 1 := by
  fin_cases i <;> simp [sg]

/-- (R4) for a frame that is no listed triple; `σ > 0`: the quarter between `b` and `c`,
`σ < 0`: the opposite quarter. -/
theorem quarter_closed (x : V → E) (T : Finset (Finset V)) {a b c : E}
    (hT : Realizes x T) (hU : VectorUncolourable x T) (hf : IsFrame a b c)
    (hF : ∀ t ∈ T, ∃ v ∈ t, ¬OnAxis a b c (x v)) (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ t ∈ T, ∀ v ∈ t, ⟪x v, a⟫_ℝ ≠ 0 ∧ ⟪x v, b⟫_ℝ ≠ 0 ∧ ⟪x v, c⟫_ℝ ≠ 0 ∧
      ¬(0 ≤ σ * (⟪x v, a⟫_ℝ * ⟪x v, b⟫_ℝ) ∧ 0 ≤ σ * (⟪x v, a⟫_ℝ * ⟪x v, c⟫_ℝ)) := by
  obtain ⟨g, -, hg⟩ := frameLemma x T a b c hT hU hf hF
  rcases lt_or_gt_of_ne hσ with hneg | hpos
  · refine ⟨g 1, (hg 1).1, fun v hv => ?_⟩
    obtain ⟨h1, h2, h3⟩ := (hg 1).2.1 v hv
    have hn := (hg 1).2.2.1 v hv
    refine ⟨h1, h2, h3, fun ⟨p, q⟩ => hn ?_⟩
    have p0 : ⟪x v, a⟫_ℝ * ⟪x v, b⟫_ℝ ≤ 0 := by nlinarith
    have q0 : ⟪x v, a⟫_ℝ * ⟪x v, c⟫_ℝ ≤ 0 := by nlinarith
    have p' : ⟪x v, a⟫_ℝ * ⟪x v, b⟫_ℝ < 0 := lt_of_le_of_ne p0 (mul_ne_zero h1 h2)
    have q' : ⟪x v, a⟫_ℝ * ⟪x v, c⟫_ℝ < 0 := lt_of_le_of_ne q0 (mul_ne_zero h1 h3)
    have r' : 0 < ⟪x v, b⟫_ℝ * ⟪x v, c⟫_ℝ := by
      have h := mul_pos_of_neg_of_neg p' q'
      have ha2 : 0 < ⟪x v, a⟫_ℝ ^ 2 := by positivity
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos ha2.le hc
      nlinarith
    have e0 : sg 1 0 = -1 := by simp [sg]
    have e1 : sg 1 1 = 1 := by simp [sg]
    have e2 : sg 1 2 = 1 := by simp [sg]
    unfold InClass Pos
    rw [e0, e1, e2]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨g 0, (hg 0).1, fun v hv => ?_⟩
    obtain ⟨h1, h2, h3⟩ := (hg 0).2.1 v hv
    have hn := (hg 0).2.2.1 v hv
    refine ⟨h1, h2, h3, fun ⟨p, q⟩ => hn ?_⟩
    have p0 : 0 ≤ ⟪x v, a⟫_ℝ * ⟪x v, b⟫_ℝ := by
      by_contra hc
      push Not at hc
      nlinarith
    have q0 : 0 ≤ ⟪x v, a⟫_ℝ * ⟪x v, c⟫_ℝ := by
      by_contra hc
      push Not at hc
      nlinarith
    have p' : 0 < ⟪x v, a⟫_ℝ * ⟪x v, b⟫_ℝ := lt_of_le_of_ne p0 (mul_ne_zero h1 h2).symm
    have q' : 0 < ⟪x v, a⟫_ℝ * ⟪x v, c⟫_ℝ := lt_of_le_of_ne q0 (mul_ne_zero h1 h3).symm
    have r' : 0 < ⟪x v, b⟫_ℝ * ⟪x v, c⟫_ℝ := by
      have h := mul_pos p' q'
      have ha2 : 0 < ⟪x v, a⟫_ℝ ^ 2 := by positivity
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos ha2.le hc
      nlinarith
    unfold InClass Pos
    rw [sg00, sg00, sg00]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A listed triple on the axes of a frame has a member on the first and one on the second. -/
theorem axes_of_triple {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T) {a b c : E}
    (hf : IsFrame a b c) {t : Finset V} (ht : t ∈ T) (hc : ∀ v ∈ t, OnAxis a b c (x v)) :
    (∃ v ∈ t, ⟪x v, b⟫_ℝ = 0 ∧ ⟪x v, c⟫_ℝ = 0) ∧ (∃ v ∈ t, ⟪x v, a⟫_ℝ = 0 ∧ ⟪x v, c⟫_ℝ = 0) := by
  classical
  obtain ⟨h3, h0, ho⟩ := hT t ht
  obtain ⟨u, v, z, huv, huz, hvz, rfl⟩ := Finset.card_eq_three.1 h3
  have o1 := ho u (by simp) v (by simp) huv
  have o2 := ho u (by simp) z (by simp) huz
  have o3 := ho v (by simp) z (by simp) hvz
  rw [hf.inner] at o1 o2 o3
  obtain ⟨h1, h2⟩ := axes_all (hf.ne (h0 u (by simp))) (hf.ne (h0 v (by simp)))
    (hf.ne (h0 z (by simp))) o1 o2 o3 (hc u (by simp)) (hc v (by simp)) (hc z (by simp))
  constructor
  · rcases h1 with h | h | h
    · exact ⟨u, by simp, h⟩
    · exact ⟨v, by simp, h⟩
    · exact ⟨z, by simp, h⟩
  · rcases h2 with h | h | h
    · exact ⟨u, by simp, h⟩
    · exact ⟨v, by simp, h⟩
    · exact ⟨z, by simp, h⟩

theorem exists_small (S : Finset V) (f : V → ℝ) (hf : ∀ v, 0 < f v) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ v ∈ S, τ < f v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨τ, h0, h⟩ := ih
    refine ⟨min τ (f a / 2), lt_min h0 (half_pos (hf a)), ?_⟩
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact (min_le_right _ _).trans_lt (half_lt_self (hf _))
    · exact (min_le_left _ _).trans_lt (h v hv)

/-- (R5): for every frame some listed triple has all its vectors off the plane of `b`, `c`,
none on the first axis, and no arrow in the quarter `(b, c]` (first point `b` left out).
The frame is turned by a small angle (`τ` is its tangent) and `quarter_closed` is used. -/
theorem quarter_half (x : V → E) (T : Finset (Finset V)) {a b c : E}
    (hT : Realizes x T) (hU : VectorUncolourable x T) (hf : IsFrame a b c) :
    ∃ t ∈ T, ∀ v ∈ t, ⟪x v, a⟫_ℝ ≠ 0 ∧ ¬(⟪x v, b⟫_ℝ = 0 ∧ ⟪x v, c⟫_ℝ = 0) ∧
      ¬(0 ≤ ⟪x v, a⟫_ℝ * ⟪x v, b⟫_ℝ ∧ 0 < ⟪x v, a⟫_ℝ * ⟪x v, c⟫_ℝ) := by
  classical
  let f : V → ℝ := fun v => if ⟪x v, b⟫_ℝ ≠ 0 ∧ ⟪x v, c⟫_ℝ ≠ 0 then
      min (|⟪x v, b⟫_ℝ| / |⟪x v, c⟫_ℝ|) (|⟪x v, c⟫_ℝ| / |⟪x v, b⟫_ℝ|) else 1
  have hfpos : ∀ v, 0 < f v := by
    intro v
    simp only [f]
    split_ifs with h
    · exact lt_min (div_pos (abs_pos.2 h.1) (abs_pos.2 h.2))
        (div_pos (abs_pos.2 h.2) (abs_pos.2 h.1))
    · exact one_pos
  obtain ⟨τ, hτ, hlt⟩ := exists_small (T.biUnion id) f hfpos
  have key : ∀ t ∈ T, ∀ v ∈ t, ⟪x v, b⟫_ℝ ≠ 0 → ⟪x v, c⟫_ℝ ≠ 0 →
      τ * |⟪x v, c⟫_ℝ| < |⟪x v, b⟫_ℝ| ∧ τ * |⟪x v, b⟫_ℝ| < |⟪x v, c⟫_ℝ| := by
    intro t ht v hv hb hc
    have h := hlt v (Finset.mem_biUnion.2 ⟨t, ht, hv⟩)
    simp only [f, if_pos (And.intro hb hc)] at h
    obtain ⟨h1, h2⟩ := lt_min_iff.1 h
    exact ⟨(lt_div_iff₀ (abs_pos.2 hc)).1 h1, (lt_div_iff₀ (abs_pos.2 hb)).1 h2⟩
  have nz : ∀ t ∈ T, ∀ v ∈ t,
      (⟪x v, b⟫_ℝ + τ * ⟪x v, c⟫_ℝ = 0 ∨ ⟪x v, c⟫_ℝ - τ * ⟪x v, b⟫_ℝ = 0) →
      ⟪x v, b⟫_ℝ = 0 ∧ ⟪x v, c⟫_ℝ = 0 := by
    intro t ht v hv h
    by_cases hb : ⟪x v, b⟫_ℝ = 0
    · rw [hb] at h
      have hc : ⟪x v, c⟫_ℝ = 0 := by
        rcases h with h | h
        · simpa [hτ.ne'] using h
        · simpa using h
      exact ⟨hb, hc⟩
    by_cases hc : ⟪x v, c⟫_ℝ = 0
    · rw [hc] at h
      exfalso
      rcases h with h | h
      · exact hb (by simpa using h)
      · exact hb (by simpa [hτ.ne'] using h)
    exfalso
    obtain ⟨k1, k2⟩ := key t ht v hv hb hc
    rcases h with h | h
    · have e : ⟪x v, b⟫_ℝ = -(τ * ⟪x v, c⟫_ℝ) := by linarith
      have : |⟪x v, b⟫_ℝ| = τ * |⟪x v, c⟫_ℝ| := by
        rw [e, abs_neg, abs_mul, abs_of_pos hτ]
      linarith
    · have e : ⟪x v, c⟫_ℝ = τ * ⟪x v, b⟫_ℝ := by linarith
      have : |⟪x v, c⟫_ℝ| = τ * |⟪x v, b⟫_ℝ| := by
        rw [e, abs_mul, abs_of_pos hτ]
      linarith
  obtain ⟨s, hs, hf2⟩ := hf.turn τ
  have ib : ∀ u : E, ⟪u, s • (b + τ • c)⟫_ℝ = s * (⟪u, b⟫_ℝ + τ * ⟪u, c⟫_ℝ) := by
    intro u
    simp only [real_inner_smul_right, inner_add_right]
  have ic : ∀ u : E, ⟪u, s • (c - τ • b)⟫_ℝ = s * (⟪u, c⟫_ℝ - τ * ⟪u, b⟫_ℝ) := by
    intro u
    simp only [real_inner_smul_right, inner_sub_right]
  have hF : ∀ t ∈ T, ∃ v ∈ t, ¬OnAxis a (s • (b + τ • c)) (s • (c - τ • b)) (x v) := by
    intro t ht
    by_contra hc
    push Not at hc
    obtain ⟨h3, h0, ho⟩ := hT t ht
    have zz : ∀ w ∈ t, ⟪x w, b⟫_ℝ = 0 ∧ ⟪x w, c⟫_ℝ = 0 := by
      intro w hw
      have := hc w hw
      unfold OnAxis at this
      rw [ib, ic] at this
      apply nz t ht w hw
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simpa [hs] using h1
      · right; simpa [hs] using h2
      · left; simpa [hs] using h2
    obtain ⟨u, v, z, huv, -, -, rfl⟩ := Finset.card_eq_three.1 h3
    have o := ho u (by simp) v (by simp) huv
    rw [hf.inner] at o
    obtain ⟨b1, c1⟩ := zz u (by simp)
    obtain ⟨b2, c2⟩ := zz v (by simp)
    rw [b1, c1] at o
    simp only [zero_mul, add_zero, mul_eq_zero] at o
    rcases o with o | o
    · exact hf.ne (h0 u (by simp)) ⟨o, b1, c1⟩
    · exact hf.ne (h0 v (by simp)) ⟨o, b2, c2⟩
  obtain ⟨t, ht, h⟩ := quarter_closed x T hT hU hf2 hF s hs
  refine ⟨t, ht, fun v hv => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h v hv
  rw [ib] at h2
  rw [ic] at h3
  rw [ib, ic] at h4
  refine ⟨h1, fun ⟨e1, e2⟩ => h2 (by simp [e1, e2]), fun ⟨p, q⟩ => h4 ?_⟩
  have hs2 : 0 < s ^ 2 := by positivity
  have g1 : 0 ≤ ⟪x v, a⟫_ℝ * ⟪x v, b⟫_ℝ + τ * (⟪x v, a⟫_ℝ * ⟪x v, c⟫_ℝ) := by
    have := mul_pos hτ q
    linarith
  have g2 : 0 ≤ ⟪x v, a⟫_ℝ * ⟪x v, c⟫_ℝ - τ * (⟪x v, a⟫_ℝ * ⟪x v, b⟫_ℝ) := by
    by_cases hb : ⟪x v, b⟫_ℝ = 0
    · rw [hb]; simp only [mul_zero, sub_zero]; exact q.le
    · have hc : ⟪x v, c⟫_ℝ ≠ 0 := by
        rintro hc; rw [hc, mul_zero] at q; exact lt_irrefl _ q
      obtain ⟨-, k2⟩ := key t ht v hv hb hc
      have eC : ⟪x v, a⟫_ℝ * ⟪x v, c⟫_ℝ = |⟪x v, a⟫_ℝ| * |⟪x v, c⟫_ℝ| := by
        rw [← abs_mul, abs_of_pos q]
      have eB : ⟪x v, a⟫_ℝ * ⟪x v, b⟫_ℝ = |⟪x v, a⟫_ℝ| * |⟪x v, b⟫_ℝ| := by
        rw [← abs_mul, abs_of_nonneg p]
      rw [eC, eB]
      have := mul_nonneg (abs_nonneg ⟪x v, a⟫_ℝ) (sub_nonneg.2 k2.le)
      linarith
  constructor
  · have := mul_nonneg hs2.le g1
    linarith
  · have := mul_nonneg hs2.le g2
    linarith

end TriangleRules
