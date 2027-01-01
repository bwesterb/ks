import SameInteriors.Tests

/-! # Type 7: opposite signs, and the three tests for like signs (064za, sections 2 and 3) -/

open PairTypes

namespace SameInteriors

/-- The whole table is nonpositive. -/
theorem Sev.neg {p k a r s t i j : ℝ} (h : Sev p k a r s t i j) (ri : 0 < r + i) (i0 : i < 0) (j0 : 0 < j) (d0 : 0 < j + p * i) (e0 : 0 < i + p * j) : False := by
  have n := h.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have rt := n.rt; have t0 := n.t0
  have ti : 0 < t + i := by linarith
  have ri1 : 0 < 1 - r * i := by have := mul_pos r0 (neg_pos.2 i0); linarith
  have ti1 : 0 < 1 - t * i := by have := mul_pos t0 (neg_pos.2 i0); linarith
  have ij : 0 < -i * j := mul_pos (neg_pos.2 i0) j0
  have dc : ∀ u v : ℝ, 0 < v → u / v * v = u := fun u v h => div_mul_cancel₀ _ h.ne'
  have K0 : 0 < k ^ 2 * (1 + i ^ 2) + (j + p * i) ^ 2 := by positivity
  obtain ⟨α, hα, α0⟩ : ∃ α : ℝ, α * (r + i) = 1 - r * i ∧ 0 < α := ⟨_, dc _ _ ri, by positivity⟩
  obtain ⟨γ, hγ, γ0⟩ : ∃ γ : ℝ, γ * (t + i) = 1 - t * i ∧ 0 < γ := ⟨_, dc _ _ ti, by positivity⟩
  obtain ⟨β, hβ, β0⟩ : ∃ β : ℝ, β * (r + i) = s * (1 + r ^ 2) * (1 + i ^ 2) + (j + p * i) * (1 - r * i) ∧ 0 < β := ⟨_, dc _ _ ri, by positivity⟩
  obtain ⟨η, hη, η0⟩ : ∃ η : ℝ, η * j = i + p * j ∧ 0 < η := ⟨_, dc _ _ j0, by positivity⟩
  have m0 : 0 < -i := by linarith
  have dγ := mul_pos d0 γ0
  have q0 : 0 < p - i * j := by linarith
  have pr : ∀ u v : ℝ, 0 < u → 0 < v → 0 < u * v := fun _ _ => mul_pos
  have y1 := pr _ _ α0 ti; have y2 := pr _ _ m0 ri; have y3 := pr _ _ m0 ti; have y4 := pr _ _ γ0 ri
  have y5 := pr _ _ dγ ri; have y6 := pr _ _ q0 ri; have y7 := pr _ _ η0 ri; have y8 := pr _ _ β0 ti; have y9 := pr _ _ q0 ti; have y10 := pr _ _ η0 ti
  have j2 := pow_pos j0 2
  have y11 := pr _ _ β0 j2; have y12 := pr _ _ q0 j2; have y13 := pr _ _ dγ j2
  have y14 := pr _ _ d0 ri1; have y15 := pr _ _ d0 ti1; have y16 := pr _ _ e0 j0
  have y17 : 0 < s * (1 + r ^ 2) * (1 + i ^ 2) := by positivity
  refine h.bd ri 1 (by norm_num) (by linarith) 0 (α + -i + γ) 0 (β + (p - i * j) + η + (j + p * i) * γ) le_rfl le_rfl (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp) (by simpa using K0) (by simpa using K0) (by simpa using K0)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · have : η * j ^ 2 = (i + p * j) * j := by rw [← hη]; ring
    linarith
  · linarith
  · linarith
  · linarith
  · have : (j + p * i) * γ * (t + i) = (j + p * i) * (1 - t * i) := by rw [← hγ]; ring
    linarith
  · linarith

/-- **Opposite signs, `J > pi`, `J ≥ s`.** -/
theorem Sev.far {p k a r s t i J : ℝ} (h : Sev p k a r s t i (-J)) (i0 : 0 < i) (Js : s ≤ J) (Jp : p * i < J) : False := by
  have n := h.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have rt := n.rt; have t0 := n.t0; have rs := n.rs; have pk := n.pk
  have J0 : 0 < J := by linarith
  have ri : 0 < r + i := by linarith
  have ti : 0 < t + i := by linarith
  have D0 : 0 < J - p * i := by linarith
  have G0 : 0 < 1 + i ^ 2 := by positivity
  have k2 := pow_pos k0 2
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α * (r + i) = 1 - r * i := ⟨_, div_mul_cancel₀ _ ri.ne'⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η * J = i - p * J := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  obtain ⟨m, hm⟩ : ∃ m, m = max 0 α := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; exact le_max_left _ _
  have mα : 1 - r * i ≤ m * (r + i) := by rw [← hα, hm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) ri.le
  have l0 : 0 < i * J + p := by positivity
  obtain ⟨b, hb⟩ : ∃ b, b = max ((J - p * i) * m) η := ⟨_, rfl⟩
  have b1 : (J - p * i) * m ≤ b := by rw [hb]; exact le_max_left _ _
  have b2 : η ≤ b := by rw [hb]; exact le_max_right _ _
  have b0 : 0 ≤ b := (mul_nonneg D0.le m0).trans b1
  have bJ : i - p * J ≤ b * J := by rw [← hη]; exact mul_le_mul_of_nonneg_right b2 J0.le
  have fα : 1 - t * i ≤ m * (t + i) := by
    refine le_of_mul_le_mul_right (?_ : _ * (r + i) ≤ _ * (r + i)) ri
    have i1 := mul_le_mul_of_nonneg_right mα ti.le
    have i2 := mul_pos (by linarith : 0 < t - r) G0
    linarith
  have b1r := mul_le_mul_of_nonneg_right b1 ri.le; have b1t := mul_le_mul_of_nonneg_right b1 ti.le
  have Da := mul_le_mul_of_nonneg_left mα D0.le; have Dt := mul_le_mul_of_nonneg_left fα D0.le
  have H0 : 0 < s * (1 + r ^ 2) * (1 + i ^ 2) := by positivity
  have k22 : b * (i * J + p) < k ^ 2 * (1 + i ^ 2) + (J - p * i) ^ 2 := by
    rw [hb]
    rcases max_choice ((J - p * i) * m) η with w | w <;> rw [w]
    · rcases max_choice 0 α with v | v <;> rw [hm, v]
      · rw [mul_zero, zero_mul]; positivity
      · refine lt_of_mul_lt_mul_right (?_ : _ * (r + i) < _ * (r + i)) ri.le
        have e : (J - p * i) * α * (i * J + p) * (r + i) = (J - p * i) * (i * J + p) * (1 - r * i) := by rw [← hα]; ring
        have i1 : 0 < (1 + i ^ 2) * (k ^ 2 * (r + i) + r * ((J - s) * (J - p * i))) := by
          have := mul_nonneg r0.le (mul_nonneg (sub_nonneg.2 Js) D0.le); have := mul_pos k2 ri
          exact mul_pos G0 (by linarith)
        have ek : k ^ 2 = 1 - (r * s) ^ 2 := by rw [rs]; linarith
        rw [e, ek, ← rs]; rw [ek, ← rs] at i1; linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * J < _ * J) J0.le
      have e : η * (i * J + p) * J = (i - p * J) * (i * J + p) := by rw [← hη]; ring
      have ek : k ^ 2 = 1 - p ^ 2 := by linarith
      have := mul_pos D0 (by positivity : 0 < 1 + J ^ 2)
      rw [e, ek]; linarith
  have eK : k ^ 2 * (1 + i ^ 2) + (-J + p * i) ^ 2 = k ^ 2 * (1 + i ^ 2) + (J - p * i) ^ 2 := by ring
  have ed : -1 * (-J + p * i) = J - p * i := by ring
  have uv := mul_nonneg (sub_nonneg.2 Js) G0.le
  refine h.bd ri (-1) (by norm_num) (by linarith) i m (i * J + p) b i0.le l0.le m0 (by linarith) ?_ ?_ ?_ (by linarith) le_rfl (by linarith) (by linarith) ?_ ?_ (by linarith) ?_ ?_ ?_ ?_ (by rw [eK]; exact k22) ?_ ?_
  · have := mul_pos i0 i0; linarith
  · linarith
  · rw [← rs]; linarith
  · have := mul_le_mul_of_nonneg_right bJ J0.le; linarith
  · have : 0 < i * J ^ 3 + i * J := by positivity
    linarith
  · have := mul_pos i0 i0; linarith
  · linarith
  · have i1 : t * i - 1 ≤ i * (t + i) := by have := mul_pos i0 i0; linarith
    have i2 := mul_le_mul_of_nonneg_left i1 D0.le
    have i3 := mul_nonneg (by have := mul_pos p0 (mul_pos i0 i0); linarith : 0 ≤ i * J + p - (J - p * i) * i) ti.le
    linarith
  · rw [hm]; rcases max_choice 0 α with v | v <;> rw [v]
    · rw [zero_mul]; exact one_pos
    · refine lt_of_mul_lt_mul_right (?_ : _ * (r + i) < _ * (r + i)) ri.le
      have e : α * i * (r + i) = i * (1 - r * i) := by rw [← hα]; ring
      have := mul_pos r0 (mul_pos i0 i0)
      rw [e]; linarith
  · rw [eK, ed]; have := mul_le_mul_of_nonneg_right b1 l0.le; linarith
  · rw [eK, ed]
    have i1 := mul_le_mul_of_nonneg_left (by have := mul_pos p0 (mul_pos i0 i0); linarith : i * (J - p * i) ≤ i * J + p) b0
    linarith

/-- **Section 2: opposite signs are impossible.** -/
theorem Sev.opposite {p k a r s t i J : ℝ} (h : Sev p k a r s t i (-J)) (i0 : 0 < i) (J0 : 0 < J) : False := by
  have n := h.num
  have p0 := n.p0; have r0 := n.r0; have s0 := n.s0; have rs := n.rs; have p3 := n.p3
  have p1 : p < 1 := by linarith
  rcases lt_or_gt_of_ne (fun e : J = p * i => h.ne.1 (by rw [e]; ring)) with q | q
  · have pi : p * i < i := by have := mul_lt_mul_of_pos_right p1 i0; linarith
    have pJ : p * J < J := by have := mul_lt_mul_of_pos_right p1 J0; linarith
    rcases lt_or_ge J s with w | w
    · exact h.bc.neg (by linarith) (by linarith) i0 (by linarith) (by linarith)
    · have i1 : 1 < r * i := by refine lt_of_mul_lt_mul_left (?_ : s * _ < s * _) s0.le; rw [← rs] at q; linarith
      have e1 : -1 / i = -(1 / i) := by ring
      have e2 : -1 / -J = 1 / J := by rw [neg_div_neg_eq]
      have h' := h.de
      rw [e1, e2] at h'
      have a1 : p * (1 / i) < 1 / J := by rw [mul_one_div, div_lt_div_iff₀ i0 J0]; linarith
      have a2 : 1 / i < p * (1 / J) := by rw [mul_one_div, div_lt_div_iff₀ i0 J0]; linarith
      have a3 : 1 / i < r := by rw [div_lt_iff₀ i0]; exact i1
      exact h'.neg (by linarith) (by have : 0 < 1 / i := by positivity
                                     linarith) (by positivity) (by linarith) (by linarith)
  · rcases le_or_gt s J with w | w
    · exact h.far i0 w q
    · have i1 : r * i < 1 := by refine lt_of_mul_lt_mul_left (?_ : s * _ < s * _) s0.le; rw [← rs] at q; linarith
      have h' := h.both
      rw [show -1 / -J = 1 / J by rw [neg_div_neg_eq], show -1 / i = -(1 / i) by ring] at h'
      exact h'.far (by positivity) (by rw [le_div_iff₀ i0]; exact i1.le) (by rw [mul_one_div, div_lt_div_iff₀ J0 i0]; linarith)

/-- **The test `B, D` for like signs.** -/
theorem Sev.like {p k a r s t i j : ℝ} (h : Sev p k a r s t i j) (i0 : 0 < i) (j0 : 0 < j) :
    (k ^ 2 * (1 + i ^ 2) + (j + p * i) ^ 2) * j ≤ (j + p * i) * i * (i + p * j) ∨ k ^ 2 * (r + i) + (r * j - s * i) * (j + p * i) ≤ 0 := by
  by_contra q; push Not at q
  obtain ⟨q1, q2⟩ := q
  have n := h.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have rt := n.rt; have t0 := n.t0; have rs := n.rs; have pk := n.pk
  have ri : 0 < r + i := by linarith
  have ti : 0 < t + i := by linarith
  have G0 : 0 < 1 + i ^ 2 := by positivity
  have k2 := pow_pos k0 2
  obtain ⟨d, hd⟩ : ∃ d, d = j + p * i := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  rw [← hd] at q1 q2
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α * (r + i) = 1 - r * i := ⟨_, div_mul_cancel₀ _ ri.ne'⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β * (r + i) = s * (1 + r ^ 2) * (1 + i ^ 2) + d * (1 - r * i) := ⟨_, div_mul_cancel₀ _ ri.ne'⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η * j = i + p * j := ⟨_, div_mul_cancel₀ _ j0.ne'⟩
  have ηp : p ≤ η := by refine le_of_mul_le_mul_right (?_ : _ * j ≤ _ * j) j0; linarith
  obtain ⟨m, hm⟩ : ∃ m, m = max 0 α := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; exact le_max_left _ _
  have mα : 1 - r * i ≤ m * (r + i) := by rw [← hα, hm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) ri.le
  have mi : m * i < 1 := by
    rw [hm]; rcases max_choice 0 α with v | v <;> rw [v]
    · rw [zero_mul]; exact one_pos
    · refine lt_of_mul_lt_mul_right (?_ : _ * (r + i) < _ * (r + i)) ri.le
      have e : α * i * (r + i) = i * (1 - r * i) := by rw [← hα]; ring
      have := mul_pos r0 (mul_pos i0 i0)
      rw [e]; linarith
  obtain ⟨b, hb⟩ : ∃ b, b = max β η := ⟨_, rfl⟩
  have b1 : β ≤ b := by rw [hb]; exact le_max_left _ _
  have b2 : η ≤ b := by rw [hb]; exact le_max_right _ _
  have bj := mul_le_mul_of_nonneg_right b2 j0.le
  rw [hη] at bj
  have br := mul_le_mul_of_nonneg_right b1 ri.le
  rw [hβ] at br
  have H0 : 0 < s * (1 + r ^ 2) * (1 + i ^ 2) := by positivity
  have tr := mul_pos (by linarith : 0 < t - r) G0
  have fα : 1 - t * i ≤ m * (t + i) := by
    refine le_of_mul_le_mul_right (?_ : _ * (r + i) ≤ _ * (r + i)) ri
    have i1 := mul_le_mul_of_nonneg_right mα ti.le
    linarith
  have fβ : d * (1 - t * i) ≤ b * (t + i) := by
    refine le_of_mul_le_mul_right (?_ : _ * (r + i) ≤ _ * (r + i)) ri
    have i1 := mul_le_mul_of_nonneg_right br ti.le
    have i2 := mul_pos d0 tr
    have i3 := mul_pos H0 ti
    linarith
  have ii := mul_pos i0 i0
  have dii := mul_pos d0 ii
  have k22 : b * (d * i) < k ^ 2 * (1 + i ^ 2) + d ^ 2 := by
    rw [hb]; rcases max_choice β η with w | w <;> rw [w]
    · refine lt_of_mul_lt_mul_right (?_ : _ * (r + i) < _ * (r + i)) ri.le
      have e : β * (d * i) * (r + i) = d * i * (s * (1 + r ^ 2) * (1 + i ^ 2) + d * (1 - r * i)) := by rw [← hβ]; ring
      have i1 := mul_pos G0 q2
      have ek : k ^ 2 = 1 - (r * s) ^ 2 := by rw [rs]; linarith
      have id : (k ^ 2 * (1 + i ^ 2) + d ^ 2) * (r + i) - d * i * (s * (1 + r ^ 2) * (1 + i ^ 2) + d * (1 - r * i)) = (1 + i ^ 2) * (k ^ 2 * (r + i) + (r * j - s * i) * d) := by
        have ej : j = d - r * s * i := by rw [hd, ← rs]; ring
        rw [ej]; ring
      rw [e]; linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * j < _ * j) j0.le
      have e : η * (d * i) * j = d * i * (i + p * j) := by rw [← hη]; ring
      rw [e]; exact q1
  have pi := mul_pos p0 ii
  refine h.bd ri 1 (by norm_num) (by rw [← hd]; linarith) i m (d * i) b i0.le (by positivity) m0 (by linarith) (by linarith) (by rw [← hd]; linarith) (by rw [← hd]; linarith) (by linarith) le_rfl (by have := mul_pos i0 j0; linarith) (by rw [hd]; linarith) ?_ ?_ (by linarith) (by linarith) (by rw [← hd]; linarith) ?_ mi (by rw [← hd]; exact k22) ?_ ?_
  · have := mul_le_mul_of_nonneg_right bj j0.le; linarith
  · have : 0 < (i + p * j) * j + d * i * j ^ 2 := by positivity
    linarith
  · rw [← hd]; linarith
  · rw [← hd]; have i1 := mul_lt_mul_of_pos_right mi (pow_pos d0 2); have := mul_pos k2 G0; linarith
  · rw [← hd]; linarith

/-- **The test `C, E`**, in the coordinates after both exchanges: `i = -h`, `j = -w`. -/
theorem Sev.ce {p k a r s t h w U : ℝ} (H : Sev p k a r s t (-h) (-w)) (h0 : 0 < h) (hr : h < r) (hw : h ≤ w) (sw : s * w < r * h) (hU : U * w = h + p * w) :
    (k ^ 2 * (1 + h ^ 2) + (w + p * h) ^ 2) * (r - h) ≤ (w + p * h) * U * (1 + r * h) := by
  by_contra q; push Not at q
  have n := H.num
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have rt := n.rt; have t0 := n.t0; have rs := n.rs
  have w0 : 0 < w := by linarith
  have rh : 0 < r - h := by linarith
  have th : 0 < t - h := by linarith
  have D0 : 0 < w + p * h := by positivity
  have U0 : 0 < U := (mul_pos_iff_of_pos_right w0).1 (by rw [hU]; positivity)
  have K0 : 0 < k ^ 2 * (1 + h ^ 2) + (w + p * h) ^ 2 := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m * (r - h) = 1 + r * h := ⟨_, div_mul_cancel₀ _ rh.ne'⟩
  have rh1 : 0 < 1 + r * h := by positivity
  have m0 : 0 < m := (mul_pos_iff_of_pos_right rh).1 (by rw [hm]; exact rh1)
  have mh : h ≤ m := by refine le_of_mul_le_mul_right (?_ : _ * (r - h) ≤ _ * (r - h)) rh; rw [hm]; have := mul_pos h0 h0; linarith
  have tr := mul_pos (by linarith : 0 < t - r) (by positivity : 0 < 1 + h ^ 2)
  have fm : 1 + t * h ≤ m * (t - h) := by
    refine le_of_mul_le_mul_right (?_ : _ * (r - h) ≤ _ * (r - h)) rh
    have e : m * (t - h) * (r - h) = (1 + r * h) * (t - h) := by rw [← hm]; ring
    rw [e]; linarith
  have Dm : (w + p * h) * m * (r - h) = (w + p * h) * (1 + r * h) := by rw [← hm]; ring
  have Df := mul_le_mul_of_nonneg_left fm D0.le
  have rwsh : 0 < r * w - s * h := by
    refine (mul_pos_iff_of_pos_right h0).1 ?_
    have i1 := mul_lt_mul_of_pos_right sw w0
    have i2 := mul_le_mul_of_nonneg_left (mul_self_le_mul_self h0.le hw) s0.le
    linarith
  have uU : s * (1 + r ^ 2) * (1 + h ^ 2) - (w + p * h) * (1 + r * h) ≤ U * (r - h) := by
    refine le_of_mul_le_mul_right (?_ : _ * w ≤ _ * w) w0
    have e : U * (r - h) * w = (h + p * w) * (r - h) := by rw [← hU]; ring
    have i1 := mul_pos (mul_pos h0 w0) rwsh
    have i2 := mul_self_le_mul_self h0.le hw
    rw [e, ← rs]; linarith
  have key : (w + p * h) * m * U < k ^ 2 * (1 + h ^ 2) + (w + p * h) ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (r - h) < _ * (r - h)) rh.le
    have e : (w + p * h) * m * U * (r - h) = (w + p * h) * U * (1 + r * h) := by rw [← hm]; ring
    rw [e]; exact q
  have H0 : 0 < s * (1 + r ^ 2) * (1 + (-h) ^ 2) := by positivity
  have eK : k ^ 2 * (1 + (-h) ^ 2) + (-w + p * -h) ^ 2 = k ^ 2 * (1 + h ^ 2) + (w + p * h) ^ 2 := by ring
  have hwD : h * w ≤ (w + p * h) * m := by
    have i1 := mul_le_mul_of_nonneg_left mh D0.le; have : 0 < p * h * h := by positivity
    linarith
  have Up : p ≤ U := by refine le_of_mul_le_mul_right (?_ : _ * w ≤ _ * w) w0; linarith
  have hw0 := mul_pos h0 w0
  have thp : 0 < (w + p * h) * (1 + t * h) := by positivity
  have UU := mul_pos U0 th
  refine H.bd (by linarith) (-1) (by norm_num) (by linarith) 0 m U ((w + p * h) * m) le_rfl U0.le m0.le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ (by linarith) ?_ (by linarith) (by linarith)
    (by rw [mul_zero]; exact one_pos) (by rw [eK]; exact key) (by rw [eK]; linarith) (by rw [eK, mul_zero, zero_mul]; exact K0)
  · have : 0 < (w + p * h) * m * (-w) ^ 2 + (h + p * w) * w := by positivity
    linarith
  · have : U * (-w) ^ 2 = (h + p * w) * w := by rw [← hU]; ring
    linarith
  · have := mul_pos t0 h0; linarith

end SameInteriors
