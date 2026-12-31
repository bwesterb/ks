import SevenApart.Table
import SevenApart.Six

/-!
# Seven bases force more than twenty degrees of separation (math-model 027e)

* `margin_one`, …, `margin_seven`: the first seven rows of the table; no hypotheses.
* `cap_misses`: every cap of an uncolourable list of bases misses `m + 1` of them.
* `apart`: two rays missed together by at most `m` bases of an uncolourable list are far apart.
* `twenty_degrees`, `eleven_bases`, `twelve_bases`: the consequences for 11 and 12 bases.
* `four_triples` (in `Four.lean`): the hand lemma.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace SevenApart

/-- **Five bases**: 37/400. -/
theorem margin_five : Margin 5 (37 / 400) := margin_five_of angularTable

/-- **Six bases**: 1/20. -/
theorem margin_six : Margin 6 (1 / 20) := margin_six_of angularTable

/-- **Seven bases**: 1/33. -/
theorem margin_seven : Margin 7 (1 / 33) := margin_seven_of searchSix angularTable

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

open Classical in
/-- **Every closed cap misses `m + 1` bases.**  `F` has no colouring, `m` bases leave the margin `d < 1/2`; the cap around `v` consists
of the rays with squared cosine at least `1 - d` to `v` (radius `arcsin √d`). -/
theorem cap_misses {m : ℕ} {d : ℝ} (hm : Margin m d) (hd : d < 1 / 2) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F)
    {v : E} (hv : v ≠ 0) : m + 1 ≤ {t ∈ F | ∀ a ∈ t, cosSq v (x a) < 1 - d}.card := by
  by_contra hcon
  obtain ⟨c, c1, c2, c3⟩ := hm V x v {t ∈ F | ∀ a ∈ t, cosSq v (x a) < 1 - d} hx hv (fun t ht => hF t (Finset.mem_filter.1 ht).1) (by omega)
  obtain ⟨t, ht, h⟩ := hU ({a | 1 - d ≤ cosSq v (x a)} ∪ c) (by
    have two := fun a b h => height_two hv (hx.ne_zero a) (hx.ne_zero b) h
    rintro a (ha | ha) b (hb | hb) hab h0
    · have h1 : 1 - d ≤ cosSq v (x a) := ha
      have h2 : 1 - d ≤ cosSq v (x b) := hb
      linarith [two a b h0]
    · have h1 : 1 - d ≤ cosSq v (x a) := ha
      linarith [two a b h0, c3 b hb]
    · have h1 : 1 - d ≤ cosSq v (x b) := hb
      linarith [two a b h0, c3 a ha]
    · exact c1 a ha b hb hab h0)
  by_cases hc : ∀ a ∈ t, cosSq v (x a) < 1 - d
  · obtain ⟨a, ha, hac⟩ := c2 t (Finset.mem_filter.2 ⟨ht, hc⟩)
    exact h a ha (Or.inr hac)
  · push Not at hc
    obtain ⟨a, ha, h1⟩ := hc
    exact h a ha (Or.inl h1)

/-- Two rays with `|cos| = γ` are both in the cap around their midpoint with squared cosine `(1 + γ) / 2`. -/
theorem midpoint {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ v : E, v ≠ 0 ∧ (1 + √(cosSq a b)) / 2 ≤ cosSq v a ∧ (1 + √(cosSq a b)) / 2 ≤ cosSq v b := by
  -- orient `b` towards `a`
  obtain ⟨u, w, hu, hw, h0, hab, ea, eb⟩ : ∃ u w : E, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ 0 ≤ ⟪u, w⟫_ℝ ∧ √(cosSq a b) = ⟪u, w⟫_ℝ ∧
      (∀ v, cosSq v a = cosSq v u) ∧ ∀ v, cosSq v b = cosSq v w := by
    have cu : ∀ {a : E}, a ≠ 0 → ∀ v, cosSq v a = cosSq v (nn a) := fun {a} ha v => by
      have : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
      unfold cosSq; rw [nn_norm ha]; unfold nn; rw [real_inner_smul_right]; field_simp
    have cn : ∀ v u : E, cosSq v (-u) = cosSq v u := fun v u => by unfold cosSq; rw [inner_neg_right, norm_neg, neg_sq]
    rw [← nn_sq, Real.sqrt_sq_eq_abs]
    rcases abs_cases ⟪nn a, nn b⟫_ℝ with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨nn a, nn b, nn_norm ha, nn_norm hb, h', h, cu ha, cu hb⟩
    · refine ⟨nn a, -nn b, nn_norm ha, by rw [norm_neg, nn_norm hb], ?_, ?_, cu ha, fun v => by rw [cn, ← cu hb]⟩ <;> rw [inner_neg_right]
      · linarith
      · exact h
  rw [hab]
  have uu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have ww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have wu : ⟪w, u⟫_ℝ = ⟪u, w⟫_ℝ := real_inner_comm _ _
  have nv : ‖u + w‖ ^ 2 = 2 * (1 + ⟪u, w⟫_ℝ) := by rw [norm_add_sq_real, hu, hw]; ring
  have pos : 0 < 1 + ⟪u, w⟫_ℝ := by linarith
  refine ⟨u + w, fun h => ?_, ?_, ?_⟩
  · rw [h, norm_zero] at nv; linarith
  · rw [ea]; unfold cosSq; rw [nv, hu, inner_add_left, uu, wu]; apply le_of_eq; field_simp
  · rw [eb]; unfold cosSq; rw [nv, hw, inner_add_left, ww]; apply le_of_eq; field_simp; ring

open Classical in
/-- **Two rays missed together by at most `m` bases** of an uncolourable list: `|cos| < 1 - 2d`, that is, the angle is more than
`2 arcsin √d`. -/
theorem apart {m : ℕ} {d : ℝ} (hm : Margin m d) (hd : d < 1 / 2) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F)
    {a b : V} (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ m) : √(cosSq (x a) (x b)) < 1 - 2 * d := by
  by_contra hcon
  obtain ⟨v, hv, h1, h2⟩ := midpoint (hx.ne_zero a) (hx.ne_zero b)
  have := cap_misses hm hd hx hF hU hv
  have := Finset.card_le_card (show {t ∈ F | ∀ a ∈ t, cosSq v (x a) < 1 - d} ⊆ {t ∈ F | a ∉ t ∧ b ∉ t} from fun t ht => by
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, fun h => ?_, fun h => ?_⟩ <;> linarith [ht.2 _ h])
  omega

/-- `cos 20° > 31/33`. -/
theorem cos_twenty : 31 / 33 < Real.cos (Real.pi / 9) := by
  have h3 := Real.cos_three_mul (Real.pi / 9)
  rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at h3
  have h0 : 0 ≤ Real.cos (Real.pi / 9) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  by_contra hcon
  push Not at hcon
  have : 4 * Real.cos (Real.pi / 9) ^ 3 - 3 * Real.cos (Real.pi / 9) < 1 / 2 := by
    set c := Real.cos (Real.pi / 9)
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hcon), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hcon), sq_nonneg (c - 1/2)]
  linarith

open Classical in
/-- **More than 20 degrees**: two rays missed together by at most seven bases of an uncolourable list.  (`angle` is between the
vectors, so the angle between the lines is its minimum with `π - angle`; both exceed `π / 9`.) -/
theorem twenty_degrees (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) {a b : V}
    (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 7) :
    Real.pi / 9 < InnerProductGeometry.angle (x a) (x b) ∧ Real.pi / 9 < Real.pi - InnerProductGeometry.angle (x a) (x b) := by
  have h1 := apart margin_seven (by norm_num) hx hF hU h
  have e : √(cosSq (x a) (x b)) = |Real.cos (InnerProductGeometry.angle (x a) (x b))| := by
    rw [InnerProductGeometry.cos_angle, ← Real.sqrt_sq_eq_abs]; congr 1; unfold cosSq; rw [div_pow, mul_pow]
  rw [e] at h1
  have h2 : |Real.cos (InnerProductGeometry.angle (x a) (x b))| < Real.cos (Real.pi / 9) := by
    refine lt_trans ?_ cos_twenty; linarith
  have h3 := abs_lt.1 h2
  have p := Real.pi_pos
  have r0 := InnerProductGeometry.angle_nonneg (x a) (x b)
  have r1 := InnerProductGeometry.angle_le_pi (x a) (x b)
  constructor
  · by_contra hcon
    push Not at hcon
    exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi r0 (by linarith) hcon) (not_le.2 h3.2)
  · by_contra hcon
    push Not at hcon
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi - InnerProductGeometry.angle (x a) (x b)) (y := Real.pi / 9) (by linarith) (by linarith) hcon
    rw [Real.cos_pi_sub] at this
    linarith

open Classical in
/-- **Counting**: rays in `p` and `q` bases of a list of `p + q + 7` bases, in no common base, make an angle of more than 20 degrees;
in a common base they are at a right angle. -/
theorem occurrences (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) {a b : V} (hab : a ≠ b)
    (h : F.card ≤ {t ∈ F | a ∈ t}.card + {t ∈ F | b ∈ t}.card + 7) :
    Real.pi / 9 < InnerProductGeometry.angle (x a) (x b) ∧ Real.pi / 9 < Real.pi - InnerProductGeometry.angle (x a) (x b) := by
  by_cases hc : ∃ t ∈ F, a ∈ t ∧ b ∈ t
  · obtain ⟨t, ht, ha, hb⟩ := hc
    have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (x a) (x b)).1 ((hF t ht).isClique ha hb hab).2
    rw [this]; constructor <;> linarith [Real.pi_pos]
  · push Not at hc
    refine twenty_degrees hx hF hU ?_
    have dj : Disjoint {t ∈ F | a ∈ t} {t ∈ F | b ∈ t} := by
      rw [Finset.disjoint_filter]; exact fun t ht ha => hc t ht ha
    have e1 : {t ∈ F | a ∉ t ∧ b ∉ t} = F \ ({t ∈ F | a ∈ t} ∪ {t ∈ F | b ∈ t}) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]; tauto
    have e2 : {t ∈ F | a ∈ t} ∪ {t ∈ F | b ∈ t} ⊆ F := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [e1, Finset.card_sdiff_of_subset e2, Finset.card_union_of_disjoint dj]
    omega

open Classical in
/-- **Eleven bases**: two different rays that each lie in two of them make an angle of more than 20 degrees. -/
theorem eleven_bases (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (h11 : F.card ≤ 11) {a b : V} (hab : a ≠ b)
    (ha : 2 ≤ {t ∈ F | a ∈ t}.card) (hb : 2 ≤ {t ∈ F | b ∈ t}.card) :
    Real.pi / 9 < InnerProductGeometry.angle (x a) (x b) ∧ Real.pi / 9 < Real.pi - InnerProductGeometry.angle (x a) (x b) :=
  occurrences hx hF hU hab (by omega)

open Classical in
/-- **Twelve bases**: the same for rays in three and in two of them. -/
theorem twelve_bases (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (h12 : F.card ≤ 12) {a b : V} (hab : a ≠ b)
    (ha : 3 ≤ {t ∈ F | a ∈ t}.card) (hb : 2 ≤ {t ∈ F | b ∈ t}.card) :
    Real.pi / 9 < InnerProductGeometry.angle (x a) (x b) ∧ Real.pi / 9 < Real.pi - InnerProductGeometry.angle (x a) (x b) :=
  occurrences hx hF hU hab (by omega)

end SevenApart
