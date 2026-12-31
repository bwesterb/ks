import ArcCharges.General

/-!
# Controls

* `A5_sharp`, `A7_sharp`: the prices 116 and 115 are wrong.  `B5_sharp`, `H5_sharp`: 80 and 40 are the exact infima, not attained.
* `three_ring`, `needs_spread`: for a triangle, or with a repeated ray, H costs exactly a quarter-turn and B exactly a half-turn, so the strict
  prices need the conditions of `Charge.Valid`.
* `overlap_counts`: charging the same ring twice without counting the overlap gives a false inequality.
-/

open scoped InnerProductSpace
open TriangleRules FrameRings BowTies Real

namespace ArcCharges
namespace Examples

/-! ### A5 and A7 -/

/-- The charge with the ring `0, 1, ..., m - 1`. -/
def whole (k : Kind) (m : ℕ) [NeZero m] : Charge (ZMod m) := ⟨k, m, fun i => i⟩

theorem whole_at (k : Kind) (m : ℕ) [NeZero m] (i : ℕ) : (whole k m).at i = (i : ZMod m) := by
  show ((i % m : ℕ) : ZMod m) = i; simp

/-- The regular ring: the arcs A have total length `m · best m`. -/
theorem regular_length {m : ℕ} [NeZero m] (hm : Odd m) (m3 : 3 ≤ m) : ∃ x : ZMod m → E, (∀ i, x i ≠ 0) ∧ (∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) ∧
    lengths x (whole .A m).turns = m * OddRings.best m := by
  obtain ⟨r, hr, h⟩ := OddRings.exists_regular hm m3
  have ne : ∀ i, r i ≠ 0 := fun i z => by have := h.unit i; rw [z, norm_zero] at this; norm_num at this
  refine ⟨r, ne, h.orth, ?_⟩
  rw [lengths_A rfl hm.pos]
  have := (OddRings.equality_two h).2 hr
  rw [← this, OddRings.sum_zmod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← OddRings.W_turn]
  unfold step OddRings.W
  rw [whole_at, whole_at, ← om_units, h.unit, h.unit, inv_one, one_smul, one_smul]

theorem best_five_lt : 5 * OddRings.best 5 < 116 / 40 * (π / 2) := by
  have p := pi_pos
  have p2 := pi_gt_d6
  have t : cos (116 * π / 400) < 2 * cos (π / 5) - 1 := by
    rw [cos_pi_div_five]
    have s : 2.236 < √5 := lt_sqrt_of_sq_lt (by norm_num)
    have nn : ∀ t : ℝ, 0 ≤ t → t ≤ π / 2 → 0 ≤ cos t := fun t h1 h2 => cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h2
    have p1 := pi_lt_d6
    have b0 : cos (116 * π / 400 / 2 / 2 / 2) ≤ 0.9935243 := by
      have h := (abs_le.1 (cos_bound (x := 116 * π / 400 / 2 / 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
      rw [abs_of_nonneg (by positivity)] at h
      have h1 : 0.113882 ≤ 116 * π / 400 / 2 / 2 / 2 := by linarith
      have h2 : 116 * π / 400 / 2 / 2 / 2 ≤ 0.113883 := by linarith
      have h3 := pow_le_pow_left₀ (by norm_num) h1 2
      have h4 := pow_le_pow_left₀ (by positivity) h2 4
      norm_num at h3 h4 ⊢; linarith
    have b1 := cos_up_half b0 (nn _ (by positivity) (by linarith))
    have b2 := cos_up_half (a := 0.9741812) (b1.trans (by norm_num)) (nn _ (by positivity) (by linarith))
    have b3 := cos_up_half (a := 0.8980582) (b2.trans (by norm_num)) (nn _ (by positivity) (by linarith))
    norm_num at b3 ⊢; linarith
  have : OddRings.best 5 < 116 * π / 400 := by
    unfold OddRings.best
    rw [← arccos_cos (x := 116 * π / 400) (by positivity) (by linarith), show ((5 : ℕ) : ℝ) = 5 by norm_num]
    exact arccos_lt_arccos (neg_one_le_cos _) t (by linarith [cos_le_one (π / 5)])
  linarith

theorem best_seven_lt : 7 * OddRings.best 7 < 115 / 40 * (π / 2) := by
  have p := pi_pos
  have p1 := pi_lt_d6
  have p2 := pi_gt_d6
  have nn : ∀ t : ℝ, 0 ≤ t → t ≤ π / 2 → 0 ≤ cos t := fun t h1 h2 => cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h2
  have t : cos (115 * π / 560) < 2 * cos (π / 7) - 1 := by
    have b0 : cos (115 * π / 560 / 2 / 2 / 2) ≤ 0.9967507 := by
      have h := (abs_le.1 (cos_bound (x := 115 * π / 560 / 2 / 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
      rw [abs_of_nonneg (by positivity)] at h
      have h1 : 0.080642 ≤ 115 * π / 560 / 2 / 2 / 2 := by linarith
      have h2 : 115 * π / 560 / 2 / 2 / 2 ≤ 0.080644 := by linarith
      have h3 := pow_le_pow_left₀ (by norm_num) h1 2
      have h4 := pow_le_pow_left₀ (by positivity) h2 4
      norm_num at h3 h4 ⊢; linarith
    have b1 := cos_up_half b0 (nn _ (by positivity) (by linarith))
    have b2 := cos_up_half (a := 0.9870241) (b1.trans (by norm_num)) (nn _ (by positivity) (by linarith))
    have b3 := cos_up_half (a := 0.9484333) (b2.trans (by norm_num)) (nn _ (by positivity) (by linarith))
    have a0 : 0.99960659 ≤ cos (π / 7 / 2 / 2 / 2 / 2) := by
      refine le_trans ?_ (one_sub_sq_div_two_le_cos)
      nlinarith
    have a1 := cos_low_half a0 (by norm_num)
    have a2 := cos_low_half (a := 0.99842665) (le_trans (by norm_num) a1) (by norm_num)
    have a3 := cos_low_half (a := 0.99371154) (le_trans (by norm_num) a2) (by norm_num)
    have a4 := cos_low_half (a := 0.97492523) (le_trans (by norm_num) a3) (by norm_num)
    norm_num at b3 a4 ⊢; linarith
  have : OddRings.best 7 < 115 * π / 560 := by
    unfold OddRings.best
    rw [← arccos_cos (x := 115 * π / 560) (by positivity) (by linarith), show ((7 : ℕ) : ℝ) = 7 by norm_num]
    exact arccos_lt_arccos (neg_one_le_cos _) t (by linarith [cos_le_one (π / 7)])
  linarith

/-- **The price 115 of A5 is the best whole number**: the regular ring costs less than 116/40 quarter-turns. -/
theorem A5_sharp : ∃ x : ZMod 5 → E, (∀ i, x i ≠ 0) ∧ (∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) ∧ lengths x (whole .A 5).turns < 116 / 40 * (π / 2) := by
  obtain ⟨x, h1, h2, h3⟩ := regular_length (m := 5) (by decide) (by norm_num)
  exact ⟨x, h1, h2, by rw [h3]; exact best_five_lt⟩

/-- **The price 114 of A7 is the best whole number.** -/
theorem A7_sharp : ∃ x : ZMod 7 → E, (∀ i, x i ≠ 0) ∧ (∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) ∧ lengths x (whole .A 7).turns < 115 / 40 * (π / 2) := by
  obtain ⟨x, h1, h2, h3⟩ := regular_length (m := 7) (by decide) (by norm_num)
  exact ⟨x, h1, h2, by rw [h3]; exact best_seven_lt⟩

/-! ### B5 and H5: a family of rings of five -/

/-- Squared cosines of a family of rings of five, `1/2 < a < 1`. -/
noncomputable def fam (a : ℝ) : Fin 5 → ℝ := ![1 / 2, a⁻¹ - 1, 1 - a, 1 - a⁻¹ / 2, 2 * a - 1]

/-- The charge with the ring `0, 1, 2, 3, 4`. -/
def five (k : Kind) : Charge (Fin 5) := ⟨k, 5, fun i => Fin.ofNat 5 i⟩

theorem fam_ring {a : ℝ} (h1 : 1 / 2 < a) (h2 : a < 1) : ∃ p : Fin 5 → E, HalfTurn.Ring5 p ∧ HalfTurn.csq p = fam a := by
  have a0 : 0 < a := by linarith
  have i1 : 1 < a⁻¹ := (one_lt_inv₀ a0).2 h2
  have i2 : a⁻¹ < 2 := by rw [inv_lt_comm₀ a0 (by norm_num)]; linarith
  have ia : a * a⁻¹ = 1 := mul_inv_cancel₀ a0.ne'
  refine HalfTurn.exists_ring (fun i => ?_) (fun i => ?_) fun i => ?_
  · fin_cases i
    · show (1 : ℝ) / 2 = (1 - (1 - a)) * (1 - (1 - a⁻¹ / 2)); linear_combination -ia / 2
    · show a⁻¹ - 1 = (1 - (1 - a⁻¹ / 2)) * (1 - (2 * a - 1)); linear_combination ia
    · show 1 - a = (1 - (2 * a - 1)) * (1 - 1 / 2); ring
    · show 1 - a⁻¹ / 2 = (1 - 1 / 2) * (1 - (a⁻¹ - 1)); ring
    · show 2 * a - 1 = (1 - (a⁻¹ - 1)) * (1 - (1 - a)); linear_combination ia
  · fin_cases i
    · show (0 : ℝ) < 1 / 2; norm_num
    · show 0 < a⁻¹ - 1; linarith
    · show 0 < 1 - a; linarith
    · show 0 < 1 - a⁻¹ / 2; linarith
    · show 0 < 2 * a - 1; linarith
  · fin_cases i
    · show (1 : ℝ) / 2 < 1; norm_num
    · show a⁻¹ - 1 < 1; linarith
    · show 1 - a < 1; linarith
    · show 1 - a⁻¹ / 2 < 1; linarith
    · show 2 * a - 1 < 1; linarith

theorem five_valid {p : Fin 5 → E} (h : HalfTurn.Ring5 p) (k : Kind) : (five k).Valid p := by
  have e : ∀ i j, (five k).at (i + j) = (five k).at i + Fin.ofNat 5 j := fun i j => by
    unfold five Charge.at Fin.ofNat; ext; simp [Fin.val_add, Nat.add_mod]
  refine ⟨fun i => h.ne_zero _, fun i => ?_, by show Odd 5; decide, fun _ => rfl, fun _ => le_rfl, fun _ i => ?_⟩
  · rw [e i 1]; exact h.orth _
  · rw [e i 2]; exact h.apart _

theorem five_step (p : Fin 5 → E) (k : Kind) (i : ℕ) : step p (five k) (i + 4) = arccos √(HalfTurn.csq p (Fin.ofNat 5 i)) := by
  unfold step
  rw [lineAngle_eq]
  have e : ∀ j, (five k).at (i + j) = Fin.ofNat 5 i + Fin.ofNat 5 j := fun j => by
    unfold five Charge.at Fin.ofNat; ext; simp [Fin.val_add, Nat.add_mod]
  rw [e 4, show i + 4 + 2 = i + 1 + (five k).len from rfl, Charge.at_add_len, e 1]; rfl

theorem B_length (p : Fin 5 → E) : lengths p (five .B).turns = ∑ i, arcsin √(HalfTurn.csq p i) := by
  show ([_, _, _, _, _] : List ℝ).sum = _
  have t : ∀ i, ((five .B).turnAt true i).length p = arcsin √(HalfTurn.csq p (Fin.ofNat 5 i)) := fun i => by
    have h := length_turnAt (x := p) (c := five .B) (by show 0 < 5; norm_num) i
    have h' : ((five .B).turnAt false i).length p = arccos √(HalfTurn.csq p (Fin.ofNat 5 i)) := h.trans (five_step p _ i)
    rw [arcsin_eq_pi_div_two_sub_arccos, ← h']; rfl
  simp only [t, Fin.sum_univ_five, List.sum_cons, List.sum_nil]
  simp only [Fin.ofNat]; norm_num; ring_nf

theorem H_length (p : Fin 5 → E) : lengths p (five .H).turns = arccos √(HalfTurn.csq p 0) + arccos √(HalfTurn.csq p 2) := by
  have t : ∀ i, ((five .H).turnAt false i).length p = arccos √(HalfTurn.csq p (Fin.ofNat 5 i)) := fun i =>
    (length_turnAt (x := p) (c := five .H) (by show 0 < 5; norm_num) i).trans (five_step p _ i)
  show ([((five .H).turnAt false 0).length p, ((five .H).turnAt false 2).length p] : List ℝ).sum = _
  simp only [t, List.sum_cons, List.sum_nil, add_zero]; rfl

theorem near {F : ℝ → ℝ} {a l ε : ℝ} (hF : ContinuousAt F a) (ha : F a = l) (hε : 0 < ε) (s : Set ℝ) (hs : (nhdsWithin a s).NeBot) : ∃ b ∈ s, F b < l + ε := by
  have h : ∀ᶠ b in nhdsWithin a s, F b < l + ε := (hF.eventually_lt continuousAt_const (by rw [ha]; linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨b, h2, h1⟩

theorem half_root : √(1 / 2 : ℝ) = √2 / 2 := by
  rw [show (1 / 2 : ℝ) = 2 / 2 ^ 2 by norm_num, sqrt_div (by norm_num), sqrt_sq (by norm_num)]

/-- **The price 80 of B5 is sharp**: rings of five different rays with arcs B of total length as close to a half-turn as one likes. -/
theorem B5_sharp {ε : ℝ} (hε : 0 < ε) : ∃ x : Fin 5 → E, (five .B).Valid x ∧ lengths x (five .B).turns < 80 / 40 * (π / 2) + ε := by
  have c : ContinuousAt (fun a : ℝ => ∑ i, arcsin √(fam a i)) 1 := by
    simp only [Fin.sum_univ_five]
    have inv : ContinuousAt (fun a : ℝ => a⁻¹) 1 := continuousAt_inv₀ one_ne_zero
    have f : ∀ {g : ℝ → ℝ}, ContinuousAt g 1 → ContinuousAt (fun a => arcsin √(g a)) 1 := fun hg =>
      continuous_arcsin.continuousAt.comp (continuous_sqrt.continuousAt.comp hg)
    refine ((((f ?_).add (f ?_)).add (f ?_)).add (f ?_)).add (f ?_)
    · exact continuousAt_const
    · exact inv.sub continuousAt_const
    · exact continuousAt_const.sub continuousAt_id
    · exact continuousAt_const.sub (inv.div_const 2)
    · exact (continuousAt_const.mul continuousAt_id).sub continuousAt_const
  have v : ∑ i, arcsin √(fam 1 i) = π := by
    have h : arcsin √(1 / 2) = π / 4 := by
      rw [arcsin_eq_of_sin_eq (x := π / 4) _ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
      rw [sin_pi_div_four, half_root]
    simp only [Fin.sum_univ_five]
    show arcsin √(1 / 2) + arcsin √((1 : ℝ)⁻¹ - 1) + arcsin √(1 - 1) + arcsin √(1 - (1 : ℝ)⁻¹ / 2) + arcsin √(2 * 1 - 1) = π
    rw [show (1 : ℝ) - 1⁻¹ / 2 = 1 / 2 by norm_num, show (1 : ℝ)⁻¹ - 1 = 0 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num, h,
      sqrt_zero, arcsin_zero, sqrt_one, arcsin_one]
    ring
  obtain ⟨a, ha, h⟩ := near c v hε (Set.Ioo (1 / 2) 1) (right_nhdsWithin_Ioo_neBot (by norm_num))
  obtain ⟨p, hp, e⟩ := fam_ring ha.1 ha.2
  exact ⟨p, five_valid hp _, by rw [B_length, e]; linarith⟩

/-- **The price 40 of H5 is sharp.** -/
theorem H5_sharp {ε : ℝ} (hε : 0 < ε) : ∃ x : Fin 5 → E, (five .H).Valid x ∧ lengths x (five .H).turns < 40 / 40 * (π / 2) + ε := by
  have c : ContinuousAt (fun a : ℝ => arccos √(1 / 2) + arccos √(1 - a)) (1 / 2) := by fun_prop
  have v : arccos √(1 / 2) + arccos √(1 - 1 / 2) = π / 2 := by
    have : √(1 / 2 : ℝ) = cos (π / 4) := by rw [cos_pi_div_four, half_root]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, this, arccos_cos (by positivity) (by linarith [pi_pos])]; ring
  obtain ⟨a, ha, h⟩ := near c v hε (Set.Ioo (1 / 2) 1) (left_nhdsWithin_Ioo_neBot (by norm_num))
  obtain ⟨p, hp, e⟩ := fam_ring ha.1 ha.2
  refine ⟨p, five_valid hp _, ?_⟩
  rw [H_length, e]
  show arccos √(1 / 2) + arccos √(1 - a) < _
  linarith

/-! ### The conditions are needed -/

/-- The three coordinate axes. -/
noncomputable def ax (i : Fin 3) : E := EuclideanSpace.single i 1

theorem ax_inner (i j : Fin 3) : ⟪ax i, ax j⟫_ℝ = if i = j then 1 else 0 := by
  unfold ax; rw [EuclideanSpace.inner_single_left]; simp

theorem ax_ne (i : Fin 3) : ax i ≠ 0 := fun h => by have := ax_inner i i; rw [h, inner_zero_left] at this; simp at this

theorem ax_angle (i j : Fin 3) : lineAngle (ax i) (ax j) = if i = j then 0 else π / 2 := by
  split_ifs with h
  · subst h; exact (SameLine.refl _).lineAngle (ax_ne i)
  · exact lineAngle_orth (by rw [ax_inner, ite_eq_right h])

/-- **A triangle**: the charge H is exactly one quarter-turn, so the strict price needs at least five rays. -/
theorem three_ring : lengths ax (charge (n := 3) .H [0, 1, 2]).turns = 40 / 40 * (π / 2) := by
  show ([lineAngle (ax 2) (ax 1)] : List ℝ).sum = _
  simp [ax_angle]

/-- **With repeated rays** the prices of H5 and B5 are attained: the ring `0, 1, 0, 1, 2` of coordinate axes. -/
theorem needs_spread : (∀ i, ⟪ax ((charge (n := 3) .B [0, 1, 0, 1, 2]).at i), ax ((charge (n := 3) .B [0, 1, 0, 1, 2]).at (i + 1))⟫_ℝ = 0) ∧
    lengths ax (charge (n := 3) .H [0, 1, 0, 1, 2]).turns = 40 / 40 * (π / 2) ∧ lengths ax (charge (n := 3) .B [0, 1, 0, 1, 2]).turns = 80 / 40 * (π / 2) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [ax_inner, ite_eq_right]
    unfold Charge.at
    show ([0, 1, 0, 1, 2] : List (Fin 3)).getD (i % 5) 0 ≠ ([0, 1, 0, 1, 2] : List (Fin 3)).getD ((i + 1) % 5) 0
    rw [← Nat.mod_add_mod]
    have := Nat.mod_lt i (show 0 < 5 by norm_num)
    interval_cases i % 5 <;> decide
  · show ([lineAngle (ax 2) (ax 1), lineAngle (ax 1) (ax 1)] : List ℝ).sum = _
    simp [ax_angle]
  · show ([π / 2 - lineAngle (ax 2) (ax 1), π / 2 - lineAngle (ax 0) (ax 0), π / 2 - lineAngle (ax 1) (ax 1), π / 2 - lineAngle (ax 0) (ax 2),
      π / 2 - lineAngle (ax 1) (ax 0)] : List ℝ).sum = _
    simp [ax_angle]; ring

/-- **Overlaps must be counted**: the same ring charged twice, with the load bound 1 instead of 2, would give `230 < 200`. -/
theorem overlap_counts : ∃ (x : Fin 5 → E) (C : Book (Fin 5)), (∀ p ∈ C, p.2.Valid x) ∧ (∀ p ∈ C, p.1 = 1) ∧ PivotsIn C Finset.univ ∧
    ¬total C < 40 * 1 * (Finset.univ : Finset (Fin 5)).card := by
  obtain ⟨p, hp, -⟩ := fam_ring (a := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨p, [(1, five .A), (1, five .A)], fun q hq => ?_, fun q hq => ?_, fun _ _ _ _ => Finset.mem_univ _, by decide⟩
  · have : q.2 = five .A := by simp at hq; rw [hq]
    rw [this]; exact five_valid hp _
  · simp at hq; rw [hq]

end Examples
end ArcCharges
