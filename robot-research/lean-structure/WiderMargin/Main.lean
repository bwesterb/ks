import WiderMargin.Rows
import EightMargin.Main

/-!
# A wider margin from the equator on eight listed bases: theorems (math-model 056bp36)

Under the two hypotheses `TwentySix`, `TwentyFive` on contacts: `rows` (the row table), `wide_margin` (1/464), `wide_cap` (2.66 degrees), `wide_angle` (5.32 degrees), `wide_example`.
Without hypothesis: `free_rows` (a second row table), `free_six` (six or more low slots: 1/454).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart EightMargin

namespace WiderMargin

variable {V : Type} {x : V → E} {v : E} {δ : ℝ} {F : Finset (Finset V)}

/-- If no base has two low slots, the number of low slots is the number of bases with a low slot. -/
theorem lowSlots_eq (h : ∀ t ∈ F, ∀ a ∈ t, ∀ b ∈ t, cosSq v (x a) ≤ δ → cosSq v (x b) ≤ δ → a = b) : lowSlots x v F δ = (tou (act x v δ) F).card := by
  classical
  unfold lowSlots tou
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs with hT
  · obtain ⟨a, ha, h0⟩ := hT
    rw [Finset.card_eq_one]
    refine ⟨a, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ha, not_lt.1 h0⟩, fun b hb => ?_⟩⟩
    rw [Finset.mem_filter] at hb
    exact h t ht b hb.1 a ha hb.2 (not_lt.1 h0)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hl
    exact hT ⟨a, ha, not_lt.2 hl⟩

/-- **The two cases of section 1**: two low slots in one base (then `1/66` suffices), or `b ≤ 8` bases with one low slot each. -/
theorem cases_low {D : ℕ → ℕ} (hD : ∀ b, 66 ≤ D b) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card = 8) (d0 : 0 ≤ δ) (hδ : δ * D (lowSlots x v F δ) ≤ 1)
    (H : ∀ b ≤ 8, (tou (act x v δ) F).card = b → δ ≤ 1 / D b → Selects x v F δ) : Selects x v F δ := by
  have cast : ∀ b, (66 : ℝ) ≤ D b := fun b => by exact_mod_cast hD b
  have le : δ ≤ 1 / D (lowSlots x v F δ) := (le_div_iff₀ (by linarith [cast (lowSlots x v F δ)])).2 hδ
  by_cases h : ∀ t ∈ F, ∀ a ∈ t, ∀ b ∈ t, cosSq v (x a) ≤ δ → cosSq v (x b) ≤ δ → a = b
  · have e := lowSlots_eq h
    refine H _ ?_ rfl (e ▸ le)
    have := tou_add_ful (act x v δ) F
    omega
  · push Not at h
    obtain ⟨t, ht, a, ha, b, hb, la, lb, hab⟩ := h
    exact of_two_low hx hv hF hc.le (le.trans (one_div_le_one_div_of_le (by norm_num) (cast _))) ht ha hb hab la lb

/-- **Two low slots in one base**: `D = 66` suffices, for up to eight bases, no hypothesis. -/
theorem two_low (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card ≤ 8) (h1 : δ ≤ 1 / 66) (h : ∃ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ cosSq v (x a) ≤ δ ∧ cosSq v (x b) ≤ δ) :
    Selects x v F δ := by
  obtain ⟨t, ht, a, ha, b, hb, hab, la, lb⟩ := h
  exact of_two_low hx hv hF hc h1 ht ha hb hab la lb

/-- **The row table of 056bp36.** -/
theorem rows (h26 : TwentySix) (h25 : TwentyFive) : Rows rowD := by
  intro V x v F δ hx hv hF hc d0 hδ
  refine cases_low (fun b => by unfold rowD; split <;> norm_num) hx hv hF hc d0 hδ fun b hb8 hb hd => ?_
  have hl : ∀ S ∈ tou (act x v δ) F, ∃ a ∈ S, a ∉ act x v δ := fun S hS => (mem_tou.1 hS).2
  have sub : tou (act x v δ) F ⊆ F := fun S hS => (mem_tou.1 hS).1
  have m0 := le_26 (A := act x v δ) h26 hx hF hc
  have m2 := fun h => le_25 (A := act x v δ) h26 hx hF hc sub h hl
  have m4 := fun h => le_24 (A := act x v δ) h26 h25 hx hF hc sub h hl
  rw [hb] at m2 m4
  interval_cases b <;> simp only [rowD, Nat.cast_ofNat] at hd
  · exact row_0_or_1 hx hv hF hc d0 (by norm_num) hd hb (by omega)
  · exact row_0_or_1 hx hv hF hc d0 (by norm_num) hd hb (by omega)
  · exact row_2 hx hv hF hc d0 hd hb (m2 (by norm_num))
  · exact row_3 hx hv hF hc d0 hd hb (m2 (by norm_num))
  · exact row_4 hx hv hF hc d0 hd hb (m4 (by norm_num))
  · exact row_5 hx hv hF hc d0 hd hb (m4 (by norm_num))
  · exact row_6 hx hv hF hc d0 hd hb (m4 (by norm_num))
  · exact row_7 hx hv hF hc d0 hd hb (m4 (by norm_num))
  · exact row_8 hx hv hF hc d0 hd hb (m4 (by norm_num))

/-- **A row table without any contact hypothesis**: only the 28 pairs of bases are used; the rows 2 to 5 are 027d. -/
theorem free_rows : Rows freeD := by
  intro V x v F δ hx hv hF hc d0 hδ
  refine cases_low (fun b => by unfold freeD; split <;> norm_num) hx hv hF hc d0 hδ fun b hb8 hb hd => ?_
  have m := le_28 (A := act x v δ) hx hF hc
  have old : δ ≤ 1 / 1764 → Selects x v F δ := fun h => by
    obtain ⟨c, c1, c2, c3⟩ := margin_eight' V x v F hx hv hF hc.le
    exact ⟨c, c1, c2, fun a ha => h.trans_lt (c3 a ha)⟩
  interval_cases b <;> simp only [freeD, Nat.cast_ofNat] at hd
  · exact row_0_or_1 hx hv hF hc d0 (by norm_num) hd hb m
  · exact row_0_or_1 hx hv hF hc d0 (by norm_num) hd hb m
  · exact old hd
  · exact old hd
  · exact old hd
  · exact old hd
  · exact row_6_free hx hv hF hc d0 hd hb m
  · exact row_7_free hx hv hF hc d0 hd hb m
  · exact row_8_free hx hv hF hc d0 hd hb m

/-- **At least seven low slots at `1/158`** allow that threshold. -/
theorem seven_low (h26 : TwentySix) (h25 : TwentyFive) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card = 8) (h7 : 7 ≤ lowSlots x v F (1 / 158)) :
    Selects x v F (1 / 158) := by
  refine rows h26 h25 V x v F _ hx hv hF hc (by norm_num) ?_
  have : rowD (lowSlots x v F (1 / 158)) ≤ 158 := by
    generalize lowSlots x v F (1 / 158) = b at *
    unfold rowD; split <;> omega
  have : (rowD (lowSlots x v F (1 / 158)) : ℝ) ≤ 158 := by exact_mod_cast this
  linarith

/-- Without hypothesis: at least six low slots at `δ ≤ 1/454`. -/
theorem free_six (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card = 8) (d0 : 0 ≤ δ) (hδ : δ ≤ 1 / 454) (h6 : 6 ≤ lowSlots x v F δ) : Selects x v F δ := by
  refine free_rows V x v F _ hx hv hF hc d0 ?_
  have : freeD (lowSlots x v F δ) ≤ 454 := by
    generalize lowSlots x v F δ = b at *
    unfold freeD; split <;> omega
  have : (freeD (lowSlots x v F δ) : ℝ) ≤ 454 := by exact_mod_cast this
  nlinarith

/-- **056bp36: at most eight bases leave the margin `1/464`.** -/
theorem wide_margin (h26 : TwentySix) (h25 : TwentyFive) : WideMargin := by
  intro V x v F hx hv hF hc
  rcases Nat.lt_or_ge F.card 8 with h | h
  · exact margin_seven.mono le_rfl (by norm_num) V x v F hx hv hF (by omega)
  · refine rows h26 h25 V x v F _ hx hv hF (by omega) (by norm_num) ?_
    have : rowD (lowSlots x v F (1 / 464)) ≤ 464 := by unfold rowD; split <;> norm_num
    have : (rowD (lowSlots x v F (1 / 464)) : ℝ) ≤ 464 := by exact_mod_cast this
    linarith

/-- `sin² 2.66° < 1/464`: by `sin z ≤ z - z³/6 + z⁵/120 ≤ z - z³/7`. -/
theorem sin_wide : Real.sin (2.66 * (Real.pi / 180)) ^ 2 < 1 / 464 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨z, hz⟩ : ∃ z, z = 2.66 * (Real.pi / 180) := ⟨_, rfl⟩
  have z1 : 0.046424 < z := by rw [hz]; linarith
  have z2 : z < 0.046427 := by rw [hz]; linarith
  rw [← hz]
  have h0 : 0 ≤ Real.sin z := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h1 := Real.sin_bound (x := z) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [abs_of_pos (show 0 < z by linarith)] at h1
  have h2 := (abs_le.1 h1).2
  have c1 : 0.046424 ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) z1.le 3
  have c2 : z ^ 5 ≤ 0.046427 ^ 5 := pow_le_pow_left₀ (by linarith) z2.le 5
  have h3 : Real.sin z ≤ 0.046412 := by norm_num at c1 c2 ⊢; linarith
  calc Real.sin z ^ 2 ≤ 0.046412 ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ < 1 / 464 := by norm_num

/-- **The cap of 2.66 degrees.** -/
theorem wide_cap (h26 : TwentySix) (h25 : TwentyFive) : WideCap := by
  classical
  intro V x F hx hF hU v hv
  refine (cap_misses (wide_margin h26 h25) (by norm_num) hx hF hU hv).trans (Finset.card_le_card fun t ht => ?_)
  rw [Finset.mem_filter] at ht ⊢
  refine ⟨ht.1, fun a ha => (ht.2 a ha).trans ?_⟩
  rw [Real.cos_sq']
  linarith [sin_wide]

/-- **The angle of 5.32 degrees.** -/
theorem wide_angle (h26 : TwentySix) (h25 : TwentyFive) : WideAngle := by
  classical
  intro V x F hx hF hU a b h
  have := angle_gt (wide_margin h26 h25) (by norm_num) hx hF hU (ρ := 2.66 * (Real.pi / 180)) (by linarith [Real.pi_pos]) sin_wide.le (a := a) (b := b) (by convert h)
  rwa [show 2 * (2.66 * (Real.pi / 180)) = 5.32 * (Real.pi / 180) by ring] at this

/-- **The example**, for any number of bases. -/
theorem wide_example (h26 : TwentySix) (h25 : TwentyFive) : WideExample := by
  classical
  intro V x F hx hF hU a b hab h
  by_cases hs : ∃ t ∈ F, a ∈ t ∧ b ∈ t
  · obtain ⟨t, ht, ha, hb⟩ := hs
    have h0 : ⟪x a, x b⟫_ℝ = 0 := ((hF t ht).isClique ha hb hab).2
    rw [(InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 h0]
    constructor <;> linarith [Real.pi_pos]
  · refine wide_angle h26 h25 V x F hx hF hU a b ?_
    push Not at hs
    have h1 := Finset.card_filter_add_card_filter_not (s := F) (fun t => a ∉ t ∧ b ∉ t)
    have h2 : (F.filter fun t => a ∈ t).card + (F.filter fun t => b ∈ t).card ≤ (F.filter fun t => ¬(a ∉ t ∧ b ∉ t)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun t ht ha hb => hs t ht ha hb)]
      refine Finset.card_le_card fun t ht => ?_
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at ht
      rw [Finset.mem_filter]
      rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩
      exacts [⟨h, fun q => q.1 h'⟩, ⟨h, fun q => q.2 h'⟩]
    have h3 : (F.filter fun t => a ∉ t ∧ b ∉ t).card ≤ 8 := by
      have h' : F.card ≤ 8 + (F.filter fun t => a ∈ t).card + (F.filter fun t => b ∈ t).card := by convert h
      omega
    convert h3

open Classical in
/-- **The example of the text**: twelve uncolourable bases, two rays each in at least two of them. -/
theorem twelve (h26 : TwentySix) (h25 : TwentyFive) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (h12 : F.card = 12) {a b : V} (hab : a ≠ b)
    (ha : 2 ≤ (F.filter fun t => a ∈ t).card) (hb : 2 ≤ (F.filter fun t => b ∈ t).card) : 5.32 * (Real.pi / 180) < InnerProductGeometry.angle (x a) (x b) :=
  (wide_example h26 h25 V x F hx hF hU a b hab (by omega)).1

/-- **Pairs as contexts, and nine bases that force a pole to 0** (the consequences of 027d, with `1/464`). -/
theorem contexts_wide (h26 : TwentySix) (h25 : TwentyFive) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsContext x v (1 / 464) t) (hc : F.card ≤ 8) : Selects x v F (1 / 464) :=
  contexts (wide_margin h26 h25) hx hv hF hc

theorem nine_wide (h26 : TwentySix) (h25 : TwentyFive) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) (h9 : F.card ≤ 9) {t : Finset V} (ht : t ∈ F) {a : V}
    (ha : a ∈ t) (h0 : ⟪v, x a⟫_ℝ ≠ 0) : cosSq v (x a) < 1 - 1 / 464 :=
  below_pole (wide_margin h26 h25) (by norm_num) hx hv hF hf h9 ht ha h0

end WiderMargin
