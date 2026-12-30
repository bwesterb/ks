import CapCircles.Cover
import CapCircles.GeneralTable
import CapCircles.TouchedTable
import Cutting.Main

/-!
# Seven bases that force a 0 have at least three untouched ones: main theorems

Hand proof: math-model 025 (`math-model/cap-cover`).  Definitions: `Statement.lean`.
-/

open scoped InnerProductSpace Real
open TriangleRules Exchange ThreeSquares

namespace CapCircles

/-! ### 1. The two bounds for one ray -/

/-- **Law GENERAL**: `100000 H(x) ≥ 84800 x - 115` for `0 ≤ x ≤ 1`. -/
theorem general_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    84800 * x - 115 ≤ 100000 * generalLaw.near x := by
  exact_mod_cast check_sound GeneralTable.law_ok GeneralTable.cells_ok h0 h1

/-- **Law TOUCHED**: `100000 H(x) ≥ 103315 x - 7675` for `0 ≤ x ≤ 1`. -/
theorem touched_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    103315 * x - 7675 ≤ 100000 * touchedLaw.near x := by
  exact_mod_cast check_sound TouchedTable.law_ok TouchedTable.cells_ok h0 h1

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {p : E}

/-! ### 2. Weighted covers -/

/-- **Weight of a cover.**  If bases with weights `w ≥ 0` cover the cap (total weight at least 1 at
every direction), the weights add up to at least `100000 / 15545 = 6.43…`. -/
theorem weight_ge (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t) {w : Finset V → ℝ}
    (hw : ∀ t ∈ F, 0 ≤ w t) (hc : CoversWeighted x F w p) : 100000 ≤ 15545 * ∑ t ∈ F, w t := by
  obtain ⟨hL, hW⟩ := okLaw_sound GeneralTable.law_ok
  have h := cover_law hL hW hx hp hF hw hc
  have h2 : ∀ t ∈ F, w t * (1 - ∑ a ∈ t, generalLaw.near (cosSq p (x a))) ≤
      w t * (15545 / 100000) := fun t ht => by
    refine mul_le_mul_of_nonneg_left ?_ (hw t ht)
    have h3 : ∑ a ∈ t, (84800 * cosSq p (x a) - 115) ≤
        ∑ a ∈ t, 100000 * generalLaw.near (cosSq p (x a)) := Finset.sum_le_sum fun a ha =>
      general_bound (cosSq_nonneg' _ _) (cosSq_le hx hp (hF t ht) ha)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, base_cosSq hx hp (hF t ht),
      Finset.sum_const, (hF t ht).card_eq] at h3
    norm_num at h3 ⊢
    linarith
  have h3 := h.trans (Finset.sum_le_sum h2)
  rw [← Finset.sum_mul] at h3
  linarith

/-- **The quantitative inequality, weighted.** -/
theorem weight_loss (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t) {w : Finset V → ℝ}
    (hw : ∀ t ∈ F, 0 ≤ w t) (hc : CoversWeighted x F w p) :
    100000 ≤ ∑ t ∈ F, w t * (19710 - ∑ a ∈ t, max 0 (7675 - 103315 * cosSq p (x a))) := by
  obtain ⟨hL, hW⟩ := okLaw_sound TouchedTable.law_ok
  have h := cover_law hL hW hx hp hF hw hc
  have h2 : ∀ t ∈ F, w t * (1 - ∑ a ∈ t, touchedLaw.near (cosSq p (x a))) ≤
      w t * (19710 - ∑ a ∈ t, max 0 (7675 - 103315 * cosSq p (x a))) / 100000 := fun t ht => by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw t ht)
    have h3 : ∑ a ∈ t, (103315 * cosSq p (x a) - 7675 + max 0 (7675 - 103315 * cosSq p (x a))) ≤
        ∑ a ∈ t, 100000 * touchedLaw.near (cosSq p (x a)) := Finset.sum_le_sum fun a ha => by
      have h4 := touched_bound (cosSq_nonneg' p (x a)) (cosSq_le hx hp (hF t ht) ha)
      have h5 := near_nonneg touchedLaw (cosSq p (x a))
      rcases max_cases 0 (7675 - 103315 * cosSq p (x a)) with h | h <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      base_cosSq hx hp (hF t ht), Finset.sum_const, (hF t ht).card_eq] at h3
    norm_num at h3 ⊢
    linarith
  have h3 := h.trans (Finset.sum_le_sum h2)
  rw [← Finset.sum_div, le_div_iff₀ (by norm_num)] at h3
  linarith

/-! ### 3. Covers of the cap -/

/-- **Seven gaps.**  Bases whose gaps cover the open cap of 45 degrees around a direction are at least
seven. -/
theorem seven_of_cover (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t)
    (hc : CoversCap x F p) : 7 ≤ F.card := by
  have h := weight_ge hx hp hF (fun _ _ => zero_le_one) hc.weighted
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  by_contra hlt
  have : (F.card : ℝ) ≤ 6 := by exact_mod_cast (by omega : F.card ≤ 6)
  linarith

/-- **The quantitative inequality** for `T` bases that cover the cap, `x` the squared cosines of their
`3T` ray occurrences: `19710 T - ∑ max(0, 7675 - 103315 x) ≥ 100000`. -/
theorem loss_of_cover (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t)
    (hc : CoversCap x F p) :
    100000 ≤ 19710 * (F.card : ℝ) -
      ∑ t ∈ F, ∑ a ∈ t, max 0 (7675 - 103315 * cosSq p (x a)) := by
  have h := weight_loss hx hp hF (fun _ _ => zero_le_one) hc.weighted
  simp only [one_mul] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  linarith

/-- The same for a chosen set `S` of ray occurrences (pairs of a base of `F` and a ray in it). -/
theorem occurrences (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t)
    (hc : CoversCap x F p) {S : Finset (Σ _ : Finset V, V)} (hS : S ⊆ F.sigma fun t => t) :
    100000 + 7675 * (S.card : ℝ) ≤ 19710 * F.card + 103315 * ∑ o ∈ S, cosSq p (x o.2) := by
  have h := loss_of_cover hx hp hF hc
  rw [← Finset.sum_sigma F (fun t => t)
    (fun o : (Σ _ : Finset V, V) => max 0 (7675 - 103315 * cosSq p (x o.2)))] at h
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hS
    (f := fun o : (Σ _ : Finset V, V) => max 0 (7675 - 103315 * cosSq p (x o.2)))
    fun _ _ _ => le_max_left _ _
  have h2 : ∑ o ∈ S, (7675 - 103315 * cosSq p (x o.2)) ≤
      ∑ o ∈ S, max 0 (7675 - 103315 * cosSq p (x o.2)) :=
    Finset.sum_le_sum fun _ _ => le_max_right _ _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h2
  linarith

/-- With **seven** bases, any five ray occurrences have squared cosines with sum at least
`405/103315`. -/
theorem five_smallest (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t)
    (hc : CoversCap x F p) (h7 : F.card = 7) {S : Finset (Σ _ : Finset V, V)}
    (hS : S ⊆ F.sigma fun t => t) (h5 : S.card = 5) :
    405 / 103315 ≤ ∑ o ∈ S, cosSq p (x o.2) := by
  have h := occurrences hx hp hF hc hS
  rw [h7, h5] at h
  rw [div_le_iff₀ (by norm_num)]
  push_cast at h
  linarith

open Classical in
/-- With **seven** bases, at most four ray occurrences have squared cosine `1/1280` or less. -/
theorem fifth_smallest (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t)
    (hc : CoversCap x F p) (h7 : F.card = 7) :
    {o ∈ F.sigma (fun t => t) | cosSq p (x o.2) ≤ 1 / 1280}.card ≤ 4 := by
  by_contra hlt
  obtain ⟨S, hS, h5⟩ := Finset.exists_subset_card_eq (n := 5) (by omega :
    5 ≤ {o ∈ F.sigma (fun t => t) | cosSq p (x o.2) ≤ 1 / 1280}.card)
  have h := five_smallest hx hp hF hc h7 (hS.trans (Finset.filter_subset _ _)) h5
  have h2 := Finset.sum_le_card_nsmul S (fun o => cosSq p (x o.2)) (1 / 1280)
    fun o ho => (Finset.mem_filter.1 (hS ho)).2
  rw [h5] at h2
  norm_num at h h2
  linarith

open Classical in
/-- Touched bases of a cover, any number of bases: `7675 · (touched) ≤ 19710 T - 100000`. -/
theorem touched_count (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t)
    (hc : CoversCap x F p) :
    100000 + 7675 * ({t ∈ F | Touched x p t}.card : ℝ) ≤ 19710 * F.card := by
  have h := loss_of_cover hx hp hF hc
  have h1 : ∑ t ∈ F with Touched x p t, (7675 : ℝ) ≤
      ∑ t ∈ F, ∑ a ∈ t, max 0 (7675 - 103315 * cosSq p (x a)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with ht
    · obtain ⟨a, ha, h0⟩ := ht
      have : cosSq p (x a) = 0 := by
        unfold cosSq; rw [real_inner_comm, h0]; simp
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun a => max 0 (7675 - 103315 * cosSq p (x a))) (fun _ _ => le_max_left _ _) ha)
      simp [this]
    · exact Finset.sum_nonneg fun _ _ => le_max_left _ _
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-- **Three untouched bases.**  If seven gaps cover the cap around `p`, at least three of the bases have
no ray orthogonal to `p`. -/
theorem three_untouched_of_cover (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (hF : ∀ t ∈ F, IsBase x t)
    (hc : CoversCap x F p) (h7 : F.card = 7) : 3 ≤ (untouched x F p).card := by
  classical
  have h := touched_count hx hp hF hc
  have h1 := Finset.card_filter_add_card_filter_not (s := F) (fun t => Touched x p t)
  have h2 : (untouched x F p).card = {t ∈ F | ¬Touched x p t}.card := by
    unfold untouched; congr
  rw [h7] at h
  have h3 : {t ∈ F | Touched x p t}.card ≤ 4 := by
    by_contra hlt
    have : (5 : ℝ) ≤ ({t ∈ F | Touched x p t}.card : ℝ) := by
      exact_mod_cast (by omega : 5 ≤ {t ∈ F | Touched x p t}.card)
    push_cast at h
    linarith
  omega

/-! ### 4. A forced 0 -/

/-- A forced 0 gives a cover. -/
theorem covers_of_forces {v : V} (hv : x v ≠ 0) (h : Cutting.Forces x F v) :
    CoversCap x F (x v) := fun u hu =>
  let ⟨t, ht, _, hg⟩ := Cutting.forced_cover (F := (F : Set (Finset V))) h hv (p := u) (le_of_lt hu)
  ⟨t, ht, hg⟩

/-- **A forced 0 needs seven bases that miss it.**  No hypothesis on numbers of rays. -/
theorem basePrice_seven : Cutting.BasePrice 7 := fun _ v _ hx hF h =>
  seven_of_cover hx.ne_zero (hx.ne_zero v) (fun t ht => (hF t ht).1)
    (covers_of_forces (hx.ne_zero v) h)

/-- **Math-model 025.**  If seven bases that miss `v` force `v` to 0, at least three of them have no ray
orthogonal to `v`. -/
theorem three_untouched {v : V} (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t)
    (h : Cutting.Forces x F v) (h7 : F.card = 7) : 3 ≤ (untouched x F (x v)).card :=
  three_untouched_of_cover hx.ne_zero (hx.ne_zero v) (fun t ht => (hF t ht).1)
    (covers_of_forces (hx.ne_zero v) h) h7

/-! ### 5. Kochen-Specker systems -/

section System
variable [Fintype V]

/-- In a system with `T` bases every ray lies in at most `T - 7` of them. -/
theorem through_le (h : IsKS x) (v : V) :
    (Cutting.through x v).card + 7 ≤ (Cutting.bases x).card := Cutting.through_le basePrice_seven h v

omit [Fintype V] in
/-- If exactly seven bases of a system miss the ray `v`, at least three of these seven have no ray
orthogonal to `v`. -/
theorem system_three_untouched (h : IsKS x) (v : V) (F : Finset (Finset V))
    (hF : ∀ t, t ∈ F ↔ IsBase x t ∧ v ∉ t) (h7 : F.card = 7) :
    3 ≤ (untouched x F (x v)).card := by
  refine three_untouched (Cutting.IsKS.isRays' h) (fun t ht => (hF t).1 ht) ?_ h7
  have : (F : Set (Finset V)) = Cutting.basesOff x v := by
    ext t; simp [hF, Cutting.basesOff]
  rw [this]
  exact Cutting.forced h v

end System

end CapCircles
