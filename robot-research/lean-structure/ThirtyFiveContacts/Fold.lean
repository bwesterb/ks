import ThirtyFiveContacts.Core

/-! # Folding to the positive octant, and the spin -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtyFiveContacts
open Polygon (Frame)
open PatternRule (dir)

/-! ### Integrals over symmetric intervals -/

lemma flip_int (m b : ℝ) {F : ℝ → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ s in Ioo m b, F s = ∫⁻ s in Ioo (2 * m - b) m, F (2 * m - s) := by
  have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * m)).setLIntegral_comp_preimage (measurableSet_Ioo (a := m) (b := b)) mF
  rw [← this]
  congr 2; ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma split_int {a m b : ℝ} (h1 : a < m) (h2 : m < b) (F : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo a b, F s = (∫⁻ s in Ioo a m, F s) + ∫⁻ s in Ioo m b, F s := by
  rw [← lintegral_union measurableSet_Ioo (disjoint_left.2 fun s q r => by linarith [q.2, r.1])]
  refine setLIntegral_congr ?_
  have : ∀ᵐ s : ℝ, s ≠ m := Measure.ae_ne volume m
  filter_upwards [this] with s hs
  apply propext
  show s ∈ Ioo a b ↔ s ∈ Ioo a m ∪ Ioo m b
  constructor
  · rintro ⟨q, r⟩
    rcases lt_or_gt_of_ne hs with k | k
    · exact .inl ⟨q, k⟩
    · exact .inr ⟨k, r⟩
  · rintro (⟨q, r⟩ | ⟨q, r⟩)
    · exact ⟨q, by linarith⟩
    · exact ⟨by linarith, r⟩

/-- The four quadrants. -/
lemma fold_int {F : ℝ → ℝ≥0∞} (mF : Measurable F) : ∫⁻ s in Ioo (-Real.pi) Real.pi, F s =
    ∫⁻ s in Ioo 0 (Real.pi / 2), ((F s + F (-s)) + (F (Real.pi - s) + F (s - Real.pi))) := by
  have hπ := Real.pi_pos
  have m1 : Measurable fun s => F (-s) := mF.comp measurable_neg
  have m2 : Measurable fun s => F s + F (-s) := mF.add m1
  have e1 : ∫⁻ s in Ioo (-Real.pi) 0, F s = ∫⁻ s in Ioo 0 Real.pi, F (-s) := by
    rw [flip_int 0 Real.pi m1]; simp
  have e2 : ∫⁻ s in Ioo (Real.pi / 2) Real.pi, (F s + F (-s)) = ∫⁻ s in Ioo 0 (Real.pi / 2), (F (Real.pi - s) + F (s - Real.pi)) := by
    rw [flip_int _ _ m2]
    simp only [show 2 * (Real.pi / 2) = Real.pi by ring, sub_self, neg_sub]
  rw [split_int (neg_lt_zero.2 hπ) hπ, e1, ← lintegral_add_left m1, lintegral_congr fun s => add_comm (F (-s)) (F s),
    split_int (half_pos hπ) (half_lt_self hπ), e2, ← lintegral_add_left m2]

/-- `-6θ` runs six times through one turn. -/
lemma six_turns {K : ℝ → Prop} (mK : MeasurableSet {ψ | K ψ}) (per : ∀ ψ, K (ψ + 2 * Real.pi) ↔ K ψ) :
    volume {θ | θ ∈ Ioo (-Real.pi) Real.pi ∧ K (-(6 * θ))} = volume {ψ | ψ ∈ Ioo 0 (2 * Real.pi) ∧ K ψ} := by
  have hπ := Real.pi_pos
  let F : ℝ → ℝ := {ψ | K ψ}.indicator fun _ => 1
  have hF : Function.Periodic F (2 * Real.pi) := fun ψ => by
    by_cases k : K ψ
    · simp only [F]; rw [indicator_of_mem (show ψ ∈ {ψ | K ψ} from k), indicator_of_mem (show _ ∈ {ψ | K ψ} from (per ψ).2 k)]
    · simp only [F]; rw [indicator_of_notMem (show ψ ∉ {ψ | K ψ} from k), indicator_of_notMem (show _ ∉ {ψ | K ψ} from fun h => k ((per ψ).1 h))]
  have int : ∀ a b, IntervalIntegrable F volume a b := fun a b =>
    ⟨(integrable_const (1:ℝ)).indicator mK, (integrable_const (1:ℝ)).indicator mK⟩
  have meas : ∀ {a b : ℝ} {Q : ℝ → Prop} (_ : MeasurableSet {s | Q s}) (_ : a ≤ b),
      volume {s | s ∈ Ioo a b ∧ Q s} = ENNReal.ofReal (∫ s in a..b, {s | Q s}.indicator (fun _ => (1:ℝ)) s) := by
    intro a b Q mQ hab
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      show ∫ s in Ioo a b, {s | Q s}.indicator (fun _ => (1:ℝ)) s = _ from integral_indicator_one mQ, ofReal_measureReal (by
        rw [Measure.restrict_apply mQ]; exact measure_ne_top_of_subset inter_subset_right (by simp)), Measure.restrict_apply mQ]
    congr 1; ext s; exact and_comm
  have mK' : MeasurableSet {θ | K (-(6 * θ))} := (show Measurable fun θ : ℝ => -(6 * θ) by fun_prop) mK
  rw [meas mK' (by linarith), meas mK (by linarith)]
  congr 1
  have e : ∀ θ, {θ | K (-(6 * θ))}.indicator (fun _ => (1:ℝ)) θ = F (-6 * θ) := fun θ => by
    simp only [F, indicator, mem_setOf_eq, neg_mul]
  simp only [e]
  rw [intervalIntegral.integral_comp_mul_left _ (by norm_num : (-6:ℝ) ≠ 0), intervalIntegral.integral_symm]
  have p := hF.intervalIntegral_add_zsmul_eq 6 (-6 * Real.pi) int
  have p0 := hF.intervalIntegral_add_eq (-6 * Real.pi) 0
  rw [zero_add] at p0
  rw [p0, show -6 * Real.pi + (6:ℤ) • (2 * Real.pi) = -6 * -Real.pi by simp; ring] at p
  rw [p, zsmul_eq_mul, smul_eq_mul]
  show _ = ∫ s in (0:ℝ)..(2 * Real.pi), F s
  push_cast; ring

lemma test_per (t ψ r : ℝ) : Test t (ψ + 2 * Real.pi) r ↔ Test t ψ r := by
  unfold Test
  rw [show ψ + 2 * Real.pi + 6 * v t r = ψ + 6 * v t r + 2 * Real.pi by ring,
    show ψ + 2 * Real.pi - 6 * v t (Real.pi / 2 - r) = ψ - 6 * v t (Real.pi / 2 - r) + 2 * Real.pi by ring]
  simp only [Real.cos_add_two_pi]

lemma tests_per (a b t s ψ : ℝ) : Tests a b t s (ψ + 2 * Real.pi) ↔ Tests a b t s ψ := by
  unfold Tests
  rw [test_per, ← test_per _ (6 * v t s - (ψ + 2 * Real.pi)), show 6 * v t s - (ψ + 2 * Real.pi) + 2 * Real.pi = 6 * v t s - ψ by ring]

/-! ### Both win: measurability, isometries -/

lemma measurable_BothWin (a m n b m' n' : E) : MeasurableSet (BothWin a m n b m' n') := by
  have h : ∀ u w : E, MeasurableSet {f : E × E | score f.1 f.2 u < score f.1 f.2 w} := fun u w =>
    measurableSet_lt (measurable_score u) (measurable_score w)
  exact ((h _ _).inter (h _ _)).inter ((h _ _).inter (h _ _))

lemma both_congr {a m n b m' n' a₁ m₁ n₁ b₁ m₁' n₁' : E} (h1 : a = a₁ ∨ a = -a₁) (h2 : m = m₁ ∨ m = -m₁) (h3 : n = n₁ ∨ n = -n₁)
    (h4 : b = b₁ ∨ b = -b₁) (h5 : m' = m₁' ∨ m' = -m₁') (h6 : n' = n₁' ∨ n' = -n₁') :
    BothWin a m n b m' n' = BothWin a₁ m₁ n₁ b₁ m₁' n₁' := by
  have k : ∀ {u w : E}, u = w ∨ u = -w → ∀ p q, score p q u = score p q w := by
    rintro u w (rfl | rfl) p q
    exacts [rfl, score_neg p q w]
  unfold BothWin
  simp only [k h1, k h2, k h3, k h4, k h5, k h6]

/-- The share of the second vectors with which both win, for the pole `p`. -/
noncomputable def shr (S : Set (E × E)) (p : E) : ℝ≥0∞ := dir {q | (p, q) ∈ S}

lemma shr_map (L : E ≃ₗᵢ[ℝ] E) (a m n b m' n' p : E) :
    shr (BothWin (L a) (L m) (L n) (L b) (L m') (L n')) (L p) = shr (BothWin a m n b m' n') p := by
  unfold shr
  have mS : MeasurableSet {q | (L p, q) ∈ BothWin (L a) (L m) (L n) (L b) (L m') (L n')} :=
    measurable_prodMk_left (measurable_BothWin _ _ _ _ _ _)
  rw [← (PatternRule.dir_preserving L).measure_preimage mS.nullMeasurableSet]
  congr 1; ext q
  show (L p, L q) ∈ BothWin _ _ _ _ _ _ ↔ (p, q) ∈ BothWin _ _ _ _ _ _
  unfold BothWin; simp only [mem_setOf_eq, score_map]

lemma measurable_shr (a m n b m' n' : E) : Measurable (shr (BothWin a m n b m' n')) :=
  measurable_measure_prodMk_left (measurable_BothWin _ _ _ _ _ _)

lemma shr_smul (a m n b m' n' : E) (r : ℝ) (p : E) (hr : r ≠ 0) :
    shr (BothWin a m n b m' n') (r • p) = shr (BothWin a m n b m' n') p := by
  unfold shr BothWin; simp only [mem_setOf_eq, score_smul_pole hr]

/-- The two bases of a contact, in coordinates. -/
noncomputable def bw (x y z : E) (a b : ℝ) : Set (E × E) :=
  BothWin x (mx y z a) (mx y z (a - Real.pi / 2)) y (mx x z b) (mx x z (b - Real.pi / 2))

lemma mirror (z : E) : ∃ L : E ≃ₗᵢ[ℝ] E, L z = -z ∧ ∀ x : E, ⟪x, z⟫_ℝ = 0 → L x = x :=
  ⟨(ℝ ∙ z)ᗮ.reflection, Submodule.reflection_orthogonalComplement_singleton_eq_neg z, fun _ h =>
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_left.2 h)⟩

variable {x y z : E}

/-- The mirror `z ↦ -z`. -/
lemma shr_z (h : Frame x y z) (a b t s : ℝ) : shr (bw x y z a b) (pnt x y z t (-s)) = shr (bw x y z (-a) (-b)) (pnt x y z t s) := by
  obtain ⟨L, hz, hL⟩ := mirror z
  have hx := hL x h.ac
  have hy := hL y h.bc
  rw [show pnt x y z t (-s) = L (pnt x y z t s) by
    unfold pnt; rw [map_add, map_add, map_smul, map_smul, map_smul, hx, hy, hz, Real.cos_neg, Real.sin_neg]; module]
  unfold bw
  have m : ∀ w c, L w = w → L (mx w z c) = mx w z (-c) := fun w c hw => by
    unfold mx; rw [map_add, map_smul, map_smul, hw, hz, Real.cos_neg, Real.sin_neg]; module
  have m' : ∀ w c, L w = w → mx w z (c - Real.pi / 2) = -L (mx w z (-c - Real.pi / 2)) := fun w c hw => by
    rw [m w _ hw]; unfold mx
    rw [show -(-c - Real.pi / 2) = c + Real.pi / 2 by ring, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two]; module
  exact (congrArg (fun S => shr S _) (both_congr (.inl hx.symm) (.inl (by rw [m y _ hy, neg_neg])) (.inr (m' y a hy)) (.inl hy.symm)
    (.inl (by rw [m x _ hx, neg_neg])) (.inr (m' x b hx)))).trans (shr_map L _ _ _ _ _ _ _)

/-- The mirror `y ↦ -y`. -/
lemma shr_y (h : Frame x y z) (a b t s : ℝ) :
    shr (bw x y z a b) (pnt x y z t (Real.pi - s)) = shr (bw x y z (-a) b) (pnt x y z t s) := by
  obtain ⟨L, hy, hL⟩ := mirror y
  have hx := hL x h.ab
  have hz := hL z ((real_inner_comm y z).trans h.bc)
  rw [show pnt x y z t (Real.pi - s) = L (pnt x y z t s) by
    unfold pnt; rw [map_add, map_add, map_smul, map_smul, map_smul, hx, hy, hz, Real.cos_pi_sub, Real.sin_pi_sub]; module]
  unfold bw
  have m : ∀ c, L (mx y z c) = -mx y z (-c) := fun c => by
    unfold mx; rw [map_add, map_smul, map_smul, hy, hz, Real.cos_neg, Real.sin_neg]; module
  have k : ∀ c, L (mx x z c) = mx x z c := fun c => by unfold mx; rw [map_add, map_smul, map_smul, hx, hz]
  have m' : mx y z (a - Real.pi / 2) = L (mx y z (-a - Real.pi / 2)) := by
    rw [m]; unfold mx
    rw [show -(-a - Real.pi / 2) = a + Real.pi / 2 by ring, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two]; module
  exact (congrArg (fun S => shr S _) (both_congr (.inl hx.symm) (.inr (by rw [m, neg_neg, neg_neg])) (.inl m') (.inr (by rw [hy, neg_neg]))
    (.inl (k _).symm) (.inl (k _).symm))).trans (shr_map L _ _ _ _ _ _ _)

lemma shr_yz (h : Frame x y z) (a b t s : ℝ) :
    shr (bw x y z a b) (pnt x y z t (s - Real.pi)) = shr (bw x y z a (-b)) (pnt x y z t s) := by
  rw [← neg_sub, shr_z h, shr_y h, neg_neg]

end ThirtyFiveContacts
