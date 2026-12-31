import AngularCost.Spin

/-! The loss of a base with one mark is at most the cost of the mark; when they are equal. -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting QuadrantSwitches

namespace AngularCost

/-! ### `asin` -/

theorem arcsin_sum {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ 1) :
    Real.arcsin u + Real.arcsin v ≤ Real.arcsin (u + v) ∧ (Real.arcsin u + Real.arcsin v = Real.arcsin (u + v) → u = 0 ∨ v = 0) := by
  have hu1 : u ≤ 1 := by linarith
  have hv1 : v ≤ 1 := by linarith
  have a0 := Real.arcsin_nonneg.2 hu
  have b0 := Real.arcsin_nonneg.2 hv
  have cu : Real.cos (Real.arcsin u) ≤ 1 := Real.cos_le_one _
  have cv : Real.cos (Real.arcsin v) ≤ 1 := Real.cos_le_one _
  have sn : Real.sin (Real.arcsin u + Real.arcsin v) = u * Real.cos (Real.arcsin v) + Real.cos (Real.arcsin u) * v := by
    rw [Real.sin_add, Real.sin_arcsin (by linarith) hu1, Real.sin_arcsin (by linarith) hv1]
  have le2 : Real.arcsin u + Real.arcsin v ≤ Real.pi / 2 := by
    have h1 : Real.arcsin u ≤ Real.arcsin (Real.sqrt (1 - v ^ 2)) :=
      Real.arcsin_le_arcsin (Real.le_sqrt_of_sq_le (by nlinarith))
    have h2 : Real.arcsin (Real.sqrt (1 - v ^ 2)) = Real.pi / 2 - Real.arcsin v := by
      rw [← Real.cos_arcsin, ← Real.sin_pi_div_two_sub, Real.arcsin_sin] <;> linarith [Real.arcsin_le_pi_div_two v]
    linarith
  refine ⟨(Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_pos], le2⟩ ⟨by linarith, h⟩).2 (by rw [sn]; nlinarith), fun e => ?_⟩
  by_contra! n
  have hu' : 0 < u := lt_of_le_of_ne hu n.1.symm
  have hv' : 0 < v := lt_of_le_of_ne hv n.2.symm
  have k := congrArg Real.sin e
  rw [sn, Real.sin_arcsin (by linarith) h] at k
  have : Real.cos (Real.arcsin v) < 1 := by
    rw [Real.cos_arcsin, Real.sqrt_lt' one_pos]; nlinarith
  nlinarith

/-! ### One base -/

variable {p a b u w s v : E}

theorem parseval (hp : ‖p‖ = 1) (hu : u ≠ 0) (hw : w ≠ 0) (hs : s ≠ 0) (uw : ⟪u, w⟫_ℝ = 0) (us : ⟪u, s⟫_ℝ = 0) (ws : ⟪w, s⟫_ℝ = 0) :
    ⟪p, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 + ⟪p, w⟫_ℝ ^ 2 / ‖w‖ ^ 2 + ⟪p, s⟫_ℝ ^ 2 / ‖s‖ ^ 2 = 1 := by
  have hf : IsFrame ((‖u‖⁻¹ : ℝ) • u) ((‖w‖⁻¹ : ℝ) • w) ((‖s‖⁻¹ : ℝ) • s) := by
    refine ⟨norm_smul_inv_norm (𝕜 := ℝ) hu, norm_smul_inv_norm (𝕜 := ℝ) hw, norm_smul_inv_norm (𝕜 := ℝ) hs, ?_, ?_, ?_⟩ <;>
      simp [real_inner_smul_left, real_inner_smul_right, uw, us, ws]
  have e := hf.inner p p
  rw [real_inner_self_eq_norm_sq, hp] at e
  simp only [real_inner_smul_right] at e
  linear_combination -e

theorem flat_quot (hp : ‖p‖ = 1) (X : Axes p a b) (hv : v ≠ 0) : ‖flat a b v‖ ^ 2 = ‖v‖ ^ 2 * (1 - ⟪p, v⟫_ℝ ^ 2 / ‖v‖ ^ 2) := by
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h := frame_norm hp X v
  field_simp; linarith

/-- `f` as a function of the height `B = cos² θ`. -/
theorem tilt_height (hp : ‖p‖ = 1) (hv : v ≠ 0) {B : ℝ} (hB : ⟪p, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 = B) (h : B < 1 / 2) : tilt p v = Real.arcsin (B / (1 - B)) := by
  obtain ⟨a, b, X⟩ := exists_axes (unit_ne hp)
  have hn : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  have h1 : ⟪p, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 * B := by rw [← hB]; field_simp
  rw [tilt_eq hp X hv, flat_quot hp X hv, hB, h1, ite_eq_left (by nlinarith), mul_div_mul_left _ _ hn.ne']

theorem cost_height (hp : ‖p‖ = 1) (hv : v ≠ 0) {B : ℝ} (hB : ⟪p, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 = B) : cost p v = Real.arcsin ((1 - B) / B) := by
  obtain ⟨a, b, X⟩ := exists_axes (unit_ne hp)
  have hn : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  have h1 : ⟪p, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 * B := by rw [← hB]; field_simp
  unfold cost
  rw [tan_sq hp X hv, flat_quot hp X hv, hB, h1, mul_div_mul_left _ _ hn.ne']

theorem cap_height (hp : ‖p‖ = 1) (hv : v ≠ 0) {B : ℝ} (hB : ⟪p, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 = B) : lineAngle p v < Real.pi / 4 ↔ 1 / 2 < B := by
  obtain ⟨a, b, X⟩ := exists_axes (unit_ne hp)
  have hn : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  have h1 : ⟪p, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 * B := by rw [← hB]; field_simp
  rw [(quarter_lt_iff hp X hv).2, flat_quot hp X hv, hB, h1]
  constructor <;> intro h <;> nlinarith

/-- **The two unmarked rays of a base**: both are less than 45 degrees above the horizontal plane, their `f` add up to at most the cost of the mark,
with equality exactly if one of them is horizontal. -/
theorem two_tilts (hp : ‖p‖ = 1) (hu : u ≠ 0) (hw : w ≠ 0) (hs : s ≠ 0) (uw : ⟪u, w⟫_ℝ = 0) (us : ⟪u, s⟫_ℝ = 0) (ws : ⟪w, s⟫_ℝ = 0)
    (cap : lineAngle p s < Real.pi / 4) :
    (⟪p, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 < 1 / 2 ∧ ⟪p, w⟫_ℝ ^ 2 / ‖w‖ ^ 2 < 1 / 2) ∧ tilt p u + tilt p w ≤ cost p s ∧
      (tilt p u + tilt p w = cost p s ↔ ⟪p, u⟫_ℝ = 0 ∨ ⟪p, w⟫_ℝ = 0) := by
  have P := parseval hp hu hw hs uw us ws
  rw [cap_height hp hs rfl] at cap
  set B := ⟪p, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 with hB
  set C := ⟪p, w⟫_ℝ ^ 2 / ‖w‖ ^ 2 with hC
  set D := ⟪p, s⟫_ℝ ^ 2 / ‖s‖ ^ 2 with hD
  have B0 : 0 ≤ B := by positivity
  have C0 : 0 ≤ C := by positivity
  have B1 : B < 1 / 2 := by linarith
  have C1 : C < 1 / 2 := by linarith
  have zB : B = 0 ↔ ⟪p, u⟫_ℝ = 0 := by rw [hB, div_eq_zero_iff]; simp [hu]
  have zC : C = 0 ↔ ⟪p, w⟫_ℝ = 0 := by rw [hC, div_eq_zero_iff]; simp [hw]
  rw [tilt_height hp hu hB.symm B1, tilt_height hp hw hC.symm C1, cost_height hp hs hD.symm]
  change _ ∧ Real.arcsin (B / (1 - B)) + Real.arcsin (C / (1 - C)) ≤ Real.arcsin ((1 - D) / D) ∧ _
  have eD : (1 - D) / D = B / (1 - B - C) + C / (1 - B - C) := by
    rw [show D = 1 - B - C by linarith, ← add_div]; congr 1; ring
  have b1 : B / (1 - B) ≤ B / (1 - B - C) := div_le_div_of_nonneg_left B0 (by linarith) (by linarith)
  have c1 : C / (1 - C) ≤ C / (1 - B - C) := div_le_div_of_nonneg_left C0 (by linarith) (by linarith)
  have b0 : 0 ≤ B / (1 - B) := div_nonneg B0 (by linarith)
  have c0 : 0 ≤ C / (1 - C) := div_nonneg C0 (by linarith)
  have d1 : B / (1 - B - C) + C / (1 - B - C) ≤ 1 := by rw [← add_div, div_le_one (by linarith)]; linarith
  obtain ⟨h1, h2⟩ := arcsin_sum b0 c0 (by linarith)
  have h3 : Real.arcsin (B / (1 - B) + C / (1 - C)) ≤ Real.arcsin ((1 - D) / D) := by rw [eD]; exact Real.arcsin_le_arcsin (by linarith)
  refine ⟨⟨B1, C1⟩, h1.trans h3, fun e => ?_, fun e => ?_⟩
  · rw [← zB, ← zC]
    refine (h2 (le_antisymm h1 (by linarith))).imp (fun h => ?_) fun h => ?_
    · exact (div_eq_zero_iff.1 h).resolve_right (by linarith)
    · exact (div_eq_zero_iff.1 h).resolve_right (by linarith)
  · change Real.arcsin (B / (1 - B)) + Real.arcsin (C / (1 - C)) = Real.arcsin ((1 - D) / D)
    rw [← zB, ← zC] at e
    rw [eD]
    rcases e with e | e <;> simp [e]

/-! ### Bases -/

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Set V}

theorem base_orth {t : Finset V} (ht : IsBase x t) : ∀ u ∈ t, ∀ w ∈ t, u ≠ w → ⟪x u, x w⟫_ℝ = 0 := fun _ hu _ hw n => (ht.1 hu hw n).2

theorem two_marks (hp : ‖p‖ = 1) (hx : ∀ v, x v ≠ 0) {t : Finset V} (ht : IsBase x t) {s s' : V} (hs : s ∈ t) (hs' : s' ∈ t)
    (h : lineAngle p (x s) < Real.pi / 4) (h' : lineAngle p (x s') < Real.pi / 4) : s = s' := by
  by_contra n
  exact near_not_orth ((near_iff hp (hx s)).2 h) ((near_iff hp (hx s')).2 h') (base_orth ht s hs s' hs' n)

/-- A base with a mark, with names for its rays. -/
theorem Capped.names (C : Capped x T A p) {t : Finset V} (ht : t ∈ T) :
    ∃ u w s, u ≠ w ∧ u ≠ s ∧ w ≠ s ∧ t = {u, w, s} ∧ s ∈ A ∧ u ∉ A ∧ w ∉ A ∧ t.filter (· ∉ A) = {u, w} := by
  obtain ⟨s, hs, sA⟩ := C.marked t ht
  have c : (t.erase s).card = 2 := by rw [Finset.card_erase_of_mem hs, (C.base t ht).2]
  obtain ⟨u, w, n, e⟩ := Finset.card_eq_two.1 c
  have hu := Finset.mem_erase.1 (e ▸ Finset.mem_insert_self u {w} : u ∈ t.erase s)
  have hw := Finset.mem_erase.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w) : w ∈ t.erase s)
  have only : ∀ v ∈ t, v ∈ A → v = s := fun v hv vA => two_marks C.unit C.ne_zero (C.base t ht) hv hs (C.cap v vA) (C.cap s sA)
  have et : t = {u, w, s} := by
    rw [← Finset.insert_erase hs, e]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have uA : u ∉ A := fun h => hu.1 (only u hu.2 h)
  have wA : w ∉ A := fun h => hw.1 (only w hw.2 h)
  refine ⟨u, w, s, n, hu.1, hw.1, et, sA, uA, wA, ?_⟩
  ext v; rw [et]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd sA h
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, uA⟩
    · exact ⟨Or.inr (Or.inl rfl), wA⟩

theorem Capped.exactly_one (C : Capped x T A p) {t : Finset V} (ht : t ∈ T) : ∃! s, s ∈ t ∧ s ∈ A := by
  obtain ⟨s, hs, sA⟩ := C.marked t ht
  exact ⟨s, ⟨hs, sA⟩, fun v hv => two_marks C.unit C.ne_zero (C.base t ht) hv.1 hs (C.cap v hv.2) (C.cap s sA)⟩

/-- **The loss of a base with one mark is at most the cost of the mark.** -/
theorem Capped.loss_le (C : Capped x T A p) {t : Finset V} (ht : t ∈ T) {s : V} (hs : s ∈ t) (sA : s ∈ A) :
    loss x A p t ≤ cost p (x s) ∧ (loss x A p t = cost p (x s) → ∃ w ∈ t, w ∉ A ∧ ⟪p, x w⟫_ℝ = 0) := by
  obtain ⟨u, w, s', n, us, ws, e, sA', uA, wA, f⟩ := C.names ht
  have hu : u ∈ t := by simp [e]
  have hw : w ∈ t := by simp [e]
  have hs' : s' ∈ t := by simp [e]
  obtain rfl := (C.exactly_one ht).unique ⟨hs, sA⟩ ⟨hs', sA'⟩
  have o := base_orth (C.base t ht)
  obtain ⟨-, h1, h2⟩ := two_tilts C.unit (C.ne_zero u) (C.ne_zero w) (C.ne_zero s) (o u hu w hw n) (o u hu s hs us) (o w hw s hs ws) (C.cap s sA)
  have l : loss x A p t = tilt p (x u) + tilt p (x w) := by unfold loss; rw [f, Finset.sum_pair n]; ring
  rw [l]
  refine ⟨h1, fun h => ?_⟩
  rcases h2.1 h with h | h
  · exact ⟨u, hu, uA, h⟩
  · exact ⟨w, hw, wA, h⟩

/-- Double counting: the marks with their numbers of bases, or the bases with their marks. -/
theorem sum_marks (one : ∀ t ∈ T, ∃! s, s ∈ t ∧ s ∈ A) (f : V → ℝ) (m : Finset V → V) (hm : ∀ t ∈ T, m t ∈ t ∧ m t ∈ A) :
    ∑ s ∈ usedMarks T A, (times T s : ℝ) * f s = ∑ t ∈ T, f (m t) := by
  have maps : ∀ t ∈ T, m t ∈ usedMarks T A := fun t ht =>
    Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, ht, (hm t ht).1⟩, (hm t ht).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun s hs => ?_
  have sA := (Finset.mem_filter.1 hs).2
  have e : T.filter (fun t => m t = s) = T.filter fun t => s ∈ t := by
    refine Finset.filter_congr fun t ht => ⟨fun h => h ▸ (hm t ht).1, fun h => (one t ht).unique (hm t ht) ⟨h, sA⟩⟩
  rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2], Finset.sum_const, e, nsmul_eq_mul]; rfl

end AngularCost
