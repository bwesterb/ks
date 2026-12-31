import FrameCover.Frames

/-! # Spinning a frame about a fixed pole (062b) -/

open MeasureTheory
open scoped InnerProductSpace ENNReal
open TriangleRules

namespace FrameCover

/-! ### The circle -/

lemma tp : 0 < 2 * Real.pi := by have := Real.pi_pos; linarith

instance : IsProbabilityMeasure circ := ⟨by
  unfold circ
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top]⟩

lemma circ_ac : circ ≪ volume := by
  unfold circ
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

lemma circ_real {S : Set ℝ} (mS : MeasurableSet S) :
    circ.real S = (2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..(2 * Real.pi), S.indicator (fun _ => (1:ℝ)) θ := by
  unfold circ
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ENNReal.toReal_ofReal tp.le, intervalIntegral.integral_of_le tp.le]
  congr 1
  exact (integral_indicator_one mS).symm

/-- **Rotation invariance** of `circ`, for sets of angles with period `2π`. -/
lemma circ_shift {S : Set ℝ} (mS : MeasurableSet S) (p : ∀ θ, θ + 2 * Real.pi ∈ S ↔ θ ∈ S) (φ : ℝ) :
    circ.real {θ | θ - φ ∈ S} = circ.real S := by
  have mS' : MeasurableSet {θ | θ - φ ∈ S} := (measurable_id.sub_const φ) mS
  rw [circ_real mS, circ_real mS']
  congr 1
  have a : ∀ θ, {θ | θ - φ ∈ S}.indicator (fun _ => (1:ℝ)) θ = S.indicator (fun _ => (1:ℝ)) (θ - φ) := fun θ => rfl
  simp only [a]
  rw [intervalIntegral.integral_comp_sub_right (fun θ => S.indicator (fun _ => (1:ℝ)) θ)]
  have per : Function.Periodic (S.indicator fun _ => (1:ℝ)) (2 * Real.pi) := fun θ => by
    by_cases q : θ ∈ S
    · rw [Set.indicator_of_mem q, Set.indicator_of_mem ((p θ).2 q)]
    · rw [Set.indicator_of_notMem q, Set.indicator_of_notMem fun h => q ((p θ).1 h)]
  have := per.intervalIntegral_add_eq (-φ) 0
  rw [zero_add] at this
  rw [← this]; congr 1 <;> ring

/-- Only countably many phases give a prescribed value of `cos²`. -/
lemma level (φ q : ℝ) : {θ | Real.cos (θ - φ) ^ 2 = q}.Countable := by
  by_cases h : ∃ θ₀, Real.cos (θ₀ - φ) ^ 2 = q
  · obtain ⟨θ₀, rfl⟩ := h
    refine ((Set.countable_range fun k : ℤ => φ + (k * Real.pi + (θ₀ - φ))).union
      (Set.countable_range fun k : ℤ => φ + (k * Real.pi - (θ₀ - φ)))).mono fun θ hθ => ?_
    have hθ : Real.cos (θ - φ) ^ 2 = Real.cos (θ₀ - φ) ^ 2 := hθ
    have : Real.cos (2 * (θ₀ - φ)) = Real.cos (2 * (θ - φ)) := by rw [Real.cos_two_mul, Real.cos_two_mul, hθ]
    obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 this
    rcases hk with hk | hk
    · exact .inl ⟨k, by simp only; linarith⟩
    · exact .inr ⟨k, by simp only; linarith⟩
  · push Not at h
    have : {θ | Real.cos (θ - φ) ^ 2 = q} = ∅ := Set.eq_empty_iff_forall_notMem.2 h
    rw [this]; exact Set.countable_empty

/-! ### Coordinates of a spinning frame -/

variable {e : Fin 3 → E}

lemma spin_on (he : Orthonormal ℝ e) (θ : ℝ) : Orthonormal ℝ (spin e θ) := by
  have n : ∀ i, ⟪e i, e i⟫_ℝ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, he.1 i]; norm_num
  have o : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j h => he.2 h
  have cs := Real.cos_sq_add_sin_sq θ
  have o1 := o 0 1 (by decide); have o2 := o 0 2 (by decide); have o3 := o 1 0 (by decide); have o4 := o 2 0 (by decide)
  have o5 := o 1 2 (by decide); have o6 := o 2 1 (by decide)
  have k : ∀ a b c d : ℝ, ⟪a • e 1 + b • e 2, c • e 1 + d • e 2⟫_ℝ = a * c + b * d := fun a b c d => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, n, o5, o6]; ring
  have k1 : ∀ c d : ℝ, ⟪e 0, c • e 1 + d • e 2⟫_ℝ = 0 := fun c d => by
    simp only [inner_add_right, real_inner_smul_right, o1, o2]; ring
  have k2 : ∀ c d : ℝ, ⟪c • e 1 + d • e 2, e 0⟫_ℝ = 0 := fun c d => by rw [real_inner_comm]; exact k1 c d
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact n 0
  · exact k1 _ _
  · exact k1 _ _
  · exact k2 _ _
  · exact (k _ _ _ _).trans (by simp only [if_true]; linarith)
  · exact (k _ _ _ _).trans (by simp; ring)
  · exact k2 _ _
  · exact (k _ _ _ _).trans (by simp; ring)
  · exact (k _ _ _ _).trans (by simp only [if_true]; linarith)

/-- **The coordinates in the turned frame**: the first one is fixed, the two others have a phase. -/
lemma spin_cy (he : Orthonormal ℝ e) {u : E} (hu : u ≠ 0) :
    ab e u 0 ^ 2 ≤ 1 ∧ ∃ φ : ℝ, ∀ θ, ab (spin e θ) u = cy (ab e u 0) (θ - φ) := by
  have s := inner_sum he (nz u) (nz u)
  rw [real_inner_self_eq_norm_sq, nz_norm hu] at s
  have t0 : ab e u 0 ^ 2 = ⟪nz u, e 0⟫_ℝ ^ 2 := ab_nz_sq _ _ _
  set a := ⟪nz u, e 1⟫_ℝ
  set c := ⟪nz u, e 2⟫_ℝ
  have r2 : 1 - ab e u 0 ^ 2 = a ^ 2 + c ^ 2 := by rw [t0]; linarith
  refine ⟨by nlinarith [sq_nonneg a, sq_nonneg c], Complex.arg ⟨a, c⟩, fun θ => ?_⟩
  set φ := Complex.arg ⟨a, c⟩
  have nn : ‖(⟨a, c⟩ : ℂ)‖ = √(1 - ab e u 0 ^ 2) := by
    rw [r2, Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  have h1 : √(1 - ab e u 0 ^ 2) * Real.cos φ = a := by rw [← nn]; exact Complex.norm_mul_cos_arg _
  have h2 : √(1 - ab e u 0 ^ 2) * Real.sin φ = c := by rw [← nn]; exact Complex.norm_mul_sin_arg _
  have r0 := Real.sqrt_nonneg (1 - ab e u 0 ^ 2)
  ext i
  fin_cases i
  · rfl
  · show ab (spin e θ) u 1 = √(1 - ab e u 0 ^ 2) * |Real.cos (θ - φ)|
    rw [ab_nz, show √(1 - ab e u 0 ^ 2) * |Real.cos (θ - φ)| = |√(1 - ab e u 0 ^ 2) * Real.cos (θ - φ)| by rw [abs_mul, abs_of_nonneg r0]]
    congr 1
    simp only [spin, Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_right, real_inner_smul_right, Real.cos_sub]
    show Real.cos θ * a + Real.sin θ * c = _
    rw [← h1, ← h2]; ring
  · show ab (spin e θ) u 2 = √(1 - ab e u 0 ^ 2) * |Real.sin (θ - φ)|
    rw [ab_nz, show √(1 - ab e u 0 ^ 2) * |Real.sin (θ - φ)| = |√(1 - ab e u 0 ^ 2) * Real.sin (θ - φ)| by rw [abs_mul, abs_of_nonneg r0],
      ← abs_neg]
    congr 1
    show -⟪nz u, -Real.sin θ • e 1 + Real.cos θ • e 2⟫_ℝ = _
    simp only [inner_add_right, real_inner_smul_right, Real.sin_sub]
    show -(-Real.sin θ * a + Real.cos θ * c) = _
    rw [← h1, ← h2]; ring

lemma cy_cont (t : ℝ) : Continuous (cy t) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul Real.continuous_cos.abs
  · exact continuous_const.mul Real.continuous_sin.abs

lemma cy_per (t θ : ℝ) : cy t (θ + 2 * Real.pi) = cy t θ := by unfold cy; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The probability of a condition on the coordinates, for a random spin, depends only on the first coordinate. -/
lemma spin_prob (he : Orthonormal ℝ e) {u : E} (hu : u ≠ 0) {C : Set (Fin 3 → ℝ)} (hC : MeasurableSet C) :
    MeasurableSet {θ | ab (spin e θ) u ∈ C} ∧ circ.real {θ | ab (spin e θ) u ∈ C} = circ.real {θ | cy (ab e u 0) θ ∈ C} := by
  obtain ⟨-, φ, h⟩ := spin_cy he hu
  have m : MeasurableSet {θ | cy (ab e u 0) θ ∈ C} := (cy_cont _).measurable hC
  have k : {θ | ab (spin e θ) u ∈ C} = {θ | θ - φ ∈ {θ | cy (ab e u 0) θ ∈ C}} := by ext θ; show _ ∈ C ↔ _ ∈ C; rw [h]
  rw [k]
  exact ⟨(measurable_id.sub_const φ) m, circ_shift m (fun θ => by show cy _ _ ∈ C ↔ cy _ _ ∈ C; rw [cy_per]) φ⟩

/-! ### Generic spins -/

/-- What fails only at isolated spins. -/
def Gen (c : Fin 3 → ℝ) : Prop :=
  c 1 ^ 2 ≠ 1 / 2 ∧ c 2 ^ 2 ≠ 1 / 2 ∧ (c 0 ^ 2 < 1 → c 1 ^ 2 ≠ c 2 ^ 2) ∧ c 1 ≠ √2 - 1 ∧ c 2 ≠ √2 - 1

lemma gen_countable (he : Orthonormal ℝ e) {u : E} (hu : u ≠ 0) : {θ | ¬Gen (ab (spin e θ) u)}.Countable := by
  obtain ⟨t1, φ, h⟩ := spin_cy he hu
  set t := ab e u 0
  have r2 := Real.sq_sqrt (sub_nonneg.2 t1)
  set ρ := √(1 - t ^ 2)
  have k0 : 0 < √2 - 1 := by have := s2_gt; linarith
  by_cases r0 : ρ = 0
  · have : {θ | ¬Gen (ab (spin e θ) u)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun θ hθ => hθ ?_
      rw [h]
      have c1 : cy t (θ - φ) 1 = 0 := by show ρ * _ = 0; rw [r0, zero_mul]
      have c2 : cy t (θ - φ) 2 = 0 := by show ρ * _ = 0; rw [r0, zero_mul]
      have c0 : cy t (θ - φ) 0 = t := rfl
      refine ⟨by rw [c1]; norm_num, by rw [c2]; norm_num, fun q => ?_, by rw [c1]; exact k0.ne, by rw [c2]; exact k0.ne⟩
      rw [c0] at q; rw [r0] at r2; nlinarith
    rw [this]; exact Set.countable_empty
  have r3 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 r0
  refine ((((level φ (1 / 2 / ρ ^ 2)).union (level φ (1 - 1 / 2 / ρ ^ 2))).union (level φ (1 / 2))).union
    ((level φ ((√2 - 1) ^ 2 / ρ ^ 2)).union (level φ (1 - (√2 - 1) ^ 2 / ρ ^ 2)))).mono fun θ hθ => ?_
  by_contra n
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at n
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4, n5⟩ := n
  refine hθ ?_
  rw [h]
  have c1 : cy t (θ - φ) 1 ^ 2 = ρ ^ 2 * Real.cos (θ - φ) ^ 2 := by
    show (ρ * |_|) ^ 2 = _; rw [mul_pow, sq_abs]
  have c2 : cy t (θ - φ) 2 ^ 2 = ρ ^ 2 * (1 - Real.cos (θ - φ) ^ 2) := by
    show (ρ * |_|) ^ 2 = _; rw [mul_pow, sq_abs, Real.sin_sq]
  have d : ∀ {a b : ℝ}, ρ ^ 2 * a = b → a = b / ρ ^ 2 := fun q => by rw [← q]; field_simp
  refine ⟨fun q => n1 (d (c1 ▸ q)), fun q => n2 ?_, fun _ q => n3 ?_, fun q => n4 (d ?_), fun q => n5 ?_⟩
  · have := d (c2 ▸ q); linarith
  · rw [c1, c2] at q; have := mul_left_cancel₀ r3 q; linarith
  · rw [← c1, q]
  · have := d (c2.symm.trans (by rw [q])); linarith

section system
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : Finset V}
open Classical

/-- All rays in bases are generic. -/
def GenAll (x : V → E) (T : Finset (Finset V)) (f : Fin 3 → E) : Prop := ∀ v ∈ rays T, Gen (ab f (x v))

lemma genAll_countable (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) : {θ | ¬GenAll x T (spin e θ)}.Countable := by
  refine ((rays T).countable_toSet.biUnion fun v _ => gen_countable he (h0 v)).mono fun θ hθ => ?_
  have hθ : ¬GenAll x T (spin e θ) := hθ
  unfold GenAll at hθ
  push Not at hθ
  obtain ⟨v, hv, n⟩ := hθ
  exact Set.mem_iUnion₂.2 ⟨v, hv, n⟩

/-- The conditions of `B(t)`. -/
def GoodW (c : Fin 3 → ℝ) : Prop := Gp c ∧ ∀ i, OneW c i

lemma measurableSet_GoodW : MeasurableSet {c : Fin 3 → ℝ | GoodW c} := by
  have : {c : Fin 3 → ℝ | GoodW c} = {c | Gp c} ∩ ⋂ i, {c | OneW c i} := by ext c; simp [GoodW]
  rw [this]; exact measurableSet_Gp.inter (MeasurableSet.iInter measurableSet_OneW)

/-- **The gaps at a generic spin**: the ties that are not selected, and the members of `P` that are gaps. -/
lemma gaps_eq (hU : Islands.Uncolourable x T) {f : Fin 3 → E} (hf : Orthonormal ℝ f) (hS : Selection x T (f 0) S)
    (hg : GenAll x T f) :
    gaps T (lb x S f) = (ties x T (f 0) \ S) ∪ (P x T (f 0)).filter fun v => Gp (ab f (x v)) := by
  ext v
  rw [gaps, Finset.mem_filter, lb_none, Finset.mem_union, Finset.mem_sdiff, ties, Finset.mem_filter, Finset.mem_filter, P,
    Finset.mem_filter, ht_ab]
  have s := row_sum hf (hU.ne_zero v) (i := 0) (j := 1) (k := 2) (by unfold D3; decide)
  have n0 := ab_nonneg f (x v) 0
  constructor
  · rintro ⟨hv, h0, h1, h2⟩
    obtain ⟨g1, g2, -⟩ := hg v hv
    have l1 := lt_of_le_of_ne (not_lt.1 h1) g1
    have l2 := lt_of_le_of_ne (not_lt.1 h2) g2
    have l0 : ab f (x v) 0 ^ 2 ≤ 1 / 2 := not_lt.1 fun q => h0 (hS.near v hv q)
    rcases l0.eq_or_lt with q | q
    · exact .inl ⟨⟨hv, q⟩, h0⟩
    · refine .inr ⟨⟨hv, n0.lt_of_ne fun z => ?_, q⟩, fun i => ?_⟩
      · rw [← z] at s; linarith
      · fin_cases i
        · exact q
        · exact l1
        · exact l2
  · rintro (⟨⟨hv, q⟩, h0⟩ | ⟨⟨hv, z, q⟩, g⟩)
    · obtain ⟨g1, g2, -⟩ := hg v hv
      refine ⟨hv, h0, fun l => ?_, fun l => ?_⟩ <;> unfold Label at l
      · have := sq_nonneg (ab f (x v) 2); linarith
      · have := sq_nonneg (ab f (x v) 1); linarith
    · exact ⟨hv, fun k => (hS.far v k).not_gt q, (g 1).not_gt, (g 2).not_gt⟩

lemma M_eq (x : V → E) (T : Finset (Finset V)) (S : Finset V) (f : Fin 3 → E) : Mi T (lb x S f) 0 = M T S := by
  refine Finset.filter_congr fun t _ => ?_
  rw [Finset.disjoint_left]
  refine forall₂_congr fun v _ => not_congr ?_
  unfold lb; split_ifs with h <;> simp [h]

/-- **The three counts at a generic spin.** -/
theorem spin_pointwise (hU : Islands.Uncolourable x T) {f : Fin 3 → E} (hf : Orthonormal ℝ f) (hS : Selection x T (f 0) S)
    (hg : GenAll x T f) :
    (2 ≤ (ties x T (f 0) \ S).card + ((P x T (f 0)).filter fun v => Gp (ab f (x v))).card +
      ((K x T (f 0) S).filter fun v => GoodW (ab f (x v))).card) ∧
    (3 ≤ ∑ v ∈ ties x T (f 0) \ S, min 2 (r T v) + ∑ v ∈ (P x T (f 0)).filter (fun v => Gp (ab f (x v))), min 2 (r T v) +
      ((K x T (f 0) S).filter fun v => GoodW (ab f (x v))).card) ∧
    ((M T S).card + 2 ≤ ∑ v ∈ ties x T (f 0) \ S, min ((M T S).card + 2) (r T v) +
      ∑ v ∈ (P x T (f 0)).filter (fun v => Gp (ab f (x v))), min ((M T S).card + 2) (r T v)) := by
  have L := lab_of hU hf hS
  have G := gaps_eq hU hf hS hg
  have dj : Disjoint (ties x T (f 0) \ S) ((P x T (f 0)).filter fun v => Gp (ab f (x v))) := by
    refine Finset.disjoint_left.2 fun v h1 h2 => ?_
    have a := (Finset.mem_filter.1 (Finset.mem_sdiff.1 h1).1).2
    have b := (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2.2
    linarith
  have c : (gaps T (lb x S f)).card = (ties x T (f 0) \ S).card + ((P x T (f 0)).filter fun v => Gp (ab f (x v))).card := by
    rw [G, Finset.card_union_of_disjoint dj]
  have su : ∀ w : V → ℕ, ∑ v ∈ gaps T (lb x S f), w v =
      ∑ v ∈ ties x T (f 0) \ S, w v + ∑ v ∈ (P x T (f 0)).filter (fun v => Gp (ab f (x v))), w v := fun w => by
    rw [G, Finset.sum_union dj]
  have third := L.trunc
  rw [M_eq, su] at third
  rw [← c, ← su]
  by_cases h2 : 2 ≤ (gaps T (lb x S f)).card
  · exact ⟨by omega, by have := L.two h2; omega, third⟩
  have h1 : (gaps T (lb x S f)).card = 1 := by have := Finset.card_pos.2 L.gaps_ne; omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
  obtain ⟨r1, r2⟩ := L.one hv
  rw [M_eq] at r1
  obtain ⟨w, sp⟩ := single_weak hU hf hS hv
  have mg : v ∈ (ties x T (f 0) \ S) ∪ (P x T (f 0)).filter fun v => Gp (ab f (x v)) := by
    rw [← G, hv]; exact Finset.mem_singleton_self v
  have hr : v ∈ rays T := (Finset.mem_filter.1 (hv ▸ Finset.mem_singleton_self v : v ∈ gaps T (lb x S f))).1
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg v hr
  have s := row_sum hf (hU.ne_zero v) (i := 0) (j := 1) (k := 2) (by unfold D3; decide)
  have n1 := ab_nonneg f (x v) 1; have n2 := ab_nonneg f (x v) 2
  have hP : v ∈ P x T (f 0) ∧ Gp (ab f (x v)) := by
    rcases Finset.mem_union.1 mg with q | q
    · exfalso
      have q : ab f (x v) 0 ^ 2 = 1 / 2 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 q).1).2
      have w1 := (oneW_iff _ (i := 1) (j := 0) (k := 2) (by unfold D3; decide)).1 (w 1)
      have w2 := (oneW_iff _ (i := 2) (j := 0) (k := 1) (by unfold D3; decide)).1 (w 2)
      have z : (1 - 2 * ab f (x v) 0 ^ 2) = 0 := by rw [q]; norm_num
      rw [z, zero_mul, Real.sqrt_zero] at w1 w2
      refine g3 (by rw [q]; norm_num) ?_
      nlinarith
    · exact Finset.mem_filter.1 q
  have ht1 : ab f (x v) 0 ^ 2 < 1 := (hP.2 0).trans (by norm_num)
  have low : ∀ i, √2 - 1 < ab f (x v) i := by
    intro i
    fin_cases i
    · obtain ⟨a, b⟩ := oneW_low hP.2 (i := 0) (j := 1) (k := 2) (by unfold D3; decide) (ab_nonneg _ _ _) s (w 0)
      exact a.lt_of_ne fun q => g3 ht1 (b q.symm)
    · exact (oneW_low hP.2 (i := 1) (j := 0) (k := 2) (by unfold D3; decide) (ab_nonneg _ _ _) (by linarith) (w 1)).1.lt_of_ne g4.symm
    · exact (oneW_low hP.2 (i := 2) (j := 0) (k := 1) (by unfold D3; decide) (ab_nonneg _ _ _) (by linarith) (w 2)).1.lt_of_ne g5.symm
  have hK : 0 < ((K x T (f 0) S).filter fun v => GoodW (ab f (x v))).card := by
    refine Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hP.1, fun t ht => ?_, r1, sp low⟩, hP.2, w⟩⟩
    exact r2 0 t (by rw [M_eq]; exact ht)
  refine ⟨by omega, ?_, third⟩
  rw [hv, Finset.sum_singleton, min_eq_left (by omega)]
  omega

/-- **062b, the theorem, for any admissible selection** (ties chosen freely, as long as no two selected rays are orthogonal). -/
theorem pole_general (hU : Islands.Uncolourable x T) {v : E} (hv : ‖v‖ = 1) (hS : Selection x T v S) :
    (2 ≤ (ties x T v \ S).card + ∑ u ∈ P x T v, A (ht x v u) + ∑ u ∈ K x T v S, B (ht x v u)) ∧
    (3 ≤ ∑ u ∈ ties x T v \ S, ((min 2 (r T u) : ℕ) : ℝ) + ∑ u ∈ P x T v, ((min 2 (r T u) : ℕ) : ℝ) * A (ht x v u) +
      ∑ u ∈ K x T v S, B (ht x v u)) ∧
    (((M T S).card + 2 : ℕ) ≤ ∑ u ∈ ties x T v \ S, ((min ((M T S).card + 2) (r T u) : ℕ) : ℝ) +
      ∑ u ∈ P x T v, ((min ((M T S).card + 2) (r T u) : ℕ) : ℝ) * A (ht x v u)) := by
  -- a frame with first axis `v`
  obtain ⟨bs, hbs⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E) (ι := Fin 3) (by simp)
    (v := fun _ => v) (s := {0}) (by
      refine ⟨fun _ => hv, fun i j h => absurd (Subtype.ext (i.2.trans j.2.symm)) h⟩)
  let e : Fin 3 → E := bs
  have he : Orthonormal ℝ e := bs.orthonormal
  have e0 : e 0 = v := hbs 0 rfl
  rw [← e0] at hS ⊢
  have gen : ∀ᵐ θ ∂circ, GenAll x T (spin e θ) := 
    ae_iff.2 (circ_ac ((genAll_countable (T := T) hU.ne_zero he).measure_zero volume))
  have key : ∀ (w : V → ℝ) (Q : Finset V) (c k : ℝ), (∀ᵐ θ ∂circ, k ≤ c + ∑ u ∈ (P x T (e 0)).filter (fun u => Gp (ab (spin e θ) (x u))), w u +
      (Q.filter fun u => GoodW (ab (spin e θ) (x u))).card) → k ≤ c + ∑ u ∈ P x T (e 0), w u * A (ht x (e 0) u) + ∑ u ∈ Q, B (ht x (e 0) u) := by
    intro w Q c k hk
    have a := average (μ := circ) ((P x T (e 0)).disjSum Q) (Sum.elim w fun _ => 1)
      (Sum.elim (fun u => {θ | Gp (ab (spin e θ) (x u))}) fun u => {θ | GoodW (ab (spin e θ) (x u))}) (by
        rintro (u | u) _
        · exact (spin_prob he (hU.ne_zero u) measurableSet_Gp).1
        · exact (spin_prob he (hU.ne_zero u) measurableSet_GoodW).1) (k - c) (by
        filter_upwards [hk] with θ hθ
        rw [sub_le_iff_le_add']
        refine hθ.trans (le_of_eq ?_)
        rw [Finset.sum_disjSum, add_assoc]
        simp only [Sum.elim_inl, Sum.elim_inr, one_mul]
        congr 2
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases q : Gp (ab (spin e θ) (x u)) <;> simp [Set.indicator, q]
        · rw [Finset.card_filter]; push_cast
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases q : GoodW (ab (spin e θ) (x u)) <;> simp [Set.indicator, q])
    rw [Finset.sum_disjSum, sub_le_iff_le_add'] at a
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul] at a
    refine a.trans (le_of_eq ?_)
    rw [add_assoc]
    congr 2
    · refine Finset.sum_congr rfl fun u _ => ?_
      congr 1; exact (spin_prob he (hU.ne_zero u) measurableSet_Gp).2
    · exact Finset.sum_congr rfl fun u _ => (spin_prob he (hU.ne_zero u) measurableSet_GoodW).2
  refine ⟨?_, ?_, ?_⟩
  · have := key (fun _ => 1) (K x T (e 0) S) (ties x T (e 0) \ S).card 2 (by
      filter_upwards [gen] with θ hθ
      have := (spin_pointwise hU (spin_on he θ) (S := S) hS hθ).1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast this)
    simpa only [one_mul] using this
  · refine key (fun u => ((min 2 (r T u) : ℕ) : ℝ)) (K x T (e 0) S) _ 3 ?_
    filter_upwards [gen] with θ hθ
    have := (spin_pointwise hU (spin_on he θ) (S := S) hS hθ).2.1
    exact_mod_cast this
  · have := key (fun u => ((min ((M T S).card + 2) (r T u) : ℕ) : ℝ)) ∅
      (∑ u ∈ ties x T (e 0) \ S, ((min ((M T S).card + 2) (r T u) : ℕ) : ℝ)) (((M T S).card + 2 : ℕ) : ℝ) (by
      filter_upwards [gen] with θ hθ
      have := (spin_pointwise hU (spin_on he θ) (S := S) hS hθ).2.2
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, add_zero]
      exact_mod_cast this)
    simpa only [Finset.sum_empty, add_zero] using this

/-- **The version keeping the phases, with closed arcs, at EVERY spin.** -/
theorem spin_all (hU : Islands.Uncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) (hS : Selection x T (e 0) S) (θ : ℝ) :
    (2 ≤ (ties x T (e 0) \ S).card + ((P x T (e 0)).filter fun v => ∀ i, ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2).card +
      ((K x T (e 0) S).filter fun v => (∀ i, ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2) ∧ ∀ i, OneW (ab (spin e θ) (x v)) i).card) ∧
    (3 ≤ ∑ v ∈ ties x T (e 0) \ S, min 2 (r T v) +
      ∑ v ∈ (P x T (e 0)).filter (fun v => ∀ i, ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2), min 2 (r T v) +
      ((K x T (e 0) S).filter fun v => (∀ i, ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2) ∧ ∀ i, OneW (ab (spin e θ) (x v)) i).card) ∧
    ((M T S).card + 2 ≤ ∑ v ∈ ties x T (e 0) \ S, min ((M T S).card + 2) (r T v) +
      ∑ v ∈ (P x T (e 0)).filter (fun v => ∀ i, ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2), min ((M T S).card + 2) (r T v)) := by
  have co : ∀ v, Continuous fun θ => ab (spin e θ) (x v) := fun v => by
    obtain ⟨-, φ, h⟩ := spin_cy he (hU.ne_zero v)
    rw [show (fun θ => ab (spin e θ) (x v)) = fun θ => cy (ab e (x v) 0) (θ - φ) from funext h]
    exact (cy_cont _).comp (continuous_id.sub continuous_const)
  let C1 : V → Set ℝ := fun v => {θ | ∀ i, ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2}
  let C2 : V → Set ℝ := fun v => {θ | ∀ i, OneW (ab (spin e θ) (x v)) i}
  have cl1 : ∀ v, IsClosed (C1 v) := fun v => by
    have : C1 v = ⋂ i, {θ | ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2} := by ext; simp [C1]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (((continuous_apply i).comp (co v)).pow 2) continuous_const
  have cl2 : ∀ v, IsClosed (C2 v) := fun v => by
    have : C2 v = ⋂ i, {θ | OneW (ab (spin e θ) (x v)) i} := by ext; simp [C2]
    rw [this]
    refine isClosed_iInter fun i => isClosed_le continuous_const ?_
    have : Continuous fun c : Fin 3 → ℝ => 2 * c i + √((1 - 2 * c (i + 1) ^ 2) * (1 - 2 * c (i + 2) ^ 2)) := by fun_prop
    exact this.comp (co v)
  have near : ∀ᶠ θ' in nhds θ, ∀ v ∈ rays T, (θ' ∈ C1 v → θ ∈ C1 v) ∧ (θ' ∈ C2 v → θ ∈ C2 v) := by
    refine (Filter.eventually_all_finset (rays T)).2 fun v _ => ?_
    have one : ∀ {C : Set ℝ}, IsClosed C → ∀ᶠ θ' in nhds θ, θ' ∈ C → θ ∈ C := fun {C} hC => by
      by_cases q : θ ∈ C
      · exact Filter.Eventually.of_forall fun _ _ => q
      · filter_upwards [hC.isOpen_compl.mem_nhds q] with θ' h h'; exact absurd h' h
    exact (one (cl1 v)).and (one (cl2 v))
  obtain ⟨U, hU1, hU2, hU3⟩ := eventually_nhds_iff.1 near
  have dn : Dense {θ | ¬GenAll x T (spin e θ)}ᶜ := (genAll_countable (T := T) hU.ne_zero he).dense_compl ℝ
  obtain ⟨θ', h1, h2⟩ := dn.exists_mem_open hU2 ⟨θ, hU3⟩
  have g : GenAll x T (spin e θ') := not_not.1 h1
  have N := hU1 θ' h2
  have pp := spin_pointwise hU (spin_on he θ') (S := S) hS g
  rw [show spin e θ' 0 = e 0 from rfl] at pp
  obtain ⟨p1, p2, p3⟩ := pp
  have PR : ∀ v ∈ P x T (e 0), v ∈ rays T := fun v hv => (Finset.mem_filter.1 hv).1
  have s1 : (P x T (e 0)).filter (fun v => Gp (ab (spin e θ') (x v))) ⊆
      (P x T (e 0)).filter fun v => ∀ i, ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2 := fun v hv => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨a, (N v (PR v a)).1 fun i => (b i).le⟩
  have s2 : (K x T (e 0) S).filter (fun v => GoodW (ab (spin e θ') (x v))) ⊆
      (K x T (e 0) S).filter fun v => (∀ i, ab (spin e θ) (x v) i ^ 2 ≤ 1 / 2) ∧ ∀ i, OneW (ab (spin e θ) (x v)) i := fun v hv => by
    obtain ⟨a, b, c⟩ := Finset.mem_filter.1 hv
    have R := PR v (Finset.mem_filter.1 a).1
    exact Finset.mem_filter.2 ⟨a, (N v R).1 fun i => (b i).le, (N v R).2 c⟩
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  refine ⟨?_, ?_, ?_⟩
  · refine p1.trans ?_; gcongr
  · refine p2.trans ?_; gcongr
  · refine p3.trans ?_; gcongr

/-! ### The tie pairs -/

/-- Two rays at 45 degrees from the pole and orthogonal to the same ray at 45 degrees lie on one line. -/
lemma partner {v u w w' : E} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) (tu : ⟪u, v⟫_ℝ ^ 2 = 1 / 2)
    (tw : ⟪w, v⟫_ℝ ^ 2 = 1 / 2) (tw' : ⟪w', v⟫_ℝ ^ 2 = 1 / 2) (o : ⟪u, w⟫_ℝ = 0) (o' : ⟪u, w'⟫_ℝ = 0) : ∃ s : ℝ, w' = s • w := by
  have k : ∀ {w : E}, ‖w‖ = 1 → ⟪w, v⟫_ℝ ^ 2 = 1 / 2 → ⟪u, w⟫_ℝ = 0 → v = ⟪u, v⟫_ℝ • u + ⟪w, v⟫_ℝ • w := by
    intro w hw tw o
    have n : ‖v - (⟪u, v⟫_ℝ • u + ⟪w, v⟫_ℝ • w)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have o2 : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, o, o2]
      simp only [real_inner_self_eq_norm_sq, hv, hu, hw, real_inner_comm u v, real_inner_comm w v]
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 n))
  have e1 := k hw tw o
  have e2 := k hw' tw' o'
  have e3 : ⟪w', v⟫_ℝ • w' = ⟪w, v⟫_ℝ • w := add_left_cancel (e2.symm.trans e1)
  have n0 : ⟪w', v⟫_ℝ ≠ 0 := fun q => by rw [q] at tw'; norm_num at tw'
  refine ⟨(⟪w', v⟫_ℝ)⁻¹ * ⟪w, v⟫_ℝ, ?_⟩
  rw [mul_smul, ← e3, smul_smul, inv_mul_cancel₀ n0, one_smul]

lemma ht_sq (x : V → E) (v : E) (u : V) : ht x v u ^ 2 = ⟪nz (x u), v⟫_ℝ ^ 2 := by
  unfold ht nz; rw [real_inner_smul_left, div_pow, sq_abs]; ring

/-- With the selection of the text there are `D` unselected ties. -/
lemma card_unselected (hx : BowTies.IsRays x) {v : E} (hv : ‖v‖ = 1) (hS : TextSelection x T v S) : (ties x T v \ S).card = D x T v := by
  have q : ∀ u, ∃ w, u ∈ ties x T v \ S → w ∈ ties x T v ∧ w ∈ S ∧ (orthGraph x).Adj u w := fun u => by
    by_cases h : u ∈ ties x T v \ S
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
      obtain ⟨w, h⟩ := hS.full u h1 h2; exact ⟨w, fun _ => h⟩
    · exact ⟨u, fun k => absurd k h⟩
  choose w hw using q
  unfold D
  refine Finset.card_bij (fun u _ => {u, w u}) (fun u hu => ?_) (fun u hu u' hu' h => ?_) fun p hp => ?_
  · obtain ⟨h1, h2, h3⟩ := hw u hu
    have o := h3.2
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair h3.1⟩, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact (Finset.mem_sdiff.1 hu).1
      · rw [Finset.mem_singleton.1 ha]; exact h1
    · intro a ha b hb ab'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl ab'
      · exact o
      · rw [real_inner_comm]; exact o
      · exact absurd rfl ab'
  · have : u ∈ ({u', w u'} : Finset V) := h ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with q | q
    · exact q
    · rw [Finset.mem_singleton] at q
      exact absurd (q ▸ (hw u' hu').2.1) (Finset.mem_sdiff.1 hu).2
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h1
    obtain ⟨a, c, ac, rfl⟩ := Finset.card_eq_two.1 h4
    have ta := h3 (Finset.mem_insert_self a {c})
    have tc := h3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have o := h2 a (Finset.mem_insert_self a {c}) c (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)) ac
    -- the unselected one of a pair determines the other one
    have go : ∀ a c, a ≠ c → a ∈ ties x T v → c ∈ ties x T v → ⟪x a, x c⟫_ℝ = 0 → a ∉ S → w a = c := by
      intro a c ac ta tc o n
      obtain ⟨k1, k2, k3⟩ := hw a (Finset.mem_sdiff.2 ⟨ta, n⟩)
      by_contra ne
      have T' : ∀ {u}, u ∈ ties x T v → ⟪nz (x u), v⟫_ℝ ^ 2 = 1 / 2 := fun h => by rw [← ht_sq]; exact (Finset.mem_filter.1 h).2
      obtain ⟨s, hs⟩ := partner hv (nz_norm (hx.ne_zero a)) (nz_norm (hx.ne_zero c)) (nz_norm (hx.ne_zero (w a))) (T' ta) (T' tc) (T' k1)
        (nz_orth o) (nz_orth k3.2)
      refine hx.not_parallel c (w a) (Ne.symm ne) (‖x (w a)‖ * (s * ‖x c‖⁻¹)) ?_
      have n0 : ‖x (w a)‖ ≠ 0 := norm_ne_zero_iff.2 (hx.ne_zero _)
      unfold nz at hs
      rw [mul_smul, mul_smul, ← hs, smul_smul, mul_inv_cancel₀ n0, one_smul]
    by_cases aS : a ∈ S
    · have cS : c ∉ S := fun cS => hS.indep a aS c cS ⟨ac, o⟩
      exact ⟨c, Finset.mem_sdiff.2 ⟨tc, cS⟩, by rw [go c a ac.symm tc ta (by rw [real_inner_comm]; exact o) cS, Finset.pair_comm]⟩
    · exact ⟨a, Finset.mem_sdiff.2 ⟨ta, aS⟩, by rw [go a c ac ta tc o aS]⟩

/-- No two orthogonal members. -/
def NoAdj (x : V → E) (S : Finset V) : Prop := ∀ u ∈ S, ∀ w ∈ S, ¬(orthGraph x).Adj u w

/-- For every pole there is a selection as in the text. -/
theorem exists_selection (h0 : ∀ v, x v ≠ 0) {v : E} (hv : ‖v‖ = 1) : ∃ S, TextSelection x T v S := by
  let nr : Finset V := {u ∈ rays T | 1 / 2 < ht x v u ^ 2}
  have sm : ∀ {u w}, (orthGraph x).Adj u w → ht x v u ^ 2 + ht x v w ^ 2 ≤ 1 := fun {u w} a => by
    have := StarBases.bessel_two (nz (x u)) (nz (x w)) (nz_norm (h0 u)) (nz_norm (h0 w)) (nz_orth a.2) v
    rw [hv, real_inner_comm, real_inner_comm (nz (x w))] at this
    rw [ht_sq, ht_sq]; simpa using this
  let F := (ties x T v).powerset.filter fun S => NoAdj x S
  obtain ⟨Z, hZ, mZ⟩ := F.exists_max_image Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp [NoAdj]⟩⟩
  obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hZ
  rw [Finset.mem_powerset] at z1
  have tz : ∀ {u}, u ∈ ties x T v → ht x v u ^ 2 = 1 / 2 := fun h => (Finset.mem_filter.1 h).2
  have nz' : ∀ {u}, u ∈ nr → 1 / 2 < ht x v u ^ 2 := fun h => (Finset.mem_filter.1 h).2
  refine ⟨nr ∪ Z, ⟨⟨fun u hu => ?_, fun u hu w hw a => ?_, fun u hu h => ?_, fun u hu => ?_⟩, fun u hu n => ?_⟩⟩
  · rcases Finset.mem_union.1 hu with h | h
    · exact (Finset.mem_filter.1 h).1
    · exact (Finset.mem_filter.1 (z1 h)).1
  · have := sm a
    rcases Finset.mem_union.1 hu with h | h <;> rcases Finset.mem_union.1 hw with k | k
    · have := nz' h; have := nz' k; linarith
    · have := nz' h; have := tz (z1 k); linarith
    · have := tz (z1 h); have := nz' k; linarith
    · exact z2 u h w k a
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
  · rcases Finset.mem_union.1 hu with h | h
    · exact (nz' h).le
    · exact (tz (z1 h)).ge
  · by_contra q
    push Not at q
    have nZ : u ∉ Z := fun h => n (Finset.mem_union_right _ h)
    have : insert u Z ∈ F := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hu z1), fun a ha b hb ad => ?_⟩
      rcases Finset.mem_insert.1 ha with ea | ha' <;> rcases Finset.mem_insert.1 hb with eb | hb'
      · exact ad.1 (ea.trans eb.symm)
      · exact q b (z1 hb') (Finset.mem_union_right _ hb') (ea ▸ ad)
      · exact q a (z1 ha') (Finset.mem_union_right _ ha') (eb ▸ ad.symm)
      · exact z2 a ha' b hb' ad
    have := mZ _ this
    rw [Finset.card_insert_of_notMem nZ] at this
    omega

/-- **062b, the theorem**, (1), (2), (3) with `D` and `J` as in the text. -/
theorem pole (hx : BowTies.IsRays x) (hU : Islands.Uncolourable x T) {v : E} (hv : ‖v‖ = 1) (hS : TextSelection x T v S) :
    (2 ≤ D x T v + ∑ u ∈ P x T v, A (ht x v u) + ∑ u ∈ K x T v S, B (ht x v u)) ∧
    (3 ≤ ∑ u ∈ ties x T v \ S, ((min 2 (r T u) : ℕ) : ℝ) + ∑ u ∈ P x T v, ((min 2 (r T u) : ℕ) : ℝ) * A (ht x v u) +
      ∑ u ∈ K x T v S, B (ht x v u)) ∧
    (((M T S).card + 2 : ℕ) ≤ ∑ u ∈ ties x T v \ S, ((min ((M T S).card + 2) (r T u) : ℕ) : ℝ) +
      ∑ u ∈ P x T v, ((min ((M T S).card + 2) (r T u) : ℕ) : ℝ) * A (ht x v u)) := by
  rw [← card_unselected hx hv hS]; exact pole_general hU hv hS.toSelection

/-- `M` is not empty, and `K` has at most three members; at most one if two bases are missed (rays on different lines); none if two
missed bases are disjoint. -/
theorem K_small (hU : Islands.Uncolourable x T) {v : E} (hS : Selection x T v S) :
    1 ≤ (M T S).card ∧ (K x T v S).card ≤ 3 ∧ (BowTies.IsRays x → 2 ≤ (M T S).card → (K x T v S).card ≤ 1) ∧
      ((∃ t ∈ M T S, ∃ t' ∈ M T S, Disjoint t t') → K x T v S = ∅) := by
  obtain ⟨t, ht, k⟩ := hU.uncol ↑S fun u hu w hw => hS.indep u hu w hw
  have tM : t ∈ M T S := Finset.mem_filter.2 ⟨ht, Finset.disjoint_left.2 k⟩
  have sub : ∀ s ∈ M T S, K x T v S ⊆ s := fun s hs u hu => (Finset.mem_filter.1 hu).2.1 s hs
  refine ⟨Finset.card_pos.2 ⟨t, tM⟩, (Finset.card_le_card (sub t tM)).trans (hU.triples t ht).card_eq.le, fun hx m2 => ?_, ?_⟩
  · obtain ⟨s, hs, s', hs', ne⟩ := Finset.one_lt_card.1 m2
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra ab'
    have q := hU.triples s (Finset.mem_filter.1 hs).1
    have q' := hU.triples s' (Finset.mem_filter.1 hs').1
    -- the third ray of a base is determined by two of them
    have ex : ∀ s : Finset V, (orthGraph x).IsNClique 3 s → a ∈ s → b ∈ s → ∃ d, d ≠ a ∧ d ≠ b ∧ s = {a, b, d} := by
      intro s q as bs
      have c : ((s.erase a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm ab', bs⟩), Finset.card_erase_of_mem as, q.card_eq]
      obtain ⟨d, hd⟩ := Finset.card_eq_one.1 c
      have md : d ∈ (s.erase a).erase b := hd ▸ Finset.mem_singleton_self d
      simp only [Finset.mem_erase] at md
      refine ⟨d, md.2.1, md.1, ?_⟩
      rw [← hd, Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm ab', bs⟩), Finset.insert_erase as]
    obtain ⟨d, d1, d2, rfl⟩ := ex s q (sub s hs ha) (sub s hs hb)
    obtain ⟨d', d3, d4, rfl⟩ := ex s' q' (sub s' hs' ha) (sub s' hs' hb)
    have dd : d ≠ d' := fun h => ne (by rw [h])
    have o1 := (q.isClique (by simp) (by simp) d1 : (orthGraph x).Adj d a).2
    have o2 := (q.isClique (by simp) (by simp) d2 : (orthGraph x).Adj d b).2
    have o3 := (q'.isClique (by simp) (by simp) d3 : (orthGraph x).Adj d' a).2
    have o4 := (q'.isClique (by simp) (by simp) d4 : (orthGraph x).Adj d' b).2
    have o5 := (q.isClique (by simp) (by simp) ab' : (orthGraph x).Adj a b).2
    have tr : Tri ![x a, x b, x d] := by
      have c : ∀ {p q : E}, ⟪p, q⟫_ℝ = 0 → ⟪q, p⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
      refine ⟨fun i => by fin_cases i <;> exact hx.ne_zero _, fun i j ij => ?_⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact o5 | exact c o5 | exact o1 | exact c o1 | exact o2 | exact c o2
    let bb := OrthonormalBasis.mk tr.on (tr.on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
    have ex := bb.sum_repr' (x d')
    have b0 : ∀ i, bb i = nz (![x a, x b, x d] i) := fun i => by simp [bb]
    rw [Fin.sum_univ_three, b0, b0, b0] at ex
    have z1 : ⟪nz (x a), x d'⟫_ℝ = 0 := by unfold nz; rw [real_inner_smul_left, real_inner_comm, o3, mul_zero]
    have z2 : ⟪nz (x b), x d'⟫_ℝ = 0 := by unfold nz; rw [real_inner_smul_left, real_inner_comm, o4, mul_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, z1, z2, zero_smul,
      zero_add] at ex
    refine hx.not_parallel d d' dd (⟪nz (x d), x d'⟫_ℝ * ‖x d‖⁻¹) ?_
    rw [mul_smul]; exact ex.symm
  · rintro ⟨s, hs, s', hs', dj⟩
    exact Finset.eq_empty_iff_forall_notMem.2 fun u hu => Finset.disjoint_left.1 dj (sub s hs hu) (sub s' hs' hu)

end system

end FrameCover
