import RestoredHoles.Statement

/-!
# Restoring (062d §3)
-/

open MeasureTheory Finset TriangleRules FrameCover SeventyTwo HoleLimits
open scoped InnerProductSpace ENNReal
namespace RestoredHoles

theorem coo_smul (e : Fin 3 → E) (k : ℝ) (y : E) : coo e (k • y) = fun i => k * coo e y i := by
  ext i; unfold coo; rw [real_inner_smul_left]

theorem coo_cont (y : E) (i : Fin 3) : Continuous fun e : Fin 3 → E => coo e y i := by unfold coo; fun_prop

theorem mx_cont : Continuous mx := by unfold mx; fun_prop

theorem meas_Evt (X Y N : E) (a b : ℝ) : MeasurableSet (Evt X Y N a b) := by
  have c := fun y i => (coo_cont y i).measurable
  have ca := fun y i => (coo_cont y i).abs.measurable
  have mb : ∀ y z : E, MeasurableSet {e : Fin 3 → E | Beats (coo e y) (coo e z)} := fun y z => by
    have hm : Measurable fun e : Fin 3 → E => (coo e y, coo e z) := by unfold coo; fun_prop
    exact hm meas_beats
  have small : ∀ y i, MeasurableSet {e : Fin 3 → E | ∀ j, j ≠ i → |coo e y j| < |coo e y i|} := fun y i => by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun j => ?_
    by_cases h : j = i
    · simp [h]
    · simpa [h] using measurableSet_lt (ca y j) (ca y i)
  unfold Evt
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter (MeasurableSet.inter
    (mb _ _) (mb _ _)) ?_))
  · exact small X i
  · exact small Y i
  · exact measurableSet_lt measurable_const ((c X i).mul (c N i))
  · exact measurableSet_lt measurable_const ((c Y i).mul (c N i))
  · refine IsOpen.measurableSet (isOpen_iff_mem_nhds.2 fun e he => ?_)
    have co : Continuous fun z : (Fin 3 → E) × ℝ => coo z.1 (Real.cos z.2 • Y + Real.sin z.2 • N) := by unfold coo; fun_prop
    have op : IsOpen {z : (Fin 3 → E) × ℝ | |coo z.1 (Real.cos z.2 • Y + Real.sin z.2 • N) i| < mx (coo z.1 (Real.cos z.2 • Y + Real.sin z.2 • N))} :=
      isOpen_lt ((continuous_apply i).comp co).abs (mx_cont.comp co)
    exact isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => op.mem_nhds (he t ht)

/-- Turning everything by an isometry. -/
theorem Evt_map (S : E ≃ₗᵢ[ℝ] E) (X Y N : E) (a b : ℝ) (e : Fin 3 → E) : (fun i => S (e i)) ∈ Evt (S X) (S Y) (S N) a b ↔ e ∈ Evt X Y N a b := by
  have h : ∀ y, coo (fun i => S (e i)) (S y) = coo e y := fun y => by ext i; exact S.inner_map_map _ _
  have h2 : ∀ (p q : ℝ) (y z : E), p • S y + q • S z = S (p • y + q • z) := fun p q y z => by simp
  simp only [Evt, Set.mem_ofPred_eq, h2, h]

theorem Evt_neg (X Y N : E) (a b : ℝ) : Evt (-X) (-Y) (-N) a b = Evt X Y N a b := by
  have h : ∀ e (y : E), coo e (-y) = fun i => -coo e y i := fun e y => by ext i; exact inner_neg_left _ _
  have h2 : ∀ (p q : ℝ) (y z : E), p • -y + q • -z = -(p • y + q • z) := fun p q y z => by simp; abel
  have hm : ∀ c : Fin 3 → ℝ, mx (fun i => -c i) = mx c := fun c => by simp [mx]
  have hn : ∀ c : Fin 3 → ℝ, nn (fun i => -c i) = nn c := fun c => by simp [nn]
  ext e
  simp only [Evt, Set.mem_ofPred_eq, h2, h, Beats, hm, hn, abs_neg, neg_mul_neg]

theorem ax_orth : Orthonormal ℝ (ax : Fin 3 → E) := by
  have : (ax : Fin 3 → E) = EuclideanSpace.basisFun (Fin 3) ℝ := by ext i j; simp [ax]
  rw [this]; exact OrthonormalBasis.orthonormal _

/-- **The chance of the event is the same for all perpendicular unit vectors.** -/
theorem chance_eq {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) {X Y N : E} (o : Orthonormal ℝ ![X, Y, N]) (a b : ℝ) :
    μ (Evt X Y N a b) = μ (Evt (ax 0) (ax 1) (ax 2) a b) := by
  have mk : ∀ {f : Fin 3 → E} (o' : Orthonormal ℝ f), ∃ bs : OrthonormalBasis (Fin 3) ℝ E, ⇑bs = f := fun {f} o' =>
    ⟨OrthonormalBasis.mk o' (o'.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge, OrthonormalBasis.coe_mk _ _⟩
  obtain ⟨B, hB⟩ := mk ax_orth
  obtain ⟨C, hC⟩ := mk o
  let S := B.equiv C (Equiv.refl _)
  have hS : ∀ i, S (ax i) = ![X, Y, N] i := fun i => by
    rw [← hB, ← hC]; simp [S, OrthonormalBasis.equiv]
  have key : ∀ R : E ≃ₗᵢ[ℝ] E, LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = 1 →
      μ (Evt (R (ax 0)) (R (ax 1)) (R (ax 2)) a b) = μ (Evt (ax 0) (ax 1) (ax 2) a b) := by
    intro R d
    have mm : Measurable fun (e : Fin 3 → E) i => R (e i) := measurable_pi_iff.2 fun i => R.continuous.measurable.comp (measurable_pi_apply i)
    conv_lhs => rw [← hμ.invariant R d]
    rw [Measure.map_apply mm (meas_Evt _ _ _ _ _)]
    congr 1; ext e; exact Evt_map R _ _ _ a b e
  have dS : LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∨ LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
    have h := B.toBasis.det_comp (S.toLinearEquiv : E →ₗ[ℝ] E) B.toBasis
    rw [Module.Basis.det_self, mul_one] at h
    have h' : ((S.toLinearEquiv : E →ₗ[ℝ] E) ∘ B.toBasis : Fin 3 → E) = C := by
      ext1 i; simp [S, OrthonormalBasis.equiv]
    rw [h'] at h
    rw [← h]; exact B.det_to_matrix_orthonormalBasis_real C
  rcases dS with d | d
  · have := key S d
    rw [hS, hS, hS] at this; exact this
  · have := key (S.trans (LinearIsometryEquiv.neg ℝ)) (by
      have e : ((S.trans (LinearIsometryEquiv.neg ℝ)).toLinearEquiv : E →ₗ[ℝ] E) = (-1 : ℝ) • (S.toLinearEquiv : E →ₗ[ℝ] E) := by
        ext v; simp
      rw [e, LinearMap.det_smul, d]; norm_num)
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg, hS] at this
    have e := Evt_neg X Y N a b
    rw [← e]; exact this

variable {V : Type} [Fintype V] {x : V → E}

/-- Perpendicular rays with a common label. -/
def Conf (x : V → E) (e : Fin 3 → E) (v w : V) : Prop :=
  (orthGraph x).Adj v w ∧ ∃ i, |coo e (x v) i| = mx (coo e (x v)) ∧ |coo e (x w) i| = mx (coo e (x w))

/-- **Restored**: erased, with one conflict only, which is erased by a third ray. -/
def Res (x : V → E) (e : Fin 3 → E) (v : V) : Prop :=
  e ∈ Er x v ∧ ∃ y, Conf x e v y ∧ (∀ w, Conf x e v w → w = y) ∧ ∃ z, z ≠ v ∧ (orthGraph x).Adj y z ∧ Beats (coo e (x z)) (coo e (x y))

theorem Conf.symm {e : Fin 3 → E} {v w : V} (h : Conf x e v w) : Conf x e w v := ⟨h.1.symm, h.2.imp fun _ k => ⟨k.2, k.1⟩⟩

open Classical in
/-- **All restorations work at the same time**, in every frame, ties included. -/
theorem holes (x : V → E) (e : Fin 3 → E) : Holes x (univ.filter fun v => e ∈ Er x v ∧ ¬Res x e v) := by
  choose lab hlab using fun v => ex_mx (coo e (x v))
  refine ⟨lab, fun v w hv hw hvw he => ?_⟩
  have cf : Conf x e v w := ⟨hvw, lab v, (hlab v).symm, by rw [he]; exact (hlab w).symm⟩
  have key : ∀ {v w}, Conf x e v w → Res x e v → e ∈ Er x w ∧ ¬Res x e w := by
    rintro v w c ⟨-, y, -, h2, z, zv, yz, bz⟩
    obtain rfl := h2 w c
    refine ⟨⟨z, yz, bz⟩, ?_⟩
    rintro ⟨-, y', -, h3, -⟩
    obtain ⟨i, k1, k2⟩ := bz.1
    exact zv ((h3 z ⟨yz, i, k1, k2⟩).trans (h3 v c.symm).symm)
  have n : ∀ {v}, v ∉ (univ.filter fun v => e ∈ Er x v ∧ ¬Res x e v) → e ∈ Er x v → Res x e v := fun h k => by
    by_contra c; exact h (mem_filter.2 ⟨mem_univ _, k, c⟩)
  by_cases rv : Res x e v
  · exact hw (mem_filter.2 ⟨mem_univ _, key cf rv⟩)
  by_cases rw' : Res x e w
  · exact hv (mem_filter.2 ⟨mem_univ _, key cf.symm rw'⟩)
  obtain ⟨-, i, h1, h2⟩ := cf
  rcases le_total (nn (coo e (x w)) * mx (coo e (x v))) (nn (coo e (x v)) * mx (coo e (x w))) with h | h
  · exact rv (n hv ⟨w, hvw, ⟨i, h1, h2⟩, h⟩)
  · exact rw' (n hw ⟨v, hvw.symm, ⟨i, h2, h1⟩, h⟩)

open Classical in
/-- **The mean with restorations**: if two holes never suffice, then the chances of any events `Ev c` that restore the ray `ray c`, and
exclude each other for the same ray, sum with 3 to at most the mean number of erased rays. -/
theorem mean_restored {μ : Measure (Fin 3 → E)} (hμ : Uniform μ) (no : ¬HolesSuffice x 2) {κ : Type} (C : Finset κ) (ray : κ → V)
    (Ev : κ → Set (Fin 3 → E)) (mE : ∀ c ∈ C, MeasurableSet (Ev c)) (h1 : ∀ c ∈ C, ∀ e ∈ Ev c, Res x e (ray c))
    (h2 : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ray c = ray c' → ∀ e, e ∈ Ev c → e ∉ Ev c') :
    3 + ∑ c ∈ C, μ (Ev c) ≤ ∑ v, μ (Er x v) := by
  have := hμ.prob
  have e1 : ∑ v, μ (Er x v) = ∫⁻ e, ∑ v, (Er x v).indicator 1 e ∂μ := by
    rw [lintegral_finsetSum _ fun v _ => measurable_one.indicator (meas_Er x v)]
    exact sum_congr rfl fun v _ => (lintegral_indicator_one (meas_Er x v)).symm
  have e2 : 3 + ∑ c ∈ C, μ (Ev c) = ∫⁻ e, (3 + ∑ c ∈ C, (Ev c).indicator 1 e) ∂μ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun c hc => measurable_one.indicator (mE c hc)]
    congr 1
    exact sum_congr rfl fun c hc => (lintegral_indicator_one (mE c hc)).symm
  rw [e1, e2]
  refine lintegral_mono fun e => ?_
  have i1 : ∑ v, (Er x v).indicator (1 : (Fin 3 → E) → ℝ≥0∞) e = ((univ.filter fun v => e ∈ Er x v).card : ℝ≥0∞) := by
    rw [card_filter]; push_cast; exact sum_congr rfl fun v _ => by simp [Set.indicator]
  have i2 : ∑ c ∈ C, (Ev c).indicator (1 : (Fin 3 → E) → ℝ≥0∞) e = ((C.filter fun c => e ∈ Ev c).card : ℝ≥0∞) := by
    rw [card_filter]; push_cast; exact sum_congr rfl fun v _ => by simp [Set.indicator]
  rw [i1, i2]
  have a1 : (C.filter fun c => e ∈ Ev c).card ≤ (univ.filter fun v => e ∈ Er x v ∧ Res x e v).card := by
    refine card_le_card_of_injOn ray (fun c hc => ?_) fun c hc c' hc' h => ?_
    · obtain ⟨k1, k2⟩ := mem_filter.1 hc
      have := h1 c k1 e k2
      exact mem_filter.2 ⟨mem_univ _, this.1, this⟩
    · obtain ⟨k1, k2⟩ := mem_filter.1 hc
      obtain ⟨k3, k4⟩ := mem_filter.1 hc'
      by_contra n
      exact h2 c k1 c' k3 n h e k2 k4
  have a2 : 3 ≤ (univ.filter fun v => e ∈ Er x v ∧ ¬Res x e v).card := by
    by_contra lt; exact no ⟨_, by omega, holes x e⟩
  have a3 := card_filter_add_card_filter_not (s := univ.filter fun v => e ∈ Er x v) (fun v => Res x e v)
  rw [filter_filter, filter_filter] at a3
  have : 3 + (C.filter fun c => e ∈ Ev c).card ≤ (univ.filter fun v => e ∈ Er x v).card := by omega
  have := (Nat.cast_le (α := ℝ≥0∞)).2 this
  push_cast at this; exact this

/-- The event restores, if the gaps are as described. -/
theorem res_of_Evt {v y : V} (vy : (orthGraph x).Adj v y) {X Y N : E} {a b : ℝ} {r s : ℝ} (r0 : r ≠ 0) (s0 : s ≠ 0) (hX : x v = r • X)
    (hY : x y = s • Y) {z : V} (zv : z ≠ v) (yz : (orthGraph x).Adj y z) {k : ℝ} (k0 : k ≠ 0) (hz : x z = k • (Real.cos b • X + Real.sin b • N))
    (oth : ∀ w, (orthGraph x).Adj v w → w ≠ y → ∃ t ∈ Set.Icc a (Real.pi - Real.pi / 18), ∃ k : ℝ, k ≠ 0 ∧ x w = k • (Real.cos t • Y + Real.sin t • N))
    {e : Fin 3 → E} (he : e ∈ Evt X Y N a b) : Res x e v ∧ ∀ w, Conf x e v w → w = y := by
  obtain ⟨i, ⟨h1, h2⟩, -, ⟨h3, h4⟩, h5⟩ := he
  have mX : mx (coo e X) = |coo e X i| := mx_eq fun j => by
    by_cases h : j = i
    · rw [h]
    · exact (h1 j h).le
  have mY : mx (coo e Y) = |coo e Y i| := mx_eq fun j => by
    by_cases h : j = i
    · rw [h]
    · exact (h2 j h).le
  have bt : ∀ {y z : E} {k l : ℝ}, k ≠ 0 → l ≠ 0 → Beats (coo e y) (coo e z) → Beats (coo e (k • y)) (coo e (l • z)) := by
    intro y z k l k0 l0 h
    have l1 := abs_pos.2 l0
    rw [coo_smul, coo_smul, beats_smul k0]
    obtain ⟨⟨j, j1, j2⟩, j3⟩ := h
    refine ⟨⟨j, by rw [mx_smul, abs_mul, j1], j2⟩, ?_⟩
    rw [mx_smul, nn_smul]
    have := mul_le_mul_of_nonneg_left j3 l1.le
    linarith
  have only : ∀ w, Conf x e v w → w = y := by
    rintro w ⟨vw, j, j1, j2⟩
    by_contra n
    obtain ⟨t, ht, k, k0, hw⟩ := oth w vw n
    have ij : j = i := by
      by_contra n'
      have := h1 j n'
      rw [hX, coo_smul, mx_smul, abs_mul, mX] at j1
      have := mul_left_cancel₀ (abs_pos.2 r0).ne' j1
      linarith
    rw [hw, coo_smul, mx_smul, abs_mul, ij] at j2
    have := mul_left_cancel₀ (abs_pos.2 k0).ne' j2
    linarith [h5 t ht]
  have b1 : Beats (coo e (x y)) (coo e (x v)) := by rw [hX, hY]; exact bt s0 r0 h3
  refine ⟨⟨⟨y, vy, b1⟩, y, ⟨vy, b1.1⟩, only, z, zv, yz, ?_⟩, only⟩
  rw [hz, hY]; exact bt k0 s0 h4

/-- With the same third vector the events for different signs exclude each other. -/
theorem sign_excl {X Y N X' Y' : E} {a b a' b' : ℝ} {e : Fin 3 → E} (h : e ∈ Evt X Y N a b) (h' : e ∈ Evt X' Y' N a' b')
    (c : X' = -X ∧ (Y' = Y ∨ Y' = -Y) ∨ (X' = X ∨ X' = -X) ∧ Y' = -Y) : False := by
  obtain ⟨i, ⟨h1, -⟩, ⟨h3, h4⟩, -⟩ := h
  obtain ⟨j, ⟨k1, -⟩, ⟨k3, k4⟩, -⟩ := h'
  have ng : ∀ (y : E) i, coo e (-y) i = -coo e y i := fun y i => inner_neg_left _ _
  have ij : j = i := by
    by_contra n
    have a1 := h1 j n
    have a2 := k1 i (Ne.symm n)
    rcases c with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩
    · rw [ng, ng, abs_neg, abs_neg] at a2; linarith
    · linarith
    · rw [ng, ng, abs_neg, abs_neg] at a2; linarith
  subst ij
  rcases c with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · rw [ng] at k3; linarith
  · rw [ng] at k4; linarith

end RestoredHoles
