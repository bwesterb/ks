import TwoBaseMatrix.Statement
import FourAngles.Conic

/-! # The fact about two quadratic forms (057zzz, section 2) -/

open scoped Matrix
open Topology

namespace TwoBaseMatrix

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}

theorem posDef_iff (hA : A.IsSymm) : A.PosDef ↔ ∀ v, v ≠ 0 → 0 < form A v := by
  constructor
  · intro h v hv; simpa [form] using h.dotProduct_mulVec_pos hv
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun {v} hv => by simpa [form] using h v hv
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

theorem form_add (A B : Matrix ι ι ℝ) (k : ℝ) (v : ι → ℝ) : form (A + k • B) v = form A v + k * form B v := by
  simp only [form, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem form_smul (A : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) : form A (c • v) = c ^ 2 * form A v := by
  simp only [form, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

theorem form_neg (A : Matrix ι ι ℝ) (v : ι → ℝ) : form (-A) v = -form A v := by simp [form, Matrix.neg_mulVec]

theorem form_comb (hA : A.IsSymm) (v w : ι → ℝ) (a b : ℝ) :
    form A (a • v + b • w) = a ^ 2 * form A v + 2 * (a * b) * (v ⬝ᵥ A *ᵥ w) + b ^ 2 * form A w := by
  have e : w ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ w := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  simp only [form, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, e]
  ring

theorem form_cont : Continuous fun z : Matrix ι ι ℝ × (ι → ℝ) => form z.1 z.2 := by
  unfold form; exact continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)

theorem form_cont' (A : Matrix ι ι ℝ) : Continuous (form A) := form_cont.comp (Continuous.prodMk_right A)

theorem dot_pos {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hv (dotProduct_self_eq_zero.1 h.symm)

theorem sphere_ne {v : ι → ℝ} (hv : v ∈ sphere ι) : v ≠ 0 := by rintro rfl; simp [sphere] at hv

theorem sphere_compact : IsCompact (sphere ι) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨1, fun v hv => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩)
  have h1 : v i * v i ≤ v ⬝ᵥ v := Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [show v ⬝ᵥ v = 1 from hv] at h1
  rw [Real.norm_eq_abs]; exact abs_le_one_iff_mul_self_le_one.2 h1

/-- Every nonzero vector is a positive multiple of a unit vector. -/
theorem to_sphere {v : ι → ℝ} (hv : v ≠ 0) : ∃ c : ℝ, 0 < c ∧ c • v ∈ sphere ι := by
  have h := dot_pos hv
  refine ⟨(√(v ⬝ᵥ v))⁻¹, inv_pos.2 (Real.sqrt_pos.2 h), ?_⟩
  show _ ⬝ᵥ _ = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- `v` is a unit vector where the form is least. -/
def IsLeast' (A : Matrix ι ι ℝ) (v : ι → ℝ) : Prop := v ∈ sphere ι ∧ ∀ w ∈ sphere ι, form A v ≤ form A w

theorem exists_least [Nonempty ι] (A : Matrix ι ι ℝ) : ∃ v, IsLeast' A v := by
  classical
  have : (sphere ι).Nonempty := ⟨Pi.single (Classical.arbitrary ι) 1, by simp [sphere]⟩
  obtain ⟨v, hv, h⟩ := sphere_compact.exists_isMinOn this (form_cont' A).continuousOn
  exact ⟨v, hv, fun w hw => h hw⟩

theorem IsLeast'.eq {v : ι → ℝ} (h : IsLeast' A v) : least A = form A v :=
  IsLeast.csInf_eq ⟨⟨v, h.1, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact h.2 w hw⟩

theorem IsLeast'.le {v : ι → ℝ} (h : IsLeast' A v) (w : ι → ℝ) : form A v * (w ⬝ᵥ w) ≤ form A w := by
  by_cases hw : w = 0
  · subst hw; simp [form]
  obtain ⟨c, c0, hc⟩ := to_sphere hw
  have h1 := h.2 _ hc
  have h2 : c ^ 2 * (w ⬝ᵥ w) = 1 := by
    have : (c • w) ⬝ᵥ (c • w) = 1 := hc
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this; linarith
  rw [form_smul] at h1
  have h3 : 0 < c ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  calc c ^ 2 * (form A v * (w ⬝ᵥ w)) = form A v * (c ^ 2 * (w ⬝ᵥ w)) := by ring
    _ ≤ _ := by rw [h2, mul_one]; exact h1

/-- **`least A` is the smallest eigenvalue** of a symmetric matrix: it is an eigenvalue, at every unit vector where the form is least, and no
eigenvalue is smaller. -/
theorem least_eigenvalue (hA : A.IsSymm) : (∀ v, IsLeast' A v → A *ᵥ v = least A • v) ∧ ∀ (μ : ℝ) (w : ι → ℝ), w ≠ 0 → A *ᵥ w = μ • w → least A ≤ μ := by
  constructor
  · intro v hv
    have key : ∀ w, w ⬝ᵥ A *ᵥ v = form A v * (w ⬝ᵥ v) := fun w => by
      have c0 : 0 ≤ form A w - form A v * (w ⬝ᵥ w) := sub_nonneg.2 (hv.le w)
      have q : ∀ x : ℝ, 0 ≤ 2 * x * (w ⬝ᵥ A *ᵥ v - form A v * (w ⬝ᵥ v)) + x ^ 2 * (form A w - form A v * (w ⬝ᵥ w)) := fun x => by
        have h := hv.le (x • w + (1 : ℝ) • v)
        rw [form_comb hA] at h
        have hv1 : v ⬝ᵥ v = 1 := hv.1
        simp only [dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hv1, dotProduct_comm v w] at h
        linarith
      generalize form A w - form A v * (w ⬝ᵥ w) = c at *
      generalize hd : w ⬝ᵥ A *ᵥ v - form A v * (w ⬝ᵥ v) = d at *
      have h := q (-d / (c + 1))
      have e : 2 * (-d / (c + 1)) * d + (-d / (c + 1)) ^ 2 * c = -(d ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
        have : c + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [e, le_div_iff₀ (by positivity), zero_mul] at h
      have h2 : d ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith) (by linarith : 0 < c + 2)) (sq_nonneg d)
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h2]
    rw [hv.eq]
    refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
    rw [dotProduct_sub, key, dotProduct_smul, smul_eq_mul, sub_self]
  · intro μ w hw e
    have : Nonempty ι := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      exact hw (Subsingleton.elim _ _)
    obtain ⟨v, hv⟩ := exists_least A
    have h := hv.le w
    rw [form, form, e, dotProduct_smul, smul_eq_mul, ← form] at h
    rw [hv.eq]
    exact le_of_mul_le_mul_right h (dot_pos hw)

/-- Two unit vectors where the form is least: all of their plane has this value. -/
theorem least_comb (hA : A.IsSymm) {v w : ι → ℝ} (hv : IsLeast' A v) (hw : IsLeast' A w) (a b : ℝ) :
    form A (a • v + b • w) = form A v * ((a • v + b • w) ⬝ᵥ (a • v + b • w)) := by
  have e : form A w = form A v := le_antisymm (hw.2 _ hv.1) (hv.2 _ hw.1)
  have hv1 : v ⬝ᵥ v = 1 := hv.1
  have hw1 : w ⬝ᵥ w = 1 := hw.1
  have d : ∀ a b : ℝ, (a • v + b • w) ⬝ᵥ (a • v + b • w) = a ^ 2 + 2 * (a * b) * (v ⬝ᵥ w) + b ^ 2 := fun a b => by
    simp only [dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, hv1, hw1, dotProduct_comm w v]; ring
  have k : v ⬝ᵥ A *ᵥ w = form A v * (v ⬝ᵥ w) := by
    have h1 := hv.le (1 • v + 1 • w)
    have h2 := hv.le ((1 : ℝ) • v + (-1 : ℝ) • w)
    have h1 := hv.le ((1 : ℝ) • v + (1 : ℝ) • w)
    rw [form_comb hA, d, e] at h1 h2
    linarith
  rw [form_comb hA, d, e, k]; ring

/-- The parameters `k` for which the least value of `A + kB` is taken where `±B` is nonnegative form a closed set. -/
theorem closed_side (A B : Matrix ι ι ℝ) (e : ℝ) : IsClosed {k : ℝ | ∃ v, IsLeast' (A + k • B) v ∧ 0 ≤ e * form B v} := by
  have c : ∀ w : ι → ℝ, Continuous fun z : ℝ × (ι → ℝ) => form (A + z.1 • B) w := fun w => by
    simp only [form_add]; fun_prop
  have cB := form_cont' B
  have cA := form_cont' A
  have hS : IsClosed {z : ℝ × (ι → ℝ) | z.2 ∈ sphere ι ∧ (∀ w ∈ sphere ι, form (A + z.1 • B) z.2 ≤ form (A + z.1 • B) w) ∧ 0 ≤ e * form B z.2} := by
    refine (sphere_compact.isClosed.preimage continuous_snd).inter (IsClosed.inter ?_ (isClosed_le continuous_const (continuous_const.mul (cB.comp continuous_snd))))
    have e : {z : ℝ × (ι → ℝ) | ∀ w ∈ sphere ι, form (A + z.1 • B) z.2 ≤ form (A + z.1 • B) w} =
        ⋂ w ∈ sphere ι, {z | form (A + z.1 • B) z.2 ≤ form (A + z.1 • B) w} := by ext z; simp
    have c' : Continuous fun z : ℝ × (ι → ℝ) => form (A + z.1 • B) z.2 := by
      simp only [form_add]; exact (cA.comp continuous_snd).add (continuous_fst.mul (cB.comp continuous_snd))
    show IsClosed {z : ℝ × (ι → ℝ) | ∀ w ∈ sphere ι, form (A + z.1 • B) z.2 ≤ form (A + z.1 • B) w}
    rw [e]; exact isClosed_biInter fun w _ => isClosed_le c' (c w)
  haveI : CompactSpace (sphere ι) := isCompact_iff_compactSpace.1 sphere_compact
  have h2 := isClosedMap_fst_of_compactSpace (X := ℝ) (Y := sphere ι) _ (hS.preimage (f := fun z : ℝ × sphere ι => (z.1, z.2.1)) (by fun_prop))
  convert h2 using 1
  ext k
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨(k, ⟨v, hv.1⟩), ⟨hv.1, hv.2, h⟩, rfl⟩
  · rintro ⟨⟨k', v, hv⟩, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨v, ⟨h1, h2⟩, h3⟩

/-- For large `k` the least value is taken where `B` is not positive. -/
theorem far_side [Nonempty ι] (A B : Matrix ι ι ℝ) {u : ι → ℝ} (hu : form B u < 0) : ∃ k : ℝ, ∃ v, IsLeast' (A + k • B) v ∧ form B v ≤ 0 := by
  obtain ⟨a, ha⟩ := exists_least A
  obtain ⟨c, c0, hc⟩ := to_sphere (v := u) (by rintro rfl; simp [form] at hu)
  have hB : form B (c • u) < 0 := by rw [form_smul]; exact mul_neg_of_pos_of_neg (by positivity) hu
  have h1 := ha.2 _ hc
  let k := (form A (c • u) - form A a) / -form B (c • u) + 1
  have k1 : k * form B (c • u) = -(form A (c • u) - form A a) + form B (c • u) := by
    simp only [k]; field_simp [hB.ne]
  have k0 : 0 < k := by have := div_nonneg (sub_nonneg.2 h1) (neg_pos.2 hB).le; simp only [k]; linarith
  obtain ⟨v, hv⟩ := exists_least (A + k • B)
  refine ⟨k, v, hv, ?_⟩
  have h2 := hv.2 _ hc
  have h3 := ha.2 _ hv.1
  rw [form_add, form_add, k1] at h2
  by_contra hn
  have := mul_pos k0 (not_le.1 hn)
  linarith

/-- **Two quadratic forms**, `B` indefinite: there are a number `k₀` and a unit vector `h` with `hᵀ B h = 0` such that `A + k₀ B` has its least value
at `h`. -/
theorem common_least (hA : A.IsSymm) (hB : B.IsSymm) {u w : ι → ℝ} (hu : form B u < 0) (hw : 0 < form B w) :
    ∃ (k₀ : ℝ) (h : ι → ℝ), form B h = 0 ∧ IsLeast' (A + k₀ • B) h := by
  have : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    rw [Subsingleton.elim u w] at hu; linarith
  -- both sides are closed, nonempty and cover the line
  obtain ⟨k, ⟨v, hv, h1⟩, ⟨v', hv', h2⟩⟩ : ({k : ℝ | ∃ v, IsLeast' (A + k • B) v ∧ 0 ≤ (1 : ℝ) * form B v} ∩
      {k : ℝ | ∃ v, IsLeast' (A + k • B) v ∧ 0 ≤ (-1 : ℝ) * form B v}).Nonempty := by
    have pc := isPreconnected_closed_iff.1 (isPreconnected_univ (α := ℝ)) _ _ (closed_side A B 1) (closed_side A B (-1)) (fun k _ => by
      obtain ⟨v, hv⟩ := exists_least (A + k • B)
      rcases le_total 0 (form B v) with h | h
      · exact Or.inl ⟨v, hv, by linarith⟩
      · exact Or.inr ⟨v, hv, by linarith⟩)
    rw [Set.univ_inter, Set.univ_inter, Set.univ_inter] at pc
    refine pc ?_ ?_
    · obtain ⟨k, v, hv, h⟩ := far_side A (-B) (u := w) (by rw [form_neg]; linarith)
      rw [form_neg] at h
      exact ⟨-k, v, by rwa [neg_smul, ← smul_neg], by linarith⟩
    · obtain ⟨k, v, hv, h⟩ := far_side A B hu
      exact ⟨k, v, hv, by linarith⟩
  have hs : (A + k • B).IsSymm := hA.add (hB.smul k)
  -- a zero of `B` in the span
  by_cases h0 : form B v = 0
  · exact ⟨k, v, h0, hv⟩
  have h1' : 0 < form B v := lt_of_le_of_ne (by linarith) (Ne.symm h0)
  obtain ⟨a, b, hab, z⟩ := ThreeSquares.exists_zero (A := form B v) (B := 2 * (v ⬝ᵥ B *ᵥ v')) (C := form B v') (by
    have : form B v * form B v' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1'.le (by linarith)
    nlinarith [sq_nonneg (v ⬝ᵥ B *ᵥ v')])
  have z' : form B (a • v + b • v') = 0 := by rw [form_comb hB]; linarith
  have n : a • v + b • v' ≠ 0 := fun e => by
    have b0 : b ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at e
      exact hab.elim (fun a0 => (smul_eq_zero.1 e).elim a0 (sphere_ne hv.1)) fun h => h rfl
    have e' : v' = (-(b⁻¹ * a)) • v := by
      have := congrArg (fun x => b⁻¹ • x) e
      simp only [smul_add, smul_smul, inv_mul_cancel₀ b0, one_smul, smul_zero] at this
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
    have h3 : form B v' = (-(b⁻¹ * a)) ^ 2 * form B v := by rw [← form_smul, ← e']
    have h4 : (-(b⁻¹ * a)) ^ 2 * form B v ≤ 0 := by rw [← h3]; linarith
    have h5 : (-(b⁻¹ * a)) ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_left h4 h1') (sq_nonneg _)
    rw [pow_eq_zero_iff two_ne_zero |>.1 h5, zero_smul] at e'
    exact sphere_ne hv'.1 e'
  obtain ⟨c, c0, hc⟩ := to_sphere n
  refine ⟨k, c • (a • v + b • v'), by rw [form_smul, z', mul_zero], hc, fun x hx => ?_⟩
  rw [form_smul, least_comb hs hv hv']
  have : c ^ 2 * ((a • v + b • v') ⬝ᵥ (a • v + b • v')) = 1 := by
    have : (c • (a • v + b • v')) ⬝ᵥ (c • (a • v + b • v')) = 1 := hc
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this; linarith
  rw [mul_left_comm, this, mul_one]
  exact hv.2 x hx

/-- **The fact of the text**: `min {hᵀ A h : |h| = 1, hᵀ B h = 0} = max {λ_min(A + k B) : k real}`, both attained. -/
theorem min_eq_max (hA : A.IsSymm) (hB : B.IsSymm) {u w : ι → ℝ} (hu : form B u < 0) (hw : 0 < form B w) :
    ∃ m : ℝ, IsLeast {y | ∃ h ∈ sphere ι, form B h = 0 ∧ form A h = y} m ∧ IsGreatest (Set.range fun k : ℝ => least (A + k • B)) m := by
  obtain ⟨k₀, h, h0, hl⟩ := common_least hA hB hu hw
  have : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    rw [Subsingleton.elim u w] at hu; linarith
  have e : ∀ k, form (A + k • B) h = form A h := fun k => by rw [form_add, h0]; ring
  refine ⟨form A h, ⟨⟨h, hl.1, h0, rfl⟩, ?_⟩, ⟨k₀, by simp only [hl.eq, e]⟩, ?_⟩
  · rintro _ ⟨v, hv, v0, rfl⟩
    have := hl.2 v hv
    rwa [e, form_add, v0, mul_zero, add_zero] at this
  · rintro _ ⟨k, rfl⟩
    obtain ⟨v, hv⟩ := exists_least (A + k • B)
    simp only [hv.eq]
    rw [← e k]; exact hv.2 h hl.1

/-- **A definite combination**: if `A` is positive on the cone `hᵀ B h = 0` of the indefinite form `B`, some `A + k B` is positive definite. -/
theorem definite_of_cone (hA : A.IsSymm) (hB : B.IsSymm) {u w : ι → ℝ} (hu : form B u < 0) (hw : 0 < form B w)
    (h : ∀ v, v ≠ 0 → form B v = 0 → 0 < form A v) : ∃ k : ℝ, (A + k • B).PosDef := by
  obtain ⟨k₀, v, h0, hl⟩ := common_least hA hB hu hw
  refine ⟨k₀, (posDef_iff (hA.add (hB.smul k₀))).2 fun x hx => ?_⟩
  refine lt_of_lt_of_le (mul_pos ?_ (dot_pos hx)) (hl.le x)
  rw [form_add, h0, mul_zero, add_zero]
  exact h v (sphere_ne hl.1) h0

/-- **Openness**: the good parameters form an open set, so if there is one there is a rational one. -/
theorem open_definite (hA : A.IsSymm) (hB : B.IsSymm) : IsOpen {k : ℝ | (A + k • B).PosDef} := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · convert isOpen_univ
    exact Set.eq_univ_of_forall fun k => (posDef_iff (hA.add (hB.smul k))).2 fun v hv => absurd (Subsingleton.elim _ _) hv
  rw [isOpen_iff_mem_nhds]
  intro k hk
  obtain ⟨v, hv⟩ := exists_least (A + k • B)
  have m0 := (posDef_iff (hA.add (hB.smul k))).1 hk v (sphere_ne hv.1)
  obtain ⟨C, hC⟩ := sphere_compact.exists_bound_of_continuousOn (form_cont' B).continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC v hv.1)
  refine Metric.mem_nhds_iff.2 ⟨form (A + k • B) v / (C + 1), by positivity, fun k' hk' => ?_⟩
  refine (posDef_iff (hA.add (hB.smul k'))).2 fun x hx => ?_
  obtain ⟨c, c0, hc⟩ := to_sphere hx
  have h1 := hv.2 _ hc
  have h2 := hC _ hc
  rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (by positivity)] at hk'
  have h3 : |(k' - k) * form B (c • x)| < form (A + k • B) v := by
    rw [abs_mul]
    refine lt_of_le_of_lt ?_ hk'
    exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; linarith) (abs_nonneg _)
  have h4 : 0 < form (A + k' • B) (c • x) := by
    have := (abs_lt.1 h3).1
    have e1 := form_add A B k (c • x)
    have e2 := form_add A B k' (c • x)
    linarith
  rw [form_smul] at h4
  exact pos_of_mul_pos_right h4 (by positivity)

theorem rational_definite (hA : A.IsSymm) (hB : B.IsSymm) {k : ℝ} (h : (A + k • B).PosDef) : ∃ ρ : ℚ, (A + (ρ : ℝ) • B).PosDef := by
  obtain ⟨ρ, hρ⟩ := Rat.denseRange_cast.exists_mem_open (open_definite hA hB) ⟨k, h⟩
  exact ⟨ρ, hρ⟩

end TwoBaseMatrix
