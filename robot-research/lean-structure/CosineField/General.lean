import CosineField.Units

/-!
# The squared cosines determine a Kochen-Specker system; rigid systems with totally real coordinates

* `congruent`: two sets of rays with the same squared cosines, one of them a Kochen-Specker system,
  differ by a rotation or reflection of space only.  (Not stated in 049b, which has the remark on
  signs at the end of section 2.)
* `rational_of_rigid`: 049b, section 5, last paragraph.
-/

open scoped InnerProductSpace
open TriangleRules

namespace CosineField

variable {V : Type}

/-- `y` is the image of `x` under an orthogonal map, up to the lengths of the vectors. -/
def Congruent (x y : V → E) : Prop :=
  ∃ L : E ≃ₗᵢ[ℝ] E, ∀ v, ∃ r : ℝ, r ≠ 0 ∧ y v = r • L (x v)

theorem cosSq_eq_zero {p q : E} (hp : p ≠ 0) (hq : q ≠ 0) : cosSq p q = 0 ↔ ⟪p, q⟫_ℝ = 0 := by
  have := norm_ne_zero_iff.2 hp; have := norm_ne_zero_iff.2 hq
  unfold cosSq
  rw [div_eq_zero_iff, or_iff_left (by positivity), pow_eq_zero_iff two_ne_zero]

theorem Congruent.cosSq {x y : V → E} (h : Congruent x y) (v w : V) :
    cosSq (y v) (y w) = cosSq (x v) (x w) := by
  obtain ⟨L, h⟩ := h
  obtain ⟨r, hr, e⟩ := h v
  obtain ⟨s, hs, f⟩ := h w
  unfold CosineField.cosSq
  rw [e, f, real_inner_smul_left, real_inner_smul_right, L.inner_map_map, norm_smul, norm_smul,
    L.norm_map, L.norm_map, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow |r|, mul_pow |s|, sq_abs,
    sq_abs]
  rw [show (r * (s * ⟪x v, x w⟫_ℝ)) ^ 2 = (r ^ 2 * s ^ 2) * ⟪x v, x w⟫_ℝ ^ 2 by ring,
    show r ^ 2 * ‖x v‖ ^ 2 * (s ^ 2 * ‖x w‖ ^ 2) = (r ^ 2 * s ^ 2) * (‖x v‖ ^ 2 * ‖x w‖ ^ 2) by ring,
    mul_div_mul_left _ _ (by positivity)]

/-- Products of coordinates are determined by squares of coordinates and of inner products. -/
theorem prod_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : V → ι → ℝ}
    (hsq : ∀ v j, X v j ^ 2 = Y v j ^ 2)
    (hin : ∀ v w, (∑ i, X v i * X w i) ^ 2 = (∑ i, Y v i * Y w i) ^ 2)
    (hp : ∀ j k, j ≠ k → ∃ h, X h j ≠ 0 ∧ X h k ≠ 0 ∧ ∀ i, i ≠ j → i ≠ k → X h i = 0)
    (u v : V) (j k : ι) :
    (X v j * X u j) * (X v k * X u k) = (Y v j * Y u j) * (Y v k * Y u k) := by
  by_cases hjk : j = k
  · subst hjk
    linear_combination X u j ^ 2 * hsq v j + Y v j ^ 2 * hsq u j
  obtain ⟨h, h1, h2, h3⟩ := hp j k hjk
  have z : ∀ i, X h i = 0 → Y h i = 0 := fun i hi => by
    have := hsq h i; rw [hi] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [← this]; norm_num)
  have ex : ∀ Z : V → ι → ℝ, (∀ i, i ≠ j → i ≠ k → Z h i = 0) → ∀ w,
      ∑ i, Z w i * Z h i = Z w j * Z h j + Z w k * Z h k := by
    intro Z hZ w
    rw [← Finset.sum_pair (f := fun i => Z w i * Z h i) hjk]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [hZ i hi.1 hi.2, mul_zero]
  have key : ∀ w, X w j * X w k * (X h j * X h k) = Y w j * Y w k * (Y h j * Y h k) := by
    intro w
    have m := hin w h
    rw [ex X h3, ex Y (fun i h1 h2 => z i (h3 i h1 h2))] at m
    linear_combination (1 / 2 : ℝ) * (m - X h j ^ 2 * hsq w j - Y w j ^ 2 * hsq h j
      - X h k ^ 2 * hsq w k - Y w k ^ 2 * hsq h k)
  have n : X h j ^ 2 * X h k ^ 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ n
  linear_combination X u j * X u k * (X h j * X h k) * key v
    + Y v j * Y v k * (Y h j * Y h k) * key u
    - (Y v j * Y u j * (Y v k * Y u k)) * (X h k ^ 2 * hsq h j + Y h j ^ 2 * hsq h k)

/-- **The squared cosines determine the system.**  `x` a Kochen-Specker system, `y` any nonzero
vectors with the same squared cosines: `y` is `x` after a rotation or reflection. -/
theorem congruent {x y : V → E} (hx : IsKS x) (hy : ∀ v, y v ≠ 0)
    (h : ∀ v w, cosSq (y v) (y w) = cosSq (x v) (x w)) : Congruent x y := by
  obtain ⟨s⟩ := exists_skeleton hx
  have nx : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (hx.ne_zero v)
  have ny : ∀ v, ‖y v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (hy v)
  have ay : IsAxes (y ∘ s.a) := ⟨fun i => hy _, fun i j hij => by
    have := s.axes.orth i j hij
    rw [Function.comp, Function.comp, ← cosSq_eq_zero (hx.ne_zero _) (hx.ne_zero _), ← h,
      cosSq_eq_zero (hy _) (hy _)] at this
    exact this⟩
  let X : V → Fin 3 → ℝ := fun v i => coord (x ∘ s.a) (x v) i / ‖x v‖
  let Y : V → Fin 3 → ℝ := fun v i => coord (y ∘ s.a) (y v) i / ‖y v‖
  have hsq : ∀ v j, X v j ^ 2 = Y v j ^ 2 := fun v j => by
    simp only [X, Y]; rw [coord_sq, coord_sq]; exact (h v (s.a j)).symm
  have gram : ∀ z : V → E, IsAxes (z ∘ s.a) → ∀ v w,
      (∑ i, coord (z ∘ s.a) (z v) i / ‖z v‖ * (coord (z ∘ s.a) (z w) i / ‖z w‖)) ^ 2 =
      cosSq (z v) (z w) := by
    intro z hz v w
    rw [cosSq, ← mul_pow, ← div_pow, hz.inner, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm]
  have pr := prod_eq (X := X) (Y := Y) hsq
    (fun v w => (gram x s.axes v w).trans ((h v w).symm.trans (gram y ay v w).symm))
    (fun j k hjk => by
      obtain ⟨i, h1, h2, h3⟩ := fin3_third j k hjk
      exact ⟨s.h i, div_ne_zero (s.ne i j h1) (nx _), div_ne_zero (s.ne i k h2) (nx _),
        fun m m1 m2 => by simp only [X]; rw [h3 m m1 m2, s.zero, zero_div]⟩) s.u
  have Xu : ∀ i, X s.u i ≠ 0 := fun i => div_ne_zero (s.inter i) (nx _)
  have Yu : ∀ i, Y s.u i ≠ 0 := fun i h0 => Xu i (by
    have := hsq s.u i; rw [h0] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [this]; norm_num))
  -- the reflections of the axes
  let d : Fin 3 → ℝ := fun i => X s.u i / Y s.u i
  have hd : ∀ i, d i ^ 2 = 1 := fun i => by
    simp only [d]; rw [div_pow, hsq, div_self (pow_ne_zero 2 (Yu i))]
  have hd0 : ∀ i, d i ≠ 0 := fun i => div_ne_zero (Xu i) (Yu i)
  have had : ∀ i, |d i| = 1 := fun i => by
    rw [← sq_eq_sq₀ (abs_nonneg _) one_pos.le, sq_abs, hd, one_pow]
  have az : IsAxes (fun i => d i • y (s.a i)) :=
    ⟨fun i => smul_ne_zero (hd0 i) (hy _), fun i j hij => by
      rw [real_inner_smul_left, real_inner_smul_right, show ⟪y (s.a i), y (s.a j)⟫_ℝ = 0 from
        ay.orth i j hij, mul_zero, mul_zero]⟩
  have cz : ∀ p i, coord (fun i => d i • y (s.a i)) p i = d i * coord (y ∘ s.a) p i := by
    intro p i
    simp only [coord, Function.comp]
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, had, one_mul, mul_div_assoc]
  obtain ⟨B, hB⟩ := s.axes.basis
  obtain ⟨C, hC⟩ := az.basis
  refine ⟨B.equiv C (Equiv.refl _), fun v => ?_⟩
  obtain ⟨k, hk⟩ := s.axes.exists_ne (hx.ne_zero v)
  have Xk : X v k ≠ 0 := div_ne_zero hk (nx v)
  have Yk : Y v k ≠ 0 := fun h0 => Xk (by
    have := hsq v k; rw [h0] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [this]; norm_num))
  -- `Y v j = t d_j X v j`
  set t := X v k * X s.u k / (Y v k * Y s.u k) with ht
  have ht0 : t ≠ 0 := div_ne_zero (mul_ne_zero Xk (Xu k)) (mul_ne_zero Yk (Yu k))
  have hYt : ∀ j, d j * Y v j = t * X v j := by
    intro j
    have e := pr v j k
    have hj := Yu j
    have hj' := Xu j
    have hk' := Yu k
    have e2 := hsq s.u j
    have e3 : Y v j * Y s.u j = t * (X v j * X s.u j) := by
      have e6 : t * (Y v k * Y s.u k) = X v k * X s.u k := div_mul_cancel₀ _ (mul_ne_zero Yk hk')
      apply mul_right_cancel₀ (mul_ne_zero Yk hk')
      linear_combination -e - X v j * X s.u j * e6
    simp only [d]
    rw [div_mul_eq_mul_div, div_eq_iff hj]
    apply mul_right_cancel₀ hj
    apply mul_right_cancel₀ hj'
    linear_combination X s.u j ^ 2 * e3 + t * X v j * X s.u j * e2
  refine ⟨t * ‖y v‖ / ‖x v‖, div_ne_zero (mul_ne_zero ht0 (ny v)) (nx v), ?_⟩
  apply C.repr.injective
  ext j
  rw [map_smul, C.repr_apply_apply, real_inner_comm, ← coord_eq hC, cz]
  have e4 : C.repr ((B.equiv C (Equiv.refl _)) (x v)) j = coord (x ∘ s.a) (x v) j := by
    rw [C.repr_apply_apply]
    have : C j = B.equiv C (Equiv.refl _) (B j) := by simp
    rw [this, LinearIsometryEquiv.inner_map_map, real_inner_comm, ← coord_eq hB]
  have e5 := hYt j
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [e4]
  have n1 := nx v; have n2 := ny v
  simp only [X, Y] at e5
  field_simp at e5 ⊢
  linear_combination e5

/-- `cos² = 1` for parallel vectors only. -/
theorem cosSq_eq_one {p q : E} (hp : p ≠ 0) (hq : q ≠ 0) : cosSq p q = 1 ↔ ∃ r : ℝ, q = r • p := by
  have h1 := norm_ne_zero_iff.2 hp; have h2 := norm_ne_zero_iff.2 hq
  constructor
  · intro h
    have : |⟪p, q⟫_ℝ / (‖p‖ * ‖q‖)| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) one_pos.le, sq_abs, one_pow, div_pow, mul_pow]; exact h
    obtain ⟨-, r, -, hr⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff p q).1 this
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := by rintro rfl; simp at hq
    unfold cosSq
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow |r|,
      sq_abs, div_eq_one_iff_eq (by positivity)]
    ring

/-- A number of a totally real number field that every embedding into `ℝ` fixes is rational. -/
theorem rational_of_fixed {K : Subfield ℝ} [NumberField K] [NumberField.IsTotallyReal K] (c : K)
    (h : ∀ f : K →+* ℝ, f c = c) : ∃ q : ℚ, (q : ℝ) = c := by
  have fix : ∀ f : K →ₐ[ℚ] ℂ, f c = ((c : ℝ) : ℂ) := by
    intro f
    have hr : NumberField.ComplexEmbedding.IsReal (f : K →+* ℂ) :=
      NumberField.InfinitePlace.isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal _)
    have := NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hr c
    rw [h] at this
    exact this.symm
  have tr := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := c)
  simp only [fix, Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul] at tr
  rw [eq_ratCast] at tr
  have n0 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have tr' : ((Algebra.trace ℚ K c : ℚ) : ℝ) = Module.finrank ℚ K * (c : ℝ) := by exact_mod_cast tr
  exact ⟨Algebra.trace ℚ K c / Module.finrank ℚ K, by push_cast; rw [tr', mul_div_cancel_left₀ _ n0]⟩

/-- **Rigid with fixed labels and totally real coordinates: all squared cosines are rational.**
`x` nonzero vectors on different lines, not necessarily uncolourable; `e` any orthogonal frame whose
coordinate field is a totally real number field.  Rigid: every other set of vectors on different
lines with the same right angles is congruent to `x`. -/
theorem rational_of_rigid {x : V → E} (h0 : ∀ v, x v ≠ 0)
    (hp : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) {e : Fin 3 → E} (he : IsAxes e)
    [NumberField (coordField x e)] [NumberField.IsTotallyReal (coordField x e)]
    (rigid : ∀ y : V → E, (∀ v, y v ≠ 0) → (∀ v w, v ≠ w → ∀ r : ℝ, y w ≠ r • y v) →
      (∀ v w, ⟪y v, y w⟫_ℝ = 0 ↔ ⟪x v, x w⟫_ℝ = 0) → Congruent x y) (v w : V) :
    ∃ q : ℚ, (q : ℝ) = cosSq (x v) (x w) := by
  have cm : ∀ v w, cosSq (x v) (x w) ∈ coordField x e := fun v w => cosField_le h0 he (cosSq_mem x v w)
  refine rational_of_fixed (K := coordField x e) ⟨_, cm v w⟩ fun f => ?_
  -- the image of the system under the embedding `f`
  choose k hk using fun v => he.exists_ne (h0 v)
  have cK : ∀ v i, coord e (x v) i / coord e (x v) (k v) ∈ coordField x e := by
    intro v i
    by_cases hi : coord e (x v) i = 0
    · rw [hi, zero_div]; exact Subfield.zero_mem _
    · exact Subfield.subset_closure ⟨v, i, k v, hi, hk v, rfl⟩
  let c : V → Fin 3 → coordField x e := fun v i => ⟨_, cK v i⟩
  let y : V → E := fun v => WithLp.toLp 2 fun i => f (c v i)
  let g : V → V → coordField x e := fun v w => ∑ i, c v i * c w i
  have gy : ∀ v w, ⟪y v, y w⟫_ℝ = f (g v w) := by
    intro v w
    simp only [y, g, map_sum, map_mul]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have gx : ∀ v w, (g v w : ℝ) = ⟪x v, x w⟫_ℝ / (coord e (x v) (k v) * coord e (x w) (k w)) := by
    intro v w
    rw [he.inner, Finset.sum_div]
    simp only [g, c, AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_mul_div_comm]
  have csx : ∀ v w, (⟨_, cm v w⟩ : coordField x e) = g v w ^ 2 / (g v v * g w w) := by
    intro v w
    apply Subtype.ext
    simp only [Subfield.coe_div, SubmonoidClass.coe_pow, Subfield.coe_mul]
    rw [gx, gx, gx, cosSq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have := norm_ne_zero_iff.2 (h0 v); have := norm_ne_zero_iff.2 (h0 w)
    have := hk v; have := hk w
    field_simp
  have csy : ∀ v w, cosSq (y v) (y w) = f ⟨_, cm v w⟩ := by
    intro v w
    rw [csx, map_div₀, map_pow, map_mul, ← gy, ← gy, ← gy, cosSq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have y0 : ∀ v, y v ≠ 0 := by
    intro v hv
    have := gy v v
    rw [hv, inner_zero_left] at this
    have h1 := congrArg Subtype.val ((map_eq_zero f).1 this.symm)
    rw [gx] at h1
    exact div_ne_zero (inner_self_ne_zero.2 (h0 v)) (mul_ne_zero (hk v) (hk v)) h1
  have cong := rigid y y0 (fun v w hvw r hr => by
      have h1 := (cosSq_eq_one (y0 v) (y0 w)).2 ⟨r, hr⟩
      rw [csy, map_eq_one_iff f f.injective] at h1
      obtain ⟨s, hs⟩ := (cosSq_eq_one (h0 v) (h0 w)).1 (congrArg Subtype.val h1)
      exact hp v w hvw s hs) (fun v w => by
      rw [← cosSq_eq_zero (y0 v) (y0 w), csy, map_eq_zero, ← cosSq_eq_zero (h0 v) (h0 w)]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
  rw [← csy, cong.cosSq]

end CosineField
