import Pentagon.Main
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# More general forms

* `folded_eq`: the four-in-a-row relations with `0 ≤ x ≤ 1` are the whole story: every such quintuple comes from a ring.
* Any 3-dimensional inner product space over ℝ or ℂ: the same relations, so the same inequalities and, for ℂ³, the same hull.
* Dimension 4: the inequality `2 - S ≤ H(x)`, the relations and the tangents fail; `S ≤ 2` holds in every dimension.
-/

open scoped InnerProductSpace

namespace Pentagon

open TriangleRules Interval

/-! ### Every quintuple with the relations -/

theorem folded_rot {x : Fin 5 → ℝ} (k : Fin 5) (h : rot k x ∈ folded) : x ∈ folded := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨fun i => r (-k + i), hr.rot _, ?_⟩
  funext i
  have := congrFun e (-k + i)
  simp only [diag, rot, add_neg_cancel_left] at this ⊢
  rw [← this, add_assoc, add_assoc]

/-- The segments between neighbouring corners. -/
theorem segment_folded {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ![0, 0, 1 - t, 1, t] ∈ folded := by
  have a := Real.mul_self_sqrt h0
  have b := Real.mul_self_sqrt (sub_nonneg.2 h1)
  generalize √t = u at *
  generalize √(1 - t) = v at *
  refine ⟨![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[u, v, 0], !₂[0, 0, 1] ], ⟨?_, ?_⟩, ?_⟩
  · intro i h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    fin_cases i <;> simp at h0 h1 h2
    rw [h0] at a; rw [h1] at b; linarith
  · intro i; rw [inner_eq]; fin_cases i <;> simp
  · funext i
    unfold diag; rw [csq_coord]
    fin_cases i <;> simp <;> rw [a, b] <;> simp <;> linarith

/-- **The relations are complete**: the quintuples of rings, coinciding rays allowed, are exactly the solutions in
`[0, 1]` of `x i = (1 - x (i+2)) (1 - x (i+3))`. -/
theorem folded_eq : folded = {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i, x i = (1 - x (i + 2)) * (1 - x (i + 3))} := by
  ext x
  constructor
  · rintro ⟨r, h, rfl⟩; exact ⟨fun i => ⟨h.tup.nonneg i, h.tup.le_one i⟩, h.tup.four⟩
  · rintro ⟨h1, h2⟩
    have h : Tup x := ⟨fun i => (h1 i).1, fun i => (h1 i).2, h2⟩
    rcases h.defect_nonneg.eq_or_lt with e | hD
    · -- all w vanish but two neighbouring ones
      have z : ∀ i, wt x i ≠ 0 → wt x (i + 2) = 0 ∧ wt x (i + 3) = 0 := fun i hi => by
        have a := h.ww i
        have b := h.ww (i + 3)
        rw [← e, zero_mul] at a b
        rw [add_assoc, show (3 + 2 : Fin 5) = 0 from rfl, add_zero] at b
        exact ⟨(mul_eq_zero.1 a).resolve_left hi, (mul_eq_zero.1 b).resolve_right hi⟩
      have seg : ∀ i, wt x (i + 2) = 0 → wt x (i + 3) = 0 → wt x (i + 4) = 0 → x ∈ folded := by
        intro i a b c
        refine folded_rot i ?_
        have m := mass (rot i x)
        rw [defect_rot, ← e, Fin.sum_univ_five] at m
        have inv := inverse (rot i x)
        simp only [defect_rot, ← e, wt_rot, zero_add, mul_zero] at inv m
        rw [a, b, c] at m
        simp only [add_zero] at m
        have i0 := inv 0; have i1 := inv 1; have i2 := inv 2; have i3 := inv 3; have i4 := inv 4
        change rot i x 0 = wt x (i + 2) + wt x (i + 3) at i0
        change rot i x 1 = wt x (i + 3) + wt x (i + 4) at i1
        change rot i x 2 = wt x (i + 4) + wt x (i + 0) at i2
        change rot i x 3 = wt x (i + 0) + wt x (i + 1) at i3
        change rot i x 4 = wt x (i + 1) + wt x (i + 2) at i4
        rw [add_zero] at i2 i3
        have : rot i x = ![0, 0, 1 - wt x (i + 1), 1, wt x (i + 1)] := by
          funext j; fin_cases j
          · show rot i x 0 = 0; rw [i0, a, b, add_zero]
          · show rot i x 1 = 0; rw [i1, b, c, add_zero]
          · show rot i x 2 = 1 - wt x (i + 1); rw [i2, c]; linarith
          · show rot i x 3 = 1; rw [i3]; linarith
          · show rot i x 4 = wt x (i + 1); rw [i4, a, add_zero]
        rw [this]
        exact segment_folded (h.wt_nonneg _) (by linarith [h.wt_nonneg i])
      obtain ⟨i, hi⟩ : ∃ i, wt x i ≠ 0 := by
        by_contra hc; push Not at hc
        have m := mass x; simp [← e, hc] at m
      obtain ⟨a, b⟩ := z i hi
      by_cases c : wt x (i + 1) = 0
      · refine seg (i + 4) ?_ ?_ ?_ <;> rw [add_assoc]
        · exact c
        · exact a
        · exact b
      · refine seg i a b ?_
        have := (z _ c).2; rwa [add_assoc] at this
    · exact genuine_sub (genuine_iff.2 ⟨h, hD⟩)

/-! ### Real and complex spaces of dimension 3 -/

section
variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

variable (𝕜) in
/-- `|⟨v, w⟩|² / (|v|² |w|²)`. -/
noncomputable def csqK (v w : V) : ℝ := ‖⟪v, w⟫_𝕜‖ ^ 2 / (‖v‖ ^ 2 * ‖w‖ ^ 2)

variable (𝕜) in
/-- five nonzero vectors, each orthogonal to the next -/
structure IsRingK (r : Fin 5 → V) : Prop where
  ne_zero : ∀ i, r i ≠ 0
  orth : ∀ i, ⟪r i, r (i + 1)⟫_𝕜 = 0

variable (𝕜) in
noncomputable def diagK (r : Fin 5 → V) (i : Fin 5) : ℝ := csqK 𝕜 (r (i + 4)) (r (i + 1))

theorem csqK_comm (v w : V) : csqK 𝕜 v w = csqK 𝕜 w v := by
  unfold csqK; rw [norm_inner_symm, mul_comm (‖v‖ ^ 2)]

theorem csqK_le_one (v w : V) : csqK 𝕜 v w ≤ 1 := by
  unfold csqK
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v w) 2

theorem csqK_smul {v w : V} {s t : 𝕜} (hs : s ≠ 0) (ht : t ≠ 0) : csqK 𝕜 (s • v) (t • w) = csqK 𝕜 v w := by
  have a := norm_pos_iff.2 hs
  have b := norm_pos_iff.2 ht
  unfold csqK
  rw [inner_smul_left, inner_smul_right, norm_smul, norm_smul, norm_mul, norm_mul, RCLike.norm_conj]
  rw [show (‖s‖ * (‖t‖ * ‖⟪v, w⟫_𝕜‖)) ^ 2 = (‖s‖ ^ 2 * ‖t‖ ^ 2) * ‖⟪v, w⟫_𝕜‖ ^ 2 by ring,
    show (‖s‖ * ‖v‖) ^ 2 * (‖t‖ * ‖w‖) ^ 2 = (‖s‖ ^ 2 * ‖t‖ ^ 2) * (‖v‖ ^ 2 * ‖w‖ ^ 2) by ring]
  exact mul_div_mul_left _ _ (by positivity)

/-- Four in a row, unit vectors, dimension 3, real or complex. -/
theorem pathK_unit (h3 : Module.finrank 𝕜 V = 3) {p a b q : V} (hp : ‖p‖ = 1) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hq : ‖q‖ = 1) (pa : ⟪p, a⟫_𝕜 = 0) (ab : ⟪a, b⟫_𝕜 = 0) (bq : ⟪b, q⟫_𝕜 = 0) :
    ‖⟪p, q⟫_𝕜‖ ^ 2 = (1 - ‖⟪p, b⟫_𝕜‖ ^ 2) * (1 - ‖⟪a, q⟫_𝕜‖ ^ 2) := by
  have : FiniteDimensional 𝕜 V := Module.finite_of_finrank_pos (by omega)
  have o : Orthonormal 𝕜 (({0, 1} : Set (Fin 3)).domRestrict ![a, b, 0]) := by
    constructor
    · rintro ⟨i, rfl | rfl⟩; exacts [ha, hb]
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ h
      · exact absurd rfl h
      · exact ab
      · exact inner_eq_zero_symm.1 ab
      · exact absurd rfl h
  obtain ⟨B, hB⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by simpa using h3)
  have B0 : B 0 = a := hB 0 (by simp)
  have B1 : B 1 = b := hB 1 (by simp)
  have sp := B.sum_sq_norm_inner_left p
  have sq := B.sum_sq_norm_inner_right q
  have pq := B.sum_inner_mul_inner p q
  rw [Fin.sum_univ_three, B0, B1] at sp sq pq
  rw [pa, bq] at pq
  rw [pa] at sp
  rw [bq] at sq
  rw [zero_mul, mul_zero, zero_add, zero_add] at pq
  rw [← pq, norm_mul, mul_pow]
  simp only [norm_zero, hp, hq] at sp sq
  have e1 : ‖⟪p, B 2⟫_𝕜‖ ^ 2 = 1 - ‖⟪p, b⟫_𝕜‖ ^ 2 := by linarith
  have e2 : ‖⟪B 2, q⟫_𝕜‖ ^ 2 = 1 - ‖⟪a, q⟫_𝕜‖ ^ 2 := by linarith
  rw [e1, e2]

theorem pathK (h3 : Module.finrank 𝕜 V = 3) {p a b q : V} (hp : p ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hq : q ≠ 0) (pa : ⟪p, a⟫_𝕜 = 0) (ab : ⟪a, b⟫_𝕜 = 0) (bq : ⟪b, q⟫_𝕜 = 0) :
    csqK 𝕜 p q = (1 - csqK 𝕜 p b) * (1 - csqK 𝕜 a q) := by
  have u : ∀ {v : V}, v ≠ 0 → ((‖v‖⁻¹ : ℝ) : 𝕜) ≠ 0 := fun h => by
    simpa using h
  have n : ∀ {v : V}, v ≠ 0 → ‖((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ = 1 := fun h => by
    have := norm_ne_zero_iff.2 h
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ this]
  have c : ∀ {v w : V}, v ≠ 0 → w ≠ 0 → csqK 𝕜 v w =
      ‖⟪((‖v‖⁻¹ : ℝ) : 𝕜) • v, ((‖w‖⁻¹ : ℝ) : 𝕜) • w⟫_𝕜‖ ^ 2 := fun hv hw => by
    rw [← csqK_smul (u hv) (u hw), csqK, n hv, n hw]; simp
  have z : ∀ {v w : V} {s t : 𝕜}, ⟪v, w⟫_𝕜 = 0 → ⟪s • v, t • w⟫_𝕜 = 0 := fun h => by
    rw [inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]
  rw [c hp hq, c hp hb, c ha hq]
  exact pathK_unit h3 (n hp) (n ha) (n hb) (n hq) (z pa) (z ab) (z bq)

/-- **Dimension 3 over ℝ or ℂ**: the relations hold, hence every inequality proved for `Tup`. -/
theorem IsRingK.tup (h3 : Module.finrank 𝕜 V = 3) {r : Fin 5 → V} (h : IsRingK 𝕜 r) : Tup (diagK 𝕜 r) := by
  refine ⟨fun _ => by unfold diagK csqK; positivity, fun _ => csqK_le_one _ _, fun i => ?_⟩
  have := pathK h3 (h.ne_zero (i + 1)) (h.ne_zero (i + 2)) (h.ne_zero (i + 3)) (h.ne_zero (i + 4))
    (by have := h.orth (i + 1); rwa [add_assoc] at this)
    (by have := h.orth (i + 2); rwa [add_assoc] at this) (by have := h.orth (i + 3); rwa [add_assoc] at this)
  unfold diagK
  rw [csqK_comm (r (i + 4)) (r (i + 1)), this, add_assoc, add_assoc, add_assoc, add_assoc]
  rfl

/-- The diagonals of a ring in a 3-dimensional real or complex space are those of a ring in real 3-space. -/
theorem IsRingK.mem_folded (h3 : Module.finrank 𝕜 V = 3) {r : Fin 5 → V} (h : IsRingK 𝕜 r) :
    diagK 𝕜 r ∈ folded := by
  have t := h.tup h3
  rw [folded_eq]; exact ⟨fun i => ⟨t.nonneg i, t.le_one i⟩, t.four⟩

/-- 010b over ℝ or ℂ. -/
theorem strongOverlapK (h3 : Module.finrank 𝕜 V = 3) {a b : Fin 5 → V} (ha : IsRingK 𝕜 a) (hb : IsRingK 𝕜 b)
    (h : diagK 𝕜 a 0 = diagK 𝕜 b 0) :
    4 * defect (diagK 𝕜 a) + 29 / 8 * defect (diagK 𝕜 b) + wt (diagK 𝕜 b) 0 + wt (diagK 𝕜 b) 2 ≤ 1 :=
  strong_tup (ha.tup h3) (hb.tup h3) h

end

/-- **The hull over ℂ³ is the hull over ℝ³.** -/
theorem hull_complex :
    convexHull ℝ {x | ∃ r : Fin 5 → EuclideanSpace ℂ (Fin 3), IsRingK ℂ r ∧ diagK ℂ r = x} = hull := by
  rw [← hullFolded]
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨r, h, rfl⟩; exact h.mem_folded (by simp)
  · rintro _ ⟨r, h, rfl⟩
    let c : E → EuclideanSpace ℂ (Fin 3) := fun v => !₂[(v 0 : ℂ), (v 1 : ℂ), (v 2 : ℂ)]
    have ci : ∀ v w, ⟪c v, c w⟫_ℂ = ((⟪v, w⟫_ℝ : ℝ) : ℂ) := fun v w => by
      rw [inner_eq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [c]; ring
    have cn : ∀ v, ‖c v‖ ^ 2 = ‖v‖ ^ 2 := fun v => by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ci, real_inner_self_eq_norm_sq]; exact Complex.ofReal_re _
    refine ⟨fun i => c (r i), ⟨fun i h0 => h.ne_zero i ?_, fun i => by rw [ci, h.orth i]; simp⟩, ?_⟩
    · have := cn (r i); rw [h0, norm_zero] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    · funext i; unfold diagK diag csqK csq
      rw [ci, cn, cn, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Other dimensions -/

/-- `S ≤ 2` in every real inner product space. -/
theorem sum_le_two {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (r : Fin 5 → V)
    (h0 : ∀ i, r i ≠ 0) (h : ∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0) : ∑ i : Fin 5, csq (r (i + 4)) (r (i + 1)) ≤ 2 := by
  have a := pathLe (r 4) (r 0) (r 1) (r 2) (h0 _) (h0 _) (h0 _) (h0 _) (h 4) (h 0) (h 1)
  have b := pathLe (r 3) (r 4) (r 0) (r 1) (h0 _) (h0 _) (h0 _) (h0 _) (h 3) (h 4) (h 0)
  have e := edge2 (v := r 0) (h0 2) (h0 3) (h 2)
  rw [Fin.sum_univ_five]
  change csq (r 4) (r 1) + csq (r 0) (r 2) + csq (r 1) (r 3) + csq (r 2) (r 4) + csq (r 3) (r 0) ≤ 2
  rw [csq_comm (r 2) (r 4), csq_comm (r 1) (r 3)]
  rw [csq_comm (r 0) (r 3)] at e
  nlinarith [mul_nonneg (csq_nonneg (r 4) (r 1)) (sub_nonneg.2 e)]

/-- In dimension 4 the bound `2 - S ≤ H(x)`, the relations and the tangent at `(1, 1)` all fail:
the ring `e₁, e₂, e₃, e₄, e₂ + e₃` has `x = (1/2, 0, 0, 1/2, 0)`. -/
theorem dimension_four : ∃ r : Fin 5 → EuclideanSpace ℝ (Fin 4), (∀ i, r i ≠ 0) ∧
    (∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0) ∧
    let x : Fin 5 → ℝ := fun i => csq (r (i + 4)) (r (i + 1))
    H (x 1) < defect x ∧ x 1 ≠ (1 - x 3) * (1 - x 4) ∧ ¬Tan x 0 1 1 := by
  let r : Fin 5 → EuclideanSpace ℝ (Fin 4) :=
    ![!₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[0, 0, 1, 0], !₂[0, 0, 0, 1], !₂[0, 1, 1, 0] ]
  have hx : (fun i => csq (r (i + 4)) (r (i + 1))) = ![1 / 2, 0, 0, 1 / 2, 0] := by
    funext i
    simp only [csq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [r] <;> norm_num
  refine ⟨r, fun i h => ?_, fun i => ?_, ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
    fin_cases i <;> simp [r] at h0 h1 h2 h3
  · simp only [PiLp.inner_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [r]
  · intro x
    have : x = ![1 / 2, 0, 0, 1 / 2, 0] := hx
    rw [this]
    refine ⟨?_, ?_, ?_⟩
    · rw [defect_eq]; simp [H]; norm_num
    · simp; norm_num
    · unfold Tan
      rw [show (0 + 2 : Fin 5) = 2 from rfl, show (0 + 3 : Fin 5) = 3 from rfl, wt0, wt2, wt3, defect_eq]
      simp; norm_num

end Pentagon
