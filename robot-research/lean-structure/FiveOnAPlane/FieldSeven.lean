import FiveOnAPlane.ExampleSeven
import FiveOnAPlane.FieldSevenData

/-! # The field of the two placements has degree ten (math-model 053c, sections 3 and 4) -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane CosineField Polynomial

namespace FiveOnAPlane

/-! ### The quintic is irreducible -/

/-- The polynomial with the root `26 X`: `26⁴ P(T/26)`. -/
noncomputable def monicP (R : Type) [CommRing R] : R[X] :=
  X ^ 5 + C 556 * X ^ 4 + C 28860 * X ^ 3 - C 856492 * X ^ 2 - C 10510448 * X - C 43412720

theorem monicP_nat (R : Type) [CommRing R] [Nontrivial R] : (monicP R).natDegree = 5 := by unfold monicP; compute_degree!

theorem monicP_monic (R : Type) [CommRing R] [Nontrivial R] : (monicP R).Monic := by unfold monicP; monicity!

theorem monicP_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (monicP R).map f = monicP S := by
  simp [monicP, map_ofNat f]

instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

theorem no_root29 : ∀ b : ZMod 29,
    (-b) ^ 5 + 556 * (-b) ^ 4 + 28860 * (-b) ^ 3 - 856492 * (-b) ^ 2 - 10510448 * -b - 43412720 ≠ 0 := by decide +kernel

theorem no_quadratic29 : ∀ a b : ZMod 29,
    (-10510448) - b * (28860 - b - a * (556 - a)) - a * ((-856492) - b * (556 - a) - a * (28860 - b - a * (556 - a))) = 0 →
      (-43412720) - b * ((-856492) - b * (556 - a) - a * (28860 - b - a * (556 - a))) ≠ 0 := by decide +kernel

/-- **Irreducible modulo 29**: no factor of degree one or two. -/
theorem irreducible29 : Irreducible (monicP (ZMod 29)) := by
  have hm := monicP_monic (ZMod 29)
  rw [hm.irreducible_iff_lt_natDegree_lt (fun h => by have := congrArg natDegree h; rw [monicP_nat] at this; simp at this)]
  intro q hq hd hdvd
  rw [monicP_nat, Finset.mem_Ioc] at hd
  have hd' : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  rcases hd' with h | h
  · have e : q = X + C (q.coeff 0) := by
      have := hq.as_sum; rw [h] at this; simpa [Finset.sum_range_succ, add_comm] using this
    generalize q.coeff 0 = b at e
    have hr : (monicP (ZMod 29)).eval (-b) = 0 := by
      obtain ⟨g, hg⟩ := hdvd; rw [hg, e]; simp
    simp only [monicP, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hr
    exact no_root29 b hr
  · have e : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      have := hq.as_sum; rw [h] at this; rw [this]; simp [Finset.sum_range_succ]; ring
    generalize q.coeff 0 = b at e
    generalize q.coeff 1 = a at e
    have hr : q ∣ C ((-10510448) - b * (28860 - b - a * (556 - a)) - a * ((-856492) - b * (556 - a) - a * (28860 - b - a * (556 - a)))) * X +
        C ((-43412720) - b * ((-856492) - b * (556 - a) - a * (28860 - b - a * (556 - a)))) := by
      have : C ((-10510448) - b * (28860 - b - a * (556 - a)) - a * ((-856492) - b * (556 - a) - a * (28860 - b - a * (556 - a)))) * X +
        C ((-43412720) - b * ((-856492) - b * (556 - a) - a * (28860 - b - a * (556 - a)))) = monicP (ZMod 29) -
          q * (X ^ 3 + C (556 - a) * X ^ 2 + C (28860 - b - a * (556 - a)) * X +
            C ((-856492) - b * (556 - a) - a * (28860 - b - a * (556 - a)))) := by
        rw [e, monicP]; simp only [C_sub, C_mul, C_neg]; ring
      rw [this]; exact dvd_sub hdvd (dvd_mul_right _ _)
    have h0 := eq_zero_of_dvd_of_natDegree_lt hr (by rw [h]; exact (natDegree_linear_le).trans_lt (by norm_num))
    have c1 := congrArg (fun p => coeff p 1) h0
    have c0 := congrArg (fun p => coeff p 0) h0
    simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_X_zero, coeff_C_zero, coeff_zero, mul_one, mul_zero, zero_add] at c1 c0
    rw [coeff_C_of_ne_zero one_ne_zero, add_zero] at c1
    exact no_quadratic29 a b c1 c0

/-- **The quintic is irreducible over ℚ**, for the root `26 X`. -/
theorem irreducibleQ : Irreducible (monicP ℚ) := by
  have h1 : Irreducible (monicP ℤ) :=
    (monicP_monic ℤ).irreducible_of_irreducible_map (Int.castRingHom (ZMod 29)) _ (by rw [monicP_map]; exact irreducible29)
  have := ((monicP_monic ℤ).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 h1
  rwa [monicP_map] at this

open IntermediateField

theorem root26 : aeval (26 * X7) (monicP ℚ) = 0 := by
  have h := X7_root
  unfold quintic at h
  simp only [monicP, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
  push_cast
  linear_combination 456976 * h

theorem integral7 : IsIntegral ℚ X7 := by
  have : IsIntegral ℚ (26 * X7) := ⟨monicP ℚ, monicP_monic ℚ, by simpa [aeval_def] using root26⟩
  have h2 := this.mul (isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 1 / 26))
  have e : 26 * X7 * algebraMap ℚ ℝ (1 / 26) = X7 := by simp; ring
  rwa [e] at h2

/-- The field of the root of the quintic. -/
noncomputable abbrev K7 : IntermediateField ℚ ℝ := ℚ⟮X7⟯

/-- **Its degree is five.** -/
theorem degree5 : Module.finrank ℚ K7 = 5 := by
  have hi : IsIntegral ℚ (26 * X7) := ⟨monicP ℚ, monicP_monic ℚ, by simpa [aeval_def] using root26⟩
  have e : K7 = ℚ⟮26 * X7⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      have h1 : 26 * X7 ∈ ℚ⟮26 * X7⟯ := mem_adjoin_simple_self ℚ _
      have := div_mem h1 (ofNat_mem _ 26 : (26 : ℝ) ∈ ℚ⟮26 * X7⟯)
      rwa [mul_div_cancel_left₀ _ (by norm_num)] at this
    · rw [adjoin_simple_le_iff]
      exact mul_mem (ofNat_mem _ 26) (mem_adjoin_simple_self ℚ _)
  rw [e, adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic irreducibleQ root26 (monicP_monic ℚ), monicP_nat]

/-! ### The discriminant is not a square: its norm is not -/

/-- The root as an element of its field. -/
noncomputable def g7 : K7 := AdjoinSimple.gen ℚ X7

theorem g7_val : (g7 : ℝ) = X7 := AdjoinSimple.coe_gen ℚ X7

/-- **The norm of the discriminant is the number of the text.** -/
theorem norm7 {d : K7} (hd : (d : ℝ) = disc7) : Algebra.norm ℚ d = 317343859841433600 / 371293 := by
  let pb := adjoin.powerBasis integral7
  have h5 : pb.dim = 5 := by rw [← pb.finrank]; exact degree5
  let b := pb.basis.reindex (finCongr h5)
  have hb : ∀ i, b i = g7 ^ (i : ℕ) := fun i => by
    simp only [b, Module.Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  have hM : (Algebra.leftMulMatrix b d).transpose = mat7 := by
    ext j i
    rw [Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul]
    have e : d * b j = ∑ i, mat7 j i • b i := by
      apply Subtype.ext
      have c : ∀ (q : ℚ) (k : ℕ), (((q • g7 ^ k : K7)) : ℝ) = (q : ℝ) * X7 ^ k := fun q k => by
        rw [Algebra.smul_def]; push_cast; rw [g7_val]; rfl
      simp only [hb]
      rw [Fin.sum_univ_five]
      push_cast [c]
      rw [hd, g7_val]
      fin_cases j
      · refine mat7_0.trans ?_; simp [mat7]
      · refine mat7_1.trans ?_; simp [mat7]
      · refine mat7_2.trans ?_; simp [mat7]
      · refine mat7_3.trans ?_; simp [mat7]
      · refine mat7_4.trans ?_; simp [mat7]
    rw [e, b.repr_sum_self]
  rw [Algebra.norm_eq_matrix_det b, ← Matrix.det_transpose, hM, mat7_det]

theorem disc7_not_square (s : K7) : (s : ℝ) ^ 2 ≠ disc7 := by
  intro h
  have := norm7 (d := s ^ 2) (by push_cast; exact h)
  rw [map_pow] at this
  have sq : IsSquare (317343859841433600 / 371293 : ℚ) := ⟨_, by rw [← this, sq]⟩
  revert sq; rw [Rat.isSquare_iff]
  rintro ⟨-, h⟩
  have e : (317343859841433600 / 371293 : ℚ).den = 371293 := by norm_num
  rw [e] at h
  obtain ⟨r, hr⟩ := h
  have : r ≤ 700 := by nlinarith
  have : 600 ≤ r := by nlinarith
  interval_cases r <;> omega

/-! ### The field of the angles -/

theorem Y7_mem : Y7 ∈ K7 := by
  have h := mem_adjoin_simple_self ℚ X7
  unfold Y7
  exact div_mem (add_mem (add_mem (sub_mem (sub_mem (mul_mem (neg_mem (ofNat_mem _ _)) (pow_mem h 4)) (mul_mem (ofNat_mem _ _) (pow_mem h 3)))
    (mul_mem (ofNat_mem _ _) (pow_mem h 2))) (mul_mem (ofNat_mem _ _) h)) (ofNat_mem _ _)) (ofNat_mem _ _)

theorem coeff_mem : qa ∈ K7 ∧ qb ∈ K7 ∧ qc ∈ K7 := by
  have h := mem_adjoin_simple_self ℚ X7
  have h' := Y7_mem
  have t : (2 : ℝ) ∈ K7 := ofNat_mem _ 2
  have o : (1 : ℝ) ∈ K7 := one_mem _
  refine ⟨?_, ?_, ?_⟩
  · exact mul_mem (add_mem (add_mem o h) (mul_mem h h')) (mul_mem h h')
  · exact neg_mem (mul_mem h (add_mem (add_mem (mul_mem h h') (mul_mem t h)) t))
  · exact add_mem (sub_mem o (pow_mem h 2)) (mul_mem h h')

theorem w7_root (e : Bool) : qa * w7 e ^ 2 + qb * w7 e + qc = 0 := w7_iff.2 (by cases e <;> simp)

theorem w7_not_mem (e : Bool) : w7 e ∉ K7 := by
  intro h
  obtain ⟨ha, hb, hc⟩ := coeff_mem
  have hs : 2 * qa * w7 e + qb ∈ K7 := add_mem (mul_mem (mul_mem (ofNat_mem _ 2) ha) h) hb
  exact disc7_not_square ⟨_, hs⟩ (by unfold disc7; linear_combination 4 * qa * w7_root e)

/-- **The degree of `w` over the field of the quintic is two.** -/
theorem degree2 (e : Bool) : Module.finrank K7 K7⟮w7 e⟯ = 2 := by
  obtain ⟨ha, hb, hc⟩ := coeff_mem
  have a0 := disc7_pos.1.ne'
  let p : K7[X] := X ^ 2 + C (⟨qb, hb⟩ / ⟨qa, ha⟩) * X + C (⟨qc, hc⟩ / ⟨qa, ha⟩)
  have pm : p.Monic := by simp only [p]; monicity!
  have pd : p.natDegree = 2 := by simp only [p]; compute_degree!
  have p0 : aeval (w7 e) p = 0 := by
    simp only [p, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change w7 e ^ 2 + qb / qa * w7 e + qc / qa = 0
    field_simp; linear_combination w7_root e
  have hi : IsIntegral K7 (w7 e) := ⟨p, pm, by simpa [aeval_def] using p0⟩
  rw [adjoin.finrank hi]
  have h1 := natDegree_le_of_dvd (minpoly.dvd K7 (w7 e) p0) pm.ne_zero
  have h2 := minpoly.natDegree_pos hi
  have h3 : (minpoly K7 (w7 e)).natDegree ≠ 1 := by
    rw [Ne, minpoly.natDegree_eq_one_iff]
    rintro ⟨s, hs⟩
    exact w7_not_mem e (hs ▸ s.2)
  omega

theorem degree10 (e : Bool) : Module.finrank ℚ (K7⟮w7 e⟯.restrictScalars ℚ) = 10 := by
  have := Module.finrank_mul_finrank ℚ K7 K7⟮w7 e⟯
  rw [degree5, degree2] at this
  exact this.symm

/-- Coordinates in a subfield. -/
theorem vec7_coord {F : Subfield ℝ} {x y w : ℝ} (hX : x ^ 2 ∈ F) (hY : y ^ 2 ∈ F) (hw : w ∈ F) (i : ℕ) :
    ∃ p ∈ F, ∃ q ∈ F, ∃ r ∈ F, vec7 x y w i = tv x y p q r := by
  generalize hx : x ^ 2 = X at hX
  generalize hy : y ^ 2 = Y at hY
  have o : (1 : ℝ) ∈ F := one_mem _
  have z : (0 : ℝ) ∈ F := zero_mem _
  have t : (2 : ℝ) ∈ F := ofNat_mem _ 2
  have t3 : (3 : ℝ) ∈ F := ofNat_mem _ 3
  have t4 : (4 : ℝ) ∈ F := ofNat_mem _ 4
  unfold vec7
  rw [hx, hy]
  split <;> refine ⟨_, ?_, _, ?_, _, ?_, rfl⟩ <;>
    repeat' first | assumption | apply neg_mem | apply add_mem | apply sub_mem | apply mul_mem

/-- **The field of the squared cosines of any copy is generated by the root `X` of the quintic and the root `w` of the quadratic
equation.** -/
theorem field7_eq {Y : Type} {y : Y → E} {e : Bool} {l : ℕ → Y} (h : IsCopy y 24 (ex7 e) l) :
    cosField y = (K7⟮w7 e⟯.restrictScalars ℚ).toSubfield := by
  have sX : Real.sqrt X7 ^ 2 = X7 := Real.sq_sqrt X7_pos.le
  have Yp : 0 < Y7 := by linarith [Y7_bounds.1]
  have sY : Real.sqrt Y7 ^ 2 = Y7 := Real.sq_sqrt Yp.le
  have kX : ∀ x ∈ K7, x ∈ (K7⟮w7 e⟯.restrictScalars ℚ).toSubfield := fun x hx =>
    (K7⟮w7 e⟯).algebraMap_mem ⟨x, hx⟩
  have mX := kX _ (mem_adjoin_simple_self ℚ X7)
  have mY := kX _ Y7_mem
  apply le_antisymm
  · rw [cosField_copy h, Subfield.closure_le]
    rintro _ ⟨i, -, j, -, rfl⟩
    have mw : w7 e ∈ (K7⟮w7 e⟯.restrictScalars ℚ).toSubfield := mem_adjoin_simple_self K7 (w7 e)
    generalize (K7⟮w7 e⟯.restrictScalars ℚ).toSubfield = F at *
    have m : ∀ i j : ℕ, ⟪ex7 e i, ex7 e j⟫_ℝ ∈ F := fun i j => by
      obtain ⟨p, hp, q, hq, r, hr, e1⟩ := vec7_coord (x := Real.sqrt X7) (y := Real.sqrt Y7) (by rwa [sX]) (by rwa [sY]) mw i
      obtain ⟨p', hp', q', hq', r', hr', e2⟩ := vec7_coord (x := Real.sqrt X7) (y := Real.sqrt Y7) (by rwa [sX]) (by rwa [sY]) mw j
      rw [ex7, ex7, e1, e2, inner_tv, sX, sY]
      exact add_mem (add_mem (mul_mem hp hp') (mul_mem mY (mul_mem hq hq'))) (mul_mem (mul_mem mX mY) (mul_mem hr hr'))
    change cosSq _ _ ∈ _
    rw [cosSq_eq]
    exact div_mem (pow_mem (m _ _) 2) (mul_mem (m _ _) (m _ _))
  · obtain ⟨-, L, hL⟩ := h
    have g1 := cosSq_mem y (l 1) (l 2)
    have g2 := cosSq_mem y (l 0) (l 12)
    rw [cosSq_copy L (hL 1 (by norm_num)) (hL 2 (by norm_num))] at g1
    rw [cosSq_copy L (hL 0 (by norm_num)) (hL 12 (by norm_num))] at g2
    have c1 : cosSq (ex7 e 1) (ex7 e 2) = 1 / (1 + X7) := by
      rw [cosSq_eq]; simp only [ex7, vec7, inner_tv, sX, sY]
      have := X7_pos
      field_simp; ring
    have c2 : cosSq (ex7 e 0) (ex7 e 12) = 1 / (1 + X7 * Y7 * w7 e ^ 2) := by
      rw [cosSq_eq]; simp only [ex7, vec7, inner_tv, sX, sY]
      have := X7_pos
      have : 0 < 1 + X7 * Y7 * w7 e ^ 2 := by positivity
      norm_num; left; ring
    rw [c1] at g1
    rw [c2] at g2
    have hX : X7 ∈ cosField y := by
      have := sub_mem (inv_mem g1) (one_mem _); rwa [one_div, inv_inv, add_sub_cancel_left] at this
    have hK : ∀ x ∈ K7, x ∈ cosField y := by
      intro x hx
      have : K7 ≤ (cosField y).toIntermediateField (fun q => by simp) := by
        rw [adjoin_simple_le_iff]; exact hX
      exact this hx
    have hY := hK _ Y7_mem
    have hw2 : w7 e ^ 2 ∈ cosField y := by
      have := div_mem (sub_mem (inv_mem g2) (one_mem _)) (mul_mem hX hY)
      rwa [one_div, inv_inv, add_sub_cancel_left, mul_div_cancel_left₀ _ (mul_pos X7_pos Yp).ne'] at this
    obtain ⟨ha, hb, hc⟩ := coeff_mem
    have hw : w7 e ∈ cosField y := by
      have b0 : qb ≠ 0 := disc7_pos.2.2.1.ne
      have : w7 e = -(qa * w7 e ^ 2 + qc) / qb := by
        rw [eq_div_iff b0]; linear_combination w7_root e
      rw [this]
      exact div_mem (neg_mem (add_mem (mul_mem (hK _ ha) hw2) (hK _ hc))) (hK _ hb)
    have : K7⟮w7 e⟯ ≤ (cosField y).toIntermediateField (K := K7) (fun q => hK _ q.2) := by
      rw [adjoin_simple_le_iff]; exact hw
    exact fun x hx => this hx

/-- **The field of the squared cosines has degree ten over ℚ**, for every copy of each of the two placements. -/
theorem field7_degree {Y : Type} {y : Y → E} {e : Bool} {l : ℕ → Y} (h : IsCopy y 24 (ex7 e) l) :
    Module.finrank ℚ (cosField y) = 10 := by
  rw [← degree10 e]
  exact ((RingEquiv.subfieldCongr (field7_eq h)).toRatAlgEquiv).toLinearEquiv.finrank_eq

theorem raysSeven_copy (e : Bool) : ∃ l : ℕ → Fin 24, IsCopy (raysSeven e) 24 (ex7 e) l := ⟨_, copy_self 24 (by norm_num) (ex7 e)⟩

theorem raysSeven_field (e : Bool) : Module.finrank ℚ (cosField (raysSeven e)) = 10 := field7_degree (raysSeven_copy e).choose_spec

end FiveOnAPlane
