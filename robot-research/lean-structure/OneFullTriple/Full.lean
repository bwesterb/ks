import OneFullTriple.Numbers

/-! Sections 2 to 4: one full triple and at most eight binary pairs. -/

open scoped InnerProductSpace
open Real

set_option linter.unusedSectionVars false

namespace OneFullTriple

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {A : Finset P} {r u w a b k z T T' : P}

/-! ### Long options -/

/-- `A` contains exactly the longer option of each pair (one of the two if both have length one). -/
def Long (A : Finset P) : Prop := ∀ T ∈ A, 1 ≤ ‖T‖ ∧ opp T ∉ A

theorem Long.zero (h : Long A) : (0 : P) ∉ A := fun h0 => by have := (h 0 h0).1; rw [norm_zero] at this; linarith

theorem Long.mono (h : Long A) {B : Finset P} (hB : B ⊆ A) : Long B := fun T hT => ⟨(h T (hB hT)).1, fun e => (h T (hB hT)).2 (hB e)⟩

open Classical in
/-- Every list of pairs can be written with the longer options; pairs given twice are dropped. -/
theorem exists_long (A : Finset P) (h0 : (0 : P) ∉ A) : ∃ B : Finset P, B.card ≤ A.card ∧ Long B ∧ ∀ r, Blocks A r → Blocks B r := by
  suffices ∃ B : Finset P, B.card ≤ A.card ∧ Long B ∧ ∀ T ∈ A, T ∈ B ∨ opp T ∈ B by
    obtain ⟨B, h1, h2, h3⟩ := this
    refine ⟨B, h1, h2, fun r h c hc hr => ?_⟩
    obtain ⟨T, hT, n1, n2⟩ := h c hc hr
    rcases h3 T hT with h | h
    · exact ⟨T, h, n1, n2⟩
    · exact ⟨_, h, n2, by rwa [opp_opp]⟩
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, fun T hT => absurd hT (Finset.notMem_empty _), fun T hT => absurd hT (Finset.notMem_empty _)⟩
  | insert a A ha ih =>
    rw [Finset.mem_insert, not_or] at h0
    obtain ⟨B, h1, h2, h3⟩ := ih h0.2
    rw [Finset.card_insert_of_notMem ha]
    by_cases hB : a ∈ B ∨ opp a ∈ B
    · refine ⟨B, by omega, h2, fun T hT => ?_⟩
      rcases Finset.mem_insert.1 hT with rfl | hT
      exacts [hB, h3 T hT]
    rw [not_or] at hB
    have a0 : a ≠ 0 := fun e => h0.1 e.symm
    have add : ∀ l : P, 1 ≤ ‖l‖ → l ∉ B → opp l ∉ B → (l = a ∨ opp l = a) → ∃ B' : Finset P, B'.card ≤ A.card + 1 ∧ Long B' ∧
        ∀ T ∈ insert a A, T ∈ B' ∨ opp T ∈ B' := by
      intro l l1 m1 m2 e
      have l0 : l ≠ 0 := by rintro rfl; rw [norm_zero] at l1; linarith
      refine ⟨insert l B, (Finset.card_insert_le _ _).trans (by omega), fun T hT => ?_, fun T hT => ?_⟩
      · rcases Finset.mem_insert.1 hT with rfl | hT
        · exact ⟨l1, fun h => by rcases Finset.mem_insert.1 h with h | h; exacts [ne_opp l0 h.symm, m2 h]⟩
        · refine ⟨(h2 T hT).1, fun h => ?_⟩
          rcases Finset.mem_insert.1 h with h | h
          · exact m2 (by rw [← h, opp_opp]; exact hT)
          · exact (h2 T hT).2 h
      · rcases Finset.mem_insert.1 hT with rfl | hT
        · rcases e with rfl | e
          · exact Or.inl (Finset.mem_insert_self _ _)
          · right; rw [← e, opp_opp]; exact Finset.mem_insert_self _ _
        · exact (h3 T hT).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)
    rcases le_total 1 ‖a‖ with h | h
    · exact add a h hB.1 hB.2 (Or.inl rfl)
    · refine add (opp a) ?_ hB.2 (by rw [opp_opp]; exact hB.1) (Or.inr (opp_opp a))
      rw [norm_opp]; exact (one_le_inv₀ (norm_pos_iff.2 a0)).2 h

/-- **Only strictly longer long options block a short option** (apart from its own partner). -/
theorem Long.blocker (hA : Long A) (hT : T ∈ A) (ne : T' ≠ T) (h : Conflict T' (opp T)) : ‖T‖ < ‖T'‖ := by
  have p := (hA T hT).1
  have h1 := h.one_le
  rw [norm_opp] at h1
  by_contra hh
  have e := h.eq_opp (by rw [norm_opp, ← div_eq_mul_inv, div_le_one (by linarith)]; exact not_lt.1 hh)
  exact ne (by rw [← opp_opp T, e, opp_opp])

open Classical in
/-- **Section 4, omitting pairs.**  The pairs in `D` can be left out if their short options are blocked neither by the root `a` nor by
a long option that is kept. -/
theorem Blocks.omit (hA : Long A) {D : Finset P} (hD : D ⊆ A)
    (h : ∀ T ∈ D, ¬Conflict a (opp T) ∧ ∀ T' ∈ A, T' ∉ D → ¬Conflict T' (opp T)) (hb : Blocks A a) : Blocks (A \ D) a := by
  intro c hc ha
  by_contra hh
  push Not at hh
  have opts : ∀ T ∈ D, ∀ T' ∈ A, ¬Conflict (opp T') (opp T) := by
    intro T hT T' hT' h
    have e := h.eq_opp (by
      rw [norm_opp, norm_opp, ← mul_inv]
      exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (hA _ hT').1 (hA _ (hD hT)).1))
    rw [opp_opp] at e
    exact (hA T (hD hT)).2 (e ▸ hT')
  obtain ⟨T, hT, n1, n2⟩ := hb ({w | w ∈ c ∧ (w = a ∨ ∃ T ∈ A, T ∉ D ∧ (w = T ∨ w = opp T))} ∪ {w | ∃ T ∈ D, w = opp T}) (by
    have mix : ∀ u, (u = a ∨ ∃ T ∈ A, T ∉ D ∧ (u = T ∨ u = opp T)) → ∀ T ∈ D, ¬Conflict u (opp T) := by
      rintro u (rfl | ⟨T', hT', n, rfl | rfl⟩) T hT
      · exact (h T hT).1
      · exact (h T hT).2 _ hT' n
      · exact opts T hT T' hT'
    rintro u (hu | ⟨T, hT, rfl⟩) w (hw | ⟨T', hT', rfl⟩) hu'
    · exact hc u hu.1 w hw.1 hu'
    · exact mix u hu.2 T' hT' hu'
    · exact mix w hw.2 T hT hu'.symm
    · exact opts T' hT' T (hD hT) hu') (Or.inl ⟨ha, Or.inl rfl⟩)
  rw [Set.mem_union, not_or] at n1 n2
  by_cases m : T ∈ D
  · exact n2.2 ⟨T, m, rfl⟩
  · by_cases hc' : T ∈ c
    · exact n1.1 ⟨hc', Or.inr ⟨T, hT, m, Or.inl rfl⟩⟩
    · exact n2.1 ⟨hh T (Finset.mem_sdiff.2 ⟨hT, m⟩) hc', Or.inr ⟨T, hT, m, Or.inr rfl⟩⟩

/-! ### The full triple -/

theorem overlap_pos (r : P) : 0 < overlap r := by unfold overlap; positivity

theorem sq_eq (r : P) : ‖r‖ ^ 2 = (overlap r)⁻¹ - 1 := by rw [overlap, inv_inv]; ring

theorem Triple.swap (h : Triple a b k) : Triple b a k := ⟨h.ab.symm, h.bk, h.ak, by linarith [h.sum]⟩
theorem Triple.rot (h : Triple a b k) : Triple b k a := ⟨h.bk, h.ab.symm, h.ak.symm, by linarith [h.sum]⟩

/-- **In the plane three slopes in conflict with each other are a full triple**: the condition on the squared overlaps is automatic. -/
theorem Triple.of_plane [FiniteDimensional ℝ P] (hP : Module.finrank ℝ P ≤ 2) (ab : Conflict a b) (ak : Conflict a k) (bk : Conflict b k) :
    Triple a b k := by
  refine ⟨ab, ak, bk, ?_⟩
  have dep : ¬LinearIndependent ℝ ![a, b, k] := fun h => by have := h.fintype_card_le_finrank; simp at this; omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 dep
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val] at hg
  have h1 : ⟪a, b⟫_ℝ = -1 := ab
  have h2 : ⟪a, k⟫_ℝ = -1 := ak
  have h3 : ⟪b, k⟫_ℝ = -1 := bk
  have h1' : ⟪b, a⟫_ℝ = -1 := ab.symm
  have h2' : ⟪k, a⟫_ℝ = -1 := ak.symm
  have h3' : ⟪k, b⟫_ℝ = -1 := bk.symm
  have ea := congrArg (fun z => ⟪z, a⟫_ℝ) hg
  have eb := congrArg (fun z => ⟪z, b⟫_ℝ) hg
  have ek := congrArg (fun z => ⟪z, k⟫_ℝ) hg
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, h1, h2, h3, h1', h2', h3', real_inner_self_eq_norm_sq] at ea eb ek
  have e : ∀ r : P, overlap r * (1 + ‖r‖ ^ 2) = 1 := fun r => inv_mul_cancel₀ (by positivity)
  have ga : g 0 = (g 0 + g 1 + g 2) * overlap a := by linear_combination overlap a * ea - g 0 * e a
  have gb : g 1 = (g 0 + g 1 + g 2) * overlap b := by linear_combination overlap b * eb - g 1 * e b
  have gk : g 2 = (g 0 + g 1 + g 2) * overlap k := by linear_combination overlap k * ek - g 2 * e k
  have s0 : g 0 + g 1 + g 2 ≠ 0 := by
    intro s0
    rw [s0, zero_mul] at ga gb gk
    fin_cases i
    exacts [hi ga, hi gb, hi gk]
  refine mul_left_cancel₀ s0 ?_
  linear_combination -(ga + gb + gk)

/-- The weighted sum of the slopes of a full triple is zero. -/
theorem Triple.center (h : Triple a b k) : overlap a • a + overlap b • b + overlap k • k = 0 := by
  have e : ∀ r : P, overlap r * ‖r‖ ^ 2 = 1 - overlap r := by
    intro r; rw [sq_eq, mul_sub, mul_inv_cancel₀ (overlap_pos r).ne', mul_one]
  have ab : ⟪a, b⟫_ℝ = -1 := h.ab
  have ak : ⟪a, k⟫_ℝ = -1 := h.ak
  have bk : ⟪b, k⟫_ℝ = -1 := h.bk
  have ea := e a
  have eb := e b
  have ek := e k
  have s := h.sum
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq_real, norm_add_sq_real]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, ab, ak, bk, Real.norm_eq_abs, sq_abs]
  linear_combination overlap a * ea + overlap b * eb + overlap k * ek - (overlap a + overlap b + overlap k) * s

/-- **A slope that is blocked by two roots is at least as long as the third root.**  (In the plane it is the third root.) -/
theorem Triple.norm_le_of_two (h : Triple a b k) {S : P} (ha : Conflict a S) (hb : Conflict b S) : ‖k‖ ≤ ‖S‖ := by
  have e := congrArg (fun z => ⟪z, S⟫_ℝ) h.center
  have ha : ⟪a, S⟫_ℝ = -1 := ha
  have hb : ⟪b, S⟫_ℝ = -1 := hb
  simp only [inner_add_left, real_inner_smul_left, ha, hb, inner_zero_left] at e
  have k0 := overlap_pos k
  have ks := sq_eq k
  have : ⟪k, S⟫_ℝ = ‖k‖ ^ 2 := by
    rw [ks]; field_simp; linarith [h.sum]
  have c := real_inner_le_norm k S
  rw [this] at c
  rcases eq_or_lt_of_le (norm_nonneg k) with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

/-- `R² = 1 + d/(c(a) c(b)) < 4.68`. -/
theorem Triple.prod_lt (h : Triple a b k) (ha : overlap a < 0.364) (hb : overlap b < 0.364) (hk : overlap k < 0.364) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 < 4.68 := by
  have a0 := overlap_pos a
  have b0 := overlap_pos b
  have s := h.sum
  rw [sq_eq, sq_eq]
  have m : 0.099 < overlap a * overlap b := by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]
  have e : ((overlap a)⁻¹ - 1) * ((overlap b)⁻¹ - 1) = 1 + overlap k / (overlap a * overlap b) := by
    field_simp; linarith
  rw [e]
  have : overlap k / (overlap a * overlap b) < 3.68 := by rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

open InnerProductGeometry in
/-- **The claim of section 3.**  If `S_i` is blocked by the root `a` and `S_j` by the root `b`, then `S_j` is not blocked by `T_i`. -/
theorem Triple.claim (h : Triple a b k) (ha : overlap a < 0.364) (hb : overlap b < 0.364) (hk : overlap k < 0.364)
    (hT : T ≠ 0) (hT' : T' ≠ 0) (l : 1.01 < ‖T'‖ ^ 2) (h1 : Conflict a (opp T)) (h2 : Conflict b (opp T')) : ¬Conflict T (opp T') := by
  intro h3
  have s1 := (step_iff hT).2 h1
  have s2 := (step_iff hT').2 h2
  have s3 := (step_iff hT').2 h3
  have a0 : 0 < ‖a‖ := (norm_pos_iff.2 hT).trans_le s1.norm_le
  have b0 : 0 < ‖b‖ := (norm_pos_iff.2 hT').trans_le s2.norm_le
  have t0 := norm_pos_iff.2 hT
  have R := h.prod_lt ha hb hk
  have cd : cos (angle a b) = -1 / (‖a‖ * ‖b‖) := by rw [InnerProductGeometry.cos_angle]; congr 1; exact h.ab
  have d0 : 0 < angle a b := by
    refine lt_of_le_of_ne (angle_nonneg _ _) fun e => ?_
    rw [← e, cos_zero] at cd
    have : -1 / (‖a‖ * ‖b‖) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith
  have tri : angle a b ≤ ∑ i : Fin 3, ![angle a T, angle T T', angle b T'] i := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have := angle_le_angle_add_angle a T b
    have := angle_le_angle_add_angle T T' b
    rw [angle_comm T' b] at this
    linarith
  have main := prod_cos_le Finset.univ ![angle a T, angle T T', angle b T'] (n := 3) (by norm_num) (by simp)
    (fun i _ => by fin_cases i <;> exact angle_nonneg _ _)
    (fun i _ => by fin_cases i; exacts [(s1.angle_lt hT).le, (s3.angle_lt hT').le, (s2.angle_lt hT').le]) d0
    (by push_cast; linarith [angle_le_pi a b, pi_pos]) tri
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at main
  rw [s1.cos_angle hT, s2.cos_angle hT', s3.cos_angle hT'] at main
  push_cast at main
  have tr := cos_three_mul (angle a b / 3)
  rw [show 3 * (angle a b / 3) = angle a b by ring, cd] at tr
  generalize cos (angle a b / 3) = c at main tr
  have e1 : ‖T‖ / ‖a‖ * (‖T'‖ / ‖T‖) * (‖T'‖ / ‖b‖) = ‖T'‖ ^ 2 / (‖a‖ * ‖b‖) := by field_simp
  rw [e1] at main
  have R0 : 0 < ‖a‖ * ‖b‖ := by positivity
  rw [← mul_pow] at R
  generalize ‖a‖ * ‖b‖ = R' at main tr R R0
  generalize ‖T'‖ ^ 2 = q at main l
  rw [div_le_iff₀ R0] at main
  rw [div_eq_iff R0.ne'] at tr
  -- `u = R c³`, `4u + 1 = 3 c R`
  have e : (4 * (c ^ 3 * R') + 1) ^ 3 = 27 * R' ^ 2 * (c ^ 3 * R') := by
    have : 4 * (c ^ 3 * R') + 1 = 3 * c * R' := by linarith
    rw [this]; ring
  have hu : 1.01 < c ^ 3 * R' := by linarith
  generalize c ^ 3 * R' = u at e hu
  have : 27 * R' ^ 2 * u < 27 * 4.68 * u := by nlinarith
  nlinarith [sq_nonneg (u - 1.01), mul_pos (sub_pos.2 hu) (sub_pos.2 hu), mul_pos (mul_pos (sub_pos.2 hu) (sub_pos.2 hu)) (sub_pos.2 hu)]

end OneFullTriple
