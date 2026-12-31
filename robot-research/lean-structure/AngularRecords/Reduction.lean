import AngularRecords.Share

/-! Sections 3 and 4: two roots, three roots, and the reduction to `FiniteCheck`. -/

open scoped InnerProductSpace
open Real OneFullTriple

set_option linter.unusedSectionVars false

namespace AngularRecords

variable {A : Finset ℂ} {a b c w : ℂ} {β : ℝ}

theorem len_overlap (a : ℂ) : len (overlap a) = ‖a‖ := by
  unfold len
  rw [one_div, ← sq_eq, sqrt_sq (norm_nonneg _)]

/-- `b` follows `a` in the positive direction, by a turn less than `π`. -/
def Pos (a b : ℂ) : Prop := ∃ β, 0 < β ∧ β < π ∧ At a β b

/-- The turn between two roots is the number `gap`. -/
theorem gap_eq (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : Conflict a b) (h0 : 0 < β) (h1 : β < π) (h : At a β b) : gap (overlap a) (overlap b) = β := by
  have na := norm_pos_iff.2 a0
  have nb := norm_pos_iff.2 b0
  have e := (At.self a0).inner a0 h
  have ab : ⟪a, b⟫_ℝ = -1 := ab
  rw [ab, sub_zero] at e
  unfold gap
  rw [len_overlap, len_overlap, show -1 / (‖a‖ * ‖b‖) = cos β by rw [div_eq_iff (by positivity)]; linarith, arccos_cos h0.le h1.le]

variable {pa qa pb qb : ℕ} {Ta Sa Tb Sb : ℕ → ℂ} {da ea db eb : ℕ → ℝ} {θa θb : ℝ}

/-- All options marked for a root. -/
noncomputable def allMarks (T S : ℕ → ℂ) (p q : ℕ) : Finset ℂ := marks T p ∪ marks S q

theorem Records.card_allMarks (h : Records A a pa qa Ta Sa da ea θa) (hA : Long A) (a0 : a ≠ 0) : (allMarks Ta Sa pa qa).card = pa + qa := by
  rw [allMarks, Finset.card_union_of_disjoint, h.plus.card_marks hA a0, h.minus.card_marks hA a0]
  refine Finset.disjoint_left.2 fun w h1 h2 => ?_
  obtain ⟨i, i0, hi, e⟩ := mem_marks.1 h1
  obtain ⟨j, j0, hj, e'⟩ := mem_marks.1 h2
  exact h.disj i j i0 hi j0 hj (e.trans e'.symm)

theorem Records.allMarks_subset (h : Records A a pa qa Ta Sa da ea θa) : allMarks Ta Sa pa qa ⊆ A := by
  intro w hw
  rcases Finset.mem_union.1 hw with h1 | h1
  · obtain ⟨i, i0, hi, rfl⟩ := mem_marks.1 h1; exact h.plus.mem i i0 hi
  · obtain ⟨i, i0, hi, rfl⟩ := mem_marks.1 h1; exact h.minus.mem i i0 hi

open Classical in
/-- **Section 3**: the number of options marked for two roots. -/
theorem pairShare (hA : Long A) (a0 : a ≠ 0) (b0 : b ≠ 0) (ab : Conflict a b) (ha : Records A a pa qa Ta Sa da ea θa) (hb : Records A b pb qb Tb Sb db eb θb)
    (pos : Pos a b) : PairShare (allMarks Ta Sa pa qa ∩ allMarks Tb Sb pb qb).card pa qa pb qb (overlap a) (overlap b) := by
  obtain ⟨β, h0, h1, h⟩ := pos
  have p0 := pi_pos
  unfold PairShare
  rw [gap_eq a0 b0 ab h0 h1 h, len_overlap, len_overlap]
  -- the angles of a common option, seen from both roots
  have uni : ∀ {w x y}, w ≠ 0 → At a x w → At b y w → ∃ n : ℤ, x = β + y + n * (2 * π) := fun w0 hx hy => hx.unique a0 w0 (h.trans b0 hy)
  have ne : ∀ {T : ℕ → ℂ} {i}, T i ∈ A → T i ≠ 0 := fun hi e => hA.zero (e ▸ hi)
  let PP := marks Ta pa ∩ marks Tb pb
  let MM := marks Sa qa ∩ marks Sb qb
  let L (T T' : ℕ → ℂ) (d d' : ℕ → ℝ) (p q : ℕ) (g : ℝ) (w : ℂ) : Prop :=
    ∃ i j, (0 < i ∧ i ≤ p ∧ T i = w) ∧ (0 < j ∧ j ≤ q ∧ T' j = w) ∧ g + d' j ≤ d i
  refine ⟨(marks Ta pa ∩ marks Sb qb).card, (marks Sa qa ∩ marks Tb pb).card, (PP.filter (L Ta Tb da db pa pb β)).card, (MM.filter (L Sb Sa eb ea qb qa β)).card,
    (PP.filter (L Tb Ta db da pb pa (2 * π - β))).card, (MM.filter (L Sa Sb ea eb qa qb (2 * π - β))).card, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : PP ⊆ PP.filter (L Ta Tb da db pa pb β) ∪ PP.filter (L Tb Ta db da pb pa (2 * π - β)) := by
      intro w hw
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hw
      obtain ⟨i, i0, hi, rfl⟩ := mem_marks.1 h1
      obtain ⟨j, j0, hj, e⟩ := mem_marks.1 h2
      obtain ⟨n, hn⟩ := uni (ne (ha.plus.mem i i0 hi)) (ha.plus.at_angle i hi) (e ▸ hb.plus.at_angle j hj)
      rw [one_mul, one_mul] at hn
      rcases le_or_gt 0 n with h | h
      · have : (0 : ℝ) ≤ n := by exact_mod_cast h
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, i, j, ⟨i0, hi, rfl⟩, ⟨j0, hj, e⟩, by nlinarith⟩)
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, j, i, ⟨j0, hj, e⟩, ⟨i0, hi, rfl⟩, by nlinarith⟩)
    have hM : MM ⊆ MM.filter (L Sb Sa eb ea qb qa β) ∪ MM.filter (L Sa Sb ea eb qa qb (2 * π - β)) := by
      intro w hw
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hw
      obtain ⟨i, i0, hi, rfl⟩ := mem_marks.1 h1
      obtain ⟨j, j0, hj, e⟩ := mem_marks.1 h2
      obtain ⟨n, hn⟩ := uni (ne (ha.minus.mem i i0 hi)) (ha.minus.at_angle i hi) (e ▸ hb.minus.at_angle j hj)
      rcases le_or_gt 0 n with h | h
      · have : (0 : ℝ) ≤ n := by exact_mod_cast h
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, j, i, ⟨j0, hj, e⟩, ⟨i0, hi, rfl⟩, by nlinarith⟩)
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, i, j, ⟨i0, hi, rfl⟩, ⟨j0, hj, e⟩, by nlinarith⟩)
    have cP := (Finset.card_le_card hP).trans (Finset.card_union_le _ _)
    have cM := (Finset.card_le_card hM).trans (Finset.card_union_le _ _)
    have all : allMarks Ta Sa pa qa ∩ allMarks Tb Sb pb qb ⊆ (marks Ta pa ∩ marks Sb qb) ∪ (marks Sa qa ∩ marks Tb pb) ∪ (PP ∪ MM) := by
      intro w hw
      simp only [allMarks, PP, MM, Finset.mem_inter, Finset.mem_union] at hw ⊢
      tauto
    have c1 := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
    have c2 := Finset.card_union_le (marks Ta pa ∩ marks Sb qb) (marks Sa qa ∩ marks Tb pb)
    have c3 := Finset.card_union_le PP MM
    omega
  · refine opposite hA a0 b0 ha.plus hb.minus h0 (by linarith) _ fun w hw => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hw
    obtain ⟨i, i0, hi, rfl⟩ := mem_marks.1 h1
    obtain ⟨j, j0, hj, e⟩ := mem_marks.1 h2
    obtain ⟨n, hn⟩ := uni (ne (ha.plus.mem i i0 hi)) (ha.plus.at_angle i hi) (e ▸ hb.minus.at_angle j hj)
    exact ⟨i, j, ⟨i0, hi, rfl⟩, ⟨j0, hj, e⟩, n, by linarith⟩
  · refine opposite hA a0 b0 ha.minus hb.plus (by linarith) (by linarith) _ fun w hw => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hw
    obtain ⟨i, i0, hi, rfl⟩ := mem_marks.1 h1
    obtain ⟨j, j0, hj, e⟩ := mem_marks.1 h2
    obtain ⟨n, hn⟩ := uni (ne (ha.minus.mem i i0 hi)) (ha.minus.at_angle i hi) (e ▸ hb.plus.at_angle j hj)
    exact ⟨i, j, ⟨i0, hi, rfl⟩, ⟨j0, hj, e⟩, -n - 1, by push_cast; linarith⟩
  · exact lead hA a0 b0 ha.plus hb.plus hb.minus hb.nonneg hb.lt hb.sum hb.close h0 _ fun w hw => (Finset.mem_filter.1 hw).2
  · have := lead hA b0 a0 hb.minus ha.minus ha.plus ha.nonneg ha.lt (by linarith [ha.sum]) (by rw [mul_comm ‖Sa qa‖]; exact ha.close) h0 (MM.filter (L Sb Sa eb ea qb qa β))
      fun w hw => (Finset.mem_filter.1 hw).2
    rwa [mul_comm ‖b‖, add_comm qa] at this
  · have := lead hA b0 a0 hb.plus ha.plus ha.minus ha.nonneg ha.lt ha.sum ha.close (by linarith : 0 < 2 * π - β) (PP.filter (L Tb Ta db da pb pa (2 * π - β)))
      fun w hw => (Finset.mem_filter.1 hw).2
    rwa [mul_comm ‖b‖] at this
  · have := lead hA a0 b0 ha.minus hb.minus hb.plus hb.nonneg hb.lt (by linarith [hb.sum]) (by rw [mul_comm ‖Sb qb‖]; exact hb.close) (by linarith : 0 < 2 * π - β)
      (MM.filter (L Sa Sb ea eb qa qb (2 * π - β))) fun w hw => (Finset.mem_filter.1 hw).2
    rwa [add_comm qb] at this

/-! ### Isometries -/

section Transport

variable {P P' : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup P'] [InnerProductSpace ℝ P'] (L : P ≃ₗᵢ[ℝ] P')

theorem conflict_map {u w : P} : Conflict (L u) (L w) ↔ Conflict u w := by unfold Conflict; rw [L.inner_map_map]

theorem opp_map (u : P) : opp (L u) = L (opp u) := by unfold opp; rw [L.norm_map, map_neg, map_smul]

theorem overlap_map (u : P) : overlap (L u) = overlap u := by unfold overlap; rw [L.norm_map]

theorem blocks_map [DecidableEq P'] {A : Finset P} {r : P} (h : Blocks A r) : Blocks (A.image L) (L r) := by
  intro c hc hr
  obtain ⟨T, hT, h1, h2⟩ := h (L ⁻¹' c) (fun u hu w hw h => hc _ hu _ hw ((conflict_map L).2 h)) hr
  exact ⟨L T, Finset.mem_image_of_mem L hT, h1, by rw [opp_map]; exact h2⟩

theorem long_map [DecidableEq P'] {A : Finset P} (h : Long A) : Long (A.image L) := by
  intro T' hT'
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hT'
  refine ⟨by rw [L.norm_map]; exact (h T hT).1, fun h' => ?_⟩
  rw [opp_map] at h'
  obtain ⟨S, hS, e⟩ := Finset.mem_image.1 h'
  exact (h T hT).2 (by rw [← L.injective e]; exact hS)

theorem triple_map {a b k : P} (h : Triple a b k) : Triple (L a) (L b) (L k) :=
  ⟨(conflict_map L).2 h.ab, (conflict_map L).2 h.ak, (conflict_map L).2 h.bk, by simp only [overlap_map]; exact h.sum⟩

end Transport

/-! ### Three roots -/

/-- The reflection of the plane reverses the turns. -/
theorem At.conj (h : At a β b) : At (Complex.conjLIE a) (-β) (Complex.conjLIE b) := by
  unfold At at *
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  conv_lhs => rw [h]
  simp only [Complex.conjLIE_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  push_cast
  ring_nf

/-- **The three roots have no closed half-plane in common**: they follow each other all in the positive or all in the negative direction. -/
theorem orientation (h : Triple a b c) (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) :
    (Pos a b ∧ Pos b c ∧ Pos c a) ∨ (Pos (Complex.conjLIE a) (Complex.conjLIE b) ∧ Pos (Complex.conjLIE b) (Complex.conjLIE c) ∧ Pos (Complex.conjLIE c) (Complex.conjLIE a)) := by
  have p0 := pi_pos
  -- each turn is between `π/2` and `π` in absolute value
  have turn : ∀ {a b c : ℂ}, Triple a b c → a ≠ 0 → b ≠ 0 → π / 2 < |Complex.arg (b / a)| ∧ |Complex.arg (b / a)| < π := by
    intro a b c h a0 b0
    have na := norm_pos_iff.2 a0
    have nb := norm_pos_iff.2 b0
    have e := (At.self a0).inner a0 (at_arg (w := b) a0)
    have ab : ⟪a, b⟫_ℝ = -1 := h.ab
    rw [ab, sub_zero, ← cos_abs] at e
    have le := Complex.abs_arg_le_pi (b / a)
    constructor
    · by_contra hh
      have := cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (Complex.arg (b / a))], not_lt.1 hh⟩
      have := mul_nonneg (mul_pos na nb).le this
      linarith
    · refine lt_of_le_of_ne le fun hh => ?_
      rw [hh, cos_pi] at e
      -- then `|a||b| = 1` and the third squared overlap would vanish
      have e1 : ‖a‖ ^ 2 * ‖b‖ ^ 2 = 1 := by rw [← mul_pow, show ‖a‖ * ‖b‖ = 1 by linarith, one_pow]
      have s := h.sum
      have oa := overlap_pos a
      have ob := overlap_pos b
      have oc := overlap_pos c
      rw [sq_eq, sq_eq] at e1
      field_simp at e1
      nlinarith
  obtain ⟨x1, x2⟩ := turn h a0 b0
  obtain ⟨y1, y2⟩ := turn h.rot b0 c0
  obtain ⟨z1, z2⟩ := turn h.rot.rot c0 a0
  have hx := at_arg (w := b) a0
  have hy := at_arg (w := c) b0
  have hz := at_arg (w := a) c0
  obtain ⟨n, hn⟩ := ((hx.trans b0 hy).trans c0 hz).unique a0 a0 (At.self a0)
  generalize Complex.arg (b / a) = x at *
  generalize Complex.arg (c / b) = y at *
  generalize Complex.arg (a / c) = z at *
  have hn' : n ≤ -1 ∨ n = 0 ∨ 1 ≤ n := by omega
  have key : (0 < x ∧ 0 < y ∧ 0 < z) ∨ (x < 0 ∧ y < 0 ∧ z < 0) := by
    rcases hn' with h | h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast h
      right
      have : x + y + z ≤ -(2 * π) := by nlinarith
      rw [abs_lt] at x2 y2 z2
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [h] at hn
      push_cast at hn
      exfalso
      rcases abs_cases x with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rcases abs_cases z with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
        rw [e1] at x1 x2 <;> rw [e2] at y1 y2 <;> rw [e3] at z1 z2 <;> linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      left
      have : 2 * π ≤ x + y + z := by nlinarith
      rw [abs_lt] at x2 y2 z2
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  rcases key with ⟨x0, y0, z0⟩ | ⟨x0, y0, z0⟩
  · rw [abs_of_pos x0] at x2
    rw [abs_of_pos y0] at y2
    rw [abs_of_pos z0] at z2
    exact Or.inl ⟨⟨x, x0, x2, hx⟩, ⟨y, y0, y2, hy⟩, ⟨z, z0, z2, hz⟩⟩
  · rw [abs_of_neg x0] at x2
    rw [abs_of_neg y0] at y2
    rw [abs_of_neg z0] at z2
    exact Or.inr ⟨⟨-x, by linarith, x2, hx.conj⟩, ⟨-y, by linarith, y2, hy.conj⟩, ⟨-z, by linarith, z2, hz.conj⟩⟩

/-- Section 4 for roots in positive order with decreasing squared overlaps. -/
theorem reduce_pos {B : ℕ} (hB : FiniteCheck B) (hA : Long A) (cA : A.card ≤ B) (t : Triple a b c) (ha : Blocks A a) (hb : Blocks A b) (hc : Blocks A c)
    (ab : Pos a b) (bc : Pos b c) (ca : Pos c a) (o1 : overlap b ≤ overlap a) (o2 : overlap c ≤ overlap b) : False := by
  classical
  have a0 := ha.ne_zero hA.zero
  have b0 := hb.ne_zero hA.zero
  have c0 := hc.ne_zero hA.zero
  obtain ⟨pa, qa, Ta, Sa, da, ea, θa, Ra⟩ := exists_records hA ha
  obtain ⟨pb, qb, Tb, Sb, db, eb, θb, Rb⟩ := exists_records hA hb
  obtain ⟨pc, qc, Tc, Sc, dc, ec, θc, Rc⟩ := exists_records hA hc
  set X := allMarks Ta Sa pa qa
  set Y := allMarks Tb Sb pb qb
  set Z := allMarks Tc Sc pc qc
  have cX : X.card = pa + qa := Ra.card_allMarks hA a0
  have cY : Y.card = pb + qb := Rb.card_allMarks hA b0
  have cZ : Z.card = pc + qc := Rc.card_allMarks hA c0
  have two : ∀ {X Y : Finset ℂ}, X ⊆ A → Y ⊆ A → X.card + Y.card ≤ B + (X ∩ Y).card := by
    intro X Y hX hY
    have := Finset.card_union_add_card_inter X Y
    have := Finset.card_le_card (Finset.union_subset hX hY)
    omega
  have sX : X ⊆ A := Ra.allMarks_subset
  have sY : Y ⊆ A := Rb.allMarks_subset
  have sZ : Z ⊆ A := Rc.allMarks_subset
  have three : X.card + Y.card + Z.card ≤ B + ((X ∩ Y).card + (Y ∩ Z).card + (Z ∩ X).card) := by
    have h1 := Finset.card_union_add_card_inter X Y
    have h2 := Finset.card_union_add_card_inter (X ∪ Y) Z
    have h3 := Finset.card_le_card (Finset.union_subset (Finset.union_subset sX sY) sZ)
    have h4 : ((X ∪ Y) ∩ Z).card ≤ (Z ∩ X).card + (Y ∩ Z).card := by
      rw [Finset.union_inter_distrib_right, Finset.inter_comm X Z]; exact Finset.card_union_le _ _
    omega
  refine hB ![overlap a, overlap b, overlap c] ![pa, pb, pc] ![qa, qb, qc] ![(X ∩ Y).card, (Y ∩ Z).card, (Z ∩ X).card] ?_ o1 o2 t.sum ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [overlap_pos a, overlap_pos b, overlap_pos c]
  · intro i; fin_cases i
    exacts [Ra.overlap_le hA a0, Rb.overlap_le hA b0, Rc.overlap_le hA c0]
  · intro i; fin_cases i
    exacts [cX ▸ (Finset.card_le_card sX).trans cA, cY ▸ (Finset.card_le_card sY).trans cA, cZ ▸ (Finset.card_le_card sZ).trans cA]
  · intro i; fin_cases i
    exacts [pairShare hA a0 b0 t.ab Ra Rb ab, pairShare hA b0 c0 t.bk Rb Rc bc, pairShare hA c0 a0 t.ak.symm Rc Ra ca]
  · intro i; fin_cases i
    · have := two sX sY; rwa [cX, cY] at this
    · have := two sY sZ; rwa [cY, cZ] at this
    · have := two sZ sX; rwa [cZ, cX] at this
  · rwa [cX, cY, cZ] at three

/-- **Section 4, the reduction in the plane**: the finite check for `B` implies that at most `B` pairs never prevent all three slopes of a full triple. -/
theorem reduce_plane {B : ℕ} (hB : FiniteCheck B) {A : Finset ℂ} (A0 : (0 : ℂ) ∉ A) (cA : A.card ≤ B) (t : Triple a b c) : ¬Blocks A a ∨ ¬Blocks A b ∨ ¬Blocks A c := by
  classical
  by_contra hh
  push Not at hh
  obtain ⟨ha, hb, hc⟩ := hh
  obtain ⟨A', c', hA, hl⟩ := exists_long A A0
  have cA := c'.trans cA
  have sorted : ∀ {a b c : ℂ}, Triple a b c → Blocks A' a → Blocks A' b → Blocks A' c → overlap b ≤ overlap a → overlap c ≤ overlap b → False := by
    intro a b c t ha hb hc o1 o2
    rcases orientation t (ha.ne_zero hA.zero) (hb.ne_zero hA.zero) (hc.ne_zero hA.zero) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact reduce_pos hB hA cA t ha hb hc h1 h2 h3 o1 o2
    · exact reduce_pos hB (long_map _ hA) (Finset.card_image_le.trans cA) (triple_map _ t) (blocks_map _ ha) (blocks_map _ hb) (blocks_map _ hc) h1 h2 h3
        (by simpa only [overlap_map] using o1) (by simpa only [overlap_map] using o2)
  have ha := hl _ ha
  have hb := hl _ hb
  have hc := hl _ hc
  rcases le_total (overlap a) (overlap b) with h1 | h1 <;> rcases le_total (overlap b) (overlap c) with h2 | h2 <;> rcases le_total (overlap a) (overlap c) with h3 | h3
  · exact sorted t.rot.swap hc hb ha h2 h1
  · exact sorted t.rot.swap hc hb ha h2 h1
  · exact sorted t.rot hb hc ha h2 h3
  · exact sorted t.swap hb ha hc h1 h3
  · exact sorted t.rot.rot hc ha hb h3 h1
  · exact sorted t.swap.rot ha hc hb h3 h2
  · exact sorted t ha hb hc h1 h2
  · exact sorted t ha hb hc h1 h2

end AngularRecords
