import OneFullTriple.Full

/-! Sections 2 and 4: at least three pairs away from unit length, and the final count. -/

open scoped InnerProductSpace
open Real

set_option linter.unusedSectionVars false

namespace OneFullTriple

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {A : Finset P} {r a b k : P}

open Classical in
/-- **Section 2 (2)** for one root: a root of squared overlap at least one third that is prevented by at most eight pairs needs three
pairs whose longer option has squared length above `1.01`. -/
theorem three_long (hA : Long A) (h8 : A.card ≤ 8) (h : Blocks A a) (ha : 1 / 3 ≤ overlap a) : 3 ≤ (A.filter fun T => 1.01 < ‖T‖ ^ 2).card := by
  by_contra hF
  obtain ⟨n, f, θ, t⟩ := exists_turning hA.zero h
  have n9 := t.le_card
  have n3 := t.three_le
  have a2 : ‖a‖ ^ 2 ≤ 2 := by
    rw [sq_eq]
    have := inv_anti₀ (by norm_num) ha
    norm_num at this; linarith
  have half : 1 / 2 ≤ ∏ i ∈ Finset.range n, cos (θ i) := by
    rw [t.prod, one_div]
    exact inv_anti₀ (pow_pos (t.pos 0 (by omega)) 2) ((pow_le_pow_left₀ (norm_nonneg _) t.start 2).trans a2)
  -- the inner slopes outside the interval belong to different long pairs
  set S := (Finset.Ioo 0 n).filter fun k => 1.01 < ‖f k‖ ^ 2 ∨ ‖f k‖ ^ 2 < 1 / 1.01 with hS
  have cS : S.card ≤ 2 := by
    refine (t.count S (A.filter fun T => 1.01 < ‖T‖ ^ 2) fun k hk => ?_).trans (by omega)
    obtain ⟨hk, hh⟩ := Finset.mem_filter.1 hk
    obtain ⟨k0, k1⟩ := Finset.mem_Ioo.1 hk
    obtain ⟨T, hT, e⟩ := t.opt k k0 k1
    refine ⟨k0, k1, T, Finset.mem_filter.2 ⟨hT, ?_⟩, e⟩
    have T1 := (hA T hT).1
    have T2 : 1 ≤ ‖T‖ ^ 2 := one_le_pow₀ T1
    rcases e with e | e <;> rw [e] at hh
    · rcases hh with hh | hh
      · exact hh
      · norm_num at hh; linarith
    · rw [norm_opp, inv_pow] at hh
      rcases hh with hh | hh
      · have := inv_le_one_of_one_le₀ T2; linarith
      · rw [one_div] at hh; exact (inv_lt_inv₀ (by positivity) (by norm_num)).1 hh
  -- the exceptional turns
  set D := (Finset.range n).filter fun k => 1.01 < ‖f k‖ ^ 2 ∨ ‖f (k + 1)‖ ^ 2 < 1 / 1.01 with hD
  have cD : D.card ≤ 4 := by
    have sub : D ⊆ insert 0 (insert (n - 1) ((S.filter fun k => 1.01 < ‖f k‖ ^ 2) ∪ (S.filter fun k => ¬1.01 < ‖f k‖ ^ 2).image fun k => k - 1)) := by
      intro k hk
      obtain ⟨hk, hh⟩ := Finset.mem_filter.1 hk
      have hk := Finset.mem_range.1 hk
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, hS, Finset.mem_Ioo]
      by_cases k0 : k = 0
      · exact Or.inl k0
      by_cases k1 : k = n - 1
      · exact Or.inr (Or.inl k1)
      right; right
      rcases hh with hh | hh
      · exact Or.inl ⟨⟨⟨by omega, hk⟩, Or.inl hh⟩, hh⟩
      · refine Or.inr ⟨k + 1, ⟨⟨⟨by omega, by omega⟩, Or.inr hh⟩, ?_⟩, by omega⟩
        norm_num at hh ⊢; linarith
    refine (Finset.card_le_card sub).trans ?_
    have h1 := Finset.card_insert_le 0 (insert (n - 1) ((S.filter fun k => 1.01 < ‖f k‖ ^ 2) ∪ (S.filter fun k => ¬1.01 < ‖f k‖ ^ 2).image fun k => k - 1))
    have h2 := Finset.card_insert_le (n - 1) ((S.filter fun k => 1.01 < ‖f k‖ ^ 2) ∪ (S.filter fun k => ¬1.01 < ‖f k‖ ^ 2).image fun k => k - 1)
    have h3 := Finset.card_union_le (S.filter fun k => 1.01 < ‖f k‖ ^ 2) ((S.filter fun k => ¬1.01 < ‖f k‖ ^ 2).image fun k => k - 1)
    have h4 : ((S.filter fun k => ¬1.01 < ‖f k‖ ^ 2).image fun k => k - 1).card ≤ _ := Finset.card_image_le
    have h5 := Finset.card_filter_add_card_filter_not (s := S) fun k => 1.01 < ‖f k‖ ^ 2
    omega
  -- exactly four, or all of them
  obtain ⟨D', d1, d2, d3, d4⟩ : ∃ D' ⊆ Finset.range n, D ⊆ D' ∧ D'.card ≤ 4 ∧ (Finset.range n \ D').card ≤ 5 := by
    by_cases n4 : n ≤ 4
    · exact ⟨Finset.range n, subset_rfl, Finset.filter_subset _ _, by simpa using n4, by simp⟩
    · obtain ⟨D', h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (Finset.filter_subset _ (Finset.range n)) cD (by rw [Finset.card_range]; omega)
      refine ⟨D', h2, h1, h3.le, ?_⟩
      rw [Finset.card_sdiff_of_subset h2, Finset.card_range]; omega
  have small : ∑ k ∈ Finset.range n \ D', θ k ≤ 0.75 := by
    refine (Finset.sum_le_card_nsmul _ _ 0.15 fun k hk => ?_).trans ?_
    · obtain ⟨hk, hk'⟩ := Finset.mem_sdiff.1 hk
      have hn := Finset.mem_range.1 hk
      have := fun h => hk' (d2 (Finset.mem_filter.2 ⟨hk, h⟩))
      have this := not_or.1 this
      rw [not_lt, not_lt] at this
      refine (small_turn (t.lt k hn).le ?_).le
      rw [t.cos k hn]
      have p1 := t.pos k (by omega)
      have p2 := t.pos (k + 1) (by omega)
      rw [div_le_div_iff₀ (by norm_num) p1]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow]
      have := this.2
      rw [div_le_iff₀ (by norm_num)] at this
      nlinarith
    · rw [nsmul_eq_mul]
      have : ((Finset.range n \ D').card : ℝ) ≤ 5 := by exact_mod_cast d4
      linarith
  have s1 := Finset.sum_sdiff d1 (f := θ)
  have s2 := t.sum
  have p1 := Finset.prod_sdiff d1 (f := fun k => cos (θ k))
  have cn : ∀ k ∈ Finset.range n, 0 ≤ cos (θ k) := fun k hk =>
    cos_nonneg_of_mem_Icc ⟨by linarith [t.nonneg k, pi_pos], (t.lt k (Finset.mem_range.1 hk)).le⟩
  have big := prod_cos_le D' θ (n := 4) (σ := 2.39) (by norm_num) d3 (fun k _ => t.nonneg k)
    (fun k hk => (t.lt k (Finset.mem_range.1 (d1 hk))).le) (by norm_num) (by push_cast; linarith [pi_gt_d2]) (by linarith [pi_gt_d2])
  have o1 : ∏ k ∈ Finset.range n \ D', cos (θ k) ≤ 1 :=
    Finset.prod_le_one₀ (fun k hk => cn k (Finset.mem_sdiff.1 hk).1) fun k _ => cos_le_one _
  have o2 : 0 ≤ ∏ k ∈ D', cos (θ k) := Finset.prod_nonneg fun k hk => cn k (d1 hk)
  have := four_turns
  push_cast at big
  nlinarith

open Classical in
/-- **Sections 2 to 4.**  At most eight binary pairs do not prevent all three slopes of a full triple. -/
theorem not_all_blocked (hA : Long A) (h8 : A.card ≤ 8) (h : Triple a b k) (ha : Blocks A a) (hb : Blocks A b) (hk : Blocks A k) : False := by
  have small : ∀ r, Blocks A r → overlap r < 0.364 := fun r hr => (overlap_le hA.zero hr h8).trans_lt bound_eight
  have ca := small a ha
  have cb := small b hb
  have ck := small k hk
  have sum := h.sum
  have F3 : 3 ≤ (A.filter fun T => 1.01 < ‖T‖ ^ 2).card := by
    by_cases h1 : 1 / 3 ≤ overlap a
    · exact three_long hA h8 ha h1
    by_cases h2 : 1 / 3 ≤ overlap b
    · exact three_long hA h8 hb h2
    · exact three_long hA h8 hk (by rw [not_le] at h1 h2; linarith)
  -- the three longest
  set F := A.filter fun T => 1.01 < ‖T‖ ^ 2 with hF
  obtain ⟨T1, m1, x1⟩ := Finset.exists_max_image F norm (Finset.card_pos.1 (by omega))
  obtain ⟨T2, m2, x2⟩ := Finset.exists_max_image (F.erase T1) norm (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem m1]; omega))
  obtain ⟨T3, m3, x3⟩ := Finset.exists_max_image ((F.erase T1).erase T2) norm
    (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1]; omega))
  obtain ⟨n32, m3⟩ := Finset.mem_erase.1 m3
  obtain ⟨n31, m3⟩ := Finset.mem_erase.1 m3
  obtain ⟨n21, m2⟩ := Finset.mem_erase.1 m2
  have l12 := x1 T2 m2
  have l23 := x2 T3 (Finset.mem_erase.2 ⟨n31, m3⟩)
  obtain ⟨A1, q1⟩ := Finset.mem_filter.1 m1
  obtain ⟨A2, q2⟩ := Finset.mem_filter.1 m2
  obtain ⟨A3, q3⟩ := Finset.mem_filter.1 m3
  have rest : ∀ T ∈ A, T ≠ T1 → T ≠ T2 → T ≠ T3 → ‖T‖ ≤ ‖T3‖ := by
    intro T hT e1 e2 e3
    by_cases hq : 1.01 < ‖T‖ ^ 2
    · exact x3 T (Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, Finset.mem_filter.2 ⟨hT, hq⟩⟩⟩)
    · exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have z1 : T1 ≠ 0 := fun e => hA.zero (e ▸ A1)
  have z2 : T2 ≠ 0 := fun e => hA.zero (e ▸ A2)
  have z3 : T3 ≠ 0 := fun e => hA.zero (e ▸ A3)
  -- who can block a short option
  have no : ∀ T ∈ A, ∀ T' : P, T' ≠ T → ‖T'‖ ≤ ‖T‖ → ¬Conflict T' (opp T) := fun T hT T' ne hl hc =>
    absurd (hA.blocker hT ne hc) (not_lt.2 hl)
  -- leaving out pairs
  have cut : ∀ r, Blocks A r → ∀ D ⊆ A, (∀ T ∈ D, ¬Conflict r (opp T) ∧ ∀ T' ∈ A, T' ∉ D → ¬Conflict T' (opp T)) →
      ∀ m, A.card - D.card ≤ m → overlap r ≤ bound m := by
    intro r hr D hD hh m hm
    refine overlap_le (hA.mono Finset.sdiff_subset).zero (hr.omit hA hD hh) ?_
    rw [Finset.card_sdiff_of_subset hD]; exact hm
  have o123 : ∀ r, Blocks A r → ¬Conflict r (opp T1) → ¬Conflict r (opp T2) → ¬Conflict r (opp T3) → overlap r < 0.297 := by
    intro r hr h1 h2 h3
    refine (cut r hr {T1, T2, T3} (by simp [Finset.insert_subset_iff, A1, A2, A3]) (fun T hT => ?_) 5
      (by rw [Finset.card_eq_three.2 ⟨T1, T2, T3, n21.symm, n31.symm, n32.symm, rfl⟩]; omega)).trans_lt bound_five
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    rcases (by simpa using hT : T = T1 ∨ T = T2 ∨ T = T3) with rfl | rfl | rfl
    · exact ⟨h1, fun T' hT' n => no _ A1 _ n.1 (by linarith [rest T' hT' n.1 n.2.1 n.2.2])⟩
    · exact ⟨h2, fun T' hT' n => no _ A2 _ n.2.1 (by linarith [rest T' hT' n.1 n.2.1 n.2.2])⟩
    · exact ⟨h3, fun T' hT' n => no _ A3 _ n.2.2 (rest T' hT' n.1 n.2.1 n.2.2)⟩
  have o12 : ∀ r, Blocks A r → ¬Conflict r (opp T1) → ¬Conflict r (opp T2) → overlap r < 0.326 := by
    intro r hr h1 h2
    refine (cut r hr {T1, T2} (by simp [Finset.insert_subset_iff, A1, A2]) (fun T hT => ?_) 6
      (by rw [Finset.card_pair n21.symm]; omega)).trans_lt bound_six
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have big : ∀ T' ∈ A, T' ≠ T1 → T' ≠ T2 → ‖T'‖ ≤ ‖T2‖ := fun T' hT' n1 n2 => by
      by_cases n3 : T' = T3
      · rw [n3]; exact l23
      · exact (rest T' hT' n1 n2 n3).trans l23
    rcases (by simpa using hT : T = T1 ∨ T = T2) with rfl | rfl
    · exact ⟨h1, fun T' hT' n => no _ A1 _ n.1 ((big T' hT' n.1 n.2).trans l12)⟩
    · exact ⟨h2, fun T' hT' n => no _ A2 _ n.2 (big T' hT' n.1 n.2)⟩
  have o13 : ∀ r, Blocks A r → ¬Conflict r (opp T1) → ¬Conflict r (opp T3) → ¬Conflict T2 (opp T3) → overlap r < 0.326 := by
    intro r hr h1 h3 h23
    refine (cut r hr {T1, T3} (by simp [Finset.insert_subset_iff, A1, A3]) (fun T hT => ?_) 6
      (by rw [Finset.card_pair n31.symm]; omega)).trans_lt bound_six
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    rcases (by simpa using hT : T = T1 ∨ T = T3) with rfl | rfl
    · refine ⟨h1, fun T' hT' n => no _ A1 _ n.1 ?_⟩
      by_cases n2 : T' = T2
      · rw [n2]; exact l12
      · linarith [rest T' hT' n.1 n2 n.2]
    · refine ⟨h3, fun T' hT' n => ?_⟩
      by_cases n2 : T' = T2
      · rw [n2]; exact h23
      · exact no _ A3 _ n.2 (rest T' hT' n.1 n2 n.2)
  have o23 : ∀ r, Blocks A r → ¬Conflict r (opp T2) → ¬Conflict r (opp T3) → ¬Conflict T1 (opp T2) → ¬Conflict T1 (opp T3) →
      overlap r < 0.326 := by
    intro r hr h2 h3 h12 h13
    refine (cut r hr {T2, T3} (by simp [Finset.insert_subset_iff, A2, A3]) (fun T hT => ?_) 6
      (by rw [Finset.card_pair n32.symm]; omega)).trans_lt bound_six
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    rcases (by simpa using hT : T = T2 ∨ T = T3) with rfl | rfl
    · refine ⟨h2, fun T' hT' n => ?_⟩
      by_cases n1 : T' = T1
      · rw [n1]; exact h12
      · exact no _ A2 _ n.1 ((rest T' hT' n1 n.1 n.2).trans l23)
    · refine ⟨h3, fun T' hT' n => ?_⟩
      by_cases n1 : T' = T1
      · rw [n1]; exact h13
      · exact no _ A3 _ n.2 (rest T' hT' n1 n.1 n.2)
  have o1 : ∀ r, Blocks A r → ¬Conflict r (opp T1) → overlap r < 0.347 := by
    intro r hr h1
    refine (cut r hr {T1} (by simpa using A1) (fun T hT => ?_) 7 (by rw [Finset.card_singleton]; omega)).trans_lt bound_seven
    obtain rfl := Finset.mem_singleton.1 hT
    refine ⟨h1, fun T' hT' n => no _ A1 _ (by simpa using n) ?_⟩
    by_cases n2 : T' = T2
    · rw [n2]; exact l12
    by_cases n3 : T' = T3
    · rw [n3]; linarith
    · linarith [rest T' hT' (by simpa using n) n2 n3]
  have o2 : ∀ r, Blocks A r → ¬Conflict r (opp T2) → ¬Conflict T1 (opp T2) → overlap r < 0.347 := by
    intro r hr h2 h12
    refine (cut r hr {T2} (by simpa using A2) (fun T hT => ?_) 7 (by rw [Finset.card_singleton]; omega)).trans_lt bound_seven
    obtain rfl := Finset.mem_singleton.1 hT
    refine ⟨h2, fun T' hT' n => ?_⟩
    by_cases n1 : T' = T1
    · rw [n1]; exact h12
    by_cases n3 : T' = T3
    · rw [n3]; exact no _ A2 _ n32 l23
    · exact no _ A2 _ (by simpa using n) ((rest T' hT' n1 (by simpa using n) n3).trans l23)
  -- a short option is blocked by at most one root
  have one : ∀ a b k : P, Triple a b k → overlap k < 0.364 → ∀ T ∈ A, Conflict a (opp T) → Conflict b (opp T) → False := by
    intro a b k h hk T hT h1 h2
    have := h.norm_le_of_two h1 h2
    rw [norm_opp] at this
    have t1 := inv_le_one_of_one_le₀ (hA T hT).1
    have : ‖k‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
    rw [sq_eq] at this
    have := inv_strictAnti₀ (overlap_pos k) hk
    norm_num at this; linarith
  have uab := one a b k h ck
  have uak := one a k b ⟨h.ak, h.ab, h.bk.symm, by linarith⟩ cb
  have ubk := one b k a h.rot ca
  have hba := h.swap
  have hak : Triple a k b := ⟨h.ak, h.ab, h.bk.symm, by linarith⟩
  -- the claim of section 3, for every ordered pair of roots
  have cl : ∀ T T' : P, T ≠ 0 → T' ≠ 0 → 1.01 < ‖T'‖ ^ 2 → Conflict T (opp T') →
      (Conflict a (opp T) → ¬Conflict b (opp T') ∧ ¬Conflict k (opp T')) ∧
      (Conflict b (opp T) → ¬Conflict a (opp T') ∧ ¬Conflict k (opp T')) ∧
      (Conflict k (opp T) → ¬Conflict a (opp T') ∧ ¬Conflict b (opp T')) := fun T T' z z' q c =>
    ⟨fun h1 => ⟨fun h2 => h.claim ca cb ck z z' q h1 h2 c, fun h2 => hak.claim ca ck cb z z' q h1 h2 c⟩,
     fun h1 => ⟨fun h2 => hba.claim cb ca ck z z' q h1 h2 c, fun h2 => h.rot.claim cb ck ca z z' q h1 h2 c⟩,
     fun h1 => ⟨fun h2 => hak.swap.claim ck ca cb z z' q h1 h2 c, fun h2 => h.rot.swap.claim ck cb ca z z' q h1 h2 c⟩⟩
  have c12 := cl T1 T2 z1 z2 q2
  have c13 := cl T1 T3 z1 z3 q3
  have c23 := cl T2 T3 z2 z3 q3
  have ua1 := uab T1 A1
  have ua2 := uab T2 A2
  have ua3 := uab T3 A3
  have ub1 := uak T1 A1
  have ub2 := uak T2 A2
  have ub3 := uak T3 A3
  have uc1 := ubk T1 A1
  have uc2 := ubk T2 A2
  have uc3 := ubk T3 A3
  have pa := o123 a ha
  have pb := o123 b hb
  have pk := o123 k hk
  have qa := o12 a ha
  have qb := o12 b hb
  have qk := o12 k hk
  have ra := o13 a ha
  have rb := o13 b hb
  have rk := o13 k hk
  have sa := o23 a ha
  have sb := o23 b hb
  have sk := o23 k hk
  have ta := o1 a ha
  have tb := o1 b hb
  have tk := o1 k hk
  have va := o2 a ha
  have vb := o2 b hb
  have vk := o2 k hk
  clear o123 o12 o13 o23 o1 o2 uab uak ubk one cl cut no rest x1 x2 x3 small
  generalize overlap a = xa at *
  generalize overlap b = xb at *
  generalize overlap k = xk at *
  generalize Conflict a (opp T1) = a1 at *
  generalize Conflict a (opp T2) = a2 at *
  generalize Conflict a (opp T3) = a3 at *
  generalize Conflict b (opp T1) = b1 at *
  generalize Conflict b (opp T2) = b2 at *
  generalize Conflict b (opp T3) = b3 at *
  generalize Conflict k (opp T1) = k1 at *
  generalize Conflict k (opp T2) = k2 at *
  generalize Conflict k (opp T3) = k3 at *
  generalize Conflict T1 (opp T2) = w12 at *
  generalize Conflict T1 (opp T3) = w13 at *
  generalize Conflict T2 (opp T3) = w23 at *
  clear ha hb hk h hba hak F3 m1 m2 m3 q1 q2 q3 hF n32 n31 n21 l12 l23 A1 A2 A3 z1 z2 z3 hA h8
  grind (splits := 40) +splitImp

/-- **Sections 2 to 4, for any list of at most eight pairs**: some root of the full triple can be selected. -/
theorem exists_root (h0 : (0 : P) ∉ A) (h8 : A.card ≤ 8) (h : Triple a b k) : ¬Blocks A a ∨ ¬Blocks A b ∨ ¬Blocks A k := by
  obtain ⟨B, h1, h2, h3⟩ := exists_long A h0
  by_contra hh
  push Not at hh
  exact not_all_blocked h2 (h1.trans h8) h (h3 _ hh.1) (h3 _ hh.2.1) (h3 _ hh.2.2)

end OneFullTriple
