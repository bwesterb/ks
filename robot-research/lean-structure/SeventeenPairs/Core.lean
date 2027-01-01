import SeventeenPairs.Numbers

/-! # Sharing of leaf pairs between the three paths (091t, sections 2 to 4) -/

open Real
open HorizontalCentres

namespace SeventeenPairs

/-- **Three directed paths.**  `Leaf j φ r`: the pair context `j` has a leaf with slope of length `r` at the angle `φ`.  Root `i` is at the angle `α i`, its length is `R i`;
the next root is at `α i + π + β i` up to full turns. -/
structure Three {J : Type} (Leaf : J → ℝ → ℝ → Prop) (α β R : Fin 3 → ℝ) (N : Fin 3 → ℕ) (t ρ : Fin 3 → ℕ → ℝ) : Prop where
  rel : ∀ j φ r φ' r', Leaf j φ r → Leaf j φ' r' → ∃ n : ℤ, φ - φ' = n * π ∧ (Even n → r = r') ∧ (¬Even n → r * r' = 1)
  R0 : ∀ i, 0 < R i
  b0 : ∀ i, 0 < β i
  b1 : ∀ i, β i < π / 2
  sum : ∀ i, β i + β (i + 1) + β (i + 1 + 1) = π
  next : ∀ i, ∃ m : ℤ, α (i + 1) = α i + π + β i - m * (2 * π)
  gap : ∀ i, cos (β i) * (R i * R (i + 1)) = 1
  height : ∀ i, 1 / (1 + R i ^ 2) + 1 / (1 + R (i + 1) ^ 2) + 1 / (1 + R (i + 1 + 1) ^ 2) = 1
  track : ∀ i, Track (R i) (N i) (t i) (ρ i) fun τ r => ∃ j, Leaf j (α i + τ) r

variable {J : Type} {Leaf : J → ℝ → ℝ → Prop} {α β R : Fin 3 → ℝ} {N : Fin 3 → ℕ} {t ρ : Fin 3 → ℕ → ℝ}

theorem cap_mono {m a : ℕ} (h : m ≤ a) : cap m ≤ cap a := by
  by_cases c : a ≤ 12
  · exact (by decide : ∀ a m : Fin 13, m.1 ≤ a.1 → cap m ≤ cap a) ⟨a, by omega⟩ ⟨m, by omega⟩ h
  · have e : cap a = 4400 := by unfold cap; repeat rw [if_neg (by omega)]
    rw [e]; unfold cap; split_ifs <;> norm_num

theorem i3 (i : Fin 3) : i + 1 + 1 + 1 = i := by revert i; decide

namespace Three

theorem rec_t (T : Three Leaf α β R N t ρ) {i k} (h : k ∈ recs (t i) (N i)) : 0 < t i k ∧ t i k < π := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_rec.1 h
  exact ⟨by rw [← (T.track i).t0]; exact h3 0 h1, (T.track i).lt k h2⟩

theorem idx {i k l} (h : k ∈ recs (t i) (N i)) (e : t i l < t i k) (hl : New (t i) l) : l < k := by
  by_contra c
  rcases (not_lt.1 c).eq_or_lt with rfl | c
  · exact lt_irrefl _ e
  · exact lt_asymm e (hl k c)

variable {jj : Fin 3 → ℕ → J} (T : Three Leaf α β R N t ρ) (hj : ∀ i, ∀ k ∈ recs (t i) (N i), Leaf (jj i k) (α i + t i k) (ρ i k))
include T hj

/-- At most one record of a path on each centre line. -/
theorem inj (i : Fin 3) : Set.InjOn (jj i) (recs (t i) (N i)) := by
  intro k hk l hl e
  have h := hj i k hk
  rw [e] at h
  obtain ⟨n, hn, -⟩ := T.rel _ _ _ _ _ h (hj i l hl)
  have a := T.rec_t hk; have b := T.rec_t hl
  have pp := pi_pos
  have n0 : n = 0 := by
    have h1 : n < 1 := by
      by_contra c; have : (1:ℝ) ≤ n := by exact_mod_cast not_lt.1 c
      nlinarith
    have h2 : -1 < n := by
      by_contra c; have : (n:ℝ) ≤ -1 := by exact_mod_cast not_lt.1 c
      nlinarith
    omega
  rw [n0] at hn; push_cast at hn
  have hk := (mem_rec.1 hk).2; have hl := (mem_rec.1 hl).2
  rcases lt_trichotomy k l with h | h | h
  · have := hl k h; linarith
  · exact h
  · have := hk l h; linarith

/-- **The two kinds of sharing** of consecutive roots. -/
theorem shared {i : Fin 3} {k l : ℕ} (hk : k ∈ recs (t i) (N i)) (hl : l ∈ recs (t (i + 1)) (N (i + 1))) (e : jj i k = jj (i + 1) l) :
    (t (i + 1) l = t i k + (π - β i) ∧ ρ i k = ρ (i + 1) l) ∨ (t i k = t (i + 1) l + β i ∧ ρ i k * ρ (i + 1) l = 1) := by
  have h := hj i k hk
  rw [e] at h
  obtain ⟨n, hn, h1, h2⟩ := T.rel _ _ _ _ _ h (hj _ l hl)
  obtain ⟨m, hm⟩ := T.next i
  have a := T.rec_t hk; have b := T.rec_t hl
  have pp := pi_pos
  have b0 := T.b0 i; have b1 := T.b1 i
  rw [hm] at hn
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = n + 1 - 2 * m := ⟨_, rfl⟩
  have e' : t i k - t (i + 1) l = β i + p * π := by rw [hp]; push_cast; linear_combination hn
  have p1 : p < 1 := by
    by_contra c; have : (1:ℝ) ≤ p := by exact_mod_cast not_lt.1 c
    nlinarith
  have p2 : -2 < p := by
    by_contra c; have : (p:ℝ) ≤ -2 := by exact_mod_cast not_lt.1 c
    nlinarith
  rcases (by omega : p = 0 ∨ p = -1) with h0 | h0
  · right
    rw [h0] at e'; push_cast at e'
    exact ⟨by linarith, h2 (by rw [Int.not_even_iff_odd]; exact ⟨m - 1, by omega⟩)⟩
  · left
    rw [h0] at e'; push_cast at e'
    exact ⟨by linarith, h1 ⟨m - 1, by omega⟩⟩

open Classical in
/-- **At most one partner sharing** for two consecutive roots, on parts without equal records. -/
theorem inter_le_one {i : Fin 3} {A B : Finset ℕ} (hA : A ⊆ recs (t i) (N i)) (hB : B ⊆ recs (t (i + 1)) (N (i + 1)))
    (ne : ∀ x ∈ A, ∀ y ∈ B, t (i + 1) y = t i x + (π - β i) → ρ i x = ρ (i + 1) y → False) : (A.image (jj i) ∩ B.image (jj (i + 1))).card ≤ 1 := by
  rw [Finset.card_le_one]
  have key : ∀ {x y x' y'}, x ∈ A → y ∈ B → x' ∈ A → y' ∈ B → jj i x = jj (i + 1) y → jj i x' = jj (i + 1) y' → x < x' → False := by
    intro x y x' y' hx hy hx' hy' e e' lt
    obtain ⟨t1, r1⟩ := (T.shared hj (hA hx) (hB hy) e).resolve_left fun h => ne x hx y hy h.1 h.2
    obtain ⟨t2, r2⟩ := (T.shared hj (hA hx') (hB hy') e').resolve_left fun h => ne x' hx' y' hy' h.1 h.2
    have mx := mem_rec.1 (hA hx); have mx' := mem_rec.1 (hA hx'); have my := mem_rec.1 (hB hy); have my' := mem_rec.1 (hB hy')
    have tt := mx'.2 x lt
    have lt' : y < y' := idx (hB hy') (by linarith) my.2
    have a := (T.track i).anti lt mx'.1.2.le mx.2 mx'.2
    have b := (T.track (i + 1)).anti lt' my'.1.2.le my.2 my'.2
    have p1 := (T.track i).pos x' mx'.1.2.le; have p2 := (T.track (i + 1)).pos y' my'.1.2.le
    nlinarith
  intro a ha b hb
  simp only [Finset.mem_inter, Finset.mem_image] at ha hb
  obtain ⟨⟨x, hx, rfl⟩, y, hy, e⟩ := ha
  obtain ⟨⟨x', hx', rfl⟩, y', hy', e'⟩ := hb
  rcases lt_trichotomy x x' with h | h | h
  · exact (key hx hy hx' hy' e.symm e'.symm h).elim
  · rw [h]
  · exact (key hx' hy' hx hy e'.symm e.symm h).elim

omit T hj in
open Classical in
/-- Counting the members of three sets. -/
theorem three_sets [Fintype J] (A B C : Finset J) : A.card + B.card + C.card ≤ Fintype.card J + (A ∩ B).card + (B ∩ C).card + (C ∩ A).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) C
  have h3 : ((A ∪ B) ∩ C).card ≤ (B ∩ C).card + (C ∩ A).card := by
    rw [Finset.union_inter_distrib_right, Finset.inter_comm A C, add_comm]; exact Finset.card_union_le _ _
  have h4 := Finset.card_le_univ (A ∪ B ∪ C)
  omega

open Classical in
/-- **(4) of section 2 for parts of the three paths.** -/
theorem parts [Fintype J] {i : Fin 3} {A B C : Finset ℕ} {c₁ c₂ c₃ : ℕ} (hA : A ⊆ recs (t i) (N i)) (hB : B ⊆ recs (t (i + 1)) (N (i + 1))) (hC : C ⊆ recs (t (i + 1 + 1)) (N (i + 1 + 1)))
    (h1 : (A.image (jj i) ∩ B.image (jj (i + 1))).card ≤ c₁) (h2 : (B.image (jj (i + 1)) ∩ C.image (jj (i + 1 + 1))).card ≤ c₂)
    (h3 : (C.image (jj (i + 1 + 1)) ∩ A.image (jj i)).card ≤ c₃) : A.card + B.card + C.card ≤ Fintype.card J + c₁ + c₂ + c₃ := by
  have := three_sets (A.image (jj i)) (B.image (jj (i + 1))) (C.image (jj (i + 1 + 1)))
  rw [Finset.card_image_of_injOn ((T.inj hj i).mono hA), Finset.card_image_of_injOn ((T.inj hj _).mono hB), Finset.card_image_of_injOn ((T.inj hj _).mono hC)] at this
  omega

omit T hj in
open Classical in
/-- The records of root `i` that are equal to a record of the next root. -/
noncomputable def eqs (β : Fin 3 → ℝ) (N : Fin 3 → ℕ) (t ρ : Fin 3 → ℕ → ℝ) (i : Fin 3) : Finset ℕ :=
  (recs (t i) (N i)).filter fun x => ∃ y ∈ recs (t (i + 1)) (N (i + 1)), t (i + 1) y = t i x + (π - β i) ∧ ρ i x = ρ (i + 1) y

omit T hj in
theorem mem_eqs {i : Fin 3} {x : ℕ} : x ∈ eqs β N t ρ i ↔ x ∈ recs (t i) (N i) ∧ ∃ y ∈ recs (t (i + 1)) (N (i + 1)), t (i + 1) y = t i x + (π - β i) ∧ ρ i x = ρ (i + 1) y := by
  unfold eqs; simp only [Finset.mem_filter]

open Classical in
theorem inter_all (i : Fin 3) : ((recs (t i) (N i)).image (jj i) ∩ (recs (t (i + 1)) (N (i + 1))).image (jj (i + 1))).card ≤ (eqs β N t ρ i).card + 1 := by
  have h1 := T.inter_le_one hj (i := i) (A := (recs (t i) (N i)) \ eqs β N t ρ i) (B := recs (t (i + 1)) (N (i + 1))) Finset.sdiff_subset subset_rfl
    fun x hx y hy e e' => (Finset.mem_sdiff.1 hx).2 (mem_eqs.2 ⟨(Finset.mem_sdiff.1 hx).1, y, hy, e, e'⟩)
  have h2 : (recs (t i) (N i)).image (jj i) ∩ (recs (t (i + 1)) (N (i + 1))).image (jj (i + 1)) ⊆
      (eqs β N t ρ i).image (jj i) ∪ (((recs (t i) (N i)) \ eqs β N t ρ i).image (jj i) ∩ (recs (t (i + 1)) (N (i + 1))).image (jj (i + 1))) := by
    intro a ha
    obtain ⟨h, h'⟩ := Finset.mem_inter.1 ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    by_cases c : x ∈ eqs β N t ρ i
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ c)
    · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hx, c⟩), h'⟩)
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h4 : ((eqs β N t ρ i).image (jj i)).card ≤ _ := Finset.card_image_le
  omega

open Classical in
theorem inter_last (i : Fin 3) : ((recs (t (i + 1 + 1)) (N (i + 1 + 1))).image (jj (i + 1 + 1)) ∩ (recs (t i) (N i)).image (jj i)).card ≤ (eqs β N t ρ (i + 1 + 1)).card + 1 := by
  have h := T.inter_all hj (i + 1 + 1)
  rw [i3] at h; exact h

/-- The bound for the height by the number of records. -/
theorem cap_i [Fintype J] (J16 : Fintype.card J ≤ 16) (i : Fin 3) : (recs (t i) (N i)).card ≤ 16 ∧ 1 / (1 + R i ^ 2) ≤ cap (recs (t i) (N i)).card / 10000 := by
  classical
  have h : (recs (t i) (N i)).card ≤ 16 := by
    rw [← Finset.card_image_of_injOn (T.inj hj i)]; exact (Finset.card_le_univ _).trans J16
  obtain ⟨a, b⟩ := (T.track i).height (T.R0 i)
  exact ⟨h, cap_bound (T.R0 i) h b a⟩

theorem low [Fintype J] (J16 : Fintype.card J ≤ 16) (i : Fin 3) : 1 / (1 + R i ^ 2) ≤ 0.44 := by
  have h := (T.cap_i hj J16 i).2
  have : cap (recs (t i) (N i)).card ≤ 4400 := by unfold cap; split_ifs <;> norm_num
  have : (cap (recs (t i) (N i)).card : ℝ) ≤ 4400 := by exact_mod_cast this
  norm_num at h ⊢; linarith

/-- The bounds of section 2 for a gap. -/
theorem gap_bounds [Fintype J] (J16 : Fintype.card J ≤ 16) (i : Fin 3) : 0.6 < β i ∧ β i < 1.28 ∧ (R i * R (i + 1)) ^ 2 ≤ 1 + 0.44 / (0.44 * (0.56 - 0.44)) := by
  have l0 := T.low hj J16 i; have l1 := T.low hj J16 (i + 1); have l2 := T.low hj J16 (i + 1 + 1)
  have r0 := T.R0 i; have r1 := T.R0 (i + 1); have r2 := T.R0 (i + 1 + 1)
  have up := prod_sq r0 r1 r2 (T.height i) l0 l1 l2 le_rfl
  have g := T.gap i
  have b0 := T.b0 i; have b1 := T.b1 i
  have p4 := pi_lt_d4; have p3 := pi_gt_d4
  have cpos : 0 < cos (β i) := cos_pos_of_mem_Ioo ⟨by linarith, b1⟩
  refine ⟨?_, ?_, up⟩
  · by_contra c
    have c1 : cos 0.6 ≤ cos (β i) := cos_le_cos_of_nonneg_of_le_pi b0.le (by linarith) (not_lt.1 c)
    have c2 := (abs_le.1 (cos_bound (x := 0.6) (by rw [abs_of_pos (by norm_num)]; norm_num))).1
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.6)] at c2
    have c3 : 0.81 ≤ cos (β i) := by norm_num at c2 ⊢; linarith
    have low : ∀ {x : ℝ}, 0 < x → 1 / (1 + x ^ 2) ≤ 0.44 → 1.128 ≤ x := fun h0 h => by
      rw [div_le_iff₀ (by positivity)] at h; norm_num at h ⊢; nlinarith
    have a := low r0 l0; have b := low r1 l1
    have : 1.128 * 1.128 ≤ R i * R (i + 1) := mul_le_mul a b (by norm_num) r0.le
    have := mul_le_mul c3 this (by norm_num) cpos.le
    rw [g] at this; norm_num at this
  · by_contra c
    have c1 : cos (β i) ≤ cos 1.28 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (not_lt.1 c)
    have c2 := cos_up (x := 1.28) (by norm_num) (by norm_num)
    have c3 : cos (β i) ≤ 0.3 := by norm_num at c2 ⊢; linarith
    have q0 : 0 < R i * R (i + 1) := mul_pos r0 r1
    have : 1 / 0.3 ≤ R i * R (i + 1) := by rw [div_le_iff₀ (by norm_num), ← g]; nlinarith
    have := pow_le_pow_left₀ (by norm_num) this 2
    norm_num at this up; linarith

/-- **Section 3, first part**: equal sharings do not occur on two pairs of roots. -/
theorem not_two [Fintype J] (J16 : Fintype.card J ≤ 16) {i : Fin 3} (h0 : (eqs β N t ρ i).Nonempty) (h1 : (eqs β N t ρ (i + 1)).Nonempty) : False := by
  classical
  obtain ⟨k0, h0⟩ := h0; obtain ⟨l1, h1⟩ := h1
  obtain ⟨m0, k1, n1, e1, r1⟩ := mem_eqs.1 h0
  obtain ⟨m1, l2, n2, e2, r2⟩ := mem_eqs.1 h1
  have pp := pi_pos
  have a0 := T.rec_t m0; have a1 := T.rec_t m1; have a2 := T.rec_t n2
  have s := T.sum i
  have b2 := T.b0 (i + 1 + 1)
  have M0 := mem_rec.1 m0; have M1 := mem_rec.1 m1; have N1 := mem_rec.1 n1; have N2 := mem_rec.1 n2
  have lk : l1 < k1 := idx n1 (by linarith) M1.2
  have T0 := T.track i; have T1 := T.track (i + 1); have T2 := T.track (i + 1 + 1)
  have L2 := T2.loss_exp N2.1.1 N2.1.2.le new0 N2.2
  have L1 := T1.loss_exp lk N1.1.2.le M1.2 N1.2
  have L0 := T0.loss_exp M0.1.2 le_rfl M0.2 T0.newN
  have c2 := cnt_pos N2.1.1 N2.2; have c1 := cnt_pos lk N1.2; have c0 := cnt_pos M0.1.2 T0.newN
  -- the number of gaps
  have count : cnt (t (i + 1 + 1)) 0 l2 + cnt (t (i + 1)) l1 k1 + cnt (t i) k0 (N i) ≤ 20 := by
    rw [cnt_between N2.1.2, cnt_between N1.1.2, T0.cnt_up M0.1.2]
    have := T.parts hj (i := i) (A := (recs (t i) (N i)).filter (k0 < ·)) (B := (recs (t (i + 1)) (N (i + 1))).filter fun k => l1 < k ∧ k ≤ k1)
      (C := (recs (t (i + 1 + 1)) (N (i + 1 + 1))).filter fun k => 0 < k ∧ k ≤ l2) (c₁ := 1) (c₂ := 1) (c₃ := 1) (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (T.inter_le_one hj (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun x hx y hy _ e => by
        obtain ⟨hx, x0⟩ := Finset.mem_filter.1 hx; obtain ⟨hy, -, y1⟩ := Finset.mem_filter.1 hy
        have u := T0.anti x0 (mem_rec.1 hx).1.2.le M0.2 (mem_rec.1 hx).2
        rcases y1.eq_or_lt with rfl | y1
        · linarith
        · have := T1.anti y1 N1.1.2.le (mem_rec.1 hy).2 N1.2; linarith)
      (T.inter_le_one hj (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun x hx y hy _ e => by
        obtain ⟨hx, x0, -⟩ := Finset.mem_filter.1 hx; obtain ⟨hy, -, y1⟩ := Finset.mem_filter.1 hy
        have u := T1.anti x0 (mem_rec.1 hx).1.2.le M1.2 (mem_rec.1 hx).2
        rcases y1.eq_or_lt with rfl | y1
        · linarith
        · have := T2.anti y1 N2.1.2.le (mem_rec.1 hy).2 N2.2; linarith)
      (by
        have h := T.inter_le_one hj (i := i + 1 + 1) (A := (recs (t (i + 1 + 1)) (N (i + 1 + 1))).filter fun k => 0 < k ∧ k ≤ l2) (B := (recs (t (i + 1 + 1 + 1)) (N (i + 1 + 1 + 1))).filter (k0 < ·))
          (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun x hx y hy _ e => by
            rw [i3] at hy e
            obtain ⟨hx, -, x0⟩ := Finset.mem_filter.1 hx; obtain ⟨hy, y1⟩ := Finset.mem_filter.1 hy
            have u := T0.anti y1 (mem_rec.1 hy).1.2.le M0.2 (mem_rec.1 hy).2
            have v := T1.anti lk N1.1.2.le M1.2 N1.2
            rcases x0.eq_or_lt with rfl | x0
            · linarith
            · have := T2.anti x0 N2.1.2.le (mem_rec.1 hx).2 N2.2; linarith
        rw [i3] at h; exact h)
    omega
  -- the loss of length
  have R2 := T.R0 (i + 1 + 1); have R0 := T.R0 i
  rw [T2.r0, T2.t0] at L2
  rw [T0.tN] at L0
  have q2 : (0:ℝ) < cnt (t (i + 1 + 1)) 0 l2 := Nat.cast_pos.2 c2
  have q1 : (0:ℝ) < cnt (t (i + 1)) l1 k1 := Nat.cast_pos.2 c1
  have q0 : (0:ℝ) < cnt (t i) k0 (N i) := Nat.cast_pos.2 c0
  have count' : (cnt (t (i + 1 + 1)) 0 l2 : ℝ) + cnt (t (i + 1)) l1 k1 + cnt (t i) k0 (N i) ≤ 20 := by exact_mod_cast count
  generalize (cnt (t (i + 1 + 1)) 0 l2 : ℝ) = g2 at *; generalize (cnt (t (i + 1)) l1 k1 : ℝ) = g1 at *; generalize (cnt (t i) k0 (N i) : ℝ) = g0 at *
  have J1 := exp_join (a := t (i + 1 + 1) l2 - 0) (b := t (i + 1) k1 - t (i + 1) l1) q2 q1
  have J2 := exp_join (a := t (i + 1 + 1) l2 - 0 + (t (i + 1) k1 - t (i + 1) l1)) (b := π - t i k0) (add_pos q2 q1) q0
  have tot : t (i + 1 + 1) l2 - 0 + (t (i + 1) k1 - t (i + 1) l1) + (π - t i k0) = 2 * π + β (i + 1 + 1) := by linarith
  rw [tot] at J2
  have all : 1 / R i ≤ R (i + 1 + 1) * exp (-((2 * π + β (i + 1 + 1)) ^ 2 / (2 * (g2 + g1 + g0)))) := by
    refine T0.rN.trans (L0.trans ?_)
    rw [r1]
    refine (mul_le_mul_of_nonneg_right L1 (exp_pos _).le).trans ?_
    rw [r2]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L2 (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← mul_assoc (exp _) (exp _) (exp _)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right J1 (exp_pos _).le).trans J2) R2.le
  have E := exp_sq R0 all
  obtain ⟨w1, -, w3⟩ := T.gap_bounds hj J16 (i + 1 + 1)
  rw [i3, mul_comm] at w3
  have p3 := pi_gt_d4
  have big : (2.3 : ℝ) ≤ (2 * π + β (i + 1 + 1)) ^ 2 / (g2 + g1 + g0) := by
    rw [le_div_iff₀ (by positivity)]
    have : (6.88:ℝ) ^ 2 ≤ (2 * π + β (i + 1 + 1)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by norm_num at w1 p3 ⊢; linarith) 2
    norm_num at this ⊢; linarith
  have f := (exp_low (x := 2.3) (c := 9.34) 64 (by norm_num) (by norm_num) (by norm_num)).trans_le ((exp_le_exp.2 big).trans (E.trans w3))
  norm_num at f

set_option maxHeartbeats 1000000 in
/-- **Section 3, second part**: no equal sharings at all. -/
theorem no_eqs [Fintype J] (J16 : Fintype.card J ≤ 16) (i : Fin 3) : eqs β N t ρ i = ∅ := by
  classical
  by_contra ne
  have ne := Finset.nonempty_iff_ne_empty.2 ne
  have e1 : eqs β N t ρ (i + 1) = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun h => T.not_two hj J16 ne h
  have e2 : eqs β N t ρ (i + 1 + 1) = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun h => T.not_two hj J16 h (by rw [i3]; exact ne)
  -- the last equal sharing
  obtain ⟨k, hk, top⟩ := (eqs β N t ρ i).exists_max_image id ne
  obtain ⟨m0, l, m1, e, r⟩ := mem_eqs.1 hk
  have M0 := mem_rec.1 m0; have M1 := mem_rec.1 m1
  have T0 := T.track i; have T1 := T.track (i + 1)
  have L1 := T1.loss_exp M1.1.1 M1.1.2.le new0 M1.2
  have L0 := T0.loss_exp M0.1.2 le_rfl M0.2 T0.newN
  have c1 := cnt_pos M1.1.1 M1.2; have c0 := cnt_pos M0.1.2 T0.newN
  have n := T.parts hj (i := i) subset_rfl subset_rfl subset_rfl (T.inter_all hj i) (T.inter_all hj (i + 1)) (T.inter_last hj i)
  rw [e1, e2, Finset.card_empty] at n
  have k1 : cnt (t (i + 1)) 0 l ≤ (recs (t (i + 1)) (N (i + 1))).card := by rw [cnt_between M1.1.2]; exact Finset.card_filter_le _ _
  have k0 : cnt (t i) k (N i) + (eqs β N t ρ i).card ≤ (recs (t i) (N i)).card + 1 := by
    rw [T0.cnt_up M0.1.2]
    have d : Disjoint ((recs (t i) (N i)).filter (k < ·)) (eqs β N t ρ i) := Finset.disjoint_left.2 fun x hx hx' => by
      have := top x hx'; have := (Finset.mem_filter.1 hx).2; simp only [id] at *; omega
    have := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (k < ·) (recs (t i) (N i))) (fun x hx => (mem_eqs.1 hx).1 : eqs β N t ρ i ⊆ recs (t i) (N i)))
    rw [Finset.card_union_of_disjoint d] at this
    omega
  obtain ⟨x16, hc⟩ := T.cap_i hj J16 (i + 1 + 1)
  have count : cnt (t (i + 1)) 0 l + cnt (t i) k (N i) + (recs (t (i + 1 + 1)) (N (i + 1 + 1))).card ≤ 20 := by omega
  obtain ⟨m2, -⟩ := (T.track (i + 1 + 1)).height (T.R0 _)
  generalize (recs (t (i + 1 + 1)) (N (i + 1 + 1))).card = m at *
  have R1 := T.R0 (i + 1); have R0 := T.R0 i
  rw [T1.r0, T1.t0] at L1
  rw [T0.tN, r] at L0
  have q1 : (0:ℝ) < cnt (t (i + 1)) 0 l := Nat.cast_pos.2 c1
  have q0 : (0:ℝ) < cnt (t i) k (N i) := Nat.cast_pos.2 c0
  have count' : (cnt (t (i + 1)) 0 l : ℝ) + cnt (t i) k (N i) + m ≤ 20 := by exact_mod_cast count
  generalize (cnt (t (i + 1)) 0 l : ℝ) = g1 at *; generalize (cnt (t i) k (N i) : ℝ) = g0 at *
  have J1 := exp_join (a := t (i + 1) l - 0) (b := π - t i k) q1 q0
  rw [show t (i + 1) l - 0 + (π - t i k) = 2 * π - β i by linarith] at J1
  have all : 1 / R i ≤ R (i + 1) * exp (-((2 * π - β i) ^ 2 / (2 * (g1 + g0)))) := by
    refine T0.rN.trans (L0.trans ((mul_le_mul_of_nonneg_right L1 (exp_pos _).le).trans ?_))
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left J1 R1.le
  have E := exp_sq R0 all
  obtain ⟨-, w2, -⟩ := T.gap_bounds hj J16 i
  have p3 := pi_gt_d4
  have sq25 : (25:ℝ) ≤ (2 * π - β i) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) (show (5:ℝ) ≤ 2 * π - β i by norm_num at w2 p3 ⊢; linarith) 2
    norm_num at this ⊢; linarith
  have fin : ∀ {m₀ : ℕ} {v c : ℝ}, m₀ ≤ m → m₀ < 20 → (cap m : ℝ) / 10000 ≤ v → v ≤ 0.44 → 1 + v / (0.44 * (0.56 - v)) ≤ c → c < (1 + 25 / (20 - m₀) / (64 : ℕ)) ^ 64 → False := by
    intro m₀ v c mm m20 hv v44 h1 h2
    have up := (prod_sq R0 R1 (T.R0 (i + 1 + 1)) (T.height i) (T.low hj J16 i) (T.low hj J16 (i + 1)) (hc.trans hv) v44).trans h1
    have mm' : (m₀:ℝ) ≤ m := by exact_mod_cast mm
    have m20' : (m₀:ℝ) < 20 := by exact_mod_cast m20
    have big : 25 / (20 - (m₀:ℝ)) ≤ (2 * π - β i) ^ 2 / (g1 + g0) := div_le_div₀ (by positivity) sq25 (by positivity) (by linarith)
    exact absurd ((exp_low 64 (by norm_num) (div_nonneg (by norm_num) (by linarith)) h2).trans_le ((exp_le_exp.2 big).trans (E.trans up))) (lt_irrefl _)
  have mono : ∀ {a : ℕ}, m ≤ a → (cap m : ℝ) ≤ cap a := fun {a} h => by
    exact_mod_cast cap_mono h
  rcases (by omega : (1 ≤ m ∧ m ≤ 5) ∨ (6 ≤ m ∧ m ≤ 7) ∨ (8 ≤ m ∧ m ≤ 9) ∨ (10 ≤ m ∧ m ≤ 16)) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · have := mono h'
    exact fin (v := 0.297) (c := 3.57) h (by norm_num) (by norm_num [cap] at this ⊢; linarith) (by norm_num) (by norm_num) (by norm_num)
  · have := mono h'
    exact fin (v := 0.3475) (c := 4.72) h (by norm_num) (by norm_num [cap] at this ⊢; linarith) (by norm_num) (by norm_num) (by norm_num)
  · have := mono h'
    exact fin (v := 0.378) (c := 5.73) h (by norm_num) (by norm_num [cap] at this ⊢; linarith) (by norm_num) (by norm_num) (by norm_num)
  · have := mono h'
    exact fin (v := 0.44) (c := 9.34) h (by norm_num) (by norm_num [cap] at this ⊢; linarith) (by norm_num) (by norm_num) (by norm_num)

/-- **Section 4**: three directed paths need seventeen pair contexts. -/
theorem seventeen [Fintype J] : 17 ≤ Fintype.card J := by
  classical
  by_contra c
  have J16 : Fintype.card J ≤ 16 := by omega
  have n := T.parts hj (i := 0) subset_rfl subset_rfl subset_rfl (T.inter_all hj 0) (T.inter_all hj (0 + 1)) (T.inter_last hj 0)
  rw [T.no_eqs hj J16, T.no_eqs hj J16, T.no_eqs hj J16, Finset.card_empty] at n
  obtain ⟨a1, a2⟩ := T.cap_i hj J16 0
  obtain ⟨b1, b2⟩ := T.cap_i hj J16 (0 + 1)
  obtain ⟨d1, d2⟩ := T.cap_i hj J16 (0 + 1 + 1)
  have h := T.height 0
  have s := cap_sum ⟨_, Nat.lt_succ_of_le a1⟩ ⟨_, Nat.lt_succ_of_le b1⟩ ⟨_, Nat.lt_succ_of_le d1⟩ (by dsimp only; omega)
  dsimp only at s
  have s := (Nat.cast_lt (α := ℝ)).2 s
  simp only [Nat.cast_add, Nat.cast_ofNat] at s
  linarith

end Three

end SeventeenPairs
