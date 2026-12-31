import FiveBowties.Moves

/-! # Sections 1 to 3 and 5: the theorems for five, four and three centres -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting LinkedWings

namespace FiveBowties

/-! ### Counting arrows -/

/-- Five centres, all but `z` with at least two arrows: a move is possible at `z`, or all ten arrows occur, two from each centre. -/
theorem count_five {e : Fin 5 → Fin 5 → ℕ} (h0 : ∀ i, e i i = 0) (h : ∀ i j, i ≠ j → e i j + e j i ≤ 1) (z : Fin 5) (hd : ∀ i, i ≠ z → 2 ≤ ∑ j, e i j) :
    (∃ i, i ≠ z ∧ e i z = 1 ∧ ∑ j, e i j = 2 ∧ ∑ j, e z j ≤ 1) ∨ ∀ i, ∑ j, e i j = 2 := by
  by_contra hn
  obtain ⟨n1, n2⟩ := not_or.1 hn
  have n1 : ∀ i, i ≠ z → ¬(e i z = 1 ∧ ∑ j, e i j = 2 ∧ ∑ j, e z j ≤ 1) := fun i hi k => n1 ⟨i, hi, k⟩
  have n2 : ¬(∑ j, e 0 j = 2 ∧ ∑ j, e 1 j = 2 ∧ ∑ j, e 2 j = 2 ∧ ∑ j, e 3 j = 2 ∧ ∑ j, e 4 j = 2) := fun k => n2 (by
    intro i; fin_cases i; exacts [k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2])
  have a := h0 0; have a1 := h0 1; have a2 := h0 2; have a3 := h0 3; have a4 := h0 4
  have b01 := h 0 1 (by decide); have b02 := h 0 2 (by decide); have b03 := h 0 3 (by decide); have b04 := h 0 4 (by decide)
  have b12 := h 1 2 (by decide); have b13 := h 1 3 (by decide); have b14 := h 1 4 (by decide)
  have b23 := h 2 3 (by decide); have b24 := h 2 4 (by decide); have b34 := h 3 4 (by decide)
  clear h0 h hn
  simp only [Fin.sum_univ_five] at *
  fin_cases z
  · have c1 := hd 1 (by decide); have c2 := hd 2 (by decide); have c3 := hd 3 (by decide); have c4 := hd 4 (by decide)
    have d1 := n1 1 (by decide); have d2 := n1 2 (by decide); have d3 := n1 3 (by decide); have d4 := n1 4 (by decide)
    clear hd n1; simp only [Fin.zero_eta] at *; omega
  · have c1 := hd 0 (by decide); have c2 := hd 2 (by decide); have c3 := hd 3 (by decide); have c4 := hd 4 (by decide)
    have d1 := n1 0 (by decide); have d2 := n1 2 (by decide); have d3 := n1 3 (by decide); have d4 := n1 4 (by decide)
    clear hd n1; simp only [Fin.mk_one] at *; omega
  · have c1 := hd 0 (by decide); have c2 := hd 1 (by decide); have c3 := hd 3 (by decide); have c4 := hd 4 (by decide)
    have d1 := n1 0 (by decide); have d2 := n1 1 (by decide); have d3 := n1 3 (by decide); have d4 := n1 4 (by decide)
    clear hd n1; simp only [Fin.reduceFinMk] at *; omega
  · have c1 := hd 0 (by decide); have c2 := hd 1 (by decide); have c3 := hd 2 (by decide); have c4 := hd 4 (by decide)
    have d1 := n1 0 (by decide); have d2 := n1 1 (by decide); have d3 := n1 2 (by decide); have d4 := n1 4 (by decide)
    clear hd n1; simp only [Fin.reduceFinMk] at *; omega
  · have c1 := hd 0 (by decide); have c2 := hd 1 (by decide); have c3 := hd 2 (by decide); have c4 := hd 3 (by decide)
    have d1 := n1 0 (by decide); have d2 := n1 1 (by decide); have d3 := n1 2 (by decide); have d4 := n1 3 (by decide)
    clear hd n1; simp only [Fin.reduceFinMk] at *; omega

/-- Ten arrows on five centres, given by ten signs. -/
def table (a b c d e f g h i j : Bool) : Fin 5 → Fin 5 → Bool :=
  ![![false, a, b, c, d], ![!a, false, e, f, g], ![!b, !e, false, h, i], ![!c, !f, !h, false, j], ![!d, !g, !i, !j, false]]

/-- **The lists of section 3.** -/
theorem lists_table : ∀ a b c d e f g h i j : Bool, (∀ k, (Finset.univ.filter fun l => table a b c d e f g h i j k l = true).card = 2) → ∀ z,
    ∃ q r s t, let T := table a b c d e f g h i j
      T z q ∧ T z r ∧ T q r ∧ T q s ∧ T r s ∧ T r t ∧ T s t ∧ T s z ∧ T t z ∧ T t q := by decide +kernel

theorem lists {R : Fin 5 → Fin 5 → Prop} [∀ i j, Decidable (R i j)] (h0 : ∀ i, ¬R i i) (h : ∀ i j, R i j → ¬R j i)
    (hd : ∀ i, (Finset.univ.filter (R i)).card = 2) (z : Fin 5) :
    ∃ q r s t, R z q ∧ R z r ∧ R q r ∧ R q s ∧ R r s ∧ R r t ∧ R s t ∧ R s z ∧ R t z ∧ R t q := by
  have tot : ∀ i j, i ≠ j → decide (R j i) = !decide (R i j) := by
    have e : ∀ i, ∑ j, (if R i j then 1 else 0) = 2 := fun i => by rw [← Finset.card_filter]; exact hd i
    have k : ∀ i j, (if R i j then 1 else 0) + (if R j i then 1 else 0) ≤ 1 := fun i j => by have := h i j; split_ifs <;> simp_all
    have a := e 0; have a1 := e 1; have a2 := e 2; have a3 := e 3; have a4 := e 4
    have b01 := k 0 1; have b02 := k 0 2; have b03 := k 0 3; have b04 := k 0 4; have b12 := k 1 2; have b13 := k 1 3; have b14 := k 1 4
    have b23 := k 2 3; have b24 := k 2 4; have b34 := k 3 4
    simp only [Fin.sum_univ_five, h0, if_false] at a a1 a2 a3 a4
    have key : ∀ i j, i < j → (if R i j then 1 else 0) + (if R j i then 1 else 0) = 1 := by
      intro i j hij
      generalize hf : (fun i j => if R i j then 1 else 0) = f at *
      have hf' : ∀ i j, (if R i j then 1 else 0) = f i j := fun i j => by rw [← hf]
      simp only [hf'] at *
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hl | hl
    · have := key i j hl; by_cases h1 : R i j <;> by_cases h2 : R j i <;> simp_all
    · have := key j i hl; by_cases h1 : R i j <;> by_cases h2 : R j i <;> simp_all
  let T := table (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 1 2) (R 1 3) (R 1 4) (R 2 3) (R 2 4) (R 3 4)
  have eT : ∀ i j, T i j = decide (R i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact (decide_eq_false (h0 _)).symm | rfl | exact (tot _ _ (by decide)).symm
  obtain ⟨q, r, s, t, k⟩ := lists_table (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 1 2) (R 1 3) (R 1 4) (R 2 3) (R 2 4) (R 3 4) (fun k => by
    rw [← hd k]; congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (by rw [show table _ _ _ _ _ _ _ _ _ _ k l = _ from eT k l, decide_eq_true_eq])) z
  refine ⟨q, r, s, t, ?_⟩
  change T z q ∧ T z r ∧ T q r ∧ T q s ∧ T r s ∧ T r t ∧ T s t ∧ T s z ∧ T t z ∧ T t q at k
  simpa only [eT, decide_eq_true_eq] using k

/-! ### Squares of overlaps -/

/-- The square of the overlap. -/
noncomputable def ov (a b : E) : ℝ := ⟪a, b⟫_ℝ ^ 2 / (⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ)

theorem ov_comm (a b : E) : ov a b = ov b a := by unfold ov; rw [real_inner_comm, mul_comm]

/-- (1) makes the overlap smaller than each of the two others. -/
theorem Proj.lt {a b c : E} (h : Proj a b c) (c0 : c ≠ 0) (d : Differ c b) (ac : ⟪a, c⟫_ℝ ≠ 0) (b0 : b ≠ 0) : ov a b < ov a c := by
  have a0 : a ≠ 0 := by rintro rfl; simp at ac
  have ha : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.2 a0
  have hb : 0 < ⟪b, b⟫_ℝ := real_inner_self_pos.2 b0
  have hc : 0 < ⟪c, c⟫_ℝ := real_inner_self_pos.2 c0
  have k : ⟪c, b⟫_ℝ ^ 2 < ⟪c, c⟫_ℝ * ⟪b, b⟫_ℝ := by
    have h1 := binet c b c b
    have h2 : 0 < ⟪cr c b, cr c b⟫_ℝ := real_inner_self_pos.2 (cr_ne c0 d)
    rw [h1, real_inner_comm c b] at h2; linarith
  have e : ov a b = ov a c * (⟪c, b⟫_ℝ ^ 2 / (⟪c, c⟫_ℝ * ⟪b, b⟫_ℝ)) := by
    unfold ov; unfold Proj at h
    have : ⟪a, b⟫_ℝ = ⟪a, c⟫_ℝ * ⟪c, b⟫_ℝ / ⟪c, c⟫_ℝ := by rw [eq_div_iff hc.ne', h]
    rw [this]; field_simp
  have p : 0 < ov a c := by unfold ov; positivity
  rw [e]
  exact mul_lt_of_lt_one_right p ((div_lt_one (by positivity)).2 k)

/-! ### The theorems -/

variable {V : Type}

theorem deg_sum {n : ℕ} {W : Fin n → Type} (x : V → E) (p : Fin n → V) (m : ∀ i, W i → Bool → V) [∀ i j, Decidable (Arr x p m i j)] (i : Fin n) :
    deg x p m i = ∑ j, if Arr x p m i j then 1 else 0 := by
  rw [← Finset.card_filter, deg]; congr

/-- All centres together are a selection. -/
theorem all_centres {ι : Type} {W : ι → Type} {x : V → E} {p : ι → V} {m : ∀ i, W i → Bool → V} (H : Bowties x p m) :
    ∃ c, Selection x p m c ∧ ∀ i, p i ∈ c := by
  obtain ⟨c, hc, h⟩ := H.selection_of (P := fun _ => True) (f := fun _ _ => false) (fun _ _ h => absurd trivial h) (fun _ _ _ h => absurd trivial h)
  exact ⟨c, hc, fun i => (h i).2 trivial⟩

section Five

variable {W : Fin 5 → Type} {x : V → E} {p : Fin 5 → V} {m : ∀ i, W i → Bool → V}

/-- Four of the five centres cannot all be fixed. -/
theorem not_four_fixed (H : Bowties x p m) (z : Fin 5) (hf : ∀ i, i ≠ z → ¬Omits x p m i) : False := by
  classical
  have d2 : ∀ i, i ≠ z → 2 ≤ ∑ j, if Arr x p m i j then 1 else 0 := fun i hi => by rw [← deg_sum]; exact H.two_le (hf i hi)
  rcases count_five (e := fun i j => if Arr x p m i j then 1 else 0) (fun i => if_neg fun h => h.1 rfl)
    (fun i j _ => by have := @Bowties.asymm _ _ _ _ _ _ H i j; split_ifs <;> simp_all) z d2 with ⟨i, hi, h1, h2, h3⟩ | hd
  · rw [← deg_sum] at h2 h3
    exact H.small (hf i hi) h2 (by by_contra h; simp [h] at h1) h3
  simp only [← deg_sum] at hd
  obtain ⟨a, b, c, d, za, zb, ab, ac, bc, bd, cd, cz, dz, da⟩ := lists (R := Arr x p m) (fun i h => h.1 rfl) (fun i j => H.asymm)
    (fun i => by have := hd i; rw [deg] at this; convert this) z
  have az := za.1; have bz := zb.1; have zc := cz.1; have zd := dz.1; have ba := ab.1; have ca := ac.1; have cb := bc.1; have db := bd.1
  have dc := cd.1; have ad := da.1
  have r1 := H.proj_two (hf a az) (hd a) ab ac cb.symm
  have r2 := H.proj_two (hf b bz) (hd b) bc bd dc.symm
  have r3 := H.proj_two (hf c zc.symm) (hd c) cd cz zd.symm
  have r4 := H.proj_two (hf d zd.symm) (hd d) dz da az.symm
  have n := fun i => H.rays.ne_zero (p i)
  rcases H.large (hd z) za zb ba.symm ⟨c, hf c zc.symm, hd c, cz⟩ with r0 | ⟨w₁, s₁, w₂, s₂, h1, h2, hb⟩
  · -- the arrows at `z` come from one wing: least overlap
    have k0' := r0.lt (n z) (H.dp bz.symm) (H.apart _ _ az) (n b)
    have k1' := r1.lt (n a) (H.dp ca.symm) (H.apart _ _ ba) (n c)
    have k2' := r2.lt (n b) (H.dp db.symm) (H.apart _ _ cb) (n d)
    have k3' := r3.lt (n c) (H.dp zc.symm) (H.apart _ _ dc) (n z)
    have k4' := r4.lt (n d) (H.dp ad.symm) (H.apart _ _ zd) (n a)
    simp only [ov_comm (x (p b)) (x (p a)), ov_comm (x (p c)) (x (p b)), ov_comm (x (p d)) (x (p c)), ov_comm (x (p d)) (x (p z)),
      ov_comm (x (p a)) (x (p z))] at *
    linarith
  · obtain ⟨w3, s3, g3, b3⟩ := hb c (hf c zc.symm) (hd c) cz
    obtain ⟨w4, s4, g4, b4⟩ := hb d (hf d zd.symm) (hd d) dz
    exact no_five_rays (H.rays.ne_zero _) (H.rays.ne_zero (m z w₁ (!s₁))) (H.rays.ne_zero (m z w₂ (!s₂))) (H.rays.ne_zero _) (H.rays.ne_zero _)
      (H.apart _ _ az.symm) (H.dp az.symm) (H.dp bz.symm) (H.mate ..) (H.mate ..) (H.opp ..) (H.mate ..) (H.mate ..) (H.opp ..) (sw h1) (sw h2)
      (sw g3) (sw g4) (H.mate ..) (H.mate ..) b3 b4 r4 r3 r1 r2

/-- **The theorem (sections 1 to 3; any number of wings: section 5).**  At least two different centres can each be omitted by a selection that keeps at least three
of the other four. -/
theorem five_bowties (H : Bowties x p m) : ∃ i j, i ≠ j ∧ Omits x p m i ∧ Omits x p m j := by
  by_contra hn
  by_cases h : ∃ z, Omits x p m z
  · obtain ⟨z, hz⟩ := h
    exact not_four_fixed H z fun i hi h => hn ⟨i, z, hi, h, hz⟩
  · exact not_four_fixed H 0 fun i _ h' => h ⟨i, h'⟩

/-- At most three of the five centres are forced to one. -/
theorem five_forced (H : Bowties x p m) (S : Finset (Fin 5)) (hS : ∀ i ∈ S, Forced x p m i) : S.card ≤ 3 := by
  obtain ⟨i, j, hij, ⟨c, hc, h1, -⟩, ⟨c', hc', h2, -⟩⟩ := five_bowties H
  have : S ⊆ (Finset.univ.erase i).erase j := fun k hk => by
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
    · rintro rfl; exact h2 (hS _ hk _ hc')
    · rintro rfl; exact h1 (hS _ hk _ hc)
  refine (Finset.card_le_card this).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

end Five

/-- **Four centres** (section 5): at least two can each be omitted by a selection that keeps at least two of the other three. -/
theorem four_bowties {W : Fin 4 → Type} {x : V → E} {p : Fin 4 → V} {m : ∀ i, W i → Bool → V} (H : Bowties x p m) :
    ∃ i j, i ≠ j ∧ Omits x p m i ∧ Omits x p m j := by
  classical
  have key : ∀ z, (∀ i, i ≠ z → ¬Omits x p m i) → False := fun z hf => by
    have d2 : ∀ i, i ≠ z → 2 ≤ ∑ j, if Arr x p m i j then 1 else 0 := fun i hi => by rw [← deg_sum]; exact H.two_le (hf i hi)
    suffices h : ∃ i, i ≠ z ∧ (if Arr x p m i z then 1 else 0) = 1 ∧ (∑ j, if Arr x p m i j then 1 else 0) = 2 ∧ (∑ j, if Arr x p m z j then 1 else 0) ≤ 1 by
      obtain ⟨i, hi, h1, h2, h3⟩ := h
      rw [← deg_sum] at h2 h3
      exact H.small (hf i hi) h2 (by by_contra h; simp [h] at h1) h3
    have k : ∀ i j, (if Arr x p m i j then 1 else 0) + (if Arr x p m j i then 1 else 0) ≤ 1 := fun i j => by
      have := @Bowties.asymm _ _ _ _ _ _ H i j; split_ifs <;> simp_all
    generalize hg : (fun i j => if Arr x p m i j then 1 else 0) = f at *
    have hg' : ∀ i j, (if Arr x p m i j then 1 else 0) = f i j := fun i j => by rw [← hg]
    simp only [hg', Fin.sum_univ_four] at *
    have a := k 0 0; have a1 := k 1 1; have a2 := k 2 2; have a3 := k 3 3
    have b01 := k 0 1; have b02 := k 0 2; have b03 := k 0 3; have b12 := k 1 2; have b13 := k 1 3; have b23 := k 2 3
    clear hg' hg
    fin_cases z
    · have c1 := d2 1 (by decide); have c2 := d2 2 (by decide); have c3 := d2 3 (by decide)
      exact ⟨1, by decide, by simp only [Fin.zero_eta]; omega⟩
    · have c1 := d2 0 (by decide); have c2 := d2 2 (by decide); have c3 := d2 3 (by decide)
      exact ⟨0, by decide, by simp only [Fin.mk_one]; omega⟩
    · have c1 := d2 0 (by decide); have c2 := d2 1 (by decide); have c3 := d2 3 (by decide)
      exact ⟨0, by decide, by simp only [Fin.reduceFinMk]; omega⟩
    · have c1 := d2 0 (by decide); have c2 := d2 1 (by decide); have c3 := d2 2 (by decide)
      exact ⟨0, by decide, by simp only [Fin.reduceFinMk]; omega⟩
  by_contra hn
  by_cases h : ∃ z, Omits x p m z
  · obtain ⟨z, hz⟩ := h
    exact key z fun i hi h => hn ⟨i, z, hi, h, hz⟩
  · exact key 0 fun i _ h' => h ⟨i, h'⟩

/-- **Three centres** (section 5): every centre can be omitted by a selection that keeps at least one of the other two. -/
theorem three_bowties {W : Fin 3 → Type} {x : V → E} {p : Fin 3 → V} {m : ∀ i, W i → Bool → V} (H : Bowties x p m) (i : Fin 3) : Omits x p m i := by
  classical
  by_contra hf
  have d2 : 2 ≤ ∑ j, if Arr x p m i j then 1 else 0 := by rw [← deg_sum]; exact H.two_le hf
  suffices h : ∃ z, (if Arr x p m i z then 1 else 0) = 1 ∧ (∑ j, if Arr x p m i j then 1 else 0) = 2 ∧ (∑ j, if Arr x p m z j then 1 else 0) ≤ 1 by
    obtain ⟨z, h1, h2, h3⟩ := h
    rw [← deg_sum] at h2 h3
    exact H.small hf h2 (by by_contra h; simp [h] at h1) h3
  have k : ∀ i j, (if Arr x p m i j then 1 else 0) + (if Arr x p m j i then 1 else 0) ≤ 1 := fun i j => by
    have := @Bowties.asymm _ _ _ _ _ _ H i j; split_ifs <;> simp_all
  generalize hg : (fun i j => if Arr x p m i j then 1 else 0) = f at *
  have hg' : ∀ i j, (if Arr x p m i j then 1 else 0) = f i j := fun i j => by rw [← hg]
  simp only [hg', Fin.sum_univ_three] at *
  have a := k 0 0; have a1 := k 1 1; have a2 := k 2 2
  have b01 := k 0 1; have b02 := k 0 2; have b12 := k 1 2
  clear hg' hg
  fin_cases i
  · simp only [Fin.zero_eta] at *; exact ⟨1, by omega⟩
  · simp only [Fin.mk_one] at *; exact ⟨0, by omega⟩
  · simp only [Fin.reduceFinMk] at *; exact ⟨0, by omega⟩

end FiveBowties
