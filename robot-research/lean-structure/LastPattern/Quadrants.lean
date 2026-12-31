import LastPattern.Rows
import QuadrantSwitches.Main

/-!
# Point 4: the counts of 051l at the three axes

`Position.few`: a plane ray without partner in its plane.  `Position.quadrant_count`: a pair; the four quadrants about the axis `i` are the
four octants.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern

open EndPrices
open TwoMoreLines
open SixResidual (InOct pos)
open QuadrantSwitches (untouched meeting weight mult Axes SameGroup)

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E} {j : Fin 3} {w : Fin 8 → Finset (Fin 4)} {f : Fin 3 → E} {A : Fin 3 → V} {p q e : V}
  {n : Fin 8 → V} {u : Fin 8 → Fin 4 → V}

local notation "𝔾" => orthGraph x

theorem quad_iff {X Y X' Y' : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (hX' : X' ≠ 0) (hY' : Y' ≠ 0) :
    QuadrantSwitches.quad X Y = QuadrantSwitches.quad X' Y' ↔ ((0 < X ↔ 0 < X') ∧ (0 < Y ↔ 0 < Y')) := by
  have d : ((0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 2 ∧ (0 : ZMod 4) ≠ 3 ∧ (1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 3) := by decide
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d
  have val : ∀ {X Y : ℝ}, X ≠ 0 → Y ≠ 0 → QuadrantSwitches.quad X Y =
      if 0 < X then (if 0 < Y then 0 else 3) else (if 0 < Y then 1 else 2) := by
    intro X Y hX hY
    unfold QuadrantSwitches.quad
    rcases lt_or_gt_of_ne hX with h | h <;> rcases lt_or_gt_of_ne hY with k | k <;>
      simp [h, k, h.le, k.le, not_lt.2 h.le, not_lt.2 k.le, not_le.2 h, not_le.2 k]
  rw [val hX hY, val hX' hY']
  by_cases h1 : 0 < X <;> by_cases h2 : 0 < Y <;> by_cases h3 : 0 < X' <;> by_cases h4 : 0 < Y' <;>
    simp [h1, h2, h3, h4, d1, d2, d3, d4, d5, d6, d1.symm, d2.symm, d3.symm, d4.symm, d5.symm, d6.symm]

/-- Four whole numbers with sum at most `t` and rises at most `t - 4`. -/
theorem four_weights (W : ZMod 4 → ℕ) {t : ℕ} (h1 : 4 + ∑ j, (W (j + 1) - W j) ≤ t) (h2 : ∑ j, W j ≤ t) :
    (∀ j, W j + 3 ≤ t) ∧ (5 ≤ t → ∀ j k, W j + 3 = t → W k + 3 = t → j = k) := by
  have e1 : ∑ j : ZMod 4, W j = W 0 + W 1 + W 2 + W 3 := Fin.sum_univ_four (fun j : Fin 4 => W j)
  have e2 : ∑ j : ZMod 4, (W (j + 1) - W j) = (W 1 - W 0) + (W 2 - W 1) + (W 3 - W 2) + (W 0 - W 3) :=
    Fin.sum_univ_four (fun j : Fin 4 => W ((show ZMod 4 from j) + 1) - W j)
  rw [e1] at h2; rw [e2] at h1
  have all : ∀ Q : ZMod 4 → Prop, Q 0 → Q 1 → Q 2 → Q 3 → ∀ j, Q j := fun Q a b c d j => by
    change Fin 4 at j; fin_cases j; exacts [a, b, c, d]
  refine ⟨all _ (by omega) (by omega) (by omega) (by omega), fun h5 => ?_⟩
  refine all _ ?_ ?_ ?_ ?_ <;> refine all _ ?_ ?_ ?_ ?_ <;> intro a b <;> first
    | rfl
    | (exfalso; omega)

namespace Position

variable (P : Position x j w f A p q e n u) (S : Covered11 x)
include P S

/-- The bases that the plane of the axis `i` does not touch: the eight without the sides with label `i`. -/
theorem untouched_sub (i : Fin 3) : untouched x (QuadrantSwitches.allBases x) (x (A i)) ⊆
    (Finset.univ.filter fun k => k ∉ sides w i).image (baseOf w n u) := by
  intro t ht
  obtain ⟨h1, h2⟩ := QuadrantSwitches.mem_untouched.1 ht
  have pr : ∀ i' r r', Two p q (n 0) e i' r r' → t ≠ {A i', r, r'} := by
    rintro i' r r' h rfl
    have := P.two_pln S h
    by_cases hi : i' = i
    · subst hi; exact h2 r (by simp) this.1.1.2
    · exact h2 (A i') (by simp) (P.ax_adj (Ne.symm hi)).2
  rcases (P.bases_iff t).1 h1 with rfl | rfl | rfl | ⟨k, rfl⟩
  · obtain ⟨l, hl, -⟩ := exists_third i i
    exact absurd (P.ax_adj hl.symm).2 (h2 (A l) (mem_frame.2 ⟨l, rfl⟩))
  · exact absurd rfl (pr 0 p q (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
  · exact absurd rfl (pr 1 (n 0) e (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
  · refine Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hk => ?_⟩, rfl⟩
    exact h2 (n k) (n_mem (mem_sides.1 hk).1) (P.side i k hk).2

theorem untouched_card (i : Fin 3) : (untouched x (QuadrantSwitches.allBases x) (x (A i))).card + (sides w i).card ≤ 8 := by
  have h1 := Finset.card_le_card (P.untouched_sub S i)
  have h2 := Finset.card_image_le (s := Finset.univ.filter fun k => k ∉ sides w i) (f := baseOf w n u)
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 8))) (fun k => k ∈ sides w i)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h3
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  omega

/-- A base away from the frame without a ray in the plane `i` is untouched. -/
theorem mem_untouched {i : Fin 3} {k : Fin 8} (hk : k ∉ sides w i) :
    baseOf w n u k ∈ untouched x (QuadrantSwitches.allBases x) (x (A i)) := by
  refine QuadrantSwitches.mem_untouched.2 ⟨P.base_mem k, fun v hv h => ?_⟩
  have ha : (𝔾).Adj (A i) v := ⟨fun h' => P.ax_not_base k i (h' ▸ hv), h⟩
  rcases mem_base hv with ⟨c, hc, rfl⟩ | ⟨h2, rfl⟩
  · exact P.u_ax hc i ha
  · exact hk (mem_sides.2 ⟨h2, (P.pln_only S.square (P.n_pln h2) ha).symm⟩)

omit S in
theorem base_inj {k k' : Fin 8} (h : baseOf w n u k = baseOf w n u k') (hc : (w k).Nonempty) : k = k' := by
  obtain ⟨c, hc⟩ := hc
  rcases mem_base (h ▸ P.u_mem hc) with ⟨c', hc', h'⟩ | ⟨h2, h'⟩
  · exact (P.u_inj k c hc k' c' hc' h').1
  · exact absurd (h' ▸ P.n_pln h2) (P.u_not_pln hc)

/-- **Point 4, an unpaired ray.** -/
theorem few (i : Fin 3) (k : Fin 8) (hk : k ∈ sides w i) (h0 : k ≠ 0) :
    ({z : Fin 8 × Fin 4 | z.2 ∈ w z.1 ∧ Partner 𝔾 (n k) (u z.1 z.2)} : Finset (Fin 8 × Fin 4)).card + 4 + (sides w i).card ≤ 8 := by
  obtain ⟨h2, hl⟩ := mem_sides.1 hk
  have hp : Pln x A i (n k) := hl ▸ P.n_pln h2
  obtain ⟨hx, hv⟩ := QuadrantSwitches.ks_cannotBeZero S.ks (A i)
  have hb := QuadrantSwitches.unpaired_bound hx hv (h := n k) hp.1.2 (fun h' h1 h3 => by
    have a1 : (𝔾).Adj (n k) h' := ⟨fun h => S.ks.ne_zero h' (by rw [BowTies.Orth, h] at h3; exact inner_self_eq_zero.1 h3), h3⟩
    have a2 : (𝔾).Adj (A i) h' := ⟨fun h => S.ks.ne_zero h' (by rw [QuadrantSwitches.Horizontal, h] at h1; exact inner_self_eq_zero.1 h1), h1⟩
    rcases P.next S hp a1 with h | ⟨k', c, hc, rfl⟩ | h
    exacts [a2.ne h.symm, P.u_ax hc i a2, P.n_not_two h2 h0 h])
  have hc := P.untouched_card S i
  have key : ({z : Fin 8 × Fin 4 | z.2 ∈ w z.1 ∧ Partner 𝔾 (n k) (u z.1 z.2)} : Finset (Fin 8 × Fin 4)).card ≤
      meeting x (QuadrantSwitches.allBases x) (x (A i)) (n k) := by
    unfold meeting
    refine Finset.card_le_card_of_injOn (fun z => baseOf w n u z.1) (fun z hz => ?_) fun z hz z' hz' h => ?_
    · obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 hz).2
      refine Finset.mem_filter.2 ⟨P.mem_untouched S fun hs => ?_, _, P.u_mem h3, h4.1.2⟩
      obtain ⟨g1, g2⟩ := mem_sides.1 hs
      have g3 : (𝔾).Adj (n z.1) (u z.1 z.2) := adj_of (P.base_mem _) (n_mem g1) (P.u_mem h3) fun h => P.u_not_pln h3 (h ▸ P.n_pln g1)
      by_cases hn : n k = n z.1
      · exact (partner_iff.1 h4).2 ⟨_, P.base_mem z.1, hn ▸ n_mem g1, P.u_mem h3⟩
      · exact S.square (n k) (n z.1) (A i) (u z.1 z.2) hn (P.u_ne_ax h3 i).symm hp.1.symm h4.1 (P.side i _ hs).symm g3
    · obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 hz).2
      obtain ⟨h3', h4'⟩ := (Finset.mem_filter.1 hz').2
      have e1 : z.1 = z'.1 := P.base_inj h ⟨_, h3⟩
      by_contra hne
      have h5 : u z.1 z.2 ≠ u z'.1 z'.2 := fun h => hne (Prod.ext e1 (P.u_inj _ _ h3 _ _ h3' h).2)
      have m' : u z'.1 z'.2 ∈ baseOf w n u z.1 := by rw [e1]; exact P.u_mem h3'
      exact (partner_iff.1 h4).2 ⟨_, P.base_mem z.1, mem_of_two S.square (P.base_mem z.1) (P.u_mem h3) m' h5 h4.1 h4'.1, P.u_mem h3⟩
  omega

/-- **Point 4, a pair**: for the four octants numbers `W c ≤ t - 3`, at most one of them `t - 3`. -/
theorem quadrant_count (i : Fin 3) {r r' : V} (t : Pair p q e (n 0) i r r') (h3 : (sides w i).card ≤ 3) :
    let N := fun c => ({k | k ∉ sides w i ∧ c ∈ w k ∧ ((𝔾).Adj r (u k c) ∨ (𝔾).Adj r' (u k c))} : Finset (Fin 8)).card
    (∀ c, N c + 3 + (sides w i).card ≤ 8) ∧
    ∀ c c', N c + 3 + (sides w i).card = 8 → N c' + 3 + (sides w i).card = 8 → c = c' := by
  intro N
  obtain ⟨hr, hr', hrr⟩ := P.two_pln S (P.pair_two t)
  obtain ⟨hx, hv⟩ := QuadrantSwitches.ks_cannotBeZero S.ks (A i)
  have hc := P.untouched_card S i
  -- the axes
  obtain ⟨k, l, hk, hl, hkl, -, -⟩ := TwelveInterior.three i
  have nz : ∀ m, ‖x (A m)‖ ≠ 0 := fun m => norm_ne_zero_iff.2 (S.ks.ne_zero _)
  let a : E := ‖x (A k)‖⁻¹ • x (A k)
  let b : E := ‖x (A l)‖⁻¹ • x (A l)
  have X : Axes (x (A i)) a b := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show ‖‖x (A k)‖⁻¹ • x (A k)‖ = 1; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (nz k)]
    · show ‖‖x (A l)‖⁻¹ • x (A l)‖ = 1; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (nz l)]
    · show ⟪‖x (A k)‖⁻¹ • x (A k), ‖x (A l)‖⁻¹ • x (A l)⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, (P.ax_adj hkl).2]; simp
    · show ⟪x (A i), ‖x (A k)‖⁻¹ • x (A k)⟫_ℝ = 0
      rw [real_inner_smul_right, (P.ax_adj hk.symm).2, mul_zero]
    · show ⟪x (A i), ‖x (A l)‖⁻¹ • x (A l)⟫_ℝ = 0
      rw [real_inner_smul_right, (P.ax_adj hl.symm).2, mul_zero]
  -- same quadrant, same octant
  obtain ⟨ri, hri, fi⟩ := P.axis i
  have side_form : ∀ m, m ≠ i → ∃ s : ℝ, s ≠ 0 ∧ ∀ y : V, ⟪x (A i), x y⟫_ℝ ≠ 0 →
      (0 < QuadrantSwitches.side (x (A i)) (x y) * ⟪x y, ‖x (A m)‖⁻¹ • x (A m)⟫_ℝ ↔ 0 < s * (⟪f i, x y⟫_ℝ * ⟪f m, x y⟫_ℝ)) := by
    intro m _
    obtain ⟨rm, hrm, fm⟩ := P.axis m
    refine ⟨ri * rm, mul_ne_zero hri hrm, fun y hy => ?_⟩
    rw [fi, fm, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm (x (A m)) (x y)]
    set Y := ⟪x (A i), x y⟫_ℝ
    set Z := ⟪x (A m), x y⟫_ℝ
    have h1 : 0 < ‖x (A m)‖⁻¹ := inv_pos.2 (lt_of_le_of_ne (norm_nonneg _) (nz m).symm)
    have h2 : 0 < (ri * rm) * (ri * rm) := mul_self_pos.2 (mul_ne_zero hri hrm)
    have e1 : ri * rm * (ri * Y * (rm * Z)) = ((ri * rm) * (ri * rm)) * (Y * Z) := by ring
    have hs : QuadrantSwitches.side (x (A i)) (x y) = if Y < 0 then -1 else 1 := rfl
    rw [e1, mul_pos_iff_of_pos_left h2, hs]
    split_ifs with hY
    · have e2 : -1 * (‖x (A m)‖⁻¹ * Z) = ‖x (A m)‖⁻¹ * -Z := by ring
      rw [e2, mul_pos_iff_of_pos_left h1]
      constructor
      · intro h; exact mul_pos_of_neg_of_neg hY (by linarith)
      · intro h; have := (neg_iff_neg_of_mul_pos h).1 hY; linarith
    · have hY' : 0 < Y := lt_of_le_of_ne (not_lt.1 hY) hy.symm
      rw [one_mul, mul_pos_iff_of_pos_left h1, mul_pos_iff_of_pos_left hY']
  have nq : ∀ k' c, c ∈ w k' → ∀ m, ⟪x (A m), x (u k' c)⟫_ℝ ≠ 0 := fun k' c hc m h => P.u_ax hc m ⟨(P.u_ne_ax hc m).symm, h⟩
  have oct : ∀ m, m ≠ i → ∀ s : ℝ, s ≠ 0 → ∀ k1 c1, c1 ∈ w k1 → ∀ k2 c2, c2 ∈ w k2 → ∀ m', m' ≠ i → m' ≠ m →
      ((0 < s * (⟪f i, x (u k1 c1)⟫_ℝ * ⟪f m, x (u k1 c1)⟫_ℝ) ↔ 0 < s * (⟪f i, x (u k2 c2)⟫_ℝ * ⟪f m, x (u k2 c2)⟫_ℝ)) ↔ pos c1 m' = pos c2 m') := by
    intro m hm s hs k1 c1 hc1 k2 c2 hc2 m' hm' hmm
    have o1 := SixResidual.oct_sign (P.octant k1 c1 hc1) (i := m') hm'.symm hmm.symm hm.symm
    have o2 := SixResidual.oct_sign (P.octant k2 c2 hc2) (i := m') hm'.symm hmm.symm hm.symm
    set y1 := ⟪f i, x (u k1 c1)⟫_ℝ * ⟪f m, x (u k1 c1)⟫_ℝ
    set y2 := ⟪f i, x (u k2 c2)⟫_ℝ * ⟪f m, x (u k2 c2)⟫_ℝ
    cases h1 : pos c1 m' <;> cases h2 : pos c2 m' <;> rcases lt_or_gt_of_ne hs with h | h
    · simp [mul_pos_of_neg_of_neg h (o1.2 h1), mul_pos_of_neg_of_neg h (o2.2 h2)]
    · simp [not_lt.2 (mul_neg_of_pos_of_neg h (o1.2 h1)).le, not_lt.2 (mul_neg_of_pos_of_neg h (o2.2 h2)).le]
    · simp [mul_pos_of_neg_of_neg h (o1.2 h1), not_lt.2 (mul_neg_of_neg_of_pos h (o2.1 h2)).le]
    · simp [not_lt.2 (mul_neg_of_pos_of_neg h (o1.2 h1)).le, mul_pos h (o2.1 h2)]
    · simp [mul_pos_of_neg_of_neg h (o2.2 h2), not_lt.2 (mul_neg_of_neg_of_pos h (o1.1 h1)).le]
    · simp [not_lt.2 (mul_neg_of_pos_of_neg h (o2.2 h2)).le, mul_pos h (o1.1 h1)]
    · simp [not_lt.2 (mul_neg_of_neg_of_pos h (o1.1 h1)).le, not_lt.2 (mul_neg_of_neg_of_pos h (o2.1 h2)).le]
    · simp [mul_pos h (o1.1 h1), mul_pos h (o2.1 h2)]
  have same : ∀ k1 c1, c1 ∈ w k1 → ∀ k2 c2, c2 ∈ w k2 →
      (QuadrantSwitches.quadrant (x (A i)) a b (x (u k1 c1)) = QuadrantSwitches.quadrant (x (A i)) a b (x (u k2 c2)) ↔ c1 = c2) := by
    intro k1 c1 hc1 k2 c2 hc2
    have nzz : ∀ k' c, c ∈ w k' → ∀ m, QuadrantSwitches.side (x (A i)) (x (u k' c)) * ⟪x (u k' c), ‖x (A m)‖⁻¹ • x (A m)⟫_ℝ ≠ 0 := by
      intro k' c hc m
      refine mul_ne_zero (by unfold QuadrantSwitches.side; split_ifs <;> norm_num) ?_
      rw [real_inner_smul_right, real_inner_comm]
      exact mul_ne_zero (inv_ne_zero (nz m)) (nq k' c hc m)
    obtain ⟨s1, hs1, e1⟩ := side_form k hk
    obtain ⟨s2, hs2, e2⟩ := side_form l hl
    unfold QuadrantSwitches.quadrant
    rw [quad_iff (nzz k1 c1 hc1 k) (nzz k1 c1 hc1 l) (nzz k2 c2 hc2 k) (nzz k2 c2 hc2 l),
      e1 _ (nq k1 c1 hc1 i), e1 _ (nq k2 c2 hc2 i), e2 _ (nq k1 c1 hc1 i), e2 _ (nq k2 c2 hc2 i),
      oct k hk s1 hs1 k1 c1 hc1 k2 c2 hc2 l hl hkl.symm, oct l hl s2 hs2 k1 c1 hc1 k2 c2 hc2 k hk hkl]
    exact ⟨fun h => pos_two i k l hk.symm hl.symm hkl c1 c2 h.2 h.1, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  -- all the counted rays are in one group
  have act : ∀ k' c, c ∈ w k' → k' ∉ sides w i → QuadrantSwitches.Active x (x (A i)) (u k' c) := fun k' c hc _ =>
    ⟨nq k' c hc i, S.ks.not_parallel _ _ (P.u_ne_ax hc i).symm⟩
  have mates : ∀ s s', (s = r ∨ s = r') → (s' = r ∨ s' = r') → QuadrantSwitches.Mates x (x (A i)) s s' := by
    rintro s s' (rfl | rfl) (rfl | rfl)
    exacts [⟨hr.1.2, hr.1.2, Or.inl rfl⟩, ⟨hr.1.2, hr'.1.2, Or.inr hrr.2⟩, ⟨hr'.1.2, hr.1.2, Or.inr hrr.symm.2⟩, ⟨hr'.1.2, hr'.1.2, Or.inl rfl⟩]
  have grp : ∀ k1 c1, c1 ∈ w k1 → k1 ∉ sides w i → ((𝔾).Adj r (u k1 c1) ∨ (𝔾).Adj r' (u k1 c1)) →
      ∀ k2 c2, c2 ∈ w k2 → k2 ∉ sides w i → ((𝔾).Adj r (u k2 c2) ∨ (𝔾).Adj r' (u k2 c2)) →
      SameGroup x (x (A i)) (u k1 c1) (u k2 c2) := by
    intro k1 c1 h1 g1 o1 k2 c2 h2 g2 o2
    refine ⟨act k1 c1 h1 g1, act k2 c2 h2 g2, Or.inr ?_⟩
    obtain ⟨s, hs, os⟩ : ∃ s, (s = r ∨ s = r') ∧ (𝔾).Adj s (u k1 c1) := by
      rcases o1 with h | h; exacts [⟨r, Or.inl rfl, h⟩, ⟨r', Or.inr rfl, h⟩]
    obtain ⟨s', hs', os'⟩ : ∃ s, (s = r ∨ s = r') ∧ (𝔾).Adj s (u k2 c2) := by
      rcases o2 with h | h; exacts [⟨r, Or.inl rfl, h⟩, ⟨r', Or.inr rfl, h⟩]
    exact ⟨s, s', mates s s' hs hs', os.2, os'.2⟩
  -- the count is at most the weight
  have wt : ∀ k0 c0, c0 ∈ w k0 → k0 ∉ sides w i → ((𝔾).Adj r (u k0 c0) ∨ (𝔾).Adj r' (u k0 c0)) → ∀ k' c, c ∈ w k' →
      N c ≤ weight x (QuadrantSwitches.allBases x) (x (A i)) a b (u k0 c0) (QuadrantSwitches.quadrant (x (A i)) a b (x (u k' c))) := by
    intro k0 c0 h0 g0 o0 k' c hc'
    unfold QuadrantSwitches.weight
    let K : Finset (Fin 8) := {k | k ∉ sides w i ∧ c ∈ w k ∧ ((𝔾).Adj r (u k c) ∨ (𝔾).Adj r' (u k c))}
    have hK : K.card = N c := rfl
    have inj : Set.InjOn (fun k => u k c) K := fun k1 h1 k2 h2 h =>
      (P.u_inj k1 c (Finset.mem_filter.1 h1).2.2.1 k2 c (Finset.mem_filter.1 h2).2.2.1 h).1
    rw [← hK, ← Finset.card_image_of_injOn inj, Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum (g := mult x (QuadrantSwitches.allBases x) (x (A i))) fun v hv => ?_).trans (Finset.sum_le_sum_of_subset fun v hv => ?_)
    · obtain ⟨k1, h1, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨g1, g2, g3⟩ := (Finset.mem_filter.1 h1).2
      exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨P.mem_untouched S g1, P.u_mem g2⟩⟩
    · obtain ⟨k1, h1, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨g1, g2, g3⟩ := (Finset.mem_filter.1 h1).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, grp k0 c0 h0 g0 o0 k1 c g2 g1 g3, (same k1 c g2 k' c hc').2 rfl⟩
  have get : ∀ c, 0 < N c → ∃ k0, k0 ∉ sides w i ∧ c ∈ w k0 ∧ ((𝔾).Adj r (u k0 c) ∨ (𝔾).Adj r' (u k0 c)) := fun c h => by
    obtain ⟨k0, h0⟩ := Finset.card_pos.1 h
    exact ⟨k0, (Finset.mem_filter.1 h0).2⟩
  have fw := fun v => four_weights _ (QuadrantSwitches.inequality_two hx hv X v)
    (QuadrantSwitches.sum_weight_le hx (QuadrantSwitches.allBases_bases x) (S.ks.ne_zero _) v)
  constructor
  · intro c
    rcases Nat.eq_zero_or_pos (N c) with h | h
    · show N c + 3 + _ ≤ 8; omega
    · obtain ⟨k0, g0, h0, o0⟩ := get c h
      have h1 := wt k0 c h0 g0 o0 k0 c h0
      have h2 := (fw (u k0 c)).1 (QuadrantSwitches.quadrant (x (A i)) a b (x (u k0 c)))
      show N c + 3 + _ ≤ 8; omega
  · intro c c' e1 e2
    obtain ⟨k0, g0, h0, o0⟩ := get c (by have : N c + 3 + _ = 8 := e1; omega)
    obtain ⟨k1, g1, h1, o1⟩ := get c' (by have : N c' + 3 + _ = 8 := e2; omega)
    have a1 := wt k0 c h0 g0 o0 k0 c h0
    have a2 := wt k0 c h0 g0 o0 k1 c' h1
    have b1 := (fw (u k0 c)).1 (QuadrantSwitches.quadrant (x (A i)) a b (x (u k0 c)))
    have b2 := (fw (u k0 c)).1 (QuadrantSwitches.quadrant (x (A i)) a b (x (u k1 c')))
    have e1 : N c + 3 + (sides w i).card = 8 := e1
    have e2 : N c' + 3 + (sides w i).card = 8 := e2
    exact (same k0 c h0 k1 c' h1).1 ((fw (u k0 c)).2 (by omega) _ _ (by omega) (by omega))

end Position

end LastPattern
