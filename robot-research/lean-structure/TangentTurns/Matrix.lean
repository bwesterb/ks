import TangentTurns.Poly

/-!
# The matrix bound: `V + J/6 ≤ 15850/18000`

(Shared with the library `MarkedComparisons` (042c): written there, copied here because 040c comes first.)
-/

open Matrix

namespace TangentTurns

open Turns TurnsHarmonic

theorem lin_le_pn {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) : lin d ≤ pn d := max_le (pn_nonneg d) (pn_linear h0 h1)

theorem GG_abs (a D F c : ℝ) : GG a |D| |F| c = GG a D F c := by unfold GG; rw [sq_abs, sq_abs]

theorem GG_comm (a D F c : ℝ) : GG a D F c = GG a F D c := by unfold GG; ring

theorem GG_mono {a D F c c' : ℝ} (ha : 0 ≤ a) (h : c ≤ c') : GG a D F c ≤ GG a D F c' := by
  unfold GG
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a * (1 + a ^ 2))
  linarith

/-- The scalar relations of `Data`. -/
structure Scal (D F X Y ε : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  X0 : 0 ≤ X
  Y0 : 0 ≤ Y
  X2 : X ^ 2 = (1 - D) * (1 - F)
  Y2 : Y ^ 2 = (1 + D) * (1 + F)
  D1 : |D| ≤ 1
  F1 : |F| ≤ 1

theorem Data.scal {R : Matrix (Fin 3) (Fin 3) ℝ} {D F X Y ε : ℝ} (d : Data R D F X Y ε) : Scal D F X Y ε :=
  ⟨d.sign, d.X0, d.Y0, d.X2, d.Y2, d.D1, d.F1⟩

namespace Scal
variable {D F X Y ε a : ℝ}

theorem swap (h : Scal D F X Y ε) : Scal F D X Y ε :=
  ⟨h.sign, h.X0, h.Y0, by rw [h.X2, mul_comm], by rw [h.Y2, mul_comm], h.F1, h.D1⟩

theorem Yle (h : Scal D F X Y ε) : Y ≤ 1 + (D + F) / 2 := by
  obtain ⟨d1, d2⟩ := abs_le.1 h.D1
  obtain ⟨f1, f2⟩ := abs_le.1 h.F1
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [h.Y2]; nlinarith [sq_nonneg (D - F)]

theorem Xge (h : Scal D F X Y ε) (hDF : |F| ≤ |D|) : 1 - |D| ≤ X := by
  obtain ⟨d1, d2⟩ := abs_le.1 h.D1
  have h1 := le_abs_self D
  have h2 := (le_abs_self F).trans hDF
  refine le_of_sq_le_sq ?_ h.X0
  rw [h.X2, sq]
  exact mul_le_mul (by linarith) (by linarith) (by linarith [h.D1]) (by linarith)

theorem XY2 (h : Scal D F X Y ε) : (X * Y) ^ 2 = (1 - D ^ 2) * (1 - F ^ 2) := by
  rw [mul_pow, h.X2, h.Y2]; ring

theorem sq1 (h : Scal D F X Y ε) : D ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h.D1

theorem XYle (h : Scal D F X Y ε) : X * Y ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [h.XY2]
  nlinarith [h.sq1, h.swap.sq1, mul_nonneg (sq_nonneg D) (sub_nonneg.2 h.swap.sq1), sq_nonneg D, sq_nonneg F]

theorem XYge (h : Scal D F X Y ε) (hDF : |F| ≤ |D|) : 1 - D ^ 2 ≤ X * Y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg h.X0 h.Y0)
  have h1 : F ^ 2 ≤ D ^ 2 := by rw [← sq_abs F, ← sq_abs D]; exact pow_le_pow_left₀ (abs_nonneg _) hDF 2
  rw [h.XY2, sq]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.sq1])

theorem XYsum (h : Scal D F X Y ε) : 2 - D ^ 2 - F ^ 2 ≤ X + Y := by
  have h1 := h.sq1
  have h2 := h.swap.sq1
  refine le_of_sq_le_sq ?_ (add_nonneg h.X0 h.Y0)
  have h3 : (1 - D ^ 2) * (1 - F ^ 2) ≤ X * Y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg h.X0 h.Y0)
    rw [h.XY2, sq]
    have : (1 - D ^ 2) * (1 - F ^ 2) ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg D) (sub_nonneg.2 h2), sq_nonneg D, sq_nonneg F]
    exact mul_le_of_le_one_left (mul_nonneg (by linarith) (by linarith)) this
  have h4 : (X + Y) ^ 2 = 2 + 2 * (D * F) + 2 * (X * Y) := by rw [add_sq, h.X2, h.Y2]; ring
  have h5 : 0 ≤ X * Y := mul_nonneg h.X0 h.Y0
  rw [h4]
  obtain ⟨z, hz⟩ : ∃ z, z = D ^ 2 + F ^ 2 := ⟨_, rfl⟩
  have h6 : -z ≤ 2 * (D * F) := by rw [hz]; nlinarith [sq_nonneg (D + F)]
  have h7 : 1 - z ≤ X * Y := by rw [hz]; nlinarith [mul_nonneg (sq_nonneg D) (sq_nonneg F)]
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have z2 : z ≤ 2 := by rw [hz]; linarith
  rw [show 2 - D ^ 2 - F ^ 2 = 2 - z by rw [hz]; ring]
  rcases le_total z 1 with hz1 | hz1 <;> nlinarith

/-- The sign term, from above. -/
theorem cross (h : Scal D F X Y ε) : ε * (X * Y) * (D * F) ≤ |D| * |F| := by
  have h1 := h.XYle
  have h2 := mul_nonneg h.X0 h.Y0
  have e : |ε| = 1 := by rcases h.sign with h | h <;> rw [h] <;> norm_num
  calc ε * (X * Y) * (D * F) ≤ |ε * (X * Y) * (D * F)| := le_abs_self _
    _ = X * Y * (|D| * |F|) := by rw [abs_mul, abs_mul, e, one_mul, abs_of_nonneg h2, abs_mul]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h1

/-- The linear relation, except in the case `ε = -1`, `D, F ≥ 0`. -/
theorem crude (h : Scal D F X Y ε) (hDF : |F| ≤ |D|) (ha : 0 ≤ a) (hn : ¬(ε = -1 ∧ 0 ≤ D ∧ 0 ≤ F)) :
    1 - |D| - a * (1 + |D| / 2) ≤ X + ε * a * Y := by
  have h1 := h.Xge hDF
  have h2 := h.Yle
  have h3 := h.Y0
  have h0 := abs_nonneg D
  rcases h.sign with e | e
  · rw [e]; have := mul_nonneg ha h3; have := mul_nonneg ha (by linarith : 0 ≤ 1 + |D| / 2); linarith
  · have h4 : Y ≤ 1 + |D| / 2 := by
      have : D + F ≤ |D| := by
        by_cases hD : 0 ≤ D
        · have : F < 0 := by by_contra hF; exact hn ⟨e, hD, not_lt.1 hF⟩
          rw [abs_of_nonneg hD]; linarith
        · have := (le_abs_self F).trans hDF
          linarith
      linarith
    rw [e]; have := mul_le_mul_of_nonneg_left h4 ha; linarith

theorem pens (h : Scal D F X Y ε) : lin |D| + lin |F| ≤ pn |D| + pn |F| :=
  add_le_add (lin_le_pn (abs_nonneg _) h.D1) (lin_le_pn (abs_nonneg _) h.F1)

theorem two (h : Scal D F X Y ε) (ha : 0 ≤ a) (ha1 : a ≤ 2 / 5) :
    35 / 96 * GG a D F (ε * (X * Y) * (D * F)) - 702 / 1000 * a - 649 / 1000 * (X + ε * a * Y)
      ≤ 139 / 1440 + pn |D| + pn |F| := by
  have key : ∀ {D F : ℝ}, Scal D F X Y ε → |F| ≤ |D| →
      35 / 96 * GG a D F (ε * (X * Y) * (D * F)) - 702 / 1000 * a - 649 / 1000 * (X + ε * a * Y)
        ≤ 139 / 1440 + pn |D| + pn |F| := by
    intro D F h hDF
    have hp := h.pens
    by_cases hc : ε = -1 ∧ 0 ≤ D ∧ 0 ≤ F
    · obtain ⟨e, hD, hF⟩ := hc
      have h1 := two_main ha ha1 hD (by have := h.D1; rwa [abs_of_nonneg hD] at this) hF
        (by have := h.F1; rwa [abs_of_nonneg hF] at this)
      have h2 : GG a D F (ε * (X * Y) * (D * F)) ≤ GG a D F (-(1 - D ^ 2) * (D * F)) := by
        refine GG_mono ha ?_
        have := mul_le_mul_of_nonneg_right (h.XYge hDF) (mul_nonneg hD hF)
        rw [e]; linarith
      have h3 := h.Xge hDF
      have h4 := mul_le_mul_of_nonneg_left h.Yle ha
      rw [abs_of_nonneg hD, abs_of_nonneg hF] at hp ⊢
      rw [abs_of_nonneg hD] at h3
      rw [e] at h2 ⊢; linarith
    · have h1 := two_crude ha ha1 (abs_nonneg D) h.D1 (abs_nonneg F) h.F1
      have h2 := GG_mono (D := D) (F := F) ha h.cross
      rw [GG_abs] at h1
      have h3 := h.crude hDF ha hc
      linarith
  rcases le_total |F| |D| with hDF | hDF
  · exact key h hDF
  · have := key h.swap hDF
    rw [GG_comm, mul_comm F D] at this
    linarith

theorem side (h : Scal D F X Y ε) (ha : 2 / 5 ≤ a) (ha1 : a ≤ 1 / 2) (hact : pn |D| + pn |F| ≤ 1 - 2 * a) :
    35 / 48 * GG a D F (ε * (X * Y) * (D * F)) - 2 * a - (X + ε * a * Y)
      ≤ 317 / 360 - 11 / 16 + pn |D| + pn |F| := by
  have ha0 : 0 ≤ a := by linarith
  have key : ∀ {D F : ℝ}, Scal D F X Y ε → |F| ≤ |D| → pn |D| + pn |F| ≤ 1 - 2 * a →
      35 / 48 * GG a D F (ε * (X * Y) * (D * F)) - 2 * a - (X + ε * a * Y)
        ≤ 317 / 360 - 11 / 16 + pn |D| + pn |F| := by
    intro D F h hDF hact
    have hp := h.pens
    have l1 := pn_linear (abs_nonneg D) h.D1
    have hD3 : |D| ≤ 1 / 3 + 20 / 109 := by linarith [pn_nonneg |F|]
    by_cases hc : ε = -1 ∧ 0 ≤ D ∧ 0 ≤ F
    · obtain ⟨e, hD, hF⟩ := hc
      have h1 := two_side ha ha1 (abs_nonneg D) hD3 (abs_nonneg F) (hDF.trans hD3)
      have h2 : GG a D F (ε * (X * Y) * (D * F)) ≤ GG a D F 0 := by
        refine GG_mono ha0 ?_
        have := mul_nonneg (mul_nonneg h.X0 h.Y0) (mul_nonneg hD hF)
        rw [e]; linarith
      have h5 := GG_mono (D := D) (F := F) ha0 (mul_nonneg (abs_nonneg D) (abs_nonneg F))
      have h3 := h.Xge hDF
      have h4 := mul_le_mul_of_nonneg_left h.Yle ha0
      rw [GG_abs, abs_of_nonneg hD, abs_of_nonneg hF] at h1
      rw [abs_of_nonneg hD, abs_of_nonneg hF] at hp h5 ⊢
      rw [abs_of_nonneg hD] at h3
      rw [e] at h2 ⊢; linarith
    · have h1 := two_side ha ha1 (abs_nonneg D) hD3 (abs_nonneg F) (hDF.trans hD3)
      have h2 := GG_mono (D := D) (F := F) ha0 h.cross
      rw [GG_abs] at h1
      have h3 := h.crude hDF ha0 hc
      have h4 := mul_nonneg ha0 (abs_nonneg F)
      linarith
  rcases le_total |F| |D| with hDF | hDF
  · exact key h hDF hact
  · have := key h.swap hDF (by linarith)
    rw [GG_comm, mul_comm F D] at this
    linarith

theorem three (h : Scal D F X Y ε) (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    35 / 144 * GG a D F (ε * (X * Y) * (D * F)) - 3 / 5 * a - 7 / 20 * ((X + ε * a * Y) + (Y + ε * a * X))
      ≤ (317 / 360 - 27 / 16) / 3 + pn |D| + pn |F| := by
  have h1 := three_one ha ha1 (abs_nonneg D) h.D1 (abs_nonneg F) h.F1
  have h2 := GG_mono (D := D) (F := F) ha h.cross
  have hp := h.pens
  rw [GG_abs, sq_abs, sq_abs] at h1
  have h3 := mul_le_mul_of_nonneg_left h.XYsum (by linarith : 0 ≤ 1 - a)
  have h4 : 0 ≤ a * (X + Y) := mul_nonneg ha (add_nonneg h.X0 h.Y0)
  rcases h.sign with e | e <;> rw [e] at h2 ⊢ <;> linarith

theorem one (h : Scal D F X Y ε) (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    35 / 48 * GG a D F (ε * (X * Y) * (D * F)) - 2 * a ≤ 317 / 360 + 5 / 16 + pn |D| + pn |F| := by
  have h1 := one_one ha ha1 (abs_nonneg D) h.D1 (abs_nonneg F) h.F1
  have h2 := GG_mono (D := D) (F := F) ha h.cross
  have hp := h.pens
  rw [GG_abs] at h1
  linarith

end Scal

/-! ### The matrix bound -/

variable {R : Matrix (Fin 3) (Fin 3) ℝ}

/-- Bring the entries `i j`, `k l` to the places `0 0`, `1 1`. -/
theorem data_at (hR : Orth R) {i j k l : Fin 3} (hik : i ≠ k) (hjl : j ≠ l) (hn : |R i j| < 1 / 2) :
    ∃ D F X Y ε, Scal D F X Y ε ∧ |D| = rowImb R i j ∧ |F| = colImb R i j ∧
      quart R = GG |R i j| D F (ε * (X * Y) * (D * F)) ∧ X + ε * |R i j| * Y ≤ 2 * |R k l| := by
  obtain ⟨e, e0, e1⟩ := perm_pair i k hik
  obtain ⟨f, f0, f1⟩ := perm_pair j l hjl
  have a0 : (R.submatrix e f) 0 0 = R i j := by simp [e0, f0]
  have a1 : (R.submatrix e f) 1 1 = R k l := by simp [e1, f1]
  obtain ⟨D, F, X, Y, ε, d⟩ := exists_data (orth_perm hR e f) (by rw [a0]; exact sq_lt_one hn)
  refine ⟨D, F, X, Y, ε, d.scal, ?_, ?_, ?_, ?_⟩
  · rw [d.row, rowImb_perm, e0, f0]
  · rw [d.col, colImb_perm, e0, f0]
  · rw [← quart_perm e f, d.quart, a0]
  · have := d.one; rwa [a0, a1] at this

theorem one_active (hR : Orth R) {i j : Fin 3} (h : 0 < act R i j) : act R i j + JJ R / 6 ≤ 15850 / 18000 := by
  obtain ⟨h1, h2⟩ := act_pos h
  obtain ⟨k, hk⟩ : ∃ k, i ≠ k := ⟨i + 1, by fin_cases i <;> decide⟩
  obtain ⟨l, hl⟩ : ∃ l, j ≠ l := ⟨j + 1, by fin_cases j <;> decide⟩
  obtain ⟨D, F, X, Y, ε, d, hD, hF, hq, -⟩ := data_at hR hk hl h2
  have := d.one (abs_nonneg _) h2.le
  rw [← hq, hD, hF] at this
  rw [h1, JJ]; linarith

theorem two_active (hR : Orth R) {i j k l : Fin 3} (hik : i ≠ k) (hjl : j ≠ l) (h : 0 < act R i j)
    (h' : 0 < act R k l) : act R i j + act R k l + JJ R / 6 ≤ 15850 / 18000 := by
  obtain ⟨h1, h2⟩ := act_pos h
  obtain ⟨h1', h2'⟩ := act_pos h'
  have key : ∀ {i j k l : Fin 3}, i ≠ k → j ≠ l → 0 < act R i j → 0 < act R k l → 2 / 5 ≤ |R i j| →
      act R i j + act R k l + JJ R / 6 ≤ 15850 / 18000 := by
    intro i j k l hik hjl h h' h3
    obtain ⟨h1, h2⟩ := act_pos h
    obtain ⟨h1', h2'⟩ := act_pos h'
    obtain ⟨D, F, X, Y, ε, d, hD, hF, hq, ho⟩ := data_at hR hik hjl h2
    have := d.side h3 h2.le (by rw [hD, hF]; linarith)
    rw [← hq, hD, hF] at this
    have := pn_nonneg (rowImb R k l)
    have := pn_nonneg (colImb R k l)
    rw [h1, h1', JJ]; linarith
  by_cases c1 : 2 / 5 ≤ |R i j|
  · exact key hik hjl h h' c1
  by_cases c2 : 2 / 5 ≤ |R k l|
  · have := key hik.symm hjl.symm h' h c2; linarith
  push Not at c1 c2
  obtain ⟨D, F, X, Y, ε, d, hD, hF, hq, ho⟩ := data_at hR hik hjl h2
  obtain ⟨D', F', X', Y', ε', d', hD', hF', hq', ho'⟩ := data_at hR hik.symm hjl.symm h2'
  have a1 := d.two (abs_nonneg _) c1.le
  have a2 := d'.two (abs_nonneg _) c2.le
  rw [← hq, hD, hF] at a1
  rw [← hq', hD', hF'] at a2
  rw [h1, h1', JJ]; linarith

theorem diag_active (hR : Orth R) (h0 : 0 < act R 0 0) (h1 : 0 < act R 1 1) (h2 : 0 < act R 2 2) :
    act R 0 0 + act R 1 1 + act R 2 2 + JJ R / 6 ≤ 15850 / 18000 := by
  have key : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Orth S → 0 < act S 0 0 →
      35 / 144 * quart S - 3 / 5 * |S 0 0| - 7 / 10 * (|S 1 1| + |S 2 2|) ≤
        (317 / 360 - 27 / 16) / 3 + pn (rowImb S 0 0) + pn (colImb S 0 0) := by
    intro S hS h
    obtain ⟨-, h2⟩ := act_pos h
    obtain ⟨D, F, X, Y, ε, d⟩ := exists_data hS (sq_lt_one h2)
    have := d.scal.three (abs_nonneg _) h2.le
    rw [← d.quart, d.row, d.col] at this
    linarith [d.one, d.two]
  obtain ⟨e, e0, e1, e2⟩ : ∃ e : Equiv.Perm (Fin 3), e 0 = 1 ∧ e 1 = 2 ∧ e 2 = 0 := by decide
  obtain ⟨f, f0, f1, f2⟩ : ∃ e : Equiv.Perm (Fin 3), e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 1 := by decide
  have k0 := key R hR h0
  have k1 := key _ (orth_perm hR e e) (by rw [act_perm, e0]; exact h1)
  have k2 := key _ (orth_perm hR f f) (by rw [act_perm, f0]; exact h2)
  rw [quart_perm, rowImb_perm, colImb_perm] at k1 k2
  simp only [submatrix_apply, e0, e1, e2, f0, f1, f2] at k1 k2
  rw [(act_pos h0).1, (act_pos h1).1, (act_pos h2).1, JJ]
  linarith

theorem matrix_sharp (hR : Orth R) : ∑ i, ∑ j, act R i j + JJ R / 6 ≤ 15850 / 18000 := by
  have row : ∀ i, (∑ j, act R i j = 0) ∨ ∃ j, 0 < act R i j ∧ ∑ j, act R i j = act R i j := by
    intro i
    by_cases hx : ∃ j, 0 < act R i j
    · obtain ⟨j, hj⟩ := hx
      refine Or.inr ⟨j, hj, Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)⟩
      by_contra hh
      exact line_row' hR hl.symm hj (lt_of_le_of_ne (act_nonneg i l) (Ne.symm hh))
    · push Not at hx
      exact Or.inl (Finset.sum_eq_zero fun j _ => le_antisymm (hx j) (act_nonneg i j))
  have col : ∀ {i k j l}, i ≠ k → 0 < act R i j → 0 < act R k l → j ≠ l := by
    rintro i k j l hik h1 h2 rfl
    exact line_col' hR hik h1 h2
  have two : ∀ {i k j l}, i ≠ k → 0 < act R i j → 0 < act R k l → act R i j + act R k l + JJ R / 6 ≤ 15850 / 18000 :=
    fun hik h1 h2 => two_active hR hik (col hik h1 h2) h1 h2
  rw [Fin.sum_univ_three]
  rcases row 0 with e0 | ⟨j0, l0, e0⟩ <;> rcases row 1 with e1 | ⟨j1, l1, e1⟩ <;>
    rcases row 2 with e2 | ⟨j2, l2, e2⟩ <;> rw [e0, e1, e2]
  · have := quart_le hR
    rw [JJ]; linarith
  · linarith [one_active hR l2]
  · linarith [one_active hR l1]
  · linarith [two (by decide) l1 l2]
  · linarith [one_active hR l0]
  · linarith [two (by decide) l0 l2]
  · linarith [two (by decide) l0 l1]
  · have inj : Function.Injective ![j0, j1, j2] := by
      have a := col (by decide) l0 l1
      have b := col (by decide) l0 l2
      have d := col (by decide) l1 l2
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all
    obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm (Fin 3), ∀ i, f i = ![j0, j1, j2] i :=
      ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun i => rfl⟩
    have f0 : f 0 = j0 := hf 0
    have f1 : f 1 = j1 := hf 1
    have f2 : f 2 = j2 := hf 2
    have h := diag_active (orth_perm hR (Equiv.refl _) f) (by rw [act_perm, f0]; exact l0) (by rw [act_perm, f1]; exact l1)
      (by rw [act_perm, f2]; exact l2)
    rw [act_perm, act_perm, act_perm, f0, f1, f2, JJ, quart_perm] at h
    exact h

/-- `V + J/6 ≤ 15850/18000 = 0.88055…`, sharper than (1) (this is (1) of 042c). -/
theorem matrixBound_sharp : MatrixBoundOf (1 / 6) (15850 / 18000) := fun R hR => by
  have := matrix_sharp hR; linarith

/-- **(1)**: `V + J/6 ≤ 8/9`. -/
theorem matrixBound : MatrixBound := fun R hR => (matrixBound_sharp R hR).trans (by norm_num)

end TangentTurns
