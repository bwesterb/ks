import VirtualContact.OneDef
import VirtualContact.One1
import VirtualContact.RunNNN
import VirtualContact.RunBNN
import VirtualContact.RunNNNN
import VirtualContact.RunANN
import VirtualContact.RunANNN
import AngleTables.Private
import TwoMoreLines.High
import ManyMates.Local

/-!
# The costs of private rays when no comparison is marked

In 042c and 040d a private ray may *mark* comparisons with other private rays, which needs `k(v) + k(u) ≤ 7` for a pair.  057d does not give
this for ten bases with a colouring, so here all comparisons between private rays are ordinary.  At most one blocker is a centre.
-/

open Classical TriangleRules

namespace VirtualContact

open AngleTables WeightedWinners
open TurnsHarmonic (F2 jc Pairing)
open MarkedComparisons (Nbr cnum lratio lres lmult lmove pen rew)

/-- The corrections of a ray with the blockers `k` at the angles `θ`, a matching `M` of them, and the transfers; no marks. -/
noncomputable def rest {m : ℕ} (k : Fin m → Nbr) (θ : Fin m → ℝ) (M : Finset (Fin m × Fin m)) : ℝ :=
  ∑ i, max 0 (18000 * pen (θ i) - lres (k i) false false) + 3000 * ∑ i, lmult (k i) * jc (F2 (θ i))
    - ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - lres (k p.1) false false - lres (k p.2) false false)
    + ∑ i, lmove m (k i) false false + ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0)

/-- The mass of the losses. -/
noncomputable def loss {m : ℕ} (k : Fin m → Nbr) (a b c : E) (θ : Fin m → ℝ) : ℝ :=
  10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false false)

/-- For all positions there is a matching with `Φ (losses) (corrections)`. -/
def Core {m : ℕ} (k : Fin m → Nbr) (Φ : ℝ → ℝ → Prop) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ θ : Fin m → ℝ, ∃ M : Finset (Fin m × Fin m), Pairing M ∧ Φ (loss k a b c θ) (rest k θ M)

theorem Core.mono {m : ℕ} {k : Fin m → Nbr} {Φ Ψ : ℝ → ℝ → Prop} (h : Core k Φ) (i : ∀ L X, Φ L X → Ψ L X) : Core k Ψ := fun a b c hF θ => by
  obtain ⟨M, h1, h2⟩ := h a b c hF θ; exact ⟨M, h1, i _ _ h2⟩

/-- From a table with marks, where a mark is impossible. -/
theorem core_of {m : ℕ} (hm : m ≤ 1) {k : Fin m → Nbr} {C : ℝ} (h : ManyMates.PrivateBound k C) : Core k fun L X => L + X ≤ C := by
  intro a b c hF θ
  obtain ⟨S, h1, h2⟩ := h a b c hF θ
  have e : S = fun _ => false := by
    funext i
    by_contra hn
    have := (h1 i (by simpa using hn)).2
    have : cnum k ≤ m := (Finset.card_filter_le _ _).trans (by simp)
    omega
  subst e
  obtain ⟨M, h3, h4⟩ := h2 (fun _ => false) (by simp)
  refine ⟨M, h3, le_trans (le_of_eq ?_) h4⟩
  unfold loss rest; ring

/-- One finished problem on the full circle. -/
theorem row0 {m : ℕ} (hm : 2 ≤ m) {t : Task} {C : ℤ} (ht : PT C t) {k : Fin m → Nbr} (hp : (List.ofFn fun i => labOf (k i) false false).Perm t.sl)
    (hw : ∀ i, t.wof (labOf (k i) false false) = (0, 768, 10)) {h : ℕ} (hh : ∑ i, (if k i = .high then 1 else 0) = h) :
    Core k fun L X => L + X ≤ C + 2625 * h := by
  intro a b c hF θ
  obtain ⟨M, h1, h2⟩ := priv_row hm ht (S := fun _ => false) (R := fun _ => false) hp hF θ (Or.inl rfl) 0 (full θ hw)
  refine ⟨M, h1, ?_⟩
  have h3 : ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0) ≤ 2625 * (h : ℝ) := by
    rw [← hh]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := MarkedComparisons.F2_le_one (θ i)
    split_ifs <;> linarith
  unfold loss rest
  linarith

lemma others {m : ℕ} {k : Fin m → Nbr} (h : cnum k ≤ 1) : k = (fun _ => .priv) ∨ ∃ i l, l ≠ Nbr.priv ∧ k = Function.update (fun _ => .priv) i l := by
  by_cases h0 : ∀ i, k i = .priv
  · exact Or.inl (funext h0)
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  refine Or.inr ⟨i, k i, hi, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp
  rw [Function.update_of_ne hj]
  by_contra hn
  have : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter fun i => k i ≠ .priv := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [hi, hn]
  have := Finset.card_le_card this
  rw [Finset.card_pair (Ne.symm hj)] at this
  unfold cnum at h; omega

/-- The prices with private blockers only. -/
def pc : ℕ → ℝ
  | 0 => 0 | 1 => 152100 | 2 => 289060 | 3 => 339500 | 4 => 378900 | _ => 423820

theorem p_nn_pt : PT 289060 p_nn := done2 _ (by simp [ts2])
theorem p_bn_pt : PT 289060 p_bn := done2 _ (by simp [ts2])
theorem p_an_pt : PT 289060 p_an := done2 _ (by simp [ts2])

theorem core_zero (k : Fin 0 → Nbr) : Core k fun L X => L + X ≤ 0 := by
  intro a b c hF θ
  refine ⟨∅, MarkedComparisons.pairing_empty, ?_⟩
  unfold loss rest
  rw [MarkedComparisons.wloss_empty]; simp

theorem core_priv {m : ℕ} (hm : m ≤ 5) : Core (fun _ : Fin m => Nbr.priv) fun L X => L + X ≤ pc m := by
  interval_cases m
  · exact core_zero _
  · exact core_of le_rfl (ManyMates.private_one' _)
  · exact (row0 le_rfl p_nn_pt (h := 0) (by decide) (by decide) (by simp)).mono fun L X h => by norm_num [pc] at h ⊢; exact h
  · exact (row0 (by norm_num) t_nnn_pt (h := 0) (by decide) (by decide) (by simp)).mono fun L X h => by norm_num [pc] at h ⊢; exact h
  · exact (row0 (by norm_num) t_nnnn_pt (h := 0) (by decide) (by decide) (by simp)).mono fun L X h => by norm_num [pc] at h ⊢; exact h
  · exact (row0 (by norm_num) p_nnnnn_pt (h := 0) (by decide) (by decide) (by simp)).mono fun L X h => by norm_num [pc] at h ⊢; exact h

theorem core_low {m : ℕ} (hm : m ≤ 4) (i : Fin m) : Core (Function.update (fun _ : Fin m => Nbr.priv) i .low) fun L X => L + X ≤ 187780 + 50640 * m := by
  interval_cases m
  · exact i.elim0
  · exact (core_of le_rfl (ManyMates.private_one' _)).mono fun L X h => by norm_num at h ⊢; linarith
  · exact (row0 le_rfl p_bn_pt (h := 0) (by revert i; decide) (by revert i; decide) (by revert i; decide)).mono fun L X h => by norm_num at h ⊢; linarith
  · exact (row0 (by norm_num) t_bnn_pt (h := 0) (by revert i; decide) (by revert i; decide) (by revert i; decide)).mono fun L X h => by norm_num at h ⊢; linarith
  · exact (row0 (by norm_num) p_bnnn_pt (h := 0) (by revert i; decide) (by revert i; decide) (by revert i; decide)).mono fun L X h => by norm_num at h ⊢; linarith

theorem core_high {m : ℕ} (hm : m ≤ 4) (i : Fin m) :
    Core (Function.update (fun _ : Fin m => Nbr.priv) i .high) fun L X => L + X ≤ 187780 + 50640 * m + (lmove m .high false false + 5225) := by
  interval_cases m
  · exact i.elim0
  · exact (core_of le_rfl (ManyMates.private_one' _)).mono fun L X h => by norm_num [lmove] at h ⊢; linarith
  · exact (row0 le_rfl p_an_pt (h := 1) (by revert i; decide) (by revert i; decide) (by revert i; decide)).mono fun L X h => by norm_num [lmove] at h ⊢; linarith
  · exact (row0 (by norm_num) t_ann_pt (h := 1) (by revert i; decide) (by revert i; decide) (by revert i; decide)).mono fun L X h => by norm_num [lmove] at h ⊢; linarith
  · exact (row0 (by norm_num) t_annn_pt (h := 1) (by revert i; decide) (by revert i; decide) (by revert i; decide)).mono fun L X h => by norm_num [lmove] at h ⊢; linarith

/-- What a private ray gets back for the comparison with a blocker. -/
def back : Nbr → ℝ
  | .low => 43400 | .high => 5225 | .priv => 0

/-- **All private rays**: at most one blocker is a centre. -/
theorem core_all {m : ℕ} (k : Fin m → Nbr) (h1 : cnum k ≤ 1) (h5 : m + cnum k ≤ 5) :
    Core k fun L X => L + X ≤ 187780 + 50640 * m + ∑ i, (lmove m (k i) false false + back (k i)) := by
  rcases others h1 with rfl | ⟨i, l, hl, rfl⟩
  · refine (core_priv (by omega)).mono fun L X h => h.trans ?_
    have : m ≤ 5 := by omega
    simp only [lmove, back, add_zero, Finset.sum_const_zero]
    interval_cases m <;> norm_num [pc]
  · have hc : 1 ≤ cnum (Function.update (fun _ : Fin m => Nbr.priv) i l) := Finset.card_pos.2 ⟨i, by simp [hl]⟩
    have e : ∑ j, (lmove m (Function.update (fun _ : Fin m => Nbr.priv) i l j) false false + back (Function.update (fun _ : Fin m => Nbr.priv) i l j)) =
        lmove m l false false + back l := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [Function.update_of_ne hj]; simp [lmove, back]
      · simp
    rw [e]
    cases l
    · exact absurd rfl hl
    · exact (core_low (by omega) i).mono fun L X h => by simp only [lmove, back]; linarith
    · exact (core_high (by omega) i).mono fun L X h => h

/-! ### One blocker, with three times the corrections -/

theorem Win1.F2_le {lo hi red cap : ℕ} {t : Task} (w : Win1 lo hi red cap t) {y : ℝ} (h0 : (lo : ℝ) ≤ y) (h1 : y ≤ hi) :
    2625 * F2 (y * hh 768) ≤ red := by
  have h2 := u_J y
  have h4 : ∀ k : ℤ, lo ≤ k → k ≤ hi + 1 → 4 * (tab 384 tJ k : ℝ) ≤ 15 * red := fun k k0 k1 => by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    have := w.J (n - lo) (List.mem_range.2 (by omega))
    rw [show lo + (n - lo) = n by omega] at this
    exact_mod_cast this
  have f0 : (lo : ℤ) ≤ ⌊y⌋ := Int.le_floor.2 (by exact_mod_cast h0)
  have f1 : ⌊y⌋ ≤ hi := by have := (Int.floor_le y).trans h1; exact_mod_cast this
  have a0 := h4 ⌊y⌋ f0 (by omega)
  have a1 := h4 (⌊y⌋ + 1) (by omega) (by omega)
  have t0 := Int.fract_nonneg y
  have t1 := (Int.fract_lt_one y).le
  have h3 : 4 * lin (fun k => (tab 384 tJ k : ℝ)) y ≤ 15 * red := by
    unfold lin
    nlinarith [mul_le_mul_of_nonneg_left a0 (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left a1 t0]
  have h5 : 0 ≤ F2 (y * hh 768) := by unfold F2; positivity
  unfold jc at h2
  nlinarith [sq_nonneg (F2 (y * hh 768))]

/-- The losses to one ordinary blocker, with three times its corrections. -/
theorem one_three {a b c : E} (hF : Polygon.Frame a b c) (θ : ℝ) :
    10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => 1) + 3 * (18000 * pen θ + 3000 * jc (F2 θ)) ≤ 155000 := by
  obtain ⟨ε, q, hε, q0, q1⟩ := norm_alpha (θ / hh 768)
  obtain ⟨lo, hi, red, cap, t, w, y0, y1⟩ := exists_win1 q0 q1
  obtain ⟨u, hu⟩ := w.wa
  obtain ⟨M, hM, hb⟩ := private_task (m := 1) (lab := fun _ => .n) w.row.good w.row.cen w.row.z w.row.ok (by rw [w.sl]; simp)
    (C := cap) (by
      have := w.row.cap; rw [w.sl] at this
      have h : ((t.cap : ℤ) : ℝ) = ((768 * cap + 2772000 : ℤ) : ℝ) := by rw [this]; norm_num [Lab.mv, Lab.mu]
      push_cast at h; simp [Lab.mu]; linarith) hF (fun _ => θ) hε q fun _ => ⟨0, by rw [hu]; push_cast; linarith, by rw [hu]; push_cast; linarith⟩
  have e : M = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun p hp => hM.1 p hp (Subsingleton.elim _ _)
  subst e
  have h1 := w.F2_le y0 y1
  rw [TwoMoreLines.F2_turn hε] at h1
  have F0 : 0 ≤ F2 θ := by unfold F2; positivity
  have F1 := MarkedComparisons.F2_le_one θ
  have hp := MarkedComparisons.pen_le θ
  have hj := MarkedComparisons.jc_le F0 F1
  have hr := w.room
  have hm := le_max_right 0 (18000 * pen θ)
  rw [Finset.sum_empty] at hb
  simp only [Lab.ratio, Lab.res, Lab.mu, Finset.univ_unique, Finset.sum_singleton, Nat.cast_zero, Nat.cast_one, one_mul, sub_zero] at hb
  have k : 29484.375 * F2 θ ≤ 29484.375 * ((red : ℝ) / 2625) := by
    have : F2 θ ≤ (red : ℝ) / 2625 := by rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  linarith

/-- **What a terminal needs**: the price, and two bounds in which the corrections count more than once. -/
theorem core_term {m : ℕ} (hm : m ≤ 5) : Core (fun _ : Fin m => Nbr.priv) fun L X => L + X ≤ pc m ∧ X ≤ 25875 * m ∧ L + 3 * X ≤ 155000 * m := by
  intro a b c hF θ
  obtain ⟨M, h1, h2⟩ := core_priv hm a b c hF θ
  have hX : rest (fun _ : Fin m => Nbr.priv) θ M ≤ ∑ i, (18000 * pen (θ i) + 3000 * jc (F2 (θ i))) := by
    have g : 0 ≤ ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - lres .priv false false - lres .priv false false) :=
      Finset.sum_nonneg fun _ _ => le_max_left _ _
    have e : ∀ i, max 0 (18000 * pen (θ i) - lres .priv false false) = 18000 * pen (θ i) := fun i => by
      have : 0 ≤ pen (θ i) := MarkedComparisons.pn_nonneg _
      simp only [lres, sub_zero]; exact max_eq_right (by positivity)
    unfold rest
    simp only [e, lmult, lmove, one_mul, Finset.sum_const_zero, add_zero, reduceCtorEq, ite_false]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at *
    linarith
  refine ⟨M, h1, h2, hX.trans ?_, ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 25875 fun i _ => ?_).trans (by simp [mul_comm])
    have F0 : 0 ≤ F2 (θ i) := by unfold F2; positivity
    have F1 := MarkedComparisons.F2_le_one (θ i)
    have hp := MarkedComparisons.pen_le (θ i)
    have hj := MarkedComparisons.jc_le F0 F1
    linarith
  · have hL : loss (fun _ : Fin m => Nbr.priv) a b c θ ≤
        ∑ i, 10 ^ 7 * PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ i) fun _ => 1) := by
      unfold loss
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((MeasureTheory.measureReal_mono ?_).trans (MeasureTheory.measureReal_iUnion_fintype_le _)) (by norm_num)
      rintro p ⟨h3, i, h4⟩
      exact Set.mem_iUnion.2 ⟨i, h3, 0, h4⟩
    have h3 := Finset.sum_le_card_nsmul Finset.univ _ 155000 fun i (_ : i ∈ Finset.univ) => one_three hF (θ i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum Finset.univ _ (3:ℝ)] at h3
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    linarith

end VirtualContact
