import HorizontalCentres.Chain

/-! # One full base needs seven distinct horizontal centres (091r, theorem) -/

open Real
open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases

namespace HorizontalCentres

variable {X : E} {J : Type} {L : J → Bool → E}

/-- **(1) of 091r.**  The leaves lie in the planes of `X` and `k` horizontal lines `W i`.  If `((1 - c)/c) cos(π/(k+1))^(k+1) < 1` for the height `c` of the root `f`,
no ray that `f` forces is at a right angle to `f`. -/
theorem no_conflict (C : Contexts X L) (nX : ‖X‖ = 1) {k : ℕ} {W : Fin k → E} (nW : ∀ i, ‖W i‖ = 1) (XW : ∀ i, ⟪X, W i⟫_ℝ = 0)
    (P : ∀ j, ∃ i, ∀ b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪W i, L j b⟫_ℝ • W i) {f : E} (nf : ‖f‖ = 1) (f0 : ⟪X, f⟫_ℝ ≠ 0)
    (H : (1 - ⟪X, f⟫_ℝ ^ 2) / ⟪X, f⟫_ℝ ^ 2 * q (k + 1) π < 1) {y : E} (h : Forced L {f} y) : ⟪y, f⟫_ℝ ≠ 0 := by
  have XX := inner_self_one nX
  have h0 : ⟪X, f⟫_ℝ ^ 2 ≠ 0 := pow_ne_zero 2 f0
  -- the slope of the root
  obtain ⟨r, hr⟩ : ∃ r, r = (⟪X, f⟫_ℝ)⁻¹ • f - X := ⟨_, rfl⟩
  have ef : f = ⟪X, f⟫_ℝ • (X + r) := by rw [hr, add_sub_cancel, smul_smul, mul_inv_cancel₀ f0, one_smul]
  have Xr : ⟪X, r⟫_ℝ = 0 := by rw [hr, inner_sub_right, real_inner_smul_right, inv_mul_cancel₀ f0, XX, sub_self]
  have rr : ‖r‖ ^ 2 = (1 - ⟪X, f⟫_ℝ ^ 2) / ⟪X, f⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hr]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, XX, inner_self_one nf, real_inner_comm X f]
    field_simp; ring
  rw [← rr] at H
  obtain ⟨e, ne, Xe, re⟩ : ∃ e : E, ‖e‖ = 1 ∧ ⟪X, e⟫_ℝ = 0 ∧ r = ‖r‖ • e := by
    by_cases z : r = 0
    · obtain ⟨b, b0, hb⟩ := exists_perp X
      exact ⟨nz b, norm_nz b0, perp_nz hb, by rw [z, norm_zero, zero_smul]⟩
    · exact ⟨nz r, norm_nz z, perp_nz Xr, by rw [nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 z), one_smul]⟩
  have F := frame_cr nX ne Xe
  generalize cr X e = m at *
  obtain ⟨-, -, nm, -, Xm, em⟩ := F
  have F : IsFrame X e m := ⟨nX, ne, nm, Xe, Xm, em⟩
  have hW : ∀ i, W i = ⟪e, W i⟫_ℝ • e + ⟪m, W i⟫_ℝ • m := fun i => by
    have := F.repr (W i)
    rw [sy (XW i), zero_smul, zero_add, real_inner_comm e (W i), real_inner_comm m (W i)] at this
    exact this
  have key : ∃ c : ℝ, c ≠ 0 ∧ ∃ v, y = c • (X + v) ∧ ⟪X, v⟫_ℝ = 0 ∧ Inv W e m ‖r‖ v := by
    induction h with
    | base hq =>
      refine ⟨_, f0, r, by rw [← ef]; exact hq, Xr, Or.inr ⟨1, 0, 0, ‖r‖, ∅, Or.inl rfl, le_rfl, le_rfl, pi_pos, by simp, norm_nonneg r, by simp [q], ?_, by simp⟩⟩
      unfold dir; rw [cos_zero, sin_zero, one_smul, zero_smul, add_zero]; exact re
    | @step y j b _ o ih =>
      obtain ⟨c, c0, v, rfl, Xv, I⟩ := ih
      obtain ⟨i, hi⟩ := P j
      have Xy : ⟪X, c • (X + v)⟫_ℝ = c := by rw [real_inner_smul_right, inner_add_right, XX, Xv]; ring
      obtain ⟨d, d0, e'⟩ := partner C nX (nW i) (XW i) hi o (by rw [Xy]; exact c0)
      refine ⟨d * c, mul_ne_zero d0 c0, ⟪W i, v⟫_ℝ • W i, ?_, by rw [real_inner_smul_right, XW, mul_zero], I.step ne nm em (norm_nonneg r) H nW hW i⟩
      rw [e', Xy, real_inner_smul_right, inner_add_right, sy (XW i), zero_add, mul_smul c, ← smul_add, smul_smul]
  obtain ⟨c, c0, v, rfl, Xv, I⟩ := key
  intro o
  rw [ef, real_inner_smul_left, real_inner_smul_right] at o
  have o := (mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left c0)).resolve_left f0
  rw [inner_add_left, inner_add_right, inner_add_right, XX, Xr, sy Xv] at o
  have nc := I.no_conflict ne nm em (norm_nonneg r) H
  rw [← re] at nc
  exact nc (by linarith)

/-- **Theorem of 091r.**  At most six distinct centres `H 0, …, H 5`: every base of the list except `k₀` contains `X` or has a centre as a slot.  Then `X` can be selected together
with any slot `i₀` of height at least 1/3 (for instance a highest one) of the base `k₀`, while every base is met. -/
theorem six_centres (nX : ‖X‖ = 1) {H : Fin 6 → E} (nH : ∀ i, ‖H i‖ = 1) (XH : ∀ i, ⟪X, H i⟫_ℝ = 0) {ι : Type} {F : ι → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) (k₀ : ι) (i₀ : Fin 3)
    (high : 1 / 3 ≤ ⟪X, F k₀ i₀⟫_ℝ ^ 2) (h : ∀ k, k ≠ k₀ → Contains (F k) X ∨ ∃ j, Contains (F k) (H j)) :
    ∃ c : ι → Fin 3, c k₀ = i₀ ∧ (∀ k, ⟪X, F k (c k)⟫_ℝ ≠ 0) ∧ ∀ k l, ⟪F k (c k), F l (c l)⟫_ℝ ≠ 0 := by
  classical
  have f0 : ⟪X, F k₀ i₀⟫_ℝ ≠ 0 := fun e => by rw [e] at high; norm_num at high
  have nf := (hF k₀).1 i₀
  let J := {k : ι // k ≠ k₀ ∧ ¬Contains (F k) X}
  have ex : ∀ k : J, ∃ i j, F k.1 i = H j ∨ F k.1 i = -H j := fun k => by
    obtain ⟨j, i, hi⟩ := (h k.1 k.2.1).resolve_left k.2.2; exact ⟨i, j, hi⟩
  choose i j hij using ex
  have o : ∀ k : J, ⟪X, F k.1 (i k)⟫_ℝ = 0 := fun k => by
    rcases hij k with e | e <;> rw [e]
    · exact XH _
    · rw [inner_neg_right, XH, neg_zero]
  obtain ⟨l, l1, C⟩ := contexts_of nX (F := fun k : J => F k.1) (fun k => hF k.1) (fun k => k.2.2) i o
  have FH := fun i => frame_cr nX (nH i) (XH i)
  have P : ∀ k : J, ∃ i : Fin 6, ∀ b, F k.1 (l k b) = ⟪X, F k.1 (l k b)⟫_ℝ • X + ⟪cr X (H i), F k.1 (l k b)⟫_ℝ • cr X (H i) := by
    intro k
    refine ⟨j k, fun b => ?_⟩
    have z : ⟪F k.1 (i k), F k.1 (l k b)⟫_ℝ = 0 := (hF k.1).2 (l1 k b)
    have z' : ⟪F k.1 (l k b), H (j k)⟫_ℝ = 0 := by
      rcases hij k with e | e <;> rw [e] at z
      · exact sy z
      · rw [inner_neg_left] at z; exact sy (neg_eq_zero.1 z)
    have r := (FH (j k)).repr (F k.1 (l k b))
    rw [z', zero_smul, add_zero, real_inner_comm X, real_inner_comm (cr X (H (j k)))] at r
    exact r
  have bound : (1 - ⟪X, F k₀ i₀⟫_ℝ ^ 2) / ⟪X, F k₀ i₀⟫_ℝ ^ 2 * q (6 + 1) π < 1 := by
    have a : (1 - ⟪X, F k₀ i₀⟫_ℝ ^ 2) / ⟪X, F k₀ i₀⟫_ℝ ^ 2 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b := q_seven
    have c : 0 ≤ q 7 π := (q_le_one pi_pos.le (by push_cast; linarith [pi_pos])).1
    have := mul_le_mul_of_nonneg_right a c
    change _ * q 7 π < 1; linarith
  have self := fun y (hy : Forced (fun (k : J) b => F k.1 (l k b)) {F k₀ i₀} y) => no_conflict C nX (fun i => (FH i).2.2.1) (fun i => (FH i).2.2.2.2.1) P nf f0 bound hy
  have XX : ⟪X, X⟫_ℝ ≠ 0 := by rw [inner_self_one nX]; exact one_ne_zero
  have all : ∀ q ∈ ({X, F k₀ i₀} : Set E), ∀ q' ∈ ({X, F k₀ i₀} : Set E), ∀ y, Forced (fun (k : J) b => F k.1 (l k b)) {q} y → ⟪y, q'⟫_ℝ ≠ 0 := by
    have onlyX : ∀ y, Forced (fun (k : J) b => F k.1 (l k b)) {X} y → y = X := by
      intro y h
      induction h with
      | base hq => exact hq
      | step _ o ih => rw [ih] at o; exact absurd o (C.active _ _)
    rintro q (rfl | rfl) q' (rfl | rfl) y h
    · rw [onlyX y h]; exact XX
    · rw [onlyX y h]; exact f0
    · intro o
      cases h with
      | base hq => rw [show y = F k₀ i₀ from hq] at o; exact f0 (sy o)
      | step _ _ => exact C.active _ _ (sy o)
    · exact self y h
  obtain ⟨s, s1, s2⟩ := extend_of C nX all
  -- the selected rays
  have R : ∀ a ∈ ({X, F k₀ i₀} ∪ Set.range fun k : J => F k.1 (l k (s k)) : Set E), ∀ b ∈ ({X, F k₀ i₀} ∪ Set.range fun k : J => F k.1 (l k (s k)) : Set E), ⟪a, b⟫_ℝ ≠ 0 := by
    rintro a (ha | ⟨k, rfl⟩) b (hb | ⟨k', rfl⟩)
    · exact all a ha b hb a (Forced.base rfl)
    · exact s1 a ha k'
    · rw [real_inner_comm]; exact s1 b hb k
    · exact s2 k k'
  have pick : ∀ k, ∃ i, (k = k₀ → i = i₀) ∧ ∃ r ∈ ({X, F k₀ i₀} ∪ Set.range fun k : J => F k.1 (l k (s k)) : Set E), F k i = r ∨ F k i = -r := by
    intro k
    by_cases e : k = k₀
    · subst e; exact ⟨i₀, fun _ => rfl, _, Or.inl (Or.inr rfl), Or.inl rfl⟩
    by_cases hk : Contains (F k) X
    · obtain ⟨i, hi⟩ := hk; exact ⟨i, fun h => absurd h e, X, Or.inl (Or.inl rfl), hi⟩
    · exact ⟨l ⟨k, e, hk⟩ (s ⟨k, e, hk⟩), fun h => absurd h e, _, Or.inr ⟨⟨k, e, hk⟩, rfl⟩, Or.inl rfl⟩
  choose c c0 r hr e using pick
  have nz2 : ∀ {a b a' b' : E}, ⟪a, b⟫_ℝ ≠ 0 → (a' = a ∨ a' = -a) → (b' = b ∨ b' = -b) → ⟪a', b'⟫_ℝ ≠ 0 := by
    rintro a b a' b' h (rfl | rfl) (rfl | rfl)
    · exact h
    · rw [inner_neg_right]; exact neg_ne_zero.2 h
    · rw [inner_neg_left]; exact neg_ne_zero.2 h
    · rw [inner_neg_neg]; exact h
  exact ⟨c, c0 k₀ rfl, fun k => nz2 (R X (Or.inl (Or.inl rfl)) _ (hr k)) (Or.inl rfl) (e k), fun k l => nz2 (R _ (hr k) _ (hr l)) (e k) (e l)⟩

/-- **If `X` cannot be selected and all bases except one contain `X` or a horizontal slot from a list of centres, the list has at least seven centres.** -/
theorem seven_needed (nX : ‖X‖ = 1) {n : ℕ} {H : Fin n → E} (nH : ∀ i, ‖H i‖ = 1) (XH : ∀ i, ⟪X, H i⟫_ℝ = 0) {ι : Type} {F : ι → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) (k₀ : ι)
    (h : ∀ k, k ≠ k₀ → Contains (F k) X ∨ ∃ j, Contains (F k) (H j)) (no : ¬Selectable X F) : 7 ≤ n := by
  by_contra c
  obtain ⟨i₀, high⟩ := high_slot nX (hF k₀)
  have n6 : n ≤ 6 := by omega
  obtain ⟨b, b0, hb⟩ := exists_perp X
  -- fill up the list
  let H' : Fin 6 → E := fun i => if h : i.1 < n then H ⟨i.1, h⟩ else nz b
  obtain ⟨c, -, c1, c2⟩ := six_centres nX (H := H') (fun i => by dsimp only [H']; split_ifs; exacts [nH _, norm_nz b0]) (fun i => by dsimp only [H']; split_ifs; exacts [XH _, perp_nz hb]) hF k₀ i₀ high
    (fun k hk => (h k hk).imp id fun ⟨j, hj⟩ => ⟨⟨j.1, j.2.trans_le n6⟩, by dsimp only [H']; rw [dite_eq_left j.2]; exact hj⟩)
  exact no ⟨c, c1, c2⟩

end HorizontalCentres
