import RigidCorner.Boxes

/-! # The cost as a function of `h`, `T = t²`, `S = s²`, `r = t s`, and its bound -/

namespace RigidCorner

/-- `F(p) = (1 - 2p)²`. -/
def F (p : ℝ) : ℝ := (1 - 2 * p) ^ 2

/-- The five terms of `X`, `Y`. -/
noncomputable def five (h T : ℝ) : ℝ :=
  F (1 / (1 + T)) + F ((1 - h ^ 2) / (1 + T)) + F (h ^ 2 / (T + h ^ 2)) + F (h ^ 2 / (1 + T)) +
    F ((1 - h ^ 2) / (T + (1 - h ^ 2)))

noncomputable def uu (h r T S : ℝ) : ℝ := (1 - h ^ 2) * (h + r) ^ 2 / ((1 + T) * (T + h ^ 2) * (1 + S))
noncomputable def vv (h T S : ℝ) : ℝ := (1 - h ^ 2) * S / ((1 + S) * (T + (1 - h ^ 2)))
noncomputable def ww (h r T S : ℝ) : ℝ :=
  (T + (1 - h ^ 2) - h * r) ^ 2 / ((1 + T) * (T + (1 - h ^ 2)) * (1 + S))

open Enclose

lemma cut_of {n d q : ℝ} (e : n / d = q) (h0 : 0 ≤ q) (h1 : q ≤ 1) : cut n d = q := by
  unfold cut; rw [e, min_eq_right h1, max_eq_right h0]

section
variable {h r T S : ℝ} (h0 : 0 < h) (h1 : h < 1) (T0 : 0 < T) (S0 : 0 < S)
include h0 h1 T0

lemma val_five {e : List ℝ} {i : ℕ} (eh : e.getD 0 0 = h) (ea : e.getD i 0 = 1 / (1 + T)) :
    (Enclose.five (.v i)).val e = five h T := by
  have L0 : 0 < 1 - h ^ 2 := by nlinarith
  have a1 : cut (h ^ 2 * (1 / (1 + T))) (1 - (1 - h ^ 2) * (1 / (1 + T))) = h ^ 2 / (T + h ^ 2) := by
    refine cut_of ?_ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have : 1 - (1 - h ^ 2) * (1 / (1 + T)) = (T + h ^ 2) / (1 + T) := by field_simp; ring
    rw [this]; field_simp
  have a2 : cut ((1 - h ^ 2) * (1 / (1 + T))) (1 - h ^ 2 * (1 / (1 + T))) =
      (1 - h ^ 2) / (T + (1 - h ^ 2)) := by
    refine cut_of ?_ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have : 1 - h ^ 2 * (1 / (1 + T)) = (T + (1 - h ^ 2)) / (1 + T) := by field_simp; ring
    rw [this]; field_simp
  simp only [Enclose.five, Enclose.f, Enclose.H, Enclose.L, Enclose.h, X.val, eh, ea, Int.cast_one,
    Int.cast_ofNat, a1, a2, five, F]
  ring

include S0

lemma val_A {e : List ℝ} {i j k : ℕ} (eh : e.getD 0 0 = h) (ea : e.getD i 0 = 1 / (1 + T))
    (ej : e.getD j 0 = 1 / (1 + T) * r) (eb : e.getD k 0 = 1 / (1 + S)) (u1 : uu h r T S ≤ 1) :
    (Enclose.tA (.v i) (.v j) (.v k)).val e = F (uu h r T S) := by
  have L0 : 0 < 1 - h ^ 2 := by nlinarith
  have a1 : cut ((1 - h ^ 2) * (h * (1 / (1 + T)) + 1 / (1 + T) * r) ^ 2 * (1 / (1 + S)))
      (1 - (1 - h ^ 2) * (1 / (1 + T))) = uu h r T S := by
    refine cut_of ?_ (by unfold uu; positivity) u1
    have : 1 - (1 - h ^ 2) * (1 / (1 + T)) = (T + h ^ 2) / (1 + T) := by field_simp; ring
    rw [this]; unfold uu; field_simp
  simp only [Enclose.tA, Enclose.f, Enclose.L, Enclose.h, X.val, eh, ea, eb, ej, Int.cast_one,
    Int.cast_ofNat, a1, F]

lemma val_B {e : List ℝ} {i k : ℕ} (eh : e.getD 0 0 = h) (ea : e.getD i 0 = 1 / (1 + T))
    (eb : e.getD k 0 = 1 / (1 + S)) :
    (Enclose.tB (.v i) (.v k)).val e = F (vv h T S) := by
  have L0 : 0 < 1 - h ^ 2 := by nlinarith
  have a1 : cut ((1 - h ^ 2) * (1 - 1 / (1 + S)) * (1 / (1 + T))) (1 - h ^ 2 * (1 / (1 + T))) =
      vv h T S := by
    refine cut_of ?_ (by unfold vv; positivity) ?_
    · have : 1 - h ^ 2 * (1 / (1 + T)) = (T + (1 - h ^ 2)) / (1 + T) := by field_simp; ring
      have h' : 1 - 1 / (1 + S) = S / (1 + S) := by field_simp; ring
      rw [this, h']; unfold vv; field_simp
    · unfold vv; rw [div_le_one (by positivity)]; nlinarith [mul_pos S0 T0, mul_pos S0 L0]
  simp only [Enclose.tB, Enclose.f, Enclose.L, Enclose.H, Enclose.h, X.val, eh, ea, eb, Int.cast_one,
    Int.cast_ofNat, a1, F]

lemma val_G {e : List ℝ} {i k : ℕ} (eh : e.getD 0 0 = h) (ea : e.getD i 0 = 1 / (1 + T))
    (er : e.getD 5 0 = h * r) (eb : e.getD k 0 = 1 / (1 + S)) (w1 : ww h r T S ≤ 1) :
    (Enclose.tG (.v i) (.v k)).val e = F (ww h r T S) := by
  have L0 : 0 < 1 - h ^ 2 := by nlinarith
  have a1 : cut ((1 - (h ^ 2 + h * r) * (1 / (1 + T))) ^ 2 * (1 / (1 + S))) (1 - h ^ 2 * (1 / (1 + T))) =
      ww h r T S := by
    refine cut_of ?_ (by unfold ww; positivity) w1
    have : 1 - h ^ 2 * (1 / (1 + T)) = (T + (1 - h ^ 2)) / (1 + T) := by field_simp; ring
    have h' : 1 - (h ^ 2 + h * r) * (1 / (1 + T)) = (T + (1 - h ^ 2) - h * r) / (1 + T) := by
      field_simp; ring
    rw [this, h']; unfold ww; field_simp
  simp only [Enclose.tG, Enclose.f, Enclose.H, Enclose.h, X.val, eh, ea, eb, er, Int.cast_one,
    Int.cast_ofNat, a1, F]

end

lemma mem_unit {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : I.mem ⟨0, sc⟩ x := by
  have := sc_pos
  exact ⟨by push_cast; positivity, by nlinarith⟩

theorem numBC {h T : ℝ} (h0 : 0 < h) (T0 : 0 < T) (e : h * (1 + T) = 1 - h ^ 2)
    (u1 : uu h T T T ≤ 1) :
    2.12 ≤ five h T + five h T + (F (uu h T T T) + F (vv h T T) + (F (vv h T T) + F (uu h T T T))) := by
  have hT : 0 < h * T := mul_pos h0 T0
  have h1 : h < 1 := by nlinarith
  have hb : h ≤ 0.6181 := by nlinarith
  have L0 : 0 < 1 - h ^ 2 := by nlinarith
  have hm : Mem [⟨0, 10370000⟩] [h] := .cons ⟨by simp [sc]; positivity, by norm_num [sc]; linarith⟩ .nil
  have := chk_sound BC _ _ _ runBC [h] hm (by simp [BC, X.val])
  have ha : cut h (1 - h ^ 2) = 1 / (1 + T) := by
    refine cut_of ?_ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    rw [← e]; field_simp
  have st : BC.st.map (X.val [h]) = [h, 1 / (1 + T), 1 / (1 + T), 1 / (1 + T) * T, 1 / (1 + T) * T, h * T] := by
    have h' : 1 - 1 / (1 + T) = 1 / (1 + T) * T := by field_simp; ring
    simp only [BC, List.map, X.val, Enclose.L, Enclose.h, Int.cast_one, List.getD_cons_zero, ha, h']
    congr 5
    simp only [List.cons.injEq, and_true]; linarith
  rw [st] at this
  simp only [BC, goalBC, Enclose.a, Enclose.b, Enclose.ar, Enclose.br] at this
  rw [X.val, X.val, X.val, X.val, X.val, val_five h0 h1 T0 (by simp) (by simp),
    val_five h0 h1 T0 (by simp) (by simp), val_A (r := T) h0 h1 T0 T0 (by simp) (by simp) (by simp) (by simp) u1,
    val_B h0 h1 T0 T0 (by simp) (by simp) (by simp), val_B h0 h1 T0 T0 (by simp) (by simp) (by simp),
    val_A (r := T) h0 h1 T0 T0 (by simp) (by simp) (by simp) (by simp) u1] at this
  norm_num at this ⊢
  linarith

section conic
variable {h r : ℝ} (h0 : 0 < h) (r0 : 0 < r) (e : r ^ 2 + h * r = 1 - h ^ 2)
include h0 r0 e

lemma conic_lt : h < 1 ∧ r < 1 := ⟨by nlinarith [mul_pos h0 r0], by nlinarith [mul_pos h0 r0]⟩

lemma conic_h (l : List ℝ) : Enclose.hm.val (r / (1 + h) :: l) = h := by
  obtain ⟨h1, r1⟩ := conic_lt h0 r0 e
  simp only [Enclose.hm, den, X.val, List.getD_cons_zero, Int.cast_one]
  refine cut_of ?_ h0.le h1.le
  rw [div_eq_iff (by positivity)]
  field_simp
  linear_combination -(1 + h) * e

lemma conic_r (l : List ℝ) : Enclose.rm.val (r / (1 + h) :: l) = r := by
  obtain ⟨h1, r1⟩ := conic_lt h0 r0 e
  simp only [Enclose.rm, den, X.val, List.getD_cons_zero, Int.cast_one, Int.cast_ofNat]
  refine cut_of ?_ r0.le r1.le
  rw [div_eq_iff (by positivity)]
  field_simp
  linear_combination -e

lemma conic_m : I.mem ⟨0, sc⟩ (r / (1 + h)) := by
  obtain ⟨h1, r1⟩ := conic_lt h0 r0 e
  exact mem_unit (by positivity) ((div_le_one (by positivity)).2 (by linarith))

theorem numBG {T S : ℝ} (T0 : 0 < T) (S0 : 0 < S) (eT : T * r = h) (eS : S * h = r ^ 3)
    (u1 : uu h r T S ≤ 1) (w1 : ww h r T S ≤ 1) (w2 : ww h r S T ≤ 1) :
    2.12 ≤ five h T + five h S + (F (uu h r T S) + F (vv h S T) + (F (ww h r T S) + F (ww h r S T))) := by
  obtain ⟨h1, r1⟩ := conic_lt h0 r0 e
  have := chk_sound BG _ _ _ runBG [r / (1 + h)] (.cons (conic_m h0 r0 e) .nil) (by simp [BG, X.val])
  have ha : cut r (h + r) = 1 / (1 + T) := by
    refine cut_of ?_ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    rw [← eT]; field_simp; ring
  have hb : cut h (h + r * r ^ 2) = 1 / (1 + S) := by
    refine cut_of ?_ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have : r * r ^ 2 = S * h := by rw [eS]; ring
    rw [this]; field_simp
  have st : BG.st.map (X.val [r / (1 + h)]) =
      [h, 1 / (1 + T), 1 / (1 + S), 1 / (1 + T) * r, 1 / (1 + S) * r, h * r] := by
    simp only [BG, List.map, X.val, conic_h h0 r0 e, conic_r h0 r0 e, ha, hb]
  rw [st] at this
  simp only [BG, goalBG, Enclose.a, Enclose.b, Enclose.ar] at this
  rw [X.val, X.val, X.val, X.val, X.val, val_five h0 h1 T0 (by simp) (by simp),
    val_five h0 h1 S0 (by simp) (by simp), val_A (r := r) h0 h1 T0 S0 (by simp) (by simp) (by simp) (by simp) u1,
    val_B h0 h1 S0 T0 (by simp) (by simp) (by simp),
    val_G (r := r) h0 h1 T0 S0 (by simp) (by simp) (by simp) (by simp) w1,
    val_G (r := r) h0 h1 S0 T0 (by simp) (by simp) (by simp) (by simp) w2] at this
  norm_num at this ⊢
  linarith

theorem numAG' {T S : ℝ} (S0 : 0 < S) (TS : S ≤ T) (eP : T * S = r ^ 2) (eS : h * (T + S + h ^ 2) = r ^ 3)
    (u1 : uu h r T S ≤ 1) (u2 : uu h r S T ≤ 1) (w1 : ww h r T S ≤ 1) (w2 : ww h r S T ≤ 1) :
    2.12 ≤ five h T + five h S + (F (uu h r T S) + F (uu h r S T) + (F (ww h r T S) + F (ww h r S T))) := by
  obtain ⟨h1, r1⟩ := conic_lt h0 r0 e
  have T0 : 0 < T := S0.trans_le TS
  have hk : r * r ^ 2 - h * h ^ 2 = h * (T + S) := by linear_combination -eS
  have hj : h * (T + S) * (1 + (T - S) / (T + S)) = 2 * h * T := by
    field_simp; ring
  have ha : cut (2 * h) (2 * h + 2 * h * T) = 1 / (1 + T) := by
    refine cut_of ?_ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    field_simp
  have hb : cut (2 * h * T) (2 * h * T + 2 * h * r ^ 2) = 1 / (1 + S) := by
    refine cut_of ?_ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    rw [← eP]; field_simp
  have st : AG.st.map (X.val [r / (1 + h), (T - S) / (T + S)]) =
      [h, 1 / (1 + T), 1 / (1 + S), 1 / (1 + T) * r, 1 / (1 + S) * r, h * r, h * (T + S) - 2 * (h * r)] := by
    simp only [AG, List.map, X.val, km, jm, conic_h h0 r0 e, conic_r h0 r0 e, List.getD_cons_zero,
      List.getD_cons_succ, Int.cast_one, Int.cast_ofNat, hk, hj, ha, hb]
  have hside : 0 ≤ h * (T + S) - 2 * (h * r) := by
    have : 2 * r ≤ T + S := by nlinarith [sq_nonneg (T - S)]
    nlinarith
  have := chk_sound AG _ _ _ runAG [r / (1 + h), (T - S) / (T + S)]
    (.cons (conic_m h0 r0 e) (.cons (mem_unit (div_nonneg (by linarith) (by positivity))
      ((div_le_one (by positivity)).2 (by linarith))) .nil)) (by rw [st]; simpa [AG, X.val] using hside)
  rw [st] at this
  simp only [AG, goalAG, Enclose.a, Enclose.b, Enclose.ar, Enclose.br] at this
  rw [X.val, X.val, X.val, X.val, X.val, val_five h0 h1 T0 (by simp) (by simp),
    val_five h0 h1 S0 (by simp) (by simp), val_A (r := r) h0 h1 T0 S0 (by simp) (by simp) (by simp) (by simp) u1,
    val_A (r := r) h0 h1 S0 T0 (by simp) (by simp) (by simp) (by simp) u2,
    val_G (r := r) h0 h1 T0 S0 (by simp) (by simp) (by simp) (by simp) w1,
    val_G (r := r) h0 h1 S0 T0 (by simp) (by simp) (by simp) (by simp) w2] at this
  norm_num at this ⊢
  linarith

theorem numAG {T S : ℝ} (T0 : 0 < T) (S0 : 0 < S) (eP : T * S = r ^ 2) (eS : h * (T + S + h ^ 2) = r ^ 3)
    (u1 : uu h r T S ≤ 1) (u2 : uu h r S T ≤ 1) (w1 : ww h r T S ≤ 1) (w2 : ww h r S T ≤ 1) :
    2.12 ≤ five h T + five h S + (F (uu h r T S) + F (uu h r S T) + (F (ww h r T S) + F (ww h r S T))) := by
  rcases le_total S T with H | H
  · exact numAG' h0 r0 e S0 H eP eS u1 u2 w1 w2
  · have := numAG' h0 r0 e T0 H (by rw [mul_comm]; exact eP) (by rw [add_comm S T]; exact eS) u2 u1 w2 w1
    linarith

end conic

end RigidCorner
