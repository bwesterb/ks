import EightPattern.Check
import AlmostAllContacts.CertSound

/-!
# Strict certificates are sound

If one term of an equation with the sum 0 has the opposite sign of all the others, its absolute value is larger than that of each of them.
-/

namespace EightPattern
open AlmostAllContacts
open SevenFrames (enc cost cost_mul cost_neg cost_eq)

variable {n t : ℕ} {G : ℕ → ℕ → ℝ} {sl : ℕ → ℕ → ℕ}

lemma cost_lt {x y : ℝ} (hx : x ≠ 0) (h : |x| < |y|) : cost y < cost x := by
  unfold SevenFrames.cost
  exact neg_lt_neg (Real.log_lt_log (abs_pos.2 hx) h)

lemma sg_pos {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : sg x = sg y) : |x + y| = |x| + |y| := by
  unfold sg at h
  rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
  · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (by linarith)]; ring
  · rw [ite_eq_left h1, ite_eq_right (by linarith)] at h; exact absurd h (by decide)
  · rw [ite_eq_right (by linarith), ite_eq_left h2] at h; exact absurd h (by decide)
  · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (by linarith)]

lemma one_two {o p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (h : sg p = sg q) (hs : o + (p + q) = 0) : cost o < cost p ∧ cost o < cost q := by
  have h1 := sg_pos hp hq h
  have h2 : |o| = |p| + |q| := by rw [← h1, show o = -(p + q) by linarith, abs_neg]
  have := abs_pos.2 hp; have := abs_pos.2 hq
  exact ⟨cost_lt hp (by linarith), cost_lt hq (by linarith)⟩

lemma one_three {o p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (h : sg p = sg q) (h' : sg p = sg r) (hs : o + (p + q + r) = 0) :
    cost o < cost p ∧ cost o < cost q ∧ cost o < cost r := by
  have h1 := sg_pos hp hq h
  have h3 := sg_add hp hq h
  have h4 := sg_pos h3.1 hr (h3.2.trans h')
  have h2 : |o| = |p| + |q| + |r| := by rw [← h1, ← h4, show o = -(p + q + r) by linarith, abs_neg]
  have := abs_pos.2 hp; have := abs_pos.2 hq; have := abs_pos.2 hr
  exact ⟨cost_lt hp (by linarith), cost_lt hq (by linarith), cost_lt hr (by linarith)⟩

/-- `p` is larger than `q`. -/
def Big (G : ℕ → ℕ → ℝ) (p q : Tm) : Prop := Good G p ∧ Good G q ∧ tot G p.2 < tot G q.2

lemma big_of {p q : Tm} (hp : Good G p) (hq : Good G q) (h : cost (tv G p) < cost (tv G q)) : Big G p q :=
  ⟨hp, hq, by rw [tot_cost hp, tot_cost hq]; exact h⟩

lemma lone3_sound {F : List ℕ} (h : Facts G F) {c k o : ℕ} {a b d : Tm} (ha : Good G a) (hb : Good G b) (hd : Good G d)
    (hs : tv G a + (tv G b + tv G d) = 0) {f : Tm → Tm → Bool} (hf : lone3 F c k a b d o f = true) : ∃ p q, Big G p q ∧ f p q = true := by
  have na := (val_mk ha).1; have nb := (val_mk hb).1; have nd := (val_mk hd).1
  unfold lone3 at hf
  simp only [brec (α := Bool), brec (α := Tm), Bool.if_false_right] at hf
  split_ifs at hf
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  · have := one_two nb nd (eqv_sound h hb hd (by tauto)) (by linarith : tv G a + _ = 0); exact ⟨_, _, big_of ha hb this.1, by tauto⟩
  · have := one_two nb nd (eqv_sound h hb hd (by tauto)) (by linarith : tv G a + _ = 0); exact ⟨_, _, big_of ha hd this.2, by tauto⟩
  · have := one_two na nd (eqv_sound h ha hd (by tauto)) (by linarith : tv G b + _ = 0); exact ⟨_, _, big_of hb ha this.1, by tauto⟩
  · have := one_two na nd (eqv_sound h ha hd (by tauto)) (by linarith : tv G b + _ = 0); exact ⟨_, _, big_of hb hd this.2, by tauto⟩
  · have := one_two na nb (eqv_sound h ha hb (by tauto)) (by linarith : tv G d + _ = 0); exact ⟨_, _, big_of hd ha this.1, by tauto⟩
  · have := one_two na nb (eqv_sound h ha hb (by tauto)) (by linarith : tv G d + _ = 0); exact ⟨_, _, big_of hd hb this.2, by tauto⟩

lemma lone4_sound {F : List ℕ} (h : Facts G F) {c k l o : ℕ} {a b d e : Tm} (ha : Good G a) (hb : Good G b) (hd : Good G d) (he : Good G e)
    (hs : tv G a + (tv G b + (tv G d + tv G e)) = 0) {f : Tm → Tm → Bool} (hf : lone4 F c k l a b d e o f = true) :
    ∃ p q, Big G p q ∧ f p q = true := by
  have na := (val_mk ha).1; have nb := (val_mk hb).1; have nd := (val_mk hd).1; have ne := (val_mk he).1
  unfold lone4 at hf
  simp only [brec (α := Bool), brec (α := Tm), Bool.if_false_right] at hf
  have k0 := fun (x : eqv F k b d = true) (y : eqv F l b e = true) =>
    one_three nb nd ne (eqv_sound h hb hd x) (eqv_sound h hb he y) (by linarith : tv G a + _ = 0)
  have k1 := fun (x : eqv F k a d = true) (y : eqv F l a e = true) =>
    one_three na nd ne (eqv_sound h ha hd x) (eqv_sound h ha he y) (by linarith : tv G b + _ = 0)
  have k2 := fun (x : eqv F k a b = true) (y : eqv F l a e = true) =>
    one_three na nb ne (eqv_sound h ha hb x) (eqv_sound h ha he y) (by linarith : tv G d + _ = 0)
  have k3 := fun (x : eqv F k a b = true) (y : eqv F l a d = true) =>
    one_three na nb nd (eqv_sound h ha hb x) (eqv_sound h ha hd y) (by linarith : tv G e + _ = 0)
  split_ifs at hf
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq, ← and_assoc] at hf
  all_goals obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  · exact ⟨_, _, big_of ha hb (k0 h1 h2).1, h3⟩
  · exact ⟨_, _, big_of ha hd (k0 h1 h2).2.1, h3⟩
  · exact ⟨_, _, big_of ha he (k0 h1 h2).2.2, h3⟩
  · exact ⟨_, _, big_of hb ha (k1 h1 h2).1, h3⟩
  · exact ⟨_, _, big_of hb hd (k1 h1 h2).2.1, h3⟩
  · exact ⟨_, _, big_of hb he (k1 h1 h2).2.2, h3⟩
  · exact ⟨_, _, big_of hd ha (k2 h1 h2).1, h3⟩
  · exact ⟨_, _, big_of hd hb (k2 h1 h2).2.1, h3⟩
  · exact ⟨_, _, big_of hd he (k2 h1 h2).2.2, h3⟩
  · exact ⟨_, _, big_of he ha (k3 h1 h2).1, h3⟩
  · exact ⟨_, _, big_of he hb (k3 h1 h2).2.1, h3⟩
  · exact ⟨_, _, big_of he hd (k3 h1 h2).2.2, h3⟩

lemma fgo_succ (N P m w : ℕ) (F : List ℕ) (f : ℕ → List ℕ → Bool) : fgo n t N P (m + 1) w F f =
    match eqE n t (Nat.mod w 16384) with
    | some [a, b] => force (Nat.shiftRight w 14) fun w => force (AlmostAllContacts.opp a b) fun x => fgo n t N P m w (x :: F) f
    | some [a, b, d] => force (Nat.shiftRight w 14) fun w =>
        three F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 3) P) a b d fun x => force x fun x =>
          force (Nat.shiftRight w (Nat.add 3 N)) fun w => fgo n t N P m w (x :: F) f
    | some [a, b, d, e] => force (Nat.shiftRight w 14) fun w =>
        four F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 3) P) (Nat.mod (Nat.shiftRight w (Nat.add 3 N)) P) a b d e fun x => force x fun x =>
          force (Nat.shiftRight w (Nat.add 3 (Nat.mul 2 N))) fun w => fgo n t N P m w (x :: F) f
    | _ => false := rfl

theorem fgo_sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) (N P : ℕ) (f : ℕ → List ℕ → Bool) :
    ∀ m w F, Facts G F → fgo n t N P m w F f = true → ∃ w F, Facts G F ∧ f w F = true := by
  intro m
  induction m with
  | zero => intro w F hF h; exact ⟨w, F, hF, h⟩
  | succ m ih =>
    intro w F hF h
    have hS := eqE_sem hn W hE (Nat.mod w 16384)
    rw [fgo_succ] at h
    split at h
    · rename_i a b e
      obtain ⟨h1, h2⟩ := hS _ e
      simp only [force_eq] at h
      have ga := h2 a (by simp); have gb := h2 b (by simp)
      exact ih _ _ (hF.cons (opp_val ga gb (sg_two (val_mk ga).1 (by simpa using h1)))) h
    · rename_i a b d e
      obtain ⟨h1, h2⟩ := hS _ e
      simp only [force_eq] at h
      obtain ⟨x, hx, h⟩ := three_sound hF (h2 a (by simp)) (h2 b (by simp)) (h2 d (by simp)) (by simpa using h1) h
      exact ih _ _ (hF.cons hx) h
    · rename_i a b d e' e
      obtain ⟨h1, h2⟩ := hS _ e
      simp only [force_eq] at h
      obtain ⟨x, hx, h⟩ := four_sound hF (h2 a (by simp)) (h2 b (by simp)) (h2 d (by simp)) (h2 e' (by simp)) (by simpa using h1) h
      exact ih _ _ (hF.cons hx) h
    · simp at h

lemma sgo_succ (N P V m w L l R r : ℕ) (F : List ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : sgo n t N P V F (m + 1) w L l R r f =
    match eqE n t (Nat.mod w 16384) with
    | some [a, b, d] => force (Nat.shiftRight w 14) fun w =>
        lone3 F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 6) P) a b d (Nat.mod (Nat.shiftRight w 3) 8) fun p q =>
          force (Nat.shiftRight w (Nat.add 6 N)) fun w => force (Nat.mod w (Nat.pow 2 V)) fun k =>
            @Bool.rec (fun _ => Bool) false
            (force (Nat.add (Nat.mul k (enc p.2)) L) fun L => force (Nat.add (Nat.mul k p.2.length) l) fun l =>
            force (Nat.add (Nat.mul k (enc q.2)) R) fun R => force (Nat.add (Nat.mul k q.2.length) r) fun r =>
              force (Nat.shiftRight w V) fun w => sgo n t N P V F m w L l R r f) (@Bool.rec (fun _ => Bool) true false (Nat.beq k 0))
    | some [a, b, d, e] => force (Nat.shiftRight w 14) fun w =>
        lone4 F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 6) P) (Nat.mod (Nat.shiftRight w (Nat.add 6 N)) P) a b d e
            (Nat.mod (Nat.shiftRight w 3) 8) fun p q =>
          force (Nat.shiftRight w (Nat.add 6 (Nat.mul 2 N))) fun w => force (Nat.mod w (Nat.pow 2 V)) fun k =>
            @Bool.rec (fun _ => Bool) false
            (force (Nat.add (Nat.mul k (enc p.2)) L) fun L => force (Nat.add (Nat.mul k p.2.length) l) fun l =>
            force (Nat.add (Nat.mul k (enc q.2)) R) fun R => force (Nat.add (Nat.mul k q.2.length) r) fun r =>
              force (Nat.shiftRight w V) fun w => sgo n t N P V F m w L l R r f) (@Bool.rec (fun _ => Bool) true false (Nat.beq k 0))
    | _ => false := rfl

/-- After `m` strict inequalities the left total is below the right one (if `m > 0`). -/
theorem sgo_sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) (N P V : ℕ) {F : List ℕ} (hF : Facts G F) (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ m w L l R r x y, Rp G L l x → Rp G R r y → x ≤ y → sgo n t N P V F m w L l R r f = true →
      ∃ w L l R r x y, Rp G L l x ∧ Rp G R r y ∧ x ≤ y ∧ (0 < m → x < y) ∧ f w L l R r = true := by
  intro m
  induction m with
  | zero => intro w L l R r x y h1 h2 h3 h; exact ⟨w, L, l, R, r, x, y, h1, h2, h3, fun h => absurd h (lt_irrefl _), h⟩
  | succ m ih =>
    -- once `x < y`, this stays
    have ih' : ∀ w L l R r x y, Rp G L l x → Rp G R r y → x < y → sgo n t N P V F m w L l R r f = true →
        ∃ w L l R r x y, Rp G L l x ∧ Rp G R r y ∧ x ≤ y ∧ (0 < m + 1 → x < y) ∧ f w L l R r = true := by
      clear ih
      induction m with
      | zero => intro w L l R r x y h1 h2 h3 h; exact ⟨w, L, l, R, r, x, y, h1, h2, h3.le, fun _ => h3, h⟩
      | succ m ih =>
        intro w L l R r x y h1 h2 h3 h
        have hS := eqE_sem hn W hE (Nat.mod w 16384)
        rw [sgo_succ] at h
        have key : ∀ {p q : Tm} {k w' : ℕ}, Big G p q →
            sgo n t N P V F m w' (Nat.add (Nat.mul k (enc p.2)) L) (Nat.add (Nat.mul k p.2.length) l) (Nat.add (Nat.mul k (enc q.2)) R)
              (Nat.add (Nat.mul k q.2.length) r) f = true →
            ∃ w L l R r x y, Rp G L l x ∧ Rp G R r y ∧ x ≤ y ∧ (0 < m + 1 + 1 → x < y) ∧ f w L l R r = true := by
          intro p q k w' hb h
          obtain ⟨w, L, l, R, r, x, y, a1, a2, a3, a4, a5⟩ := ih _ _ _ _ _ _ _ (h1.add k p.2) (h2.add k q.2)
            (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith [hb.2.2]) h
          exact ⟨w, L, l, R, r, x, y, a1, a2, a3, fun _ => a4 (Nat.succ_pos _), a5⟩
        split at h
        · rename_i a b d e
          obtain ⟨h4, h5⟩ := hS _ e
          simp only [force_eq] at h
          obtain ⟨p, q, hb, h⟩ := lone3_sound hF (h5 a (by simp)) (h5 b (by simp)) (h5 d (by simp)) (by simpa using h4) h
          rw [band] at h
          exact key hb h.2
        · rename_i a b d e' e
          obtain ⟨h4, h5⟩ := hS _ e
          simp only [force_eq] at h
          obtain ⟨p, q, hb, h⟩ := lone4_sound hF (h5 a (by simp)) (h5 b (by simp)) (h5 d (by simp)) (h5 e' (by simp)) (by simpa using h4) h
          rw [band] at h
          exact key hb h.2
        · simp at h
    intro w L l R r x y h1 h2 h3 h
    have hS := eqE_sem hn W hE (Nat.mod w 16384)
    rw [sgo_succ] at h
    have key : ∀ {p q : Tm} {k w' : ℕ}, Big G p q → k ≠ 0 →
        sgo n t N P V F m w' (Nat.add (Nat.mul k (enc p.2)) L) (Nat.add (Nat.mul k p.2.length) l) (Nat.add (Nat.mul k (enc q.2)) R)
          (Nat.add (Nat.mul k q.2.length) r) f = true →
        ∃ w L l R r x y, Rp G L l x ∧ Rp G R r y ∧ x ≤ y ∧ (0 < m + 1 → x < y) ∧ f w L l R r = true := by
      intro p q k w' hb hk h
      exact ih' _ _ _ _ _ _ _ (h1.add k p.2) (h2.add k q.2)
        (by have : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk); nlinarith [hb.2.2]) h
    split at h
    · rename_i a b d e
      obtain ⟨h4, h5⟩ := hS _ e
      simp only [force_eq] at h
      obtain ⟨p, q, hb, h⟩ := lone3_sound hF (h5 a (by simp)) (h5 b (by simp)) (h5 d (by simp)) (by simpa using h4) h
      rw [band, bne'] at h
      exact key hb h.1 h.2
    · rename_i a b d e' e
      obtain ⟨h4, h5⟩ := hS _ e
      simp only [force_eq] at h
      obtain ⟨p, q, hb, h⟩ := lone4_sound hF (h5 a (by simp)) (h5 b (by simp)) (h5 d (by simp)) (h5 e' (by simp)) (by simpa using h4) h
      rw [band, bne'] at h
      exact key hb h.1 h.2
    · simp at h

/-- Equations with two terms add the same to both sides. -/
theorem ego_diff (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) (V : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ m w L l R r x y, Rp G L l x → Rp G R r y → ego n t V m w L l R r f = true →
      ∃ L l R r c, Rp G L l (x + c) ∧ Rp G R r (y + c) ∧ f L l R r = true := by
  intro m
  induction m with
  | zero => intro w L l R r x y h1 h2 h; exact ⟨L, l, R, r, 0, by simpa using h1, by simpa using h2, h⟩
  | succ m ih =>
    intro w L l R r x y h1 h2 h
    have hS := eqE_sem hn W hE (Nat.mod w 16384)
    rw [ego_succ] at h
    split at h
    · rename_i a b e
      obtain ⟨h3, h4⟩ := hS _ e
      have hab : tot G a.2 = tot G b.2 := by
        rw [tot_cost (h4 a (by simp)), tot_cost (h4 b (by simp))]; exact cost_eq (by simpa using h3)
      simp only [force_eq, brec (α := Bool)] at h
      have fin : ∀ {k : ℕ}, (∃ L l R r c, Rp G L l ((k : ℝ) * tot G a.2 + x + c) ∧ Rp G R r ((k : ℝ) * tot G a.2 + y + c) ∧ f L l R r = true) →
          ∃ L l R r c, Rp G L l (x + c) ∧ Rp G R r (y + c) ∧ f L l R r = true := by
        rintro k ⟨L, l, R, r, c, a1, a2, a3⟩
        exact ⟨L, l, R, r, k * tot G a.2 + c, by rw [show x + (k * tot G a.2 + c) = k * tot G a.2 + x + c by ring]; exact a1,
          by rw [show y + (k * tot G a.2 + c) = k * tot G a.2 + y + c by ring]; exact a2, a3⟩
      split_ifs at h
      · exact fin (ih _ _ _ _ _ _ _ (h1.add _ a.2) (by rw [hab]; exact h2.add _ b.2) h)
      · exact fin (ih _ _ _ _ _ _ _ (by rw [hab]; exact h1.add _ b.2) (h2.add _ a.2) h)
    · simp at h

/-- **Strict certificates are sound.** -/
theorem strictOK_sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) {w : ℕ} (h : strictOK n t w = true) : False := by
  unfold strictOK strictOK.ego' at h
  simp only [force_eq] at h
  obtain ⟨w, F, hF, h⟩ := fgo_sound hn W hE _ _ _ _ _ [] (fun f hf => by simp at hf) h
  obtain ⟨v, L, l, R, r, x, y, hL, hR, hxy, hs, h⟩ := sgo_sound hn W hE _ _ _ hF _ _ _ _ _ _ _ 0 0 Rp.nil Rp.nil le_rfl h
  obtain ⟨v, S, s, z, hS, hz, h⟩ := pgo_sound' hn W hE _ _ _ _ _ _ 0 Rp.nil ⟨le_rfl, fun h => by simp at h⟩ h
  obtain ⟨L, l, R, r, c, hL, hR, h⟩ := ego_diff hn W hE _ _ _ _ _ _ _ _ x y hL hR h
  simp only [band, bor, beq_iff, blt_iff] at h
  obtain ⟨e, h3, h4, h5⟩ := h
  obtain ⟨A, rfl, rfl, rfl⟩ := hS
  obtain ⟨B, rfl, rfl, hB⟩ := hL
  obtain ⟨C, rfl, rfl, hC⟩ := hR
  have hp : B.Perm (A ++ C) := SevenFrames.enc_perm (by norm_num; exact h4) (by rw [List.length_append]; norm_num; exact h5)
    (by rw [SevenFrames.enc_app]; exact e)
  have : tot G B = tot G (A ++ C) := (hp.map _).sum_eq
  rw [tot_app] at this
  rcases h3 with h3 | h3
  · have := hz.2 h3; linarith
  · have := hs h3; have := hz.1; linarith
where
  /-- `pgo_sound` with `0 ≤ x` as well. -/
  pgo_sound' (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) (V : ℕ) (f : ℕ → ℕ → ℕ → Bool) (m w L l : ℕ) (x : ℝ) (h1 : Rp G L l x)
      (h2 : 0 ≤ x ∧ (0 < l → 0 < x)) (h : pgo n t V m w L l f = true) :
      ∃ w L l x, Rp G L l x ∧ (0 ≤ x ∧ (0 < l → 0 < x)) ∧ f w L l = true := by
    obtain ⟨w, L, l, x, a1, a2, a3⟩ := pgo_sound hn W hE V f m w L l x h1 h2 h
    refine ⟨w, L, l, x, a1, ⟨?_, a2⟩, a3⟩
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · obtain ⟨M, -, h5, h6⟩ := a1
      rw [h0, List.length_eq_zero_iff] at h5
      subst h5; rw [← h6]; simp [tot]
    · exact (a2 h0).le

end EightPattern
