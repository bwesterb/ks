import AlmostAllContacts.Terms
import SevenFrames.Logs

/-!
# The certificates are sound

`xgo_sound`: signs; `log_sound`: logarithms; `certOK_sound`: all four kinds.
-/

namespace AlmostAllContacts
open SevenFrames (bs st ry rot enc cost cost_mul cost_neg cost_eq cost_pos cost_one)
open Finset

variable {n t : ℕ} {G : ℕ → ℕ → ℝ} {sl : ℕ → ℕ → ℕ}

/-! ### Signs -/

noncomputable def sg (r : ℝ) : ZMod 2 := if r < 0 then 1 else 0

lemma sg_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : sg (r * s) = sg r + sg s := by
  unfold sg
  rcases lt_or_gt_of_ne hr with h | h <;> rcases lt_or_gt_of_ne hs with h' | h'
  · rw [ite_eq_right (by nlinarith [mul_pos_of_neg_of_neg h h']), ite_eq_left h, ite_eq_left h']; decide
  · rw [ite_eq_left (mul_neg_of_neg_of_pos h h'), ite_eq_left h, ite_eq_right h'.le.not_gt]; decide
  · rw [ite_eq_left (mul_neg_of_pos_of_neg h h'), ite_eq_right h.le.not_gt, ite_eq_left h']; decide
  · rw [ite_eq_right (mul_pos h h').le.not_gt, ite_eq_right h.le.not_gt, ite_eq_right h'.le.not_gt]; decide

/-- Two terms with the sum 0 have different signs. -/
lemma sg_two {a b : ℝ} (ha : a ≠ 0) (h : a + b = 0) : sg a + sg b + 1 = 0 := by
  have : b = -a := by linarith
  subst this
  unfold sg
  rcases lt_or_gt_of_ne ha with h | h
  · rw [ite_eq_left h, ite_eq_right (by linarith)]; decide
  · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; decide

/-- Terms of the same sign can be added. -/
lemma sg_add {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : sg a = sg b) : a + b ≠ 0 ∧ sg (a + b) = sg a := by
  unfold sg at *
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · rw [ite_eq_left h1, ite_eq_left (by linarith)]; exact ⟨by linarith, rfl⟩
  · rw [ite_eq_left h1, ite_eq_right (by linarith)] at h; exact absurd h (by decide)
  · rw [ite_eq_right (by linarith), ite_eq_left h2] at h; exact absurd h (by decide)
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; exact ⟨by linarith, rfl⟩

/-- Bit 0 counts 1, bit `d + 1` the sign of entry `d`. -/
noncomputable def sb (G : ℕ → ℕ → ℝ) : ℕ → ZMod 2
  | 0 => 1
  | d + 1 => sg (gv G d)

noncomputable def val (G : ℕ → ℕ → ℝ) (m : ℕ) : ZMod 2 := ∑ i ∈ range 730, if m.testBit i = true then sb G i else 0

lemma z2 (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma val_xor (a b : ℕ) : val G (Nat.xor a b) = val G a + val G b := by
  unfold val
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
  rw [this]
  cases a.testBit i <;> cases b.testBit i <;> simp [z2]

lemma val_zero : val G 0 = 0 := by simp [val]
lemma val_one : val G 1 = 1 := by
  unfold val
  rw [sum_eq_single_of_mem 0 (mem_range.2 (by norm_num))]
  · rw [ite_eq_left (by decide)]; rfl
  · intro i _ hi
    have : Nat.testBit 1 i = false := by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [Ne.symm hi]
    simp [this]
lemma val_bit {d : ℕ} (hd : d < 729) : val G (Nat.shiftLeft 1 (Nat.succ d)) = sg (gv G d) := by
  have e : Nat.shiftLeft 1 (Nat.succ d) = 2 ^ (d + 1) := Nat.one_shiftLeft (d + 1)
  unfold val
  rw [e, sum_eq_single_of_mem (d + 1) (mem_range.2 (by omega))]
  · rw [ite_eq_left (by rw [Nat.testBit_two_pow]; simp)]; rfl
  · intro i _ hi
    rw [Nat.testBit_two_pow]; simp [Ne.symm hi]

lemma val_mk {τ : Tm} (h : Good G τ) : tv G τ ≠ 0 ∧ val G (mk τ) = sg (tv G τ) := by
  obtain ⟨s, l⟩ := τ
  have key : ∀ l : List ℕ, (∀ d ∈ l, gv G d ≠ 0 ∧ d < 729) → (l.map (gv G)).prod ≠ 0 ∧ val G (mkL l) = sg (l.map (gv G)).prod := by
    intro l
    induction l with
    | nil => intro _; simp [mkL, val_zero, sg]; 
    | cons d l ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih fun d h => hd d (List.mem_cons_of_mem _ h)
      obtain ⟨h3, h4⟩ := hd d (List.mem_cons_self ..)
      refine ⟨by simp only [List.map_cons, List.prod_cons]; exact mul_ne_zero h3 h1, ?_⟩
      show val G (Nat.xor _ _) = _
      rw [val_xor, val_bit h4, h2, List.map_cons, List.prod_cons, sg_mul h3 h1]
  obtain ⟨h1, h2⟩ := key l h
  unfold mk tv
  simp only
  cases s
  · refine ⟨by simpa using h1, ?_⟩
    show val G (Nat.xor 0 (mkL l)) = _
    rw [val_xor, val_zero, h2]; simp
  · refine ⟨by simpa using h1, ?_⟩
    show val G (Nat.xor 1 (mkL l)) = _
    rw [val_xor, val_one, h2]
    simp only [if_true]
    rw [sg_mul (by norm_num) h1]
    rw [show sg (-1) = 1 from by unfold sg; rw [ite_eq_left (by norm_num)]]

/-- All facts in the list hold. -/
def Facts (G : ℕ → ℕ → ℝ) (F : List ℕ) : Prop := ∀ f ∈ F, val G f = 0

lemma comb_val : ∀ (F : List ℕ), Facts G F → ∀ k, val G (comb F k) = 0
  | [], _, k => val_zero
  | f :: F, h, k => by
    have ih := comb_val F fun f hf => h f (List.mem_cons_of_mem _ hf)
    cases k with
    | zero => exact val_zero
    | succ k =>
      show val G (@Bool.rec (fun _ => ℕ) _ _ _) = 0
      rw [brec]
      split
      · rw [val_xor, ih, h f (List.mem_cons_self ..), add_zero]
      · exact ih _

lemma eqv_sound {F : List ℕ} (h : Facts G F) {k : ℕ} {p q : Tm} (hp : Good G p) (hq : Good G q) (he : eqv F k p q = true) :
    sg (tv G p) = sg (tv G q) := by
  unfold eqv at he
  rw [beq_iff] at he
  have h1 := comb_val F h k
  rw [he, val_xor, (val_mk hp).2, (val_mk hq).2] at h1
  generalize sg (tv G p) = a at *; generalize sg (tv G q) = b at *
  revert a b; decide

lemma opp_val {p q : Tm} (hp : Good G p) (hq : Good G q) (h : sg (tv G p) + sg (tv G q) + 1 = 0) : val G (opp p q) = 0 := by
  unfold opp; rw [val_xor, val_xor, (val_mk hp).2, (val_mk hq).2, val_one, h]

/-- One term against two of the same sign. -/
lemma three_val {o p q : Tm} (ho : Good G o) (hp : Good G p) (hq : Good G q) (h : sg (tv G p) = sg (tv G q)) (hs : tv G o + (tv G p + tv G q) = 0) :
    val G (opp o p) = 0 := by
  have h1 := sg_add (val_mk hp).1 (val_mk hq).1 h
  exact opp_val ho hp (by rw [← h1.2]; exact sg_two (val_mk ho).1 hs)

/-- One against three. -/
lemma four_val {o p q r : Tm} (ho : Good G o) (hp : Good G p) (hq : Good G q) (hr : Good G r) (h : sg (tv G p) = sg (tv G q))
    (h' : sg (tv G p) = sg (tv G r)) (hs : tv G o + (tv G p + tv G q + tv G r) = 0) : val G (opp o p) = 0 := by
  have h1 := sg_add (val_mk hp).1 (val_mk hq).1 h
  have h2 := sg_add h1.1 (val_mk hr).1 (h1.2.trans h')
  exact opp_val ho hp (by rw [← h1.2, ← h2.2]; exact sg_two (val_mk ho).1 hs)

/-- Two against two. -/
lemma pair_val {o p q r : Tm} (ho : Good G o) (hp : Good G p) (hq : Good G q) (hr : Good G r) (h : sg (tv G o) = sg (tv G p))
    (h' : sg (tv G q) = sg (tv G r)) (hs : tv G o + tv G p + (tv G q + tv G r) = 0) : val G (opp o q) = 0 := by
  have h1 := sg_add (val_mk ho).1 (val_mk hp).1 h
  have h2 := sg_add (val_mk hq).1 (val_mk hr).1 h'
  exact opp_val ho hq (by rw [← h1.2, ← h2.2]; exact sg_two h1.1 hs)

lemma three_sound {F : List ℕ} (h : Facts G F) {c k : ℕ} {a b d : Tm} (ha : Good G a) (hb : Good G b) (hd : Good G d)
    (hs : tv G a + (tv G b + tv G d) = 0) {f : ℕ → Bool} (hf : three F c k a b d f = true) : ∃ m, val G m = 0 ∧ f m = true := by
  unfold three at hf
  simp only [brec (α := Bool), Bool.if_false_right] at hf
  split_ifs at hf
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  · exact ⟨_, three_val ha hb hd (eqv_sound h hb hd (by tauto)) (by linarith), by tauto⟩
  · exact ⟨_, three_val hb ha hd (eqv_sound h ha hd (by tauto)) (by linarith), by tauto⟩
  · exact ⟨_, three_val hd ha hb (eqv_sound h ha hb (by tauto)) (by linarith), by tauto⟩

lemma four_sound {F : List ℕ} (h : Facts G F) {c k l : ℕ} {a b d e : Tm} (ha : Good G a) (hb : Good G b) (hd : Good G d) (he : Good G e)
    (hs : tv G a + (tv G b + (tv G d + tv G e)) = 0) {f : ℕ → Bool} (hf : four F c k l a b d e f = true) :
    ∃ m, val G m = 0 ∧ f m = true := by
  unfold four at hf
  simp only [brec (α := Bool), Bool.if_false_right] at hf
  split_ifs at hf
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  · exact ⟨_, four_val ha hb hd he (eqv_sound h hb hd (by tauto)) (eqv_sound h hb he (by tauto)) (by linarith), by tauto⟩
  · exact ⟨_, four_val hb ha hd he (eqv_sound h ha hd (by tauto)) (eqv_sound h ha he (by tauto)) (by linarith), by tauto⟩
  · exact ⟨_, four_val hd ha hb he (eqv_sound h ha hb (by tauto)) (eqv_sound h ha he (by tauto)) (by linarith), by tauto⟩
  · exact ⟨_, four_val he ha hb hd (eqv_sound h ha hb (by tauto)) (eqv_sound h ha hd (by tauto)) (by linarith), by tauto⟩
  · exact ⟨_, pair_val ha hb hd he (eqv_sound h ha hb (by tauto)) (eqv_sound h hd he (by tauto)) (by linarith), by tauto⟩
  · exact ⟨_, pair_val ha hd hb he (eqv_sound h ha hd (by tauto)) (eqv_sound h hb he (by tauto)) (by linarith), by tauto⟩
  · exact ⟨_, pair_val ha he hb hd (eqv_sound h ha he (by tauto)) (eqv_sound h hb hd (by tauto)) (by linarith), by tauto⟩

lemma xgo_succ (N P k m w : ℕ) (F : List ℕ) : xgo n t N P k (m + 1) w F =
    match eqE n t (Nat.mod w 16384) with
    | some [a, b] => force (Nat.shiftRight w 14) fun w => force (opp a b) fun f => xgo n t N P k m w (f :: F)
    | some [a, b, d] => force (Nat.shiftRight w 14) fun w =>
        three F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 3) P) a b d fun f => force f fun f =>
          force (Nat.shiftRight w (Nat.add 3 N)) fun w => xgo n t N P k m w (f :: F)
    | some [a, b, d, e] => force (Nat.shiftRight w 14) fun w =>
        four F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 3) P) (Nat.mod (Nat.shiftRight w (Nat.add 3 N)) P) a b d e fun f => force f fun f =>
          force (Nat.shiftRight w (Nat.add 3 (Nat.mul 2 N))) fun w => xgo n t N P k m w (f :: F)
    | _ => false := rfl

lemma Facts.cons {F : List ℕ} (h : Facts G F) {m : ℕ} (hm : val G m = 0) : Facts G (m :: F) := by
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact hm
  · exact h f hf

/-- **A certificate of signs is a contradiction.** -/
theorem xgo_sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) (N P k : ℕ) :
    ∀ m w F, Facts G F → xgo n t N P k m w F = true → False := by
  intro m
  induction m with
  | zero =>
    intro w F hF h
    have h1 := comb_val F hF k
    have h2 : Nat.beq (comb F k) 1 = true := h
    rw [beq_iff.1 h2, val_one] at h1
    exact absurd h1 (by decide)
  | succ m ih =>
    intro w F hF h
    have hS := eqE_sem hn W hE (Nat.mod w 16384)
    rw [xgo_succ] at h
    split at h
    · rename_i a b e
      obtain ⟨h1, h2⟩ := hS _ e
      simp only [force_eq] at h
      have ga := h2 a (by simp); have gb := h2 b (by simp)
      exact ih _ _ (hF.cons (opp_val ga gb (sg_two (val_mk ga).1 (by simpa using h1)))) h
    · rename_i a b d e
      obtain ⟨h1, h2⟩ := hS _ e
      simp only [force_eq] at h
      obtain ⟨f, hf, h⟩ := three_sound hF (h2 a (by simp)) (h2 b (by simp)) (h2 d (by simp)) (by simpa using h1) h
      exact ih _ _ (hF.cons hf) h
    · rename_i a b d e' e
      obtain ⟨h1, h2⟩ := hS _ e
      simp only [force_eq] at h
      obtain ⟨f, hf, h⟩ := four_sound hF (h2 a (by simp)) (h2 b (by simp)) (h2 d (by simp)) (h2 e' (by simp)) (by simpa using h1) h
      exact ih _ _ (hF.cons hf) h
    · simp at h

/-! ### Logarithms -/

noncomputable def tot (G : ℕ → ℕ → ℝ) (l : List ℕ) : ℝ := (l.map fun d => cost (gv G d)).sum

lemma tot_app (l m : List ℕ) : tot G (l ++ m) = tot G l + tot G m := by simp [tot]
lemma tot_rep (k : ℕ) (l : List ℕ) : tot G (SevenFrames.rep k l) = k * tot G l := by
  induction k with
  | zero => simp [SevenFrames.rep, tot]
  | succ k ih =>
    show tot G (l ++ SevenFrames.rep k l) = _
    rw [tot_app, ih]; push_cast; ring

lemma tot_cost {τ : Tm} (h : Good G τ) : tot G τ.2 = cost (tv G τ) := by
  obtain ⟨s, l⟩ := τ
  have key : ∀ l : List ℕ, (∀ d ∈ l, gv G d ≠ 0 ∧ d < 729) → (l.map (gv G)).prod ≠ 0 ∧ tot G l = cost (l.map (gv G)).prod := by
    intro l
    induction l with
    | nil => intro _; simp [tot, cost_one]
    | cons d l ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih fun d h => hd d (List.mem_cons_of_mem _ h)
      obtain ⟨h3, h4⟩ := hd d (List.mem_cons_self ..)
      refine ⟨by simp only [List.map_cons, List.prod_cons]; exact mul_ne_zero h3 h1, ?_⟩
      rw [List.map_cons, List.prod_cons, cost_mul h3 h1, ← h2]; simp [tot]
  rw [(key l h).2]
  unfold tv
  cases s <;> simp [cost_neg]

/-- `L`, `l` are the number and the length of a list with the total `r`. -/
def Rp (G : ℕ → ℕ → ℝ) (L l : ℕ) (r : ℝ) : Prop := ∃ M : List ℕ, enc M = L ∧ M.length = l ∧ tot G M = r

lemma Rp.nil : Rp G 0 0 0 := ⟨[], rfl, rfl, by simp [tot]⟩
lemma Rp.add {L l : ℕ} {r : ℝ} (h : Rp G L l r) (k : ℕ) (m : List ℕ) :
    Rp G (Nat.add (Nat.mul k (enc m)) L) (Nat.add (Nat.mul k m.length) l) (k * tot G m + r) := by
  obtain ⟨M, rfl, rfl, rfl⟩ := h
  exact ⟨SevenFrames.rep k m ++ M, SevenFrames.enc_rep .., SevenFrames.length_rep .., by rw [tot_app, tot_rep]⟩

lemma ego_succ (V m w L l R r : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) : ego n t V (m + 1) w L l R r f =
    match eqE n t (Nat.mod w 16384) with
    | some [a, b] => force (Nat.mod (Nat.shiftRight w 15) (Nat.pow 2 V)) fun k =>
        @Bool.rec (fun _ => Bool)
          (force (Nat.add (Nat.mul k (enc b.2)) L) fun L => force (Nat.add (Nat.mul k b.2.length) l) fun l =>
          force (Nat.add (Nat.mul k (enc a.2)) R) fun R => force (Nat.add (Nat.mul k a.2.length) r) fun r =>
            force (Nat.shiftRight w (Nat.add 15 V)) fun w => ego n t V m w L l R r f)
          (force (Nat.add (Nat.mul k (enc a.2)) L) fun L => force (Nat.add (Nat.mul k a.2.length) l) fun l =>
          force (Nat.add (Nat.mul k (enc b.2)) R) fun R => force (Nat.add (Nat.mul k b.2.length) r) fun r =>
            force (Nat.shiftRight w (Nat.add 15 V)) fun w => ego n t V m w L l R r f)
          (Nat.beq (Nat.mod (Nat.shiftRight w 14) 2) 1)
    | _ => false := rfl

theorem ego_sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) (V : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ m w L l R r x, Rp G L l x → Rp G R r x → ego n t V m w L l R r f = true →
      ∃ L l R r x, Rp G L l x ∧ Rp G R r x ∧ f L l R r = true := by
  intro m
  induction m with
  | zero => intro w L l R r x h1 h2 h; exact ⟨L, l, R, r, x, h1, h2, h⟩
  | succ m ih =>
    intro w L l R r x h1 h2 h
    have hS := eqE_sem hn W hE (Nat.mod w 16384)
    rw [ego_succ] at h
    split at h
    · rename_i a b e
      obtain ⟨h3, h4⟩ := hS _ e
      have hab : tot G a.2 = tot G b.2 := by
        rw [tot_cost (h4 a (by simp)), tot_cost (h4 b (by simp))]; exact cost_eq (by simpa using h3)
      simp only [force_eq, brec (α := Bool)] at h
      split_ifs at h
      · exact ih _ _ _ _ _ _ (h1.add _ _) (by rw [hab]; exact h2.add _ _) h
      · exact ih _ _ _ _ _ _ (h1.add _ _) (by rw [← hab]; exact h2.add _ _) h
    · simp at h

lemma pgo_succ (V m w L l : ℕ) (f : ℕ → ℕ → ℕ → Bool) : pgo n t V (m + 1) w L l f =
    @Bool.rec (fun _ => Bool) false
      (force (Nat.mod (Nat.shiftRight w 10) (Nat.pow 2 V)) fun k =>
        force (Nat.add (Nat.mul k (Nat.shiftLeft 1 (Nat.mul 20 (idn (Nat.mod w 32) (Nat.mod (Nat.shiftRight w 5) 32))))) L) fun L =>
          force (Nat.add k l) fun l => force (Nat.shiftRight w (Nat.add 10 V)) fun w => pgo n t V m w L l f)
      (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false
          (nzB t (Nat.mod w 32) (Nat.mod (Nat.shiftRight w 5) 32))
          (@Bool.rec (fun _ => Bool) true false (Nat.beq (bs (Nat.mod w 32)) (bs (Nat.mod (Nat.shiftRight w 5) 32)))))
        (Nat.blt (Nat.mod (Nat.shiftRight w 5) 32) (Nat.mul 3 n))) (Nat.blt (Nat.mod w 32) (Nat.mul 3 n))) := rfl

theorem pgo_sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) (V : ℕ) (f : ℕ → ℕ → ℕ → Bool) :
    ∀ m w L l x, Rp G L l x → (0 ≤ x ∧ (0 < l → 0 < x)) → pgo n t V m w L l f = true →
      ∃ w L l x, Rp G L l x ∧ (0 < l → 0 < x) ∧ f w L l = true := by
  intro m
  induction m with
  | zero => intro w L l x h1 h2 h; exact ⟨w, L, l, x, h1, h2.2, h⟩
  | succ m ih =>
    intro w L l x h1 h2 h
    rw [pgo_succ] at h
    simp only [force_eq] at h
    rw [brec] at h
    split_ifs at h with hc
    simp only [band, blt_iff, bne'] at hc
    obtain ⟨hx, hy, hb, hz⟩ := hc
    generalize Nat.mod w 32 = p at *
    generalize Nat.mod (Nat.shiftRight w 5) 32 = q at *
    have hx' : p < 3 * n := hx
    have hy' : q < 3 * n := hy
    have hp : bs p < n := by show p / 3 < n; omega
    have hq : bs q < n := by show q / 3 < n; omega
    have e1 : ry (bs p) (st p) = p := SevenFrames.ray p
    have e2 : ry (bs q) (st q) = q := SevenFrames.ray q
    have hne : G p q ≠ 0 := by
      have h5 := en_spec W hE hp hq hb (SevenFrames.st_lt p) (SevenFrames.st_lt q) false true false
      rw [e1, e2] at h5
      unfold nzB at hz
      rcases h5 with h5 | h5 | h5
      · rw [hz] at h5; simp at h5
      · exact h5.2
      · rw [hz] at h5; simp at h5
    have hpos := cost_pos hne (W.small p q hx' hy' hb)
    have hg := (gv_idn W (by omega : p < 27) (by omega : q < 27)).1
    have key := h1.add (Nat.mod (Nat.shiftRight w 10) (Nat.pow 2 V)) [idn p q]
    have he : enc [idn p q] = Nat.shiftLeft 1 (Nat.mul 20 (idn p q)) := by simp [enc]
    have ht : tot G [idn p q] = cost (G p q) := by simp [tot, hg]
    rw [he, ht] at key
    simp only [List.length_singleton] at key
    generalize Nat.mod (Nat.shiftRight w 10) (Nat.pow 2 V) = k at *
    have e3 : Nat.add (Nat.mul k 1) l = Nat.add k l := by show k * 1 + l = k + l; ring
    rw [e3] at key
    refine ih _ _ _ _ key ⟨by have := h2.1; positivity, fun hl => ?_⟩ h
    have hl' : 0 < k + l := hl
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; have := h2.2 (by omega); simpa using this
    · have : (0 : ℝ) < k := by exact_mod_cast hk
      have := h2.1; positivity

/-! ### All certificates -/

lemma sld_iff {d : ℕ} : sld d = true ↔ d ≠ 0 ∧ d < 4 := by unfold sld; rw [band, bne', blt_iff]

theorem triOK_sound (W : World n G sl) (hE : Ext n t sl) {i j k : ℕ} (h : triOK n t i j k = true) : False := by
  unfold triOK at h
  simp only [band, blt_iff, bne', beq_iff, sld_iff] at h
  obtain ⟨hi, hj, hk, hij, hik, hjk, h1, h2, h3, h4⟩ := h
  have a1 := hE i j hi hj hij
  have a2 := hE i k hi hk hik
  have a3 := hE j i hj hi hij.symm
  have a4 := hE j k hj hk hjk
  exact W.tri i j k hi hj hk hij hik hjk (by omega) (by omega) (by omega) ⟨by omega, by omega⟩

theorem quadOK_sound (W : World n G sl) (hE : Ext n t sl) {i j k l : ℕ} (h : quadOK n t i j k l = true) : False := by
  unfold quadOK at h
  simp only [band, blt_iff, bne', beq_iff, sld_iff] at h
  obtain ⟨hi, hj, hk, hl, hij, hjk, hkl, hli, hik, hjl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have a1 := hE i j hi hj hij
  have a2 := hE i l hi hl hli.symm
  have a3 := hE j i hj hi hij.symm
  have a4 := hE j k hj hk hjk
  have a5 := hE k j hk hj hjk.symm
  have a6 := hE k l hk hl hkl
  have a7 := hE l k hl hk hkl.symm
  have a8 := hE l i hl hi hli
  exact W.quad i j k l hi hj hk hl hij hjk hkl hli hik hjl (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega, by omega⟩

/-- **Certificates are sound.** -/
theorem certOK_sound (hn : n ≤ 9) (W : World n G sl) (hE : Ext n t sl) {w : ℕ} (h : certOK n t w = true) : False := by
  unfold certOK at h
  rw [brec] at h
  split_ifs at h with h1
  · simp only [force_eq] at h
    exact xgo_sound hn W hE _ _ _ _ _ [] (fun f hf => by simp at hf) h
  · rw [brec] at h
    split_ifs at h with h2
    · simp only [force_eq] at h
      obtain ⟨v, S, s, x, hS, hx, h⟩ := pgo_sound hn W hE _ _ _ _ _ _ 0 Rp.nil ⟨le_rfl, fun h => by simp at h⟩ h
      obtain ⟨L, l, R, r, y, hL, hR, h⟩ := ego_sound hn W hE _ _ _ _ _ _ _ _ 0 Rp.nil Rp.nil h
      simp only [band, beq_iff, blt_iff] at h
      obtain ⟨e, h3, h4, h5⟩ := h
      obtain ⟨A, rfl, rfl, rfl⟩ := hS
      obtain ⟨B, rfl, rfl, hB⟩ := hL
      obtain ⟨C, rfl, rfl, hC⟩ := hR
      have hp : B.Perm (A ++ C) := SevenFrames.enc_perm (by norm_num; exact h4) (by rw [List.length_append]; norm_num; exact h5)
        (by rw [SevenFrames.enc_app]; exact e)
      have : tot G B = tot G (A ++ C) := (hp.map _).sum_eq
      rw [tot_app] at this
      have := hx h3
      linarith
    · rw [brec] at h
      split_ifs at h
      · exact triOK_sound W hE h
      · exact quadOK_sound W hE h

end AlmostAllContacts
