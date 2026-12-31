import FivePrices.Checker

/-!
# The checker is right

Adapted from `AngleTables.Sound` and `ManyMates.Sound`.
-/

namespace FivePrices

open AngleTables

set_option exponentiation.threshold 1000

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
attribute [local irreducible] pk hi31

theorem pk_nought : ∀ N : ℕ, pk N (fun _ => 0) = 0
  | 0 => by rw [pk]
  | N + 1 => by rw [pk_succ, pk_nought N]; norm_num

section Price
variable {D : Dat} {S : Sem} (h : DatOK D S)
include h

theorem fix_eq {l : List ℕ} (hl : ∀ p ∈ l, p ≤ 768) : fixP D l = pk 768 fun j => S.fxl l j := by
  have small : ∀ l : List ℕ, ∀ j : ℤ, S.fxl l j < 8388608 := fun l j => by
    induction l with
    | nil => show 0 < 8388608; norm_num
    | cons p l ih => exact max_lt (h.tT0.lt _) ih
  induction l with
  | nil => exact (pk_nought 768).symm
  | cons p l ih =>
    have ih := ih fun q hq => hl q (by simp [hq])
    show pmax D.H1 (rot D.R D.TZ p) (fixP D l) = _
    rw [ih, h.H1, h.R, h.TZ, h.tT0.rot_eq (by norm_num [BB]) (hl p (by simp)),
      pmax_eq (fun i _ => (h.tT0.lt _).trans (by norm_num)) (fun i _ => (small l _).trans (by norm_num))]
    rfl

theorem gTab_eq {d : ℕ} (hd : d ≤ 768) (v : ℕ) : gTab D d v = pk 768 fun a => S.G D d v a := by
  have b1 : (65536 : ℕ) ≤ BB := by norm_num [BB]
  unfold gTab Sem.G
  rw [h.FT, h.JT, h.JP, h.JQ, h.R, h.tF.low b1, h.tJ.low b1, h.tP.low b1, h.tQ.low b1, h.tF.rot_eq b1 hd, h.tJ.rot_eq b1 hd,
    h.tP.rot_eq b1 hd, h.tQ.rot_eq b1 hd]
  split_ifs <;> simp only [pk_add, pk_mul]

theorem G_lt {d : ℕ} (v : ℕ) (a : ℤ) : S.G D d v a < 400000 := by
  have m := h.mu
  have f1 := h.tF.lt a
  have f2 := h.tF.lt (a - d)
  have j1 := h.tJ.lt a
  have j2 := h.tJ.lt (a - d)
  have p1 := h.tP.lt a
  have p2 := h.tP.lt (a - d)
  have q1 := h.tQ.lt a
  have q2 := h.tQ.lt (a - d)
  unfold Sem.G
  have k1 : D.mul * (S.J a + S.J (a - d)) ≤ 2 * (S.J a + S.J (a - d)) := Nat.mul_le_mul_right _ m
  have k2 : D.mul * (S.P a + S.Q (a - d)) ≤ 2 * (S.P a + S.Q (a - d)) := Nat.mul_le_mul_right _ m
  have k3 : D.mul * (S.Q a + S.P (a - d)) ≤ 2 * (S.Q a + S.P (a - d)) := Nat.mul_le_mul_right _ m
  split_ifs <;> omega

theorem G_per {d : ℕ} (v : ℕ) (a : ℕ) : S.G D d v ((a + 768 : ℕ) : ℤ) = S.G D d v a := by
  have e1 : ((a + 768 : ℕ) : ℤ) = a + 768 := by push_cast; ring
  have e2 : ((a : ℤ) + 768 - d) = a - d + 768 := by ring
  unfold Sem.G
  rw [e1, e2, h.tF.per, h.tF.per, h.tJ.per, h.tJ.per, h.tP.per, h.tP.per, h.tQ.per, h.tQ.per]

/-- What the entry of a class holds. -/
def LevOK (D : Dat) (S : Sem) (d : ℕ) (MV : ℕ → ℕ) (c v : ℕ) (w : List ℕ) : Prop :=
  w.length = 9 ∧ Lev 1536 (fun a => Sfun (S.T c) MV a + 768 * S.G D d v a) w

def ClsOK (D : Dat) (S : Sem) (d : ℕ) (MV : ℕ → ℕ) (c : ℕ) (w : List (List ℕ)) : Prop :=
  ∀ v < 4, LevOK D S d MV c v (w.getD v [])

theorem levels_of {c d : ℕ} (hc : c < D.cls.length) (hd : d ≤ 768) {MV : ℕ → ℕ} (v : ℕ) {g : ℕ → ℕ}
    (hS : ∀ i : ℕ, i < 768 → Sfun (S.T c) MV i ≤ g i ∧ g i < 1800000000) {K : List ℕ → Bool}
    (hk : allLevels D.H2 8 ((pk 768 g + 768 * gTab D d v) * (D.R + 1)) K = true) :
    ∃ l : List ℕ, K l = true ∧ LevOK D S d MV c v l := by
  let f : ℕ → ℕ := fun a => g (a % 768) + 768 * S.G D d v a
  have per : ∀ a, f (768 + a) = f a := fun a => by
    show g ((768 + a) % 768) + 768 * S.G D d v ((768 + a : ℕ) : ℤ) = _
    rw [add_comm 768 a, G_per h, Nat.add_mod_right]
  have small : ∀ i, f i < 2147483648 := fun i => by
    have := (hS (i % 768) (Nat.mod_lt _ (by norm_num))).2
    have := G_lt h (d := d) v i
    show _ + _ < _
    omega
  have e : (pk 768 g + 768 * gTab D d v) * (D.R + 1) = pk 1536 f := by
    rw [gTab_eq h hd, pk_mul, pk_add, h.R, show (1536 : ℕ) = 768 + 768 by norm_num, pk_append]
    have : (pk 768 fun i => f (768 + i)) = pk 768 f := pk_congr fun i _ => per i
    have e2 : pk 768 f = pk 768 fun i => g i + 768 * S.G D d v i := pk_congr fun i hi => by
      show g (i % 768) + _ = _
      rw [Nat.mod_eq_of_lt hi]
    rw [this, e2, mul_add, mul_one, mul_comm (pk 768 _), add_comm]
  rw [e, h.H2] at hk
  obtain ⟨l, k1, k2, k3⟩ := allLevels_sound (by norm_num) (fun i _ => small i) hk
  have low : ∀ a : ℕ, Sfun (S.T c) MV a + 768 * S.G D d v a ≤ f a := fun a => by
    refine Nat.add_le_add_right ?_ _
    have e3 : Sfun (S.T c) MV a = Sfun (S.T c) MV ((a % 768 : ℕ) : ℤ) := by
      conv_lhs => rw [← Nat.mod_add_div a 768]
      induction a / 768 with
      | zero => simp
      | succ k ih => rw [show a % 768 + 768 * (k + 1) = a % 768 + 768 * k + 768 by ring, Sfun_per (h.tT c hc), ih]
    rw [e3]
    exact (hS _ (Nat.mod_lt _ (by norm_num))).1
  exact ⟨l, k1, k2, fun e he a ha i hi => (low _).trans (k3.1 e he a ha i hi), fun a ha => (low _).trans (k3.2 a ha)⟩

theorem clsLoop_sound {mask d : ℕ} (hd : d ≤ 768) {MV : ℕ → ℕ} (hMV : ∀ j < 768, MV j < 2147483648)
    (hMV' : ∀ j < 768, 4194304 ≤ MV j) :
    ∀ (r : List ℕ) (c0 : ℕ) (K : List (List (List ℕ)) → Bool), D.cls.drop c0 = r →
      clsLoop D mask d (pk 768 MV) r K = true → ∃ W : List (List (List ℕ)), K W = true ∧
        ∀ i < r.length, ClsOK D S d MV (c0 + i) (W.getD i [])
  | [], _, K, _, hk => ⟨[], hk, fun i hi => by simp at hi⟩
  | TT :: r, c0, K, hr, hk => by
      have hc : c0 < D.cls.length := by
        by_contra hn
        rw [List.drop_eq_nil_of_le (not_lt.1 hn)] at hr; simp at hr
      have he := h.cls c0 hc
      have h1 : D.cls.getD c0 0 = TT := by
        have := congrArg (fun l => l.getD 0 0) hr
        simpa [List.getD_eq_getElem?_getD] using this
      have h2 : D.cls.drop (c0 + 1) = r := by
        rw [← List.drop_drop, hr]; rfl
      rw [h1] at he
      subst he
      rw [clsLoop, force_eq, force_eq, h.H1, h.R] at hk
      obtain ⟨g, k1, k2⟩ := sfold_sound (h.tT c0 hc) (h.sT c0 hc) hMV hMV' hk
      rw [← h.R] at k1
      obtain ⟨l0, k3, k4⟩ := levels_of h hc hd 0 k2 k1
      obtain ⟨l1, k5, k6⟩ := levels_of h hc hd 1 k2 k3
      have wrap : ∀ w : List (List ℕ), ClsOK D S d MV c0 w →
          clsLoop D mask d (pk 768 MV) r (fun W => K (w :: W)) = true → ∃ W : List (List (List ℕ)), K W = true ∧
            ∀ i < (pk2 (S.T c0) :: r).length, ClsOK D S d MV (c0 + i) (W.getD i []) := by
        intro w a2 a3
        obtain ⟨W, w1, w2⟩ := clsLoop_sound hd hMV hMV' r (c0 + 1) _ h2 a3
        refine ⟨_, w1, fun i hi => ?_⟩
        cases i with
        | zero => exact a2
        | succ i =>
          have := w2 i (by simpa using hi)
          rw [show c0 + 1 + i = c0 + (i + 1) by ring] at this
          simpa using this
      by_cases hb : D.ded = true
      · rw [ite_eq_left hb] at k5
        obtain ⟨l2, m1, m2⟩ := levels_of h hc hd 2 k2 k5
        obtain ⟨l3, m3, m4⟩ := levels_of h hc hd 3 k2 m1
        refine wrap [l0, l1, l2, l3] (fun v hv => ?_) m3
        interval_cases v
        exacts [k4, k6, m2, m4]
      · rw [ite_eq_right hb] at k5
        have hb' : D.ded = false := Bool.eq_false_iff.2 hb
        have e : ∀ v a, S.G D d (v + 2) a = S.G D d v a := fun v a => by
          unfold Sem.G; rw [hb', Bool.false_and, Bool.false_and, Nat.add_mod_right]; rfl
        refine wrap [l0, l1, l0, l1] (fun v hv => ?_) k5
        interval_cases v
        · exact k4
        · exact k6
        · show LevOK D S d MV c0 (0 + 2) l0
          exact ⟨k4.1, by simp only [e 0]; exact k4.2⟩
        · show LevOK D S d MV c0 (1 + 2) l1
          exact ⟨k6.1, by simp only [e 1]; exact k6.2⟩

/-- A valid price for the second base `d`. -/
def DEOK (D : Dat) (S : Sem) (d : ℕ) (x : DE) : Prop :=
  x.1 = d ∧ ∃ v : ℕ → ℕ, ∑ j ∈ range 768, v j + ∑ j ∈ range 768, (S.fxl (fpt D.a D.sd d) j - (S.M d j + v j)) + S.cst D d ≤ x.2.1 ∧
    ∀ c < D.cls.length, ClsOK D S d (fun j => S.M d j + v j) c (x.2.2.getD c [])

theorem mTab_eq {d : ℕ} (hd : d ≤ 768) : mTab D d = pk 768 (S.M d) := by
  have b1 : (8388608 : ℕ) ≤ BB := by norm_num [BB]
  unfold mTab Sem.M
  rw [h.LT, h.R, h.H1, h.tL.low b1, h.tL.rot_eq b1 hd]
  rw [pmin_eq (fun i _ => (h.tL.lt _).trans (by norm_num)) (fun i _ => (h.tL.lt _).trans (by norm_num))]

theorem mkDE_sound {d : ℕ} (hd : d ≤ 192) {b : Box} {mode mask : ℕ} {K : DE → Bool} (hk : mkDE D b mode mask d K = true) :
    ∃ x, K x = true ∧ DEOK D S d x := by
  have b1 : (65536 : ℕ) ≤ BB := by norm_num [BB]
  rw [mkDE, force_eq, force_eq] at hk
  obtain ⟨p, q, hk⟩ := foldv_sound _ _ _ _ hk
  rw [force_eq, force_eq, force_eq] at hk
  generalize (if Nat.beq mode 1 then (p + q) >>> 1 else q) = X at hk
  -- `v` is a vector with small lanes
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℕ → ℕ, X &&& D.K22 = pk 768 v ∧ ∀ i < 768, v i ≤ 4194303 := by
    have hlt : X &&& D.K22 < BB ^ 768 := by
      refine lt_of_le_of_lt Nat.and_le_right ?_
      rw [h.K22]; exact pk_lt fun i _ => by norm_num [BB]
    have e := pk_lanes 768 _ hlt
    have e2 : X &&& D.K22 = pk 768 fun i => lane (X &&& D.K22) i &&& 4194303 := by
      have : (X &&& D.K22) &&& D.K22 = X &&& D.K22 := by rw [Nat.and_assoc, Nat.and_self]
      rw [← pk_land (fun i _ => lane_lt _ _) (fun i _ => by norm_num [BB]), ← e, ← h.K22, this]
    exact ⟨_, e2, fun i _ => Nat.and_le_right⟩
  have hM : ∀ j, S.M d j < 8388608 := fun j => by
    unfold Sem.M; exact (min_le_left _ _).trans_lt (h.tL.lt _)
  have hMV : ∀ j < 768, S.M d j + v j < 2147483648 := fun j hj => by have := hM j; have := hv' j hj; omega
  have hMV' : ∀ j < 768, 4194304 ≤ S.M d j + v j := fun j _ => by
    have : 4194304 ≤ S.M d j := by unfold Sem.M; exact le_min (h.Ll _) (h.Ll _)
    omega
  rw [hv, mTab_eq h (by omega), pk_add] at hk
  obtain ⟨W, w1, w2⟩ := clsLoop_sound h (by omega) hMV hMV' D.cls 0 _ rfl hk
  refine ⟨_, w1, rfl, v, ?_, fun c hc => by simpa using w2 c hc⟩
  have s1 : pk 768 v % 4294967295 = ∑ j ∈ range 768, v j := pk_sum (by
    exact lt_of_le_of_lt (sum_le_card_nsmul _ _ 4194303 fun j hj => hv' j (mem_range.1 hj)) (by simp [BB]))
  have hf : ∀ p ∈ fpt D.a D.sd d, p ≤ 768 := fun p hp => by
    have := h.sd
    unfold fpt at hp
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp <;> split_ifs at hp <;> simp at hp <;> subst hp
    · omega
    · omega
    · have : D.sd = 1 ∨ D.sd = 2 := by omega
      rcases this with e | e <;> rw [e] <;> omega
  have fs : ∀ j : ℤ, S.fxl (fpt D.a D.sd d) j < 8388608 := fun j => by
    generalize fpt D.a D.sd d = l
    induction l with
    | nil => show 0 < 8388608; norm_num
    | cons p l ih => exact max_lt (h.tT0.lt _) ih
  have s2 : psub D.H1 (fixP D (fpt D.a D.sd d)) (pk 768 fun i => S.M d i + v i) % 4294967295 =
      ∑ j ∈ range 768, (S.fxl (fpt D.a D.sd d) j - (S.M d j + v j)) := by
    rw [fix_eq h hf, h.H1, psub_eq (fun i _ => (fs _).trans (by norm_num)) hMV, pk_sum]
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 4194304 fun j hj => by
      have := fs j; have := hMV' j (mem_range.1 hj); omega) ?_
    simp [BB]
  have s3 : constN D d = S.cst D d := by
    unfold constN Sem.cst
    rw [h.JS, h.FT, h.JT, h.tJs.lane_eq b1 (by omega), h.tF.lane_eq b1 (by omega), h.tJ.lane_eq b1 (by omega)]
  simp only
  rw [s1, s2, s3]

theorem mkAll_sound {b : Box} {mode mask : ℕ} : ∀ (ds : List ℕ) (K : List DE → Bool), (∀ d ∈ ds, d ≤ 192) →
    mkAll D b mode mask ds K = true → ∃ l, K l = true ∧ List.Forall₂ (DEOK D S) ds l
  | [], K, _, hk => ⟨[], hk, .nil⟩
  | d :: ds, K, hd, hk => by
      rw [mkAll] at hk
      obtain ⟨x, hx, ok⟩ := mkDE_sound h (hd d (by simp)) hk
      obtain ⟨l, h1, h2⟩ := mkAll_sound ds _ (fun d' h' => hd d' (by simp [h'])) hx
      exact ⟨_, h1, .cons ok h2⟩

end Price

section Leaf
variable {D : Dat} {S : Sem} (h : DatOK D S)
include h

/-- Weak duality, and the maxima over the windows. -/
theorem sumW_sound {d : ℕ} {W : List (List (List ℕ))} {v : ℕ → ℕ}
    (hx : ∀ c < D.cls.length, ClsOK D S d (fun j => S.M d j + v j) c (W.getD c [])) :
    ∀ (b : Box) (bt : ℕ) (e : ℕ → ℤ), boxOK b = true → (∀ y ∈ b, y.1 < D.cls.length) → InB b e →
      ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) e j - (S.M d j + v j)) + 768 * Sem.Gsum D S (b.map Prod.fst) bt e d ≤
        sumW W b bt
  | [], bt, e, _, _, _ => by simp [Sem.mxl, Sem.Gsum, sumW]
  | (c, lo, w) :: b, bt, e, hb, hc, he => by
      rw [boxOK, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨h1, h2⟩ := hb
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      obtain ⟨⟨e1, e2⟩, e3⟩ := he
      have ih := sumW_sound hx b (bt / 4) (fun i => e (i + 1)) h2 (fun y hy => hc y (by simp [hy])) e3
      obtain ⟨i, hi⟩ := Int.le.dest e1
      have hi2 : i ≤ 2 ^ w := by
        have : (i : ℤ) ≤ (2 : ℤ) ^ w := by linarith
        exact_mod_cast this
      have hcl := hx c (hc (c, lo, w) (by simp))
      have he0 : e 0 = ((lo + i : ℕ) : ℤ) := by rw [← hi]; push_cast; ring
      have one : Sfun (S.T c) (fun j => S.M d j + v j) (e 0) + 768 * S.G D d (bt % 4) (e 0) ≤
          ent W c (bt % 4) w lo := by
        rw [he0]
        have q := hcl (bt % 4) (Nat.mod_lt _ (by norm_num))
        exact q.2.1 w (by rw [q.1]; exact Nat.succ_lt_succ h1.1) lo (h1.2.trans (by norm_num)) i hi2
      have two : ∑ j ∈ range 768, (S.mxl (((c, lo, w) :: b).map Prod.fst) e j - (S.M d j + v j)) ≤
          Sfun (S.T c) (fun j => S.M d j + v j) (e 0) +
            ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j - (S.M d j + v j)) := by
        rw [Sfun, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        show max (S.T c (j - e 0)) (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j) - _ ≤ _
        omega
      rw [List.map_cons, Sem.Gsum, sumW]
      rw [List.map_cons] at two
      rw [mul_add]
      linarith

theorem mass_le {d : ℕ} {x : DE} (hx : DEOK D S d x) {b : Box} {bt : ℕ} {e : ℕ → ℤ} (hb : boxOK b = true)
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (he : InB b e) :
    S.massL D (b.map Prod.fst) d e + 768 * Sem.Gsum D S (b.map Prod.fst) bt e d + S.cst D d ≤ x.2.1 + sumW x.2.2 b bt := by
  obtain ⟨-, v, h1, h2⟩ := hx
  have h3 := sumW_sound h h2 b bt e hb hc he
  have h4 : S.massL D (b.map Prod.fst) d e ≤ ∑ j ∈ range 768, v j +
      ∑ j ∈ range 768, (S.fxl (fpt D.a D.sd d) j - (S.M d j + v j)) +
      ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) e j - (S.M d j + v j)) := by
    unfold Sem.massL
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by omega
  linarith

omit h in
theorem pts_ok {F : List ℕ} (hF : ∀ p ∈ F, p < 1024) {b : Box} {e : ℕ → ℤ} (hb : boxOK b = true) (he : InB b e) {i : ℕ}
    (hi : i < F.length + b.length) : PtOK ((pts F b).getD i (0, 0, 0)) (Sem.pe F e i) := by
  unfold pts Sem.pe
  by_cases h : i < F.length
  · rw [ite_eq_left h, List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
      List.getD_eq_getElem _ _ h, List.getElem_map]
    exact ⟨le_rfl, le_rfl, le_rfl, Nat.le_add_right _ _, hF _ (List.getElem_mem h), by norm_num⟩
  · rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by simpa using h), List.length_map]
    exact box_pts b e hb he _ (by omega)

theorem xval_ok {p q : ℕ × ℕ × ℕ} {a c : ℤ} (hp : PtOK p a) (hq : PtOK q c) : S.X (a - c) ≤ xval D.XL p q := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq
  have hl := h.XL.1
  have hlen := h.XLl
  set w := max p.2.2 q.2.2 with hw
  have w1 : 2 ^ p.2.2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have w2 : 2 ^ q.2.2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have w7 : w < 8 := max_lt p6 q6
  have w8 : 2 ^ w ≤ 128 := (Nat.pow_le_pow_right (by norm_num) (show w ≤ 7 by omega)).trans (by norm_num)
  have shift : ∀ k : ℤ, S.X (k + 1536) = S.X k := fun k => by
    rw [show k + 1536 = k + 768 + 768 by ring, h.tX.per, h.tX.per]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = a - c + 1536 := ⟨(a - c + 1536).toNat, Int.toNat_of_nonneg (by omega)⟩
  have e : S.X (a - c) = S.X k := by rw [hk, shift]
  rw [e]
  unfold xval
  simp only [← hw]
  by_cases hs : k ≤ 1536 + p.1 - q.2.1 + 2 ^ w
  · refine le_trans ?_ (le_max_left _ _)
    have := hl w (by rw [hlen]; omega) (1536 + p.1 - q.2.1) (by omega) (k - (1536 + p.1 - q.2.1)) (by omega)
    rwa [show 1536 + p.1 - q.2.1 + (k - (1536 + p.1 - q.2.1)) = k by omega] at this
  · refine le_trans ?_ (le_max_right _ _)
    have := hl w (by rw [hlen]; omega) (1536 + p.2.1 - q.1 - 2 ^ w) (by omega) (k - (1536 + p.2.1 - q.1 - 2 ^ w)) (by omega)
    rwa [show 1536 + p.2.1 - q.1 - 2 ^ w + (k - (1536 + p.2.1 - q.1 - 2 ^ w)) = k by omega] at this

theorem xsum_ok {F : List ℕ} (hF : ∀ p ∈ F, p < 1024) {b : Box} {e : ℕ → ℤ} (hb : boxOK b = true) (he : InB b e) :
    ∀ o : List (ℕ × ℕ), (∀ p ∈ o, p.1 < F.length + b.length ∧ p.2 < F.length + b.length) →
      S.Xs F e o ≤ xsum D.XL (pts F b) o
  | [], _ => le_rfl
  | (i, j) :: o, ho => by
      rw [Sem.Xs, xsum]
      have := ho (i, j) (by simp)
      exact add_le_add (xval_ok h (pts_ok hF hb he this.1) (pts_ok hF hb he this.2))
        (xsum_ok hF hb he o fun p hp => ho p (by simp [hp]))

/-- The matchings use existing points. -/
def MatsOK (D : Dat) (m : ℕ) : Prop := ∀ o ∈ D.mats, ∀ p ∈ o.1, p.1 < nf D.a D.sd + m ∧ p.2 < nf D.a D.sd + m

omit h in
theorem fpt_lt (hs : D.sd ≤ 2) {d : ℕ} (hd : d ≤ 192) : ∀ p ∈ fpt D.a D.sd d, p < 1024 := fun p hp => by
  unfold fpt at hp
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp <;> split_ifs at hp <;> simp at hp <;> subst hp
  · omega
  · omega
  · have : D.sd = 1 ∨ D.sd = 2 := by omega
    rcases this with e | e <;> rw [e] <;> omega

theorem xpt_ok {e : ℕ → ℤ} {P : List ℕ} {F : List ℕ} {N : ℕ} (hP : ∀ i < N, (P.getD i 0 : ℤ) = Sem.pe F e i ∧ P.getD i 0 < 1024) :
    ∀ o : List (ℕ × ℕ), (∀ p ∈ o, p.1 < N ∧ p.2 < N) → S.Xs F e o ≤ xpt D.XL P o
  | [], _ => le_rfl
  | (i, j) :: o, ho => by
      rw [Sem.Xs, xpt, force_eq]
      have := ho (i, j) (by simp)
      refine add_le_add ?_ (xpt_ok hP o fun p hp => ho p (by simp [hp]))
      obtain ⟨a1, a2⟩ := hP i this.1
      obtain ⟨b1, b2⟩ := hP j this.2
      have shift : ∀ k : ℤ, S.X (k + 1536) = S.X k := fun k => by
        rw [show k + 1536 = k + 768 + 768 by ring, h.tX.per, h.tX.per]
      have l := h.XL.2 (1536 + P.getD i 0 - P.getD j 0) (by omega)
      rw [h.XLl] at l
      refine le_trans (le_of_eq ?_) l
      rw [← a1, ← b1, ← shift]
      show S.X _ = S.X _
      congr 1; omega

theorem fine_sound {d : ℕ} {F : List ℕ} {x : DE} {v : ℕ → ℕ} {w : ℕ} {mi mj : List (ℕ × ℕ) × ℕ}
    (hx : ∀ c < D.cls.length, ClsOK D S d (fun j => S.M d j + v j) c (x.2.2.getD c [])) {N : ℕ} {e0 : ℕ → ℤ}
    (hi : ∀ p ∈ mi.1, p.1 < N ∧ p.2 < N) (hj : ∀ p ∈ mj.1, p.1 < N ∧ p.2 < N) :
    ∀ (b : Box) (bt acc : ℕ) (e : ℕ → ℤ) (P : List ℕ), fine D x w mi mj b bt acc P = true → boxOK b = true →
      (∀ y ∈ b, y.1 < D.cls.length) → InB b e → P.length + b.length = N →
      (∀ i < P.length, (P.getD i 0 : ℤ) = Sem.pe F e0 i ∧ P.getD i 0 < 1024) →
      (∀ i < b.length, Sem.pe F e0 (P.length + i) = e i) →
      4 * (acc + (∑ j ∈ range 768, (S.mxl (b.map Prod.fst) e j - (S.M d j + v j)) +
        768 * Sem.Gsum D S (b.map Prod.fst) bt e d)) + 768 * (w * S.Xs F e0 mi.1 + (4 - w) * S.Xs F e0 mj.1) ≤
        4 * D.cap + (w * mi.2 + (4 - w) * mj.2)
  | [], bt, acc, e, P, hk, _, _, _, hN, hP, _ => by
      rw [fine, Nat.ble_eq] at hk
      have hN : P.length = N := by simpa using hN
      have h1 := Nat.mul_le_mul_left w (xpt_ok h (e := e0) (P := P) (hN ▸ hP) mi.1 hi)
      have h2 := Nat.mul_le_mul_left (4 - w) (xpt_ok h (e := e0) (P := P) (hN ▸ hP) mj.1 hj)
      have h3 : ∑ j ∈ range 768, (S.mxl (([] : Box).map Prod.fst) e j - (S.M d j + v j)) = 0 := by simp [Sem.mxl]
      have h4 : Sem.Gsum D S (([] : Box).map Prod.fst) bt e d = 0 := rfl
      rw [h3, h4]
      omega
  | (c, lo, k) :: b, bt, acc, e, P, hk, hb, hc, he, hN, hP, hE => by
      rw [boxOK, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨h1, h2⟩ := hb
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      obtain ⟨⟨e1, e2⟩, e3⟩ := he
      obtain ⟨i, hi'⟩ := Int.le.dest e1
      have hi2 : i ≤ 2 ^ k := by
        have : (i : ℤ) ≤ (2 : ℤ) ^ k := by linarith
        exact_mod_cast this
      have hcl := hx c (hc (c, lo, k) (by simp))
      have he0 : e 0 = ((lo + i : ℕ) : ℤ) := by rw [← hi']; push_cast; ring
      rw [fine] at hk
      have hk := List.all_eq_true.1 hk i (List.mem_range.2 (by omega))
      rw [force_eq, force_eq] at hk
      have one : Sfun (S.T c) (fun j => S.M d j + v j) (e 0) + 768 * S.G D d (bt % 4) (e 0) ≤ ent x.2.2 c (bt % 4) 8 (lo + i) := by
        rw [he0]
        have q := hcl (bt % 4) (Nat.mod_lt _ (by norm_num))
        have := q.2.2 (lo + i) (by omega)
        rwa [q.1] at this
      have two : ∑ j ∈ range 768, (S.mxl (((c, lo, k) :: b).map Prod.fst) e j - (S.M d j + v j)) ≤
          Sfun (S.T c) (fun j => S.M d j + v j) (e 0) +
            ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j - (S.M d j + v j)) := by
        rw [Sfun, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        show max (S.T c (j - e 0)) (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j) - _ ≤ _
        omega
      have ih := fine_sound (F := F) (e0 := e0) hx hi hj b (bt / 4) _ (fun i => e (i + 1)) _ hk h2 (fun y hy => hc y (by simp [hy])) e3
        (by rw [← hN]; simp; omega) (fun l hl => ?_) (fun l hl => ?_)
      · rw [List.map_cons] at two
        have g1 : Sem.Gsum D S (((c, lo, k) :: b).map Prod.fst) bt e d = S.G D d (bt % 4) (e 0) +
          Sem.Gsum D S (b.map Prod.fst) (bt / 4) (fun i => e (i + 1)) d := rfl
        rw [g1, List.map_cons]
        generalize S.G D d (bt % 4) (e 0) = G0 at *
        generalize S.Xs F e0 mi.1 = X1 at *
        generalize S.Xs F e0 mj.1 = X2 at *
        generalize w * X1 + (4 - w) * X2 = X3 at *
        rw [mul_add 768]
        omega
      · by_cases hl' : l < P.length
        · rw [List.getD_append _ _ _ _ hl']; exact hP l hl'
        · have : l = P.length := by simp at hl; omega
          subst this
          have h0 := hE 0 (by simp)
          rw [add_zero] at h0
          rw [h0, he0, List.getD_append_right _ _ _ _ le_rfl]
          simp only [Nat.sub_self, List.getD_cons_zero, true_and]
          omega
      · have := hE (l + 1) (by simpa using hl)
        rw [← this]; congr 1; simp; omega

theorem leaf_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 192) {es : List DE} (hes : List.Forall₂ (DEOK D S) ds es) {b : Box} {o : ℕ}
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (ho : MatsOK D b.length) (hk : leafOK D es b o = true) {δ : ℕ → ℝ} (hg : Good b δ) :
    S.Concl D ds (b.map Prod.fst) δ := by
  rw [leafOK, Bool.and_eq_true, force_eq, force_eq] at hk
  obtain ⟨hb, hk⟩ := hk
  generalize o % 8 = w at hk
  split at hk
  swap
  · simp at hk
  rename_i mi _ mj _ hi hj
  have hi : mi ∈ D.mats := List.mem_of_mem_drop (by rw [hi]; exact List.mem_cons_self)
  have hj : mj ∈ D.mats := List.mem_of_mem_drop (by rw [hj]; exact List.mem_cons_self)
  rw [Bool.and_eq_true, Nat.ble_eq] at hk
  obtain ⟨hw, hk⟩ := hk
  refine ⟨mi, hi, mj, hj, w, hw, bits es b, fun d hd e he => ?_⟩
  have hin := inB_of b δ e hg (by simpa using he)
  have hF := fpt_lt h.sd (hds d hd)
  obtain ⟨x, hx, hdx⟩ : ∃ x ∈ es, DEOK D S d x := by
    clear hk hb hg hds hF
    induction hes with
    | nil => simp at hd
    | cons h1 _ ih =>
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨_, by simp, h1⟩
      · obtain ⟨x, h2, h3⟩ := ih hd
        exact ⟨x, by simp [h2], h3⟩
  rw [Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · have hk := List.all_eq_true.1 hk x hx
    rw [Nat.ble_eq, hdx.1] at hk
    have h1 := mass_le h hdx (bt := bits es b) hb hc hin
    have h3 := Nat.mul_le_mul_left w (xsum_ok h hF hb hin mi.1 (by rw [fpt_length]; exact ho mi hi))
    have h4 := Nat.mul_le_mul_left (4 - w) (xsum_ok h hF hb hin mj.1 (by rw [fpt_length]; exact ho mj hj))
    omega
  · rw [Bool.and_eq_true] at hk
    have hf := List.all_eq_true.1 hk.2 x hx
    obtain ⟨xd, v, v1, v2⟩ := hdx
    rw [xd] at hf
    have h1 := fine_sound h (F := fpt D.a D.sd d) v2 (e0 := e) (ho mi hi) (ho mj hj) b _ _ e _ hf hb hc hin (by rw [fpt_length])
      (fun i hi => ⟨by unfold Sem.pe; rw [ite_eq_left hi], by rw [List.getD_eq_getElem _ _ hi]; exact hF _ (List.getElem_mem hi)⟩)
      (fun i hi => by unfold Sem.pe; rw [ite_eq_right (by omega)]; congr 1; omega)
    have h4 : S.massL D (b.map Prod.fst) d e ≤ ∑ j ∈ range 768, v j +
        ∑ j ∈ range 768, (S.fxl (fpt D.a D.sd d) j - (S.M d j + v j)) +
        ∑ j ∈ range 768, (S.mxl (b.map Prod.fst) e j - (S.M d j + v j)) := by
      unfold Sem.massL
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun j _ => by omega
    omega

/-! ### The tree -/

theorem run_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 192) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
    (ho : MatsOK D cs.length) : ∀ (f s : ℕ) (ps : List (List DE)) (b : Box) (K : ℕ → List (List DE) → Bool),
      (∀ p ∈ ps, List.Forall₂ (DEOK D S) ds p) → b.map Prod.fst = cs → run D ds f s ps b K = true →
      (∀ δ, Good b δ → Srt D.win cs δ → S.Concl D ds cs δ) ∧
        ∃ s' ps', (∀ p ∈ ps', List.Forall₂ (DEOK D S) ds p) ∧ K s' ps' = true
  | 0, _, _, _, _, _, _, hk => by simp [run] at hk
  | f + 1, s, ps, b, K, hps, hb, hk => by
      have hc : ∀ y ∈ b, y.1 < D.cls.length := fun y hy => hcs _ (hb ▸ List.mem_map_of_mem hy)
      have hl : b.length = cs.length := by rw [← hb, List.length_map]
      rw [run] at hk
      by_cases h0 : bad D.win b = true
      · rw [ite_eq_left h0] at hk
        exact ⟨fun δ hg hs => (bad_sound D.win b δ h0 hg (hb ▸ hs)).elim, s, ps, hps, hk⟩
      rw [ite_eq_right h0, force_eq, force_eq] at hk
      by_cases h1 : Nat.blt (s % 256) 5 = true
      · rw [ite_eq_left h1] at hk
        obtain ⟨g1, s1, ps1, v1, k1⟩ := run_sound hds hcs ho f _ _ _ _ hps ((half_fst _ _ _).trans hb) hk
        obtain ⟨g2, s2, ps2, v2, k2⟩ := run_sound hds hcs ho f _ _ _ _ v1 ((half_fst _ _ _).trans hb) k1
        exact ⟨fun δ hg hs => (half_cover _ b δ hg).elim (fun h => g1 δ h hs) fun h => g2 δ h hs, s2, ps2, v2, k2⟩
      rw [ite_eq_right h1] at hk
      by_cases h2 : Nat.blt (s % 256) 8 = true
      · rw [ite_eq_left h2, force_eq, force_eq, force_eq, force_eq] at hk
        obtain ⟨l, k1, k2⟩ := mkAll_sound h ds _ hds hk
        rw [Bool.and_eq_true] at k1
        refine ⟨fun δ hg _ => hb ▸ leaf_sound h hds k2 hc (hl ▸ ho) k1.1 hg, _, _, ?_, k1.2⟩
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        exacts [k2, hps p hp]
      rw [ite_eq_right h2] at hk
      split at hk
      · simp at hk
      · rename_i e r hr
        rw [force_eq, force_eq, Bool.and_eq_true] at hk
        have he : e ∈ ps := List.mem_of_mem_drop (i := s % 256 - 8) (by rw [hr]; simp)
        exact ⟨fun δ hg _ => hb ▸ leaf_sound h hds (hps e he) hc (hl ▸ ho) hk.1 hg, _, _, hps, hk.2⟩

/-- The bound in a box. -/
def Holds (D : Dat) (S : Sem) (ds cs : List ℕ) (b : Box) : Prop := ∀ δ, Good b δ → Srt D.win cs δ → S.Concl D ds cs δ

/-- **A finished piece.** -/
theorem piece_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 192) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
    (ho : MatsOK D cs.length) {s : ℕ} {b : Box} (hb : b.map Prod.fst = cs) (hk : run D ds 100 s [] b (fun _ _ => true) = true) :
    Holds D S ds cs b := (run_sound h hds hcs ho 100 s [] b _ (by simp) hb hk).1

omit h in
/-- The boxes `Bs` cover `b`: the first widest side is halved again and again. -/
theorem cov_sound {ds cs : List ℕ} {Bs : List Box} (hB : ∀ b ∈ Bs, Holds D S ds cs b) :
    ∀ (f : ℕ) (b : Box), b.map Prod.fst = cs → cov D.win Bs f b = true → Holds D S ds cs b
  | f, b, hb, hk => by
      rw [cov.eq_def, Bool.or_eq_true, Bool.or_eq_true] at hk
      rcases hk with (h1 | h1) | h1
      · exact hB _ (List.elem_iff.1 h1)
      · exact fun δ hg hs => (bad_sound D.win b δ h1 hg (hb ▸ hs)).elim
      · cases f with
        | zero => simp at h1
        | succ f =>
          simp only [Bool.and_eq_true] at h1
          have a1 := cov_sound hB f _ ((half_fst _ _ _).trans hb) h1.1
          have a2 := cov_sound hB f _ ((half_fst _ _ _).trans hb) h1.2
          exact fun δ hg hs => (half_cover _ b δ hg).elim (fun h => a1 δ h hs) fun h => a2 δ h hs

end Leaf

end FivePrices
