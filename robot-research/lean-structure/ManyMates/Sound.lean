import ManyMates.Checker

/-!
# The checker is right

Adapted from `TangentTurns.Sound` (M43).
-/

namespace ManyMates

open TurnsHarmonic
open TangentTurns (Gc gsum giant mkGc rot lev8 Lev8 Box wd foldv boxOK lk xsum xval boxCorners bad half ofL rowsOf startCls box0 pk2 Tame GcOK
  Sfun Sfun_per lev8_sound foldv_sound small_of wd_mono boxCorners_mem bad_sound half_fst half_cover inB_of wd_zero
  gsum_eq InB Good Srt cover period)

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

omit h in
theorem rows_sum {D : Dat} (hg : GcOK D.gc) (hR : D.R = BB ^ 384) {T : ℤ → ℕ} (hT : Tame T 8388608) {MV : ℕ → ℕ}
    (hMV : ∀ j < 384, MV j < 2147483648) :
    gsum D.gc (rowsOf D.gc D.R (pk2 T)) (pk 384 MV) = pk 384 fun i => Sfun T MV i := by
  rw [rowsOf, hR, gsum_eq hg (t := fun j a => T (a - j)) (fun _ _ _ _ => hT.lt _) (fun j hj => hT.rot_eq (by norm_num [BB]) hj.le) hMV]
  refine pk_congr fun a _ => sum_congr rfl fun j _ => ?_
  rw [← hT.even]; congr 2; ring

theorem fix_eq {l : List ℕ} (hl : ∀ p ∈ l, p ≤ 384) : fixP D l = pk 384 fun j => S.fxl l j := by
  have small : ∀ l : List ℕ, ∀ j : ℤ, S.fxl l j < 8388608 := fun l j => by
    induction l with
    | nil => show 0 < 8388608; norm_num
    | cons p l ih => exact max_lt (h.tT0.lt _) ih
  induction l with
  | nil => exact (pk_nought 384).symm
  | cons p l ih =>
    have ih := ih fun q hq => hl q (by simp [hq])
    show pmax D.H1 (rot D.R D.TZ p) (fixP D l) = _
    rw [ih, h.H1, h.R, h.TZ, h.tT0.rot_eq (by norm_num [BB]) (hl p (by simp)),
      pmax_eq (fun i _ => (h.tT0.lt _).trans (by norm_num)) (fun i _ => (small l _).trans (by norm_num))]
    rfl

theorem gTab_eq {c d : ℕ} (hd : d ≤ 384) (v : ℕ) :
    gTab D (S.mu c) d v = pk 384 fun a => S.G D c d v a := by
  have b1 : (65536 : ℕ) ≤ BB := by norm_num [BB]
  unfold gTab Sem.G
  rw [h.FT, h.JT, h.JP, h.JQ, h.R, h.tF.low b1, h.tJ.low b1, h.tP.low b1, h.tQ.low b1, h.tF.rot_eq b1 hd, h.tJ.rot_eq b1 hd,
    h.tP.rot_eq b1 hd, h.tQ.rot_eq b1 hd]
  split_ifs <;> simp only [pk_add, pk_mul]

theorem G_lt {c d : ℕ} (hc : c < D.cls.length) (v : ℕ) (a : ℤ) : S.G D c d v a < 400000 := by
  have m := h.mu c hc
  have f1 := h.tF.lt a
  have f2 := h.tF.lt (a - d)
  have j1 := h.tJ.lt a
  have j2 := h.tJ.lt (a - d)
  have p1 := h.tP.lt a
  have p2 := h.tP.lt (a - d)
  have q1 := h.tQ.lt a
  have q2 := h.tQ.lt (a - d)
  unfold Sem.G
  have k1 : S.mu c * (S.J a + S.J (a - d)) ≤ 2 * (S.J a + S.J (a - d)) := Nat.mul_le_mul_right _ m
  split_ifs <;> omega

theorem G_per {c d : ℕ} (v : ℕ) (a : ℕ) : S.G D c d v ((a + 384 : ℕ) : ℤ) = S.G D c d v a := by
  have e1 : ((a + 384 : ℕ) : ℤ) = a + 384 := by push_cast; ring
  have e2 : ((a : ℤ) + 384 - d) = a - d + 384 := by ring
  unfold Sem.G
  rw [e1, e2, h.tF.per, h.tF.per, h.tJ.per, h.tJ.per, h.tP.per, h.tP.per, h.tQ.per, h.tQ.per]

/-- What the entry of a class holds. -/
def LevOK (D : Dat) (S : Sem) (d : ℕ) (MV : ℕ → ℕ) (c v : ℕ) (w : List ℕ) : Prop :=
  w.length = 8 ∧ Lev8 768 (fun a => Sfun (S.T c) MV a + 384 * S.G D c d v a) w

def ClsOK (D : Dat) (S : Sem) (d : ℕ) (MV : ℕ → ℕ) (c : ℕ) (w : List (List ℕ)) : Prop :=
  ∀ v < 4, LevOK D S d MV c v (w.getD v [])

theorem levels_of {c d : ℕ} (hc : c < D.cls.length) (hd : d ≤ 384) {MV : ℕ → ℕ} (v : ℕ)
    (hS : ∀ i : ℕ, i < 384 → Sfun (S.T c) MV i < 1073741824) {K : List ℕ → Bool}
    (hk : lev8 D.H2 ((pk 384 (fun i => Sfun (S.T c) MV i) + 384 * gTab D (S.mu c) d v) * (D.R + 1)) K = true) :
    ∃ l : List ℕ, K l = true ∧ LevOK D S d MV c v l := by
  let f : ℕ → ℕ := fun a => Sfun (S.T c) MV a + 384 * S.G D c d v a
  have per : ∀ a, f (384 + a) = f a := fun a => by
    show Sfun _ _ ((384 + a : ℕ) : ℤ) + 384 * S.G D c d v ((384 + a : ℕ) : ℤ) = _
    rw [add_comm 384 a, Sfun_per (h.tT c hc), G_per h]
  have small : ∀ i < 384, f i < 2147483648 := fun i hi => by
    have := hS i hi
    have := G_lt h (d := d) hc v i
    show _ + _ < _
    omega
  have e : (pk 384 (fun i => Sfun (S.T c) MV i) + 384 * gTab D (S.mu c) d v) * (D.R + 1) = pk 768 f := by
    rw [gTab_eq h hd, pk_mul, pk_add, h.R, show (768 : ℕ) = 384 + 384 by norm_num, pk_append]
    have : (pk 384 fun i => f (384 + i)) = pk 384 f := pk_congr fun i _ => per i
    rw [this, mul_add, mul_one, mul_comm (pk 384 _), add_comm]
  rw [e, h.H2] at hk
  refine lev8_sound (by norm_num) (fun i hi => ?_) hk
  by_cases h' : i < 384
  · exact small i h'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h')
    have := small j (by omega)
    rwa [← per] at this

theorem clsLoop_sound {d : ℕ} (hd : d ≤ 384) {MV : ℕ → ℕ} (hMV : ∀ j < 384, MV j < 2147483648) :
    ∀ (r : List (ℕ × ℕ × ℕ)) (c0 : ℕ) (K : List (List (List ℕ)) → Bool), D.cls.drop c0 = r →
      clsLoop D d (pk 384 MV) r K = true → ∃ W : List (List (List ℕ)), K W = true ∧
        ∀ i < r.length, ClsOK D S d MV (c0 + i) (W.getD i [])
  | [], _, K, _, hk => ⟨[], hk, fun i hi => by simp at hi⟩
  | (TT, mul, TH) :: r, c0, K, hr, hk => by
      have hc : c0 < D.cls.length := by
        by_contra hn
        rw [List.drop_eq_nil_of_le (not_lt.1 hn)] at hr; simp at hr
      have he := h.cls c0 hc
      have h1 : D.cls.getD c0 (0, 0, 0) = (TT, mul, TH) := by
        have := congrArg (fun l => l.getD 0 (0, 0, 0)) hr
        simpa [List.getD_eq_getElem?_getD] using this
      have h2 : D.cls.drop (c0 + 1) = r := by
        rw [← List.drop_drop, hr]; rfl
      rw [h1, Prod.mk.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rw [clsLoop, force_eq, rows_sum h.gc h.R (h.tT c0 hc) hMV, Bool.and_eq_true, Nat.beq_eq] at hk
      obtain ⟨k2, k1⟩ := hk
      have k2 := small_of (fun i _ => by
        refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 8388608 fun j _ => (Nat.sub_le _ _).trans ((h.tT c0 hc).lt _).le) ?_
        simp [BB]) (h.gc.top ▸ k2)
      obtain ⟨l0, k3, k4⟩ := levels_of h hc hd 0 k2 k1
      obtain ⟨l1, k5, k6⟩ := levels_of h hc hd 1 k2 k3
      have wrap : ∀ w : List (List ℕ), ClsOK D S d MV c0 w →
          clsLoop D d (pk 384 MV) r (fun W => K (w :: W)) = true → ∃ W : List (List (List ℕ)), K W = true ∧
            ∀ i < ((pk2 (S.T c0), S.mu c0, rowsOf D.gc D.R (pk2 (S.T c0))) :: r).length, ClsOK D S d MV (c0 + i) (W.getD i []) := by
        intro w a2 a3
        obtain ⟨W, w1, w2⟩ := clsLoop_sound hd hMV r (c0 + 1) _ h2 a3
        refine ⟨_, w1, fun i hi => ?_⟩
        cases i with
        | zero => exact a2
        | succ i =>
          have := w2 i (by simpa using hi)
          rw [show c0 + 1 + i = c0 + (i + 1) by ring] at this
          simpa using this
      by_cases hb : (D.ded && Nat.beq (S.mu c0) 1) = true
      · rw [ite_eq_left hb] at k5
        obtain ⟨l2, m1, m2⟩ := levels_of h hc hd 2 k2 k5
        obtain ⟨l3, m3, m4⟩ := levels_of h hc hd 3 k2 m1
        refine wrap [l0, l1, l2, l3] (fun v hv => ?_) m3
        interval_cases v
        exacts [k4, k6, m2, m4]
      · rw [ite_eq_right hb] at k5
        have hb' : (D.ded && Nat.beq (S.mu c0) 1) = false := Bool.eq_false_iff.2 hb
        have e : ∀ v a, S.G D c0 d (v + 2) a = S.G D c0 d v a := fun v a => by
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
  x.1 = d ∧ ∃ v : ℕ → ℕ, ∑ j ∈ range 384, v j + ∑ j ∈ range 384, (S.fxl (fpt D.a D.sd d) j - (S.M d j + v j)) + S.cst D d ≤ x.2.1 ∧
    ∀ c < D.cls.length, ClsOK D S d (fun j => S.M d j + v j) c (x.2.2.getD c [])

theorem mTab_eq {d : ℕ} (hd : d ≤ 384) : mTab D d = pk 384 (S.M d) := by
  have b1 : (8388608 : ℕ) ≤ BB := by norm_num [BB]
  unfold mTab Sem.M
  rw [h.LT, h.R, h.H1, h.tL.low b1, h.tL.rot_eq b1 hd]
  rw [pmin_eq (fun i _ => (h.tL.lt _).trans (by norm_num)) (fun i _ => (h.tL.lt _).trans (by norm_num))]

theorem mkDE_sound {d : ℕ} (hd : d ≤ 96) {b : Box} {mode : ℕ} {K : DE → Bool} (hk : mkDE D b mode d K = true) :
    ∃ x, K x = true ∧ DEOK D S d x := by
  have b1 : (65536 : ℕ) ≤ BB := by norm_num [BB]
  rw [mkDE, force_eq, force_eq] at hk
  obtain ⟨p, q, hk⟩ := foldv_sound _ _ _ _ hk
  rw [force_eq, force_eq, force_eq] at hk
  generalize (if Nat.beq mode 1 then (p + q) >>> 1 else q) = X at hk
  -- `v` is a vector with small lanes
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℕ → ℕ, X &&& D.K23 = pk 384 v ∧ ∀ i < 384, v i ≤ 8388607 := by
    have hlt : X &&& D.K23 < BB ^ 384 := by
      refine lt_of_le_of_lt Nat.and_le_right ?_
      rw [h.K23]; exact pk_lt fun i _ => by norm_num [BB]
    have e := pk_lanes 384 _ hlt
    have e2 : X &&& D.K23 = pk 384 fun i => lane (X &&& D.K23) i &&& 8388607 := by
      have : (X &&& D.K23) &&& D.K23 = X &&& D.K23 := by rw [Nat.and_assoc, Nat.and_self]
      rw [← pk_land (fun i _ => lane_lt _ _) (fun i _ => by norm_num [BB]), ← e, ← h.K23, this]
    exact ⟨_, e2, fun i _ => Nat.and_le_right⟩
  have hM : ∀ j, S.M d j < 8388608 := fun j => by
    unfold Sem.M; exact (min_le_left _ _).trans_lt (h.tL.lt _)
  have hMV : ∀ j < 384, S.M d j + v j < 2147483648 := fun j hj => by have := hM j; have := hv' j hj; omega
  rw [hv, mTab_eq h (by omega), pk_add] at hk
  obtain ⟨W, w1, w2⟩ := clsLoop_sound h (by omega) hMV D.cls 0 _ rfl hk
  refine ⟨_, w1, rfl, v, ?_, fun c hc => by simpa using w2 c hc⟩
  have s1 : pk 384 v % 4294967295 = ∑ j ∈ range 384, v j := pk_sum (by
    exact lt_of_le_of_lt (sum_le_card_nsmul _ _ 8388607 fun j hj => hv' j (mem_range.1 hj)) (by simp [BB]))
  have hf : ∀ p ∈ fpt D.a D.sd d, p ≤ 384 := fun p hp => by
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
  have s2 : psub D.H1 (fixP D (fpt D.a D.sd d)) (pk 384 fun i => S.M d i + v i) % 4294967295 =
      ∑ j ∈ range 384, (S.fxl (fpt D.a D.sd d) j - (S.M d j + v j)) := by
    rw [fix_eq h hf, h.H1, psub_eq (fun i _ => (fs _).trans (by norm_num)) hMV, pk_sum]
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 8388608 fun j _ => (Nat.sub_le _ _).trans (fs _).le) ?_
    simp [BB]
  have s3 : constN D d = S.cst D d := by
    unfold constN Sem.cst
    rw [h.JS, h.FT, h.JT, h.tJs.lane_eq b1 (by omega), h.tF.lane_eq b1 (by omega), h.tJ.lane_eq b1 (by omega)]
  simp only
  rw [s1, s2, s3]

theorem mkAll_sound {b : Box} {mode : ℕ} : ∀ (ds : List ℕ) (K : List DE → Bool), (∀ d ∈ ds, d ≤ 96) →
    mkAll D b mode ds K = true → ∃ l, K l = true ∧ List.Forall₂ (DEOK D S) ds l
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
      ∑ j ∈ range 384, (S.mxl (b.map Prod.fst) e j - (S.M d j + v j)) + 384 * Sem.Gsum D S (b.map Prod.fst) bt e d ≤
        sumW W b bt
  | [], bt, e, _, _, _ => by simp [Sem.mxl, Sem.Gsum, sumW]
  | (c, lo, w) :: b, bt, e, hb, hc, he => by
      rw [boxOK, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨h1, h2⟩ := hb
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      obtain ⟨⟨e1, e2⟩, e3⟩ := he
      have ih := sumW_sound hx b (bt / 4) (fun i => e (i + 1)) h2 (fun y hy => hc y (by simp [hy])) e3
      obtain ⟨i, hi⟩ := Int.le.dest e1
      have hi2 : i ≤ wd w := by
        have : (i : ℤ) ≤ wd w := by linarith
        exact_mod_cast this
      have hcl := hx c (hc (c, lo, w) (by simp))
      have he0 : e 0 = ((lo + i : ℕ) : ℤ) := by rw [← hi]; push_cast; ring
      have one : Sfun (S.T c) (fun j => S.M d j + v j) (e 0) + 384 * S.G D c d (bt % 4) (e 0) ≤
          lk ((W.getD c []).getD (bt % 4) []) w lo := by
        rw [he0]
        have q := hcl (bt % 4) (Nat.mod_lt _ (by norm_num))
        exact q.2 w (by rw [q.1]; exact h1.1) lo (h1.2.trans (by norm_num)) i hi2
      have two : ∑ j ∈ range 384, (S.mxl (((c, lo, w) :: b).map Prod.fst) e j - (S.M d j + v j)) ≤
          Sfun (S.T c) (fun j => S.M d j + v j) (e 0) +
            ∑ j ∈ range 384, (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j - (S.M d j + v j)) := by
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
    S.massL D (b.map Prod.fst) d e + 384 * Sem.Gsum D S (b.map Prod.fst) bt e d + S.cst D d ≤ x.2.1 + sumW x.2.2 b bt := by
  obtain ⟨-, v, h1, h2⟩ := hx
  have h3 := sumW_sound h h2 b bt e hb hc he
  have h4 : S.massL D (b.map Prod.fst) d e ≤ ∑ j ∈ range 384, v j +
      ∑ j ∈ range 384, (S.fxl (fpt D.a D.sd d) j - (S.M d j + v j)) +
      ∑ j ∈ range 384, (S.mxl (b.map Prod.fst) e j - (S.M d j + v j)) := by
    unfold Sem.massL
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by omega
  linarith

/-- A point of the list `pts`. -/
def PtOK (p : ℕ × ℕ × ℕ) (a : ℤ) : Prop :=
  (p.1 : ℤ) ≤ a ∧ a ≤ p.2.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.1 + wd p.2.2 ∧ p.2.1 < 512 ∧ p.2.2 < 8

omit h in
theorem box_pts : ∀ (b : Box) (e : ℕ → ℤ), boxOK b = true → InB b e → ∀ i < b.length,
    PtOK ((b.map fun x => (x.2.1, x.2.1 + wd x.2.2, x.2.2)).getD i (0, 0, 0)) (e i)
  | [], _, _, _, i, hi => by simp at hi
  | (c, lo, w) :: b, e, hb, he, i, hi => by
      rw [boxOK, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨h1, h2⟩ := hb
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      cases i with
      | zero =>
        refine ⟨he.1.1, ?_, Nat.le_add_right _ _, le_rfl, h1.2, h1.1⟩
        have := he.1.2
        push_cast; exact this
      | succ i => exact box_pts b _ h2 he.2 i (by simpa using hi)

omit h in
theorem pts_ok {F : List ℕ} (hF : ∀ p ∈ F, p < 512) {b : Box} {e : ℕ → ℤ} (hb : boxOK b = true) (he : InB b e) {i : ℕ}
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
  have hl := h.XL
  have hlen := h.XLl
  set w := max p.2.2 q.2.2 with hw
  have w1 : wd p.2.2 ≤ wd w := wd_mono (le_max_left _ _)
  have w2 : wd q.2.2 ≤ wd w := wd_mono (le_max_right _ _)
  have w7 : w < 8 := max_lt p6 q6
  have w8 : wd w ≤ 64 := (wd_mono (show w ≤ 7 by omega)).trans (by norm_num [wd])
  have shift : ∀ k : ℤ, S.X (k + 768) = S.X k := fun k => by
    rw [show k + 768 = k + 384 + 384 by ring, h.tX.per, h.tX.per]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = a - c + 768 := ⟨(a - c + 768).toNat, Int.toNat_of_nonneg (by omega)⟩
  have e : S.X (a - c) = S.X k := by rw [hk, shift]
  rw [e]
  unfold xval
  simp only [← hw]
  by_cases hs : k ≤ 768 + p.1 - q.2.1 + wd w
  · refine le_trans ?_ (le_max_left _ _)
    have := hl w (by omega) (768 + p.1 - q.2.1) (by omega) (k - (768 + p.1 - q.2.1)) (by omega)
    rwa [show 768 + p.1 - q.2.1 + (k - (768 + p.1 - q.2.1)) = k by omega] at this
  · refine le_trans ?_ (le_max_right _ _)
    have := hl w (by omega) (768 + p.2.1 - q.1 - wd w) (by omega) (k - (768 + p.2.1 - q.1 - wd w)) (by omega)
    rwa [show 768 + p.2.1 - q.1 - wd w + (k - (768 + p.2.1 - q.1 - wd w)) = k by omega] at this

theorem xsum_ok {F : List ℕ} (hF : ∀ p ∈ F, p < 512) {b : Box} {e : ℕ → ℤ} (hb : boxOK b = true) (he : InB b e) :
    ∀ o : List (ℕ × ℕ), (∀ p ∈ o, p.1 < F.length + b.length ∧ p.2 < F.length + b.length) →
      S.Xs F e o ≤ xsum D.XL (pts F b) o
  | [], _ => le_rfl
  | (i, j) :: o, ho => by
      rw [Sem.Xs, xsum]
      have := ho (i, j) (by simp)
      exact add_le_add (xval_ok h (pts_ok hF hb he this.1) (pts_ok hF hb he this.2))
        (xsum_ok hF hb he o fun p hp => ho p (by simp [hp]))

/-- The matchings use existing points. -/
def OptsOK (D : Dat) (m : ℕ) : Prop := ∀ o ∈ D.opts, ∀ p ∈ o, p.1 < nf D.a D.sd + m ∧ p.2 < nf D.a D.sd + m

omit h in
theorem fpt_lt (hs : D.sd ≤ 2) {d : ℕ} (hd : d ≤ 96) : ∀ p ∈ fpt D.a D.sd d, p < 512 := fun p hp => by
  unfold fpt at hp
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp <;> split_ifs at hp <;> simp at hp <;> subst hp
  · omega
  · omega
  · have : D.sd = 1 ∨ D.sd = 2 := by omega
    rcases this with e | e <;> rw [e] <;> omega

theorem okAt_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 96) {es : List DE} (hes : List.Forall₂ (DEOK D S) ds es) {b : Box} {o : List (ℕ × ℕ)}
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (ho : ∀ p ∈ o, p.1 < nf D.a D.sd + b.length ∧ p.2 < nf D.a D.sd + b.length) {bt : ℕ}
    (hk : okAt D es b o bt = true) {d : ℕ} (hd : d ∈ ds) {e : ℕ → ℤ} (he : InB b e) :
    S.massL D (b.map Prod.fst) d e + 384 * (Sem.Gsum D S (b.map Prod.fst) bt e d + S.Xs (fpt D.a D.sd d) e o) + S.cst D d ≤
      D.cap + 6912000 * o.length := by
  rw [okAt, Bool.and_eq_true, force_eq] at hk
  obtain ⟨hb, hle⟩ := hk
  obtain ⟨x, hx, hdx⟩ : ∃ x ∈ es, DEOK D S d x := by
    clear hle hds
    induction hes with
    | nil => simp at hd
    | cons h1 _ ih =>
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨_, by simp, h1⟩
      · obtain ⟨x, h2, h3⟩ := ih hd
        exact ⟨x, by simp [h2], h3⟩
  have hq := List.all_eq_true.1 hle x hx
  rw [Nat.ble_eq, hdx.1] at hq
  have h1 := mass_le h hdx (bt := bt) hb hc he
  have h3 := xsum_ok h (fpt_lt h.sd (hds d hd)) hb he o (by rw [fpt_length]; exact ho)
  rw [mul_add]
  omega

theorem leaf_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 96) {es : List DE} (hes : List.Forall₂ (DEOK D S) ds es) {b : Box}
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (ho : OptsOK D b.length) {i bt : ℕ} (hk : leafOK D es b i bt = true) {δ : ℕ → ℝ}
    (hg : Good b δ) : S.Concl D ds (b.map Prod.fst) δ := by
  rw [leafOK, Bool.and_eq_true, Nat.blt_eq] at hk
  have hm : D.opts.getD i [] ∈ D.opts := by rw [List.getD_eq_getElem _ _ hk.1]; exact List.getElem_mem hk.1
  exact ⟨_, hm, bt, fun d hd e he => okAt_sound h hds hes hc (ho _ hm) hk.2 hd (inB_of b δ e hg (by simpa using he))⟩

theorem corn_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 96) {es : List DE} (hes : List.Forall₂ (DEOK D S) ds es) {b : Box}
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (ho : OptsOK D b.length) {i bt : ℕ} (hk : cornOK D es b i bt = true) {δ : ℕ → ℝ}
    (hg : Good b δ) : S.Concl D ds (b.map Prod.fst) δ := by
  rw [cornOK, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at hk
  obtain ⟨⟨hi, hw⟩, hall⟩ := hk
  have hm : D.opts.getD i [] ∈ D.opts := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  refine ⟨_, hm, bt, fun d hd e he => ?_⟩
  obtain ⟨p, hp, hin, hf⟩ := boxCorners_mem b e hw (inB_of b δ e hg (by simpa using he))
  have hq := List.all_eq_true.1 hall p hp
  have hl : p.length = b.length := by simpa using congrArg List.length hf
  rw [← hf]
  refine okAt_sound h hds hes (fun y hy => ?_) (by rw [hl]; exact ho _ hm) hq hd hin
  have : y.1 ∈ b.map Prod.fst := hf ▸ List.mem_map_of_mem hy
  obtain ⟨y', h1, h2⟩ := List.mem_map.1 this
  exact h2 ▸ hc y' h1

theorem run_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 96) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
    (ho : OptsOK D cs.length) : ∀ (f s : ℕ) (ps : List (List DE)) (b : Box) (K : ℕ → List (List DE) → Bool),
      (∀ p ∈ ps, List.Forall₂ (DEOK D S) ds p) → b.map Prod.fst = cs → run D ds f s ps b K = true →
      (∀ δ, Good b δ → Srt cs δ → S.Concl D ds cs δ) ∧
        ∃ s' ps', (∀ p ∈ ps', List.Forall₂ (DEOK D S) ds p) ∧ K s' ps' = true
  | 0, _, _, _, _, _, _, hk => by simp [run] at hk
  | f + 1, s, ps, b, K, hps, hb, hk => by
      have hc : ∀ y ∈ b, y.1 < D.cls.length := fun y hy => hcs _ (hb ▸ List.mem_map_of_mem hy)
      have hl : b.length = cs.length := by rw [← hb, List.length_map]
      rw [run] at hk
      by_cases h0 : bad b = true
      · rw [ite_eq_left h0] at hk
        exact ⟨fun δ hg hs => (bad_sound b δ h0 hg (hb ▸ hs)).elim, s, ps, hps, hk⟩
      rw [ite_eq_right h0, force_eq, force_eq] at hk
      by_cases h1 : Nat.blt (s % 256) 5 = true
      · rw [ite_eq_left h1] at hk
        obtain ⟨g1, s1, ps1, v1, k1⟩ := run_sound hds hcs ho f _ _ _ _ hps ((half_fst _ _ _).trans hb) hk
        obtain ⟨g2, s2, ps2, v2, k2⟩ := run_sound hds hcs ho f _ _ _ _ v1 ((half_fst _ _ _).trans hb) k1
        exact ⟨fun δ hg hs => (half_cover _ b δ hg).elim (fun h => g1 δ h hs) fun h => g2 δ h hs, s2, ps2, v2, k2⟩
      rw [ite_eq_right h1] at hk
      by_cases h2 : Nat.blt (s % 256) 8 = true
      · rw [ite_eq_left h2] at hk
        obtain ⟨l, k1, k2⟩ := mkAll_sound h ds _ hds hk
        refine run_sound hds hcs ho f _ _ _ _ (fun p hp => ?_) hb k1
        rcases List.mem_cons.1 hp with rfl | hp
        exacts [k2, hps p hp]
      rw [ite_eq_right h2] at hk
      rw [force_eq, force_eq, force_eq] at hk
      by_cases h3 : Nat.blt (s % 256) 132 = true
      · rw [ite_eq_left h3] at hk
        split at hk
        · simp at hk
        · rename_i e r hr
          rw [Bool.and_eq_true] at hk
          have he : e ∈ ps := List.mem_of_mem_drop (i := s % 256 - 8) (by rw [hr]; simp)
          exact ⟨fun δ hg _ => hb ▸ leaf_sound h hds (hps e he) hc (hl ▸ ho) hk.1 hg, _, _, hps, hk.2⟩
      rw [ite_eq_right h3] at hk
      split at hk
      · simp at hk
      · rename_i e r hr
        rw [Bool.and_eq_true] at hk
        have he : e ∈ ps := List.mem_of_mem_drop (i := s % 256 - 132) (by rw [hr]; simp)
        exact ⟨fun δ hg _ => hb ▸ corn_sound h hds (hps e he) hc (hl ▸ ho) hk.1 hg, _, _, hps, hk.2⟩

/-- **A finished job.** -/
theorem job_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 96) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
    (ho : OptsOK D cs.length) {b : Box} (hb : b.map Prod.fst = cs) {s : ℕ} (hk : job D (ds, b, s) = true) {δ : ℕ → ℝ}
    (hg : Good b δ) (hs : Srt cs δ) : S.Concl D ds cs δ :=
  (run_sound h hds hcs ho 60 s [] b _ (by simp) hb hk).1 δ hg hs

end Leaf

end ManyMates
