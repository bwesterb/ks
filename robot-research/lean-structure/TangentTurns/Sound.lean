import TangentTurns.Checker

/-!
# The checker is right

Adapted from `TurnsHarmonic.Sound`.
-/

namespace TangentTurns

open TurnsHarmonic

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
attribute [local irreducible] pk hi31

/-! ### Tables -/

namespace Tame
variable {T : ℤ → ℕ} {B : ℕ} (h : Tame T B)
include h

theorem lanes (hB : B ≤ BB) (N : ℕ) : ∀ i < N, (fun i : ℕ => T i) i < BB := fun i _ => (h.lt i).trans_le hB

theorem low (hB : B ≤ BB) : pk2 T % BB ^ 384 = pk 384 fun i => T i := pk_mod (N := 384) (h.lanes hB 384)

/-- Moving a table. -/
theorem rot_eq (hB : B ≤ BB) {a : ℕ} (ha : a ≤ 384) : rot (BB ^ 384) (pk2 T) a = pk 384 fun j => T (j - a) := by
  unfold rot pk2
  rw [show (768 : ℕ) = (384 - a) + (384 + a) by omega, pk_shift (h.lanes hB _), pk_mod fun i _ => (h.lt _).trans_le hB]
  refine pk_congr fun i _ => ?_
  rw [← h.per (i - a)]; congr 1; push_cast [Nat.cast_sub ha]; ring

theorem lane_eq (hB : B ≤ BB) {a : ℕ} (ha : a < 768) : lane (pk2 T) a = T a := lane_pk (h.lanes hB 768) ha

theorem per_nat (a : ℕ) : T ((a % 384 : ℕ) : ℤ) = T a := by
  have key : ∀ q r : ℕ, T ((r + q * 384 : ℕ) : ℤ) = T r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [← ih, ← h.per ((r + q * 384 : ℕ) : ℤ)]; congr 1; push_cast; ring
  conv_rhs => rw [← Nat.mod_add_div a 384, mul_comm 384]
  exact (key _ _).symm

end Tame

theorem wd_zero : wd 0 = 0 := rfl
theorem wd_succ (e : ℕ) : wd (e + 1) = 2 ^ e := by unfold wd; rw [pow_succ]; omega
theorem wd_mono {a b : ℕ} (h : a ≤ b) : wd a ≤ wd b := Nat.div_le_div_right (Nat.pow_le_pow_right (by norm_num) h)

theorem lev8_sound {N : ℕ} {f : ℕ → ℕ} (hN : 2 ^ 7 ≤ N) (hf : ∀ i < N, f i < 2147483648) {K : List ℕ → Bool}
    (h : lev8 (hi31 N) (pk N f) K = true) : ∃ l : List ℕ, K l = true ∧ l.length = 8 ∧ Lev8 N f l := by
  rw [lev8, force_eq] at h
  obtain ⟨l, h1, h2, h3⟩ := allLevels_sound hN hf h
  refine ⟨_, h1, by simp [h2], fun e he a ha i hi => ?_⟩
  cases e with
  | zero =>
    rw [wd_zero] at hi ha
    obtain rfl : i = 0 := by omega
    simp only [List.getD_cons_zero, add_zero] at ha ⊢
    rw [lane_pk (fun i hi => (hf i hi).trans (by norm_num [BB])) ha]
  | succ e =>
    rw [wd_succ] at hi ha
    simpa using h3 e (by simpa using he) a ha i hi

/-! ### Making a price -/

section Price
variable {D : Dat} {S : Sem} (h : DatOK D S)
include h

/-- The sum for a blocker at `a` that is left above the heights `M + v`. -/
def Sfun (T : ℤ → ℕ) (MV : ℕ → ℕ) (a : ℤ) : ℕ := ∑ j ∈ range 384, (T (j - a) - MV j)

omit h in
theorem Sfun_per {T : ℤ → ℕ} {B : ℕ} (hT : Tame T B) (MV : ℕ → ℕ) (a : ℕ) : Sfun T MV ((a + 384 : ℕ) : ℤ) = Sfun T MV a := by
  unfold Sfun
  refine sum_congr rfl fun j _ => ?_
  rw [← hT.per (j - ((a + 384 : ℕ) : ℤ))]; congr 2; push_cast; ring

omit h in
theorem one_sum {T : ℤ → ℕ} (hT : Tame T 8388608) {MV : ℕ → ℕ} (hMV : ∀ j < 384, MV j < 2147483648) {a : ℕ} (ha : a ≤ 384) :
    psub (hi31 384) (rot (BB ^ 384) (pk2 T) a) (pk 384 MV) % 4294967295 = Sfun T MV a := by
  rw [hT.rot_eq (by norm_num [BB]) ha, psub_eq (fun i _ => (hT.lt _).trans (by norm_num)) hMV, pk_sum]
  · rfl
  · refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 8388608 fun j _ => (Nat.sub_le _ _).trans (hT.lt _).le) ?_
    simp [BB]

omit h in
theorem rows_sum {D : Dat} (hg : GcOK D.gc) (hR : D.R = BB ^ 384) {T : ℤ → ℕ} (hT : Tame T 8388608) {MV : ℕ → ℕ}
    (hMV : ∀ j < 384, MV j < 2147483648) :
    gsum D.gc (rowsOf D.gc D.R (pk2 T)) (pk 384 MV) = pk 384 fun i => Sfun T MV i := by
  rw [rowsOf, hR, gsum_eq hg (t := fun j a => T (a - j)) (fun _ _ _ _ => hT.lt _) (fun j hj => hT.rot_eq (by norm_num [BB]) hj.le) hMV]
  refine pk_congr fun a _ => sum_congr rfl fun j _ => ?_
  rw [← hT.even]; congr 2; ring

theorem gTab_eq {c d : ℕ} (hc : c < D.cls.length) (hd : d ≤ 384) (br : Bool) :
    gTab D (S.mu c) d br = pk 384 fun a => S.G D c d br a := by
  have b1 : (65536 : ℕ) ≤ BB := by norm_num [BB]
  unfold gTab Sem.G
  rw [h.FT, h.JT, h.R, h.tF.low b1, h.tJ.low b1, h.tF.rot_eq b1 hd, h.tJ.rot_eq b1 hd]
  split_ifs
  · rw [pk_add, pk_mul, pk_add]
  · rw [pk_add, pk_mul, pk_add]
  · rw [pk_mul, pk_add]

theorem G_lt {c d : ℕ} (hc : c < D.cls.length) (br : Bool) (a : ℤ) : S.G D c d br a < 400000 := by
  have m := h.mu c hc
  have f1 := h.tF.lt a
  have f2 := h.tF.lt (a - d)
  have j1 := h.tJ.lt a
  have j2 := h.tJ.lt (a - d)
  unfold Sem.G
  have k1 : S.mu c * (S.J a + S.J (a - d)) ≤ 2 * (S.J a + S.J (a - d)) := Nat.mul_le_mul_right _ m
  have k2 : S.mu c * S.J a ≤ 2 * S.J a := Nat.mul_le_mul_right _ m
  split_ifs <;> omega

theorem G_per {c d : ℕ} (hc : c < D.cls.length) (br : Bool) (a : ℕ) :
    S.G D c d br ((a + 384 : ℕ) : ℤ) = S.G D c d br a := by
  have e1 : ((a + 384 : ℕ) : ℤ) = a + 384 := by push_cast; ring
  have e2 : ((a : ℤ) + 384 - d) = a - d + 384 := by ring
  unfold Sem.G
  rw [e1, e2, h.tF.per, h.tF.per, h.tJ.per, h.tJ.per]

/-- What the entry of a class holds. -/
def ClsOK (D : Dat) (S : Sem) (d : ℕ) (MV : ℕ → ℕ) (c : ℕ) (w : List ℕ × List ℕ) : Prop :=
  (w.1.length = 8 ∧ Lev8 768 (fun a => Sfun (S.T c) MV a + 384 * S.G D c d false a) w.1) ∧
  (w.2.length = 8 ∧ Lev8 768 (fun a => Sfun (S.T c) MV a + 384 * S.G D c d true a) w.2)

theorem levels_of {c d : ℕ} (hc : c < D.cls.length) (hd : d ≤ 384) {MV : ℕ → ℕ} (br : Bool)
    (hS : ∀ i : ℕ, i < 384 → Sfun (S.T c) MV i < 1073741824) {K : List ℕ → Bool}
    (hk : lev8 D.H2 ((pk 384 (fun i => Sfun (S.T c) MV i) + 384 * gTab D (S.mu c) d br) * (D.R + 1)) K = true) :
    ∃ l : List ℕ, K l = true ∧ l.length = 8 ∧ Lev8 768 (fun a => Sfun (S.T c) MV a + 384 * S.G D c d br a) l := by
  let f : ℕ → ℕ := fun a => Sfun (S.T c) MV a + 384 * S.G D c d br a
  have per : ∀ a, f (384 + a) = f a := fun a => by
    show Sfun _ _ ((384 + a : ℕ) : ℤ) + 384 * S.G D c d br ((384 + a : ℕ) : ℤ) = _
    rw [add_comm 384 a, Sfun_per (h.tT c hc), G_per h hc]
  have small : ∀ i < 384, f i < 2147483648 := fun i hi => by
    have := hS i hi
    have := G_lt h (d := d) hc br i
    show _ + _ < _
    omega
  have e : (pk 384 (fun i => Sfun (S.T c) MV i) + 384 * gTab D (S.mu c) d br) * (D.R + 1) = pk 768 f := by
    rw [gTab_eq h hc hd, pk_mul, pk_add, h.R, show (768 : ℕ) = 384 + 384 by norm_num, pk_append]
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
    ∀ (r : List (ℕ × ℕ × ℕ)) (c0 : ℕ) (K : List (List ℕ × List ℕ) → Bool), D.cls.drop c0 = r →
      clsLoop D d (pk 384 MV) r K = true → ∃ W : List (List ℕ × List ℕ), K W = true ∧
        ∀ i < r.length, ClsOK D S d MV (c0 + i) (W.getD i ([], []))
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
      obtain ⟨l0, k3, k4, k5⟩ := levels_of h hc hd false k2 k1
      have wrap : ∀ l1 : List ℕ, l1.length = 8 → Lev8 768 (fun a => Sfun (S.T c0) MV a + 384 * S.G D c0 d true a) l1 →
          clsLoop D d (pk 384 MV) r (fun W => K ((l0, l1) :: W)) = true → ∃ W : List (List ℕ × List ℕ), K W = true ∧
            ∀ i < ((pk2 (S.T c0), S.mu c0, rowsOf D.gc D.R (pk2 (S.T c0))) :: r).length, ClsOK D S d MV (c0 + i) (W.getD i ([], [])) := by
        intro l1 a1 a2 a3
        obtain ⟨W, w1, w2⟩ := clsLoop_sound hd hMV r (c0 + 1) _ h2 a3
        refine ⟨_, w1, fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨⟨k4, k5⟩, a1, a2⟩
        | succ i =>
          have := w2 i (by simpa using hi)
          rw [show c0 + 1 + i = c0 + (i + 1) by ring] at this
          simpa using this
      by_cases hcen : D.cen = true
      · rw [ite_eq_left hcen] at k3
        obtain ⟨l1, m1, m2, m3⟩ := levels_of h hc hd true k2 k3
        exact wrap l1 m2 m3 m1
      · rw [ite_eq_right hcen] at k3
        refine wrap l0 k4 ?_ k3
        have : ∀ a, S.G D c0 d true a = S.G D c0 d false a := fun a => by unfold Sem.G; simp [hcen]
        simpa only [this] using k5

/-- A valid price for the second base `d`. -/
def DEOK (D : Dat) (S : Sem) (d : ℕ) (x : DE) : Prop :=
  ∃ v : ℕ → ℕ, ∑ j ∈ range 384, v j + (if D.z then Sfun S.T0 (fun j => S.M D d j + v j) 0 else 0) + S.cst D d ≤ x.1 ∧
    ∀ c < D.cls.length, ClsOK D S d (fun j => S.M D d j + v j) c (x.2.getD c ([], []))

theorem mTab_eq {d : ℕ} (hd : d ≤ 384) : mTab D d = pk 384 (S.M D d) := by
  have b1 : (8388608 : ℕ) ≤ BB := by norm_num [BB]
  unfold mTab Sem.M
  rw [h.LT, h.R, h.H1, h.tL.low b1, h.tL.rot_eq b1 hd]
  split_ifs with hc
  · rw [pmin_eq (fun i _ => (h.tL.lt _).trans (by norm_num)) (fun i _ => (h.tL.lt _).trans (by norm_num))]
  · exact pk_congr fun i _ => rfl

omit h in
theorem foldv_sound {H : ℕ} : ∀ (l : List ℕ) (a b : ℕ) (K : ℕ → ℕ → Bool), foldv H l a b K = true → ∃ p q, K p q = true
  | [], a, b, _, h => ⟨a, b, h⟩
  | x :: l, a, b, K, h => by
      rw [foldv, force_eq, force_eq, force_eq, force_eq] at h
      exact foldv_sound l _ _ K h

theorem mkDE_sound {d : ℕ} (hd : d ≤ 384) {b : Box} {mode : ℕ} {K : DE → Bool} (hk : mkDE D b mode d K = true) :
    ∃ x, K x = true ∧ DEOK D S d x := by
  have b1 : (65536 : ℕ) ≤ BB := by norm_num [BB]
  rw [mkDE, force_eq] at hk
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
  have hM : ∀ j, S.M D d j < 8388608 := fun j => by
    unfold Sem.M; split_ifs
    · exact (min_le_left _ _).trans_lt (h.tL.lt _)
    · exact h.tL.lt _
  have hMV : ∀ j < 384, S.M D d j + v j < 2147483648 := fun j hj => by have := hM j; have := hv' j hj; omega
  rw [hv, mTab_eq h hd, pk_add] at hk
  obtain ⟨W, w1, w2⟩ := clsLoop_sound h hd hMV D.cls 0 _ rfl hk
  refine ⟨_, w1, v, ?_, fun c hc => by simpa using w2 c hc⟩
  have s1 : pk 384 v % 4294967295 = ∑ j ∈ range 384, v j := pk_sum (by
    exact lt_of_le_of_lt (sum_le_card_nsmul _ _ 8388607 fun j hj => hv' j (mem_range.1 hj)) (by simp [BB]))
  have s2 : psub D.H1 (D.TZ % D.R) (pk 384 fun i => S.M D d i + v i) % 4294967295 =
      Sfun S.T0 (fun j => S.M D d j + v j) 0 := by
    have := one_sum h.tT0 hMV (a := 0) (by norm_num)
    rw [h.tT0.rot_eq (by norm_num [BB]) (by norm_num)] at this
    rw [h.H1, h.TZ, h.R, h.tT0.low (by norm_num [BB])]
    simpa using this
  have s3 : constN D d = S.cst D d := by
    unfold constN Sem.cst
    rw [h.JS, h.FT, h.JT, h.tJs.lane_eq b1 (by omega), h.tF.lane_eq b1 (by omega), h.tJ.lane_eq b1 (by omega)]
  simp only
  rw [s1, s2, s3]

theorem mkAll_sound {b : Box} {mode : ℕ} : ∀ (ds : List ℕ) (K : List DE → Bool), (∀ d ∈ ds, d ≤ 384) →
    mkAll D b mode ds K = true → ∃ l, K l = true ∧ List.Forall₂ (DEOK D S) ds l
  | [], K, _, hk => ⟨[], hk, .nil⟩
  | d :: ds, K, hd, hk => by
      rw [mkAll] at hk
      obtain ⟨x, hx, ok⟩ := mkDE_sound h (hd d (by simp)) hk
      obtain ⟨l, h1, h2⟩ := mkAll_sound ds _ (fun d' h' => hd d' (by simp [h'])) hx
      exact ⟨_, h1, .cons ok h2⟩

end Price

/-! ### A leaf -/

/-- `e` lies in the box. -/
def InB : Box → (ℕ → ℤ) → Prop
  | [], _ => True
  | (_, lo, x) :: b, e => ((lo : ℤ) ≤ e 0 ∧ e 0 ≤ lo + wd x) ∧ InB b fun i => e (i + 1)

section Leaf
variable {D : Dat} {S : Sem} (h : DatOK D S)
include h

/-- Weak duality, and the maxima over the windows. -/
theorem sumW_sound {d : ℕ} {x : DE} {v : ℕ → ℕ}
    (hx : ∀ c < D.cls.length, ClsOK D S d (fun j => S.M D d j + v j) c (x.2.getD c ([], []))) :
    ∀ (b : Box) (bt : ℕ) (e : ℕ → ℤ), boxOK b = true → (∀ y ∈ b, y.1 < D.cls.length) → InB b e →
      ∑ j ∈ range 384, (S.mxl (b.map Prod.fst) e j - (S.M D d j + v j)) + 384 * Sem.Gsum D S (b.map Prod.fst) bt e d ≤
        sumW x b bt
  | [], bt, e, _, _, _ => by simp [Sem.mxl, Sem.Gsum, sumW]
  | (c, lo, w) :: b, bt, e, hb, hc, he => by
      rw [boxOK, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨h1, h2⟩ := hb
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      obtain ⟨⟨e1, e2⟩, e3⟩ := he
      have ih := sumW_sound hx b (bt / 2) (fun i => e (i + 1)) h2 (fun y hy => hc y (by simp [hy])) e3
      obtain ⟨i, hi⟩ := Int.le.dest e1
      have hi2 : i ≤ wd w := by
        have : (i : ℤ) ≤ wd w := by linarith
        exact_mod_cast this
      have hcl := hx c (hc (c, lo, w) (by simp))
      have he0 : e 0 = ((lo + i : ℕ) : ℤ) := by rw [← hi]; push_cast; ring
      have one : Sfun (S.T c) (fun j => S.M D d j + v j) (e 0) + 384 * S.G D c d (!Nat.beq (bt % 2) 0) (e 0) ≤
          (if Nat.beq (bt % 2) 0 then lk (x.2.getD c ([], [])).1 w lo else lk (x.2.getD c ([], [])).2 w lo) := by
        rw [he0]
        cases hbt : Nat.beq (bt % 2) 0
        · exact hcl.2.2 w (by rw [hcl.2.1]; exact h1.1) lo (h1.2.trans (by norm_num)) i hi2
        · exact hcl.1.2 w (by rw [hcl.1.1]; exact h1.1) lo (h1.2.trans (by norm_num)) i hi2
      have two : ∑ j ∈ range 384, (S.mxl (((c, lo, w) :: b).map Prod.fst) e j - (S.M D d j + v j)) ≤
          Sfun (S.T c) (fun j => S.M D d j + v j) (e 0) +
            ∑ j ∈ range 384, (S.mxl (b.map Prod.fst) (fun i => e (i + 1)) j - (S.M D d j + v j)) := by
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
    S.massL D (b.map Prod.fst) d e + 384 * Sem.Gsum D S (b.map Prod.fst) bt e d + S.cst D d ≤ x.1 + sumW x b bt := by
  obtain ⟨v, h1, h2⟩ := hx
  have h3 := sumW_sound h h2 b bt e hb hc he
  have h4 : S.massL D (b.map Prod.fst) d e ≤ ∑ j ∈ range 384, v j +
      (if D.z then Sfun S.T0 (fun j => S.M D d j + v j) 0 else 0) +
      ∑ j ∈ range 384, (S.mxl (b.map Prod.fst) e j - (S.M D d j + v j)) := by
    unfold Sem.massL
    split_ifs
    · rw [Sfun, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [sub_zero]; omega
    · rw [add_zero, ← sum_add_distrib]
      exact sum_le_sum fun j _ => by omega
  linarith

omit h in
theorem le_maxL : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ maxL l
  | y :: l, x, h => by
      rw [maxL]
      rcases List.mem_cons.1 h with rfl | h
      exacts [le_max_left _ _, (le_maxL h).trans (le_max_right _ _)]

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
theorem pts_ok {z : Bool} {b : Box} {e : ℕ → ℤ} (hb : boxOK b = true) (he : InB b e) {i : ℕ} (hi : i < (pts z b).length) :
    PtOK ((pts z b).getD i (0, 0, 0)) (Sem.pe z e i) := by
  cases z with
  | false =>
    have := box_pts b e hb he i (by simpa [pts] using hi)
    simpa [pts, Sem.pe] using this
  | true =>
    cases i with
    | zero => simp [pts, Sem.pe, PtOK]
    | succ i =>
      have := box_pts b e hb he i (by simpa [pts] using hi)
      simpa [pts, Sem.pe] using this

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

theorem xsum_ok {b : Box} {e : ℕ → ℤ} (hb : boxOK b = true) (he : InB b e) :
    ∀ o : List (ℕ × ℕ), (∀ p ∈ o, p.1 < (pts D.z b).length ∧ p.2 < (pts D.z b).length) →
      S.Xs D.z e o ≤ xsum D.XL (pts D.z b) o
  | [], _ => le_rfl
  | (i, j) :: o, ho => by
      rw [Sem.Xs, xsum]
      have := ho (i, j) (by simp)
      exact add_le_add (xval_ok h (pts_ok hb he this.1) (pts_ok hb he this.2))
        (xsum_ok hb he o fun p hp => ho p (by simp [hp]))

/-- The matchings use existing points. -/
def OptsOK (D : Dat) (m : ℕ) : Prop :=
  ∀ o ∈ D.opts, ∀ p ∈ o, p.1 < (if D.z then 1 else 0) + m ∧ p.2 < (if D.z then 1 else 0) + m

omit h in
theorem pts_length (z : Bool) (b : Box) : (pts z b).length = (if z then 1 else 0) + b.length := by
  cases z <;> simp [pts, add_comm]

/-- `δ` lies in the box, sorted within the classes, below 384. -/
def Good : Box → (ℕ → ℝ) → Prop
  | [], _ => True
  | (_, lo, x) :: b, δ => ((lo : ℝ) ≤ δ 0 ∧ δ 0 ≤ lo + wd x) ∧ Good b fun i => δ (i + 1)

def Srt : List ℕ → (ℕ → ℝ) → Prop
  | [], _ => True
  | [_], δ => δ 0 < 384
  | c :: c' :: cs, δ => δ 0 < 384 ∧ (c = c' → δ 0 ≤ δ 1) ∧ Srt (c' :: cs) fun i => δ (i + 1)

omit h in
theorem inB_of : ∀ (b : Box) (δ : ℕ → ℝ) (e : ℕ → ℤ), Good b δ → (∀ k < b.length, |(e k : ℝ) - δ k| < 1) → InB b e
  | [], _, _, _, _ => trivial
  | (c, lo, w) :: b, δ, e, hg, hn => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hg
      have h0 := abs_lt.1 (hn 0 (by simp))
      refine ⟨⟨?_, ?_⟩, inB_of b _ _ h3 fun k hk => hn (k + 1) (by simpa using hk)⟩
      · have : ((lo : ℤ) : ℝ) < ((e 0 + 1 : ℤ) : ℝ) := by push_cast; linarith [h0.1]
        have : (lo : ℤ) < e 0 + 1 := by exact_mod_cast this
        omega
      · have : ((e 0 : ℤ) : ℝ) < ((lo + wd w + 1 : ℤ) : ℝ) := by push_cast; linarith [h0.2]
        have : e 0 < (lo : ℤ) + wd w + 1 := by exact_mod_cast this
        omega

theorem leaf_sound {ds : List ℕ} {es : List DE} (hes : List.Forall₂ (DEOK D S) ds es) {b : Box}
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (ho : OptsOK D b.length) (hk : leafOK D es b = true) {δ : ℕ → ℝ} (hg : Good b δ) :
    S.Concl D ds (b.map Prod.fst) δ := by
  rw [leafOK, Bool.and_eq_true, force_eq, force_eq, List.any_eq_true] at hk
  obtain ⟨hb, o, hoo, hle⟩ := hk
  rw [Nat.ble_eq] at hle
  refine ⟨o, hoo, bits es b, fun d hd e he => ?_⟩
  have hin := inB_of b δ e hg (by simpa using he)
  obtain ⟨x, hx, hdx⟩ : ∃ x ∈ es, DEOK D S d x := by
    clear hle hb hg hoo
    induction hes with
    | nil => simp at hd
    | cons h1 _ ih =>
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨_, by simp, h1⟩
      · obtain ⟨x, h2, h3⟩ := ih hd
        exact ⟨x, by simp [h2], h3⟩
  have h1 := mass_le h hdx (bt := bits es b) hb hc hin
  have h2 := le_maxL (List.mem_map_of_mem (f := fun x : DE => x.1 + sumW x b (bits es b)) hx)
  have h3 := xsum_ok h hb hin o (by rw [pts_length]; exact ho o hoo)
  have h4 := (h1.trans h2)
  rw [mul_add]
  omega

/-! ### The tree -/

omit h in
theorem bad_sound : ∀ (b : Box) (δ : ℕ → ℝ), bad b = true → Good b δ → Srt (b.map Prod.fst) δ → False
  | [], _, h, _, _ => by simp [bad] at h
  | [(c, lo, w)], δ, h, hg, hs => by
      rw [bad, Nat.ble_eq] at h
      have h' : (384 : ℝ) ≤ lo := by exact_mod_cast h
      have h1 := hg.1.1
      have h2 : δ 0 < 384 := hs
      linarith
  | (c, lo, w) :: (c', lo', w') :: b, δ, h, hg, hs => by
      rw [bad, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at h
      obtain ⟨h1, h2, h3⟩ := hs
      rcases h with (h | ⟨e, h⟩) | h
      · have h' : (384 : ℝ) ≤ lo := by exact_mod_cast h
        have := hg.1.1
        linarith
      · have h' : (lo' : ℝ) + wd w' < lo := by exact_mod_cast h
        have := hg.1.1
        have := hg.2.1.2
        have := h2 e
        simp only [zero_add] at *
        linarith
      · exact bad_sound ((c', lo', w') :: b) _ h hg.2 h3

omit h in
theorem half_fst (up : Bool) : ∀ (k : ℕ) (b : Box), (half up k b).map Prod.fst = b.map Prod.fst
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, (c, lo, w) :: b => by rw [half]; split_ifs <;> rfl
  | k + 1, x :: b => by rw [half, List.map_cons, List.map_cons, half_fst up k b]

omit h in
theorem half_cover : ∀ (k : ℕ) (b : Box) (δ : ℕ → ℝ), Good b δ → Good (half false k b) δ ∨ Good (half true k b) δ
  | 0, [], _, h => Or.inl h
  | _ + 1, [], _, h => Or.inl h
  | 0, (c, lo, w) :: b, δ, ⟨⟨h1, h2⟩, h3⟩ => by
      rw [half, half]
      by_cases hw : w ≤ 1
      · rw [ite_eq_left (by simpa [Nat.ble_eq] using hw)]; exact Or.inl ⟨⟨h1, h2⟩, h3⟩
      · rw [ite_eq_right (by simpa [Nat.ble_eq] using hw), ite_eq_right (by simpa [Nat.ble_eq] using hw)]
        obtain ⟨w, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
        have e : wd (w + 2) = wd (w + 1) + wd (w + 1) := by rw [wd_succ, wd_succ, pow_succ]; ring
        rw [e] at h2
        push_cast at h2
        by_cases hm : δ 0 ≤ lo + wd (w + 1)
        · exact Or.inl ⟨⟨h1, hm⟩, h3⟩
        · refine Or.inr ⟨⟨?_, ?_⟩, h3⟩
          · show ((lo + wd (w + 1) : ℕ) : ℝ) ≤ δ 0
            push_cast; exact (not_le.1 hm).le
          · show δ 0 ≤ ((lo + wd (w + 1) : ℕ) : ℝ) + wd (w + 1)
            push_cast; linarith
  | k + 1, (c, lo, w) :: b, δ, ⟨h1, h2⟩ => by
      rcases half_cover k b _ h2 with h | h
      exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨h1, h⟩]

/-! ### The corners of a small box -/

omit h in
theorem boxCorners_mem : ∀ (b : Box) (e : ℕ → ℤ), (b.all fun x => Nat.beq x.2.2 1) = true → InB b e →
    ∃ p ∈ boxCorners b, InB p e ∧ p.map Prod.fst = b.map Prod.fst
  | [], _, _, _ => ⟨[], by simp [boxCorners], trivial, rfl⟩
  | (c, lo, w) :: b, e, hb, he => by
      rw [List.all_cons, Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨rfl, hb⟩ := hb
      obtain ⟨p, h1, h2, h3⟩ := boxCorners_mem b _ hb he.2
      have e1 := he.1.1
      have e2 := he.1.2
      have e3 : wd 1 = 1 := rfl
      rw [boxCorners, force_eq]
      rw [e3] at e2
      by_cases h0 : e 0 = lo
      · exact ⟨(c, lo, 0) :: p, List.mem_flatMap.2 ⟨p, h1, by simp⟩, ⟨⟨h0.ge, by rw [h0, wd_zero]; simp⟩, h2⟩, by simp [h3]⟩
      · have h0 : e 0 = ((lo + 1 : ℕ) : ℤ) := by push_cast at e2 ⊢; omega
        exact ⟨(c, lo + 1, 0) :: p, List.mem_flatMap.2 ⟨p, h1, by simp⟩, ⟨⟨h0.ge, by rw [h0, wd_zero]; simp⟩, h2⟩, by simp [h3]⟩

theorem corn_sound {ds : List ℕ} {es : List DE} (hes : List.Forall₂ (DEOK D S) ds es) {b : Box}
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (ho : OptsOK D b.length) (hk : cornOK D es b = true) {δ : ℕ → ℝ} (hg : Good b δ) :
    S.Concl D ds (b.map Prod.fst) δ := by
  rw [cornOK, Bool.and_eq_true, force_eq, List.any_eq_true] at hk
  obtain ⟨hw, o, hoo, hall⟩ := hk
  refine ⟨o, hoo, bits es b, fun d hd e he => ?_⟩
  obtain ⟨p, hp, hin, hm⟩ := boxCorners_mem b e hw (inB_of b δ e hg (by simpa using he))
  have hq := List.all_eq_true.1 hall p hp
  rw [Bool.and_eq_true, Nat.ble_eq] at hq
  obtain ⟨hb, hle⟩ := hq
  have hc' : ∀ y ∈ p, y.1 < D.cls.length := fun y hy => by
    have : y.1 ∈ b.map Prod.fst := hm ▸ List.mem_map_of_mem hy
    obtain ⟨y', h1, h2⟩ := List.mem_map.1 this
    exact h2 ▸ hc y' h1
  have hl : p.length = b.length := by simpa using congrArg List.length hm
  obtain ⟨x, hx, hdx⟩ : ∃ x ∈ es, DEOK D S d x := by
    clear hall hg hoo hle
    induction hes with
    | nil => simp at hd
    | cons h1 _ ih =>
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨_, by simp, h1⟩
      · obtain ⟨x, h2, h3⟩ := ih hd
        exact ⟨x, by simp [h2], h3⟩
  have h1 := mass_le h hdx (bt := bits es b) hb hc' hin
  have h2 := le_maxL (List.mem_map_of_mem (f := fun x : DE => x.1 + sumW x p (bits es b)) hx)
  have h3 := xsum_ok h hb hin o (by rw [pts_length, hl]; exact ho o hoo)
  have h4 := (h1.trans h2)
  rw [hm] at h4
  rw [mul_add]
  omega

theorem run_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 384) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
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
      by_cases h3 : Nat.blt (s % 256) 132 = true
      · rw [ite_eq_left h3] at hk
        split at hk
        · simp at hk
        · rename_i e r hr
          rw [Bool.and_eq_true] at hk
          have he : e ∈ ps := List.mem_of_mem_drop (i := s % 256 - 8) (by rw [hr]; simp)
          exact ⟨fun δ hg _ => hb ▸ leaf_sound h (hps e he) hc (hl ▸ ho) hk.1 hg, _, _, hps, hk.2⟩
      rw [ite_eq_right h3] at hk
      split at hk
      · simp at hk
      · rename_i e r hr
        rw [Bool.and_eq_true] at hk
        have he : e ∈ ps := List.mem_of_mem_drop (i := s % 256 - 132) (by rw [hr]; simp)
        exact ⟨fun δ hg _ => hb ▸ corn_sound h (hps e he) hc (hl ▸ ho) hk.1 hg, _, _, hps, hk.2⟩

/-- **A finished job.** -/
theorem job_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 384) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
    (ho : OptsOK D cs.length) {b : Box} (hb : b.map Prod.fst = cs) {s : ℕ} (hk : job D (ds, b, s) = true) {δ : ℕ → ℝ}
    (hg : Good b δ) (hs : Srt cs δ) : S.Concl D ds cs δ :=
  (run_sound h hds hcs ho 60 s [] b _ (by simp) hb hk).1 δ hg hs

omit h in
theorem box0_good : ∀ (cs : List ℕ) (δ : ℕ → ℝ), (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ 384) → Good (box0 cs) δ
  | [], _, _, _ => trivial
  | c :: cs, δ, h0, h1 => by
      refine ⟨⟨by simpa using h0 0, ?_⟩, box0_good cs _ (fun i => h0 _) fun i => h1 _⟩
      have := h1 0
      have e : wd 10 = 512 := by norm_num [wd]
      rw [e]; norm_num; linarith

/-- The box `b` is made of boxes of `P` and of boxes without a sorted position. -/
def cover (P : List Box) : ℕ → Box → Bool
  | 0, _ => false
  | f + 1, b => P.elem b || bad b ||
      (cover P f (half false (b.findIdx fun x => (b.all fun y => Nat.ble y.2.2 x.2.2)) b) &&
        cover P f (half true (b.findIdx fun x => (b.all fun y => Nat.ble y.2.2 x.2.2)) b))

omit h in
theorem cover_sound {P : List Box} {cs : List ℕ} {C : (ℕ → ℝ) → Prop} (hP : ∀ b ∈ P, ∀ δ, Good b δ → Srt cs δ → C δ) :
    ∀ (f : ℕ) (b : Box), b.map Prod.fst = cs → cover P f b = true → ∀ δ, Good b δ → Srt cs δ → C δ
  | 0, _, _, h, _, _, _ => by simp [cover] at h
  | f + 1, b, hb, h, δ, hg, hs => by
      rw [cover, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | ⟨h1, h2⟩
      · exact hP b (List.elem_iff.1 h) δ hg hs
      · exact (bad_sound b δ h hg (hb ▸ hs)).elim
      · rcases half_cover _ b δ hg with h | h
        exacts [cover_sound hP f _ ((half_fst _ _ _).trans hb) h1 δ h hs, cover_sound hP f _ ((half_fst _ _ _).trans hb) h2 δ h hs]

end Leaf

end TangentTurns
