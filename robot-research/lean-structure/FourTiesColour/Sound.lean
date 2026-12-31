import FourTiesColour.Checker

/-!
# The checker is right
-/

namespace FourTiesColour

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
theorem sfold_step (H R TT MV a acc : ℕ) (K : ℕ → Bool) : sfold H R TT MV (a + 1) acc K =
    (Nat.blt (psub H (rot R TT a) MV % 4294967295) 1073741824 &&
      sfold H R TT MV a (psub H (rot R TT a) MV % 4294967295 + acc * 4294967296) K) := by
  rw [sfold, force_eq, force_eq]; rfl

omit h in
theorem sfold_gen {H R TT MV m : ℕ} (s : ℕ → ℕ) (hs : ∀ a < m, psub H (rot R TT a) MV % 4294967295 = s a) :
    ∀ (a N acc : ℕ) (K : ℕ → Bool), a ≤ m → acc = pk N (fun i => s (a + i)) → sfold H R TT MV a acc K = true →
      K (pk (a + N) s) = true ∧ ∀ i < a, s i < 1073741824 := by
  intro a
  induction a with
  | zero =>
    intro N acc K _ hacc hk
    rw [sfold, hacc] at hk
    simp only [zero_add] at hk ⊢
    exact ⟨hk, fun i hi => by omega⟩
  | succ a ih =>
    intro N acc K ha hacc hk
    rw [sfold_step, hs a (by omega), Bool.and_eq_true] at hk
    obtain ⟨h1, h2⟩ := hk
    have h1 : s a < 1073741824 := by simpa [Nat.blt_eq] using h1
    have := ih (N + 1) _ K (by omega) (by
      have e2 : (pk N fun i => s (a + 1 + i)) = pk N fun i => s (a + (i + 1)) := pk_congr fun i _ => by congr 1; ring
      rw [pk_succ, hacc, add_zero, mul_comm, e2]; rfl) h2
    rw [show a + 1 + N = a + (N + 1) by ring]
    refine ⟨this.1, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    exacts [this.2 i h, h1]

omit h in
theorem sfold_sound {T : ℤ → ℕ} (hT : Tame T 8388608) {MV : ℕ → ℕ} (hMV : ∀ j < 384, MV j < 2147483648) {K : ℕ → Bool}
    (hk : sfold (hi31 384) (BB ^ 384) (pk2 T) (pk 384 MV) 384 0 K = true) :
    K (pk 384 fun i => Sfun T MV i) = true ∧ ∀ i : ℕ, i < 384 → Sfun T MV i < 1073741824 :=
  sfold_gen (m := 384) (fun i : ℕ => Sfun T MV i) (fun a ha => one_sum hT hMV ha.le) 384 0 0 K le_rfl
    (by rw [pk]) hk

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

/-- `w` holds the values of `f` and its maxima over the windows. -/
def RowOK (f : ℕ → ℕ) (w : ℕ × List ℕ) : Prop := (∀ a < 768, lane w.1 a = f a) ∧ w.2.length = 7 ∧ Lev 768 f w.2

/-- What the entry of a class holds. -/
def ClsOK (D : Dat) (S : Sem) (d : ℕ) (MV : ℕ → ℕ) (c : ℕ) (w : Ent) : Prop :=
  RowOK (fun a => Sfun (S.T c) MV a + 384 * S.G D c d false a) w.1 ∧
  RowOK (fun a => Sfun (S.T c) MV a + 384 * S.G D c d true a) w.2

theorem levels_of {c d : ℕ} (hc : c < D.cls.length) (hd : d ≤ 384) {MV : ℕ → ℕ} (br : Bool)
    (hS : ∀ i : ℕ, i < 384 → Sfun (S.T c) MV i < 1073741824) {K : ℕ → List ℕ → Bool}
    (hk : (force ((pk 384 (fun i => Sfun (S.T c) MV i) + 384 * gTab D (S.mu c) d br) * (D.R + 1)) fun A0 =>
      allLevels D.H2 7 A0 (K A0)) = true) :
    ∃ w : ℕ × List ℕ, K w.1 w.2 = true ∧ RowOK (fun a => Sfun (S.T c) MV a + 384 * S.G D c d br a) w := by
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
  rw [force_eq, e, h.H2] at hk
  have small' : ∀ i < 768, f i < 2147483648 := fun i hi => ?_
  · obtain ⟨l, h1, h2, h3⟩ := allLevels_sound (by norm_num) small' hk
    exact ⟨(_, l), h1, fun a ha => lane_pk (fun i hi => (small' i hi).trans (by norm_num [BB])) ha, h2, h3⟩
  by_cases h' : i < 384
  · exact small i h'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h')
    have := small j (by omega)
    rwa [← per] at this

theorem clsLoop_sound {d : ℕ} (hd : d ≤ 384) {MV : ℕ → ℕ} (hMV : ∀ j < 384, MV j < 2147483648) :
    ∀ (r : List (ℕ × ℕ)) (c0 : ℕ) (K : List Ent → Bool), D.cls.drop c0 = r →
      clsLoop D d (pk 384 MV) r K = true → ∃ W : List Ent, K W = true ∧
        ∀ i < r.length, ClsOK D S d MV (c0 + i) (W.getD i e0)
  | [], _, K, _, hk => ⟨[], hk, fun i hi => by simp at hi⟩
  | (TT, mul) :: r, c0, K, hr, hk => by
      have hc : c0 < D.cls.length := by
        by_contra hn
        rw [List.drop_eq_nil_of_le (not_lt.1 hn)] at hr; simp at hr
      have he := h.cls c0 hc
      have h1 : D.cls.getD c0 (0, 0) = (TT, mul) := by
        have := congrArg (fun l => l.getD 0 (0, 0)) hr
        simpa [List.getD_eq_getElem?_getD] using this
      have h2 : D.cls.drop (c0 + 1) = r := by
        rw [← List.drop_drop, hr]; rfl
      rw [h1, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [clsLoop, force_eq, force_eq, h.H1, h.R] at hk
      obtain ⟨k1, k2⟩ := sfold_sound (h.tT c0 hc) hMV hk
      rw [← h.R] at k1
      by_cases hcen : D.cen = true
      · obtain ⟨w0, k3, k4⟩ := levels_of h hc hd false (K := fun A0 l0 => if D.cen = true then
          force ((pk 384 (fun i => Sfun (S.T c0) MV i) + 384 * gTab D (S.mu c0) d true) * (D.R + 1)) fun A1 => allLevels D.H2 7 A1 fun l1 =>
            clsLoop D d (pk 384 MV) r fun W => K (((A0, l0), (A1, l1)) :: W)
          else clsLoop D d (pk 384 MV) r fun W => K (((A0, l0), (A0, l0)) :: W)) k2 k1
        rw [ite_eq_left hcen] at k3
        obtain ⟨w1, m1, m2⟩ := levels_of h hc hd true (K := fun A1 l1 => clsLoop D d (pk 384 MV) r fun W => K ((w0, (A1, l1)) :: W)) k2 k3
        obtain ⟨W, w2, w3⟩ := clsLoop_sound hd hMV r (c0 + 1) _ h2 m1
        refine ⟨_, w2, fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨k4, m2⟩
        | succ i =>
          have := w3 i (by simpa using hi)
          rw [show c0 + 1 + i = c0 + (i + 1) by ring] at this
          simpa using this
      · obtain ⟨w0, k3, k4⟩ := levels_of h hc hd false (K := fun A0 l0 => if D.cen = true then
          force ((pk 384 (fun i => Sfun (S.T c0) MV i) + 384 * gTab D (S.mu c0) d true) * (D.R + 1)) fun A1 => allLevels D.H2 7 A1 fun l1 =>
            clsLoop D d (pk 384 MV) r fun W => K (((A0, l0), (A1, l1)) :: W)
          else clsLoop D d (pk 384 MV) r fun W => K (((A0, l0), (A0, l0)) :: W)) k2 k1
        rw [ite_eq_right hcen] at k3
        obtain ⟨W, w2, w3⟩ := clsLoop_sound hd hMV r (c0 + 1) _ h2 k3
        refine ⟨_, w2, fun i hi => ?_⟩
        cases i with
        | zero =>
          refine ⟨k4, ?_⟩
          have : ∀ a, S.G D c0 d true a = S.G D c0 d false a := fun a => by unfold Sem.G; simp [hcen]
          show RowOK (fun a => Sfun (S.T c0) MV a + 384 * S.G D c0 d true a) w0
          simp only [this]; exact k4
        | succ i =>
          have := w3 i (by simpa using hi)
          rw [show c0 + 1 + i = c0 + (i + 1) by ring] at this
          simpa using this

/-- A valid price for the second base `d`. -/
def DEOK (D : Dat) (S : Sem) (d : ℕ) (x : DE) : Prop :=
  ∃ v : ℕ → ℕ, ∑ j ∈ range 384, v j + (if D.z then Sfun S.T0 (fun j => S.M D d j + v j) 0 else 0) + S.cst D d ≤ x.1 ∧
    ∀ c < D.cls.length, ClsOK D S d (fun j => S.M D d j + v j) c (x.2.getD c e0)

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
  generalize (if Nat.beq (mode % 2) 1 then (p + q) >>> 1 else if Nat.beq mode 4 then (p + 3 * q) >>> 2 else q) = X at hk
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
  | (_, lo, x) :: b, e => ((lo : ℤ) ≤ e 0 ∧ e 0 ≤ lo + 2 ^ x) ∧ InB b fun i => e (i + 1)

section Leaf
variable {D : Dat} {S : Sem} (h : DatOK D S)
include h

/-- Weak duality, and the maxima over the windows. -/
theorem sumW_sound {d : ℕ} {x : DE} {v : ℕ → ℕ}
    (hx : ∀ c < D.cls.length, ClsOK D S d (fun j => S.M D d j + v j) c (x.2.getD c e0)) :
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
      have hi2 : i ≤ 2 ^ w := by
        have : (i : ℤ) ≤ (2 : ℤ) ^ w := by linarith
        exact_mod_cast this
      have hcl := hx c (hc (c, lo, w) (by simp))
      have he0 : e 0 = ((lo + i : ℕ) : ℤ) := by rw [← hi]; push_cast; ring
      have one : Sfun (S.T c) (fun j => S.M D d j + v j) (e 0) + 384 * S.G D c d (!Nat.beq (bt % 2) 0) (e 0) ≤
          (if Nat.beq (bt % 2) 0 then lk (x.2.getD c e0).1.2 w lo else lk (x.2.getD c e0).2.2 w lo) := by
        rw [he0]
        cases hbt : Nat.beq (bt % 2) 0
        · exact hcl.2.2.2 w (by rw [hcl.2.2.1]; exact h1.1) lo (h1.2.trans (by norm_num)) i hi2
        · exact hcl.1.2.2 w (by rw [hcl.1.2.1]; exact h1.1) lo (h1.2.trans (by norm_num)) i hi2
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
  (p.1 : ℤ) ≤ a ∧ a ≤ p.2.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.1 + 2 ^ p.2.2 ∧ p.2.1 < 512 ∧ p.2.2 < 7

omit h in
theorem box_pts : ∀ (b : Box) (e : ℕ → ℤ), boxOK b = true → InB b e → ∀ i < b.length,
    PtOK ((b.map fun x => (x.2.1, x.2.1 + 2 ^ x.2.2, x.2.2)).getD i (0, 0, 0)) (e i)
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
  have w1 : 2 ^ p.2.2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have w2 : 2 ^ q.2.2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have w7 : w < 7 := max_lt p6 q6
  have w8 : 2 ^ w ≤ 64 := (Nat.pow_le_pow_right (by norm_num) (show w ≤ 6 by omega)).trans (by norm_num)
  have shift : ∀ k : ℤ, S.X (k + 768) = S.X k := fun k => by
    rw [show k + 768 = k + 384 + 384 by ring, h.tX.per, h.tX.per]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = a - c + 768 := ⟨(a - c + 768).toNat, Int.toNat_of_nonneg (by omega)⟩
  have e : S.X (a - c) = S.X k := by rw [hk, shift]
  rw [e]
  unfold xval
  simp only [← hw]
  by_cases hs : k ≤ 768 + p.1 - q.2.1 + 2 ^ w
  · refine le_trans ?_ (le_max_left _ _)
    have := hl w (by omega) (768 + p.1 - q.2.1) (by omega) (k - (768 + p.1 - q.2.1)) (by omega)
    rwa [show 768 + p.1 - q.2.1 + (k - (768 + p.1 - q.2.1)) = k by omega] at this
  · refine le_trans ?_ (le_max_right _ _)
    have := hl w (by omega) (768 + p.2.1 - q.1 - 2 ^ w) (by omega) (k - (768 + p.2.1 - q.1 - 2 ^ w)) (by omega)
    rwa [show 768 + p.2.1 - q.1 - 2 ^ w + (k - (768 + p.2.1 - q.1 - 2 ^ w)) = k by omega] at this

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

/-- `δ` lies in the box. -/
def Good : Box → (ℕ → ℝ) → Prop
  | [], _ => True
  | (_, lo, x) :: b, δ => ((lo : ℝ) ≤ δ 0 ∧ δ 0 ≤ lo + 2 ^ x) ∧ Good b fun i => δ (i + 1)

/-- Sorted within the classes, below `n`. -/
def Srt (n : ℕ) : List ℕ → (ℕ → ℝ) → Prop
  | [], _ => True
  | [_], δ => δ 0 < n
  | c :: c' :: cs, δ => δ 0 < n ∧ (c = c' → δ 0 ≤ δ 1) ∧ Srt n (c' :: cs) fun i => δ (i + 1)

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
      · have : ((e 0 : ℤ) : ℝ) < ((lo + 2 ^ w + 1 : ℤ) : ℝ) := by push_cast; linarith [h0.2]
        have : e 0 < (lo : ℤ) + 2 ^ w + 1 := by exact_mod_cast this
        omega

/-- The sums of a price at single positions. -/
def sumE (D : Dat) (S : Sem) (d : ℕ) (MV : ℕ → ℕ) : List ℕ → ℕ → (ℕ → ℤ) → ℕ
  | [], _, _ => 0
  | c :: cs, bt, e => (Sfun (S.T c) MV (e 0) + 384 * S.G D c d (!Nat.beq (bt % 2) 0) (e 0)) + sumE D S d MV cs (bt / 2) fun i => e (i + 1)

omit h in
theorem sumE_sound (d : ℕ) (MV : ℕ → ℕ) : ∀ (cs : List ℕ) (bt : ℕ) (e : ℕ → ℤ),
    ∑ j ∈ range 384, (S.mxl cs e j - MV j) + 384 * Sem.Gsum D S cs bt e d ≤ sumE D S d MV cs bt e
  | [], bt, e => by simp [Sem.mxl, Sem.Gsum, sumE]
  | c :: cs, bt, e => by
      have ih := sumE_sound d MV cs (bt / 2) fun i => e (i + 1)
      have two : ∑ j ∈ range 384, (S.mxl (c :: cs) e j - MV j) ≤
          Sfun (S.T c) MV (e 0) + ∑ j ∈ range 384, (S.mxl cs (fun i => e (i + 1)) j - MV j) := by
        rw [Sfun, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        show max (S.T c (j - e 0)) (S.mxl cs (fun i => e (i + 1)) j) - _ ≤ _
        omega
      rw [Sem.Gsum, sumE, mul_add]
      linarith

omit h in
theorem allTo_get : ∀ {n : ℕ} {f : ℕ → Bool}, allTo n f = true → ∀ i ≤ n, f i = true
  | 0, f, h, i, hi => by obtain rfl : i = 0 := by omega
                         exact h
  | n + 1, f, h, i, hi => by
      rw [allTo, Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h1 | rfl
      exacts [allTo_get h.2 i (by omega), h.1]

theorem xraw_eq (hz : D.z = false) {e : ℕ → ℤ} {ps : List ℕ} (hp : ∀ i, i < ps.length → (ps.getD i 0 : ℤ) = e i ∧ ps.getD i 0 < 512) :
    ∀ o : List (ℕ × ℕ), (∀ p ∈ o, p.1 < ps.length ∧ p.2 < ps.length) → xraw D.XT ps o = S.Xs D.z e o
  | [], _ => rfl
  | (i, j) :: o, ho => by
      obtain ⟨h1, h2⟩ := ho (i, j) (by simp)
      have a1 := hp i h1
      have a2 := hp j h2
      rw [xraw, Sem.Xs, xraw_eq hz hp o fun p hp => ho p (by simp [hp]), h.XT,
        lane_pk (fun k _ => (h.tX.lt _).trans (by norm_num [BB])) (by omega), hz]
      congr 1
      show S.X _ = S.X (e i - e j)
      rw [← a1.1, ← a2.1, ← h.tX.per ((ps.getD i 0 : ℤ) - ps.getD j 0), ← h.tX.per ((ps.getD i 0 : ℤ) - ps.getD j 0 + 384)]
      congr 1; omega

theorem exGo_sound (hz : D.z = false) {d : ℕ} {MV : ℕ → ℕ} {x : DE} (hx : ∀ c < D.cls.length, ClsOK D S d MV c (x.2.getD c e0))
    {o : List (ℕ × ℕ)} {cap : ℕ} : ∀ (b : Box) (bt : ℕ) (ps : List ℕ) (acc : ℕ) (e : ℕ → ℤ), boxOK b = true →
      (∀ y ∈ b, y.1 < D.cls.length) → (∀ p ∈ o, p.1 < ps.length + b.length ∧ p.2 < ps.length + b.length) →
      (∀ i, i < ps.length → (ps.getD i 0 : ℤ) = e i ∧ ps.getD i 0 < 512) → InB b (fun i => e (ps.length + i)) →
      exGo D.XT x o cap b bt ps acc = true → acc + sumE D S d MV (b.map Prod.fst) bt (fun i => e (ps.length + i)) + 384 * S.Xs D.z e o ≤ cap
  | [], bt, ps, acc, e, _, _, ho, hp, _, hk => by
      rw [exGo, Nat.ble_eq, xraw_eq h hz hp o fun p hp => by simpa using ho p hp] at hk
      simpa [sumE] using hk
  | (c, lo, w) :: b, bt, ps, acc, e, hb, hc, ho, hp, he, hk => by
      rw [boxOK, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨h1, h2⟩ := hb
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      obtain ⟨⟨e1, e2⟩, e3⟩ := he
      simp only [add_zero] at e1 e2
      obtain ⟨i, hi⟩ := Int.le.dest e1
      have hi2 : i ≤ 2 ^ w := by
        have : (i : ℤ) ≤ (2 : ℤ) ^ w := by linarith
        exact_mod_cast this
      have hk := allTo_get hk i hi2
      rw [force_eq, force_eq] at hk
      have hcl := hx c (hc (c, lo, w) (by simp))
      have he0 : e ps.length = ((lo + i : ℕ) : ℤ) := by rw [← hi]; push_cast; ring
      have hp512 : lo + i < 512 := by omega
      have one : lane (if Nat.beq (bt % 2) 0 then (x.2.getD c e0).1.1 else (x.2.getD c e0).2.1) (lo + i) =
          Sfun (S.T c) MV (e ps.length) + 384 * S.G D c d (!Nat.beq (bt % 2) 0) (e ps.length) := by
        rw [he0]
        cases hbt : Nat.beq (bt % 2) 0
        · exact hcl.2.1 _ (by omega)
        · exact hcl.1.1 _ (by omega)
      rw [one] at hk
      have hl : (ps ++ [lo + i]).length = ps.length + 1 := by simp
      have sh : (fun j => e ((ps ++ [lo + i]).length + j)) = fun j => e (ps.length + (j + 1)) := by
        funext j; rw [hl]; congr 1; ring
      have ih := exGo_sound hz hx b (bt / 2) (ps ++ [lo + i]) _ e h2 (fun y hy => hc y (by simp [hy]))
        (fun p hp => by have := ho p hp; rw [hl]; simp only [List.length_cons] at this; omega) (fun j hj => by
          rw [hl] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
          · rw [List.getD_append _ _ _ _ h']; exact hp j h'
          · rw [List.getD_append_right _ _ _ _ le_rfl]; simp only [Nat.sub_self, List.getD_cons_zero]
            exact ⟨he0.symm, hp512⟩) (by rw [sh]; exact e3) hk
      rw [sh] at ih
      rw [List.map_cons, sumE, add_zero]
      linarith

theorem exact_sound {ds : List ℕ} {es : List DE} (hes : List.Forall₂ (DEOK D S) ds es) {b : Box} (hb : boxOK b = true)
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (ho : OptsOK D b.length) {bt : ℕ} (hk : exactOK D es b bt = true) {δ : ℕ → ℝ} (hg : Good b δ) :
    S.Concl D ds (b.map Prod.fst) δ := by
  rw [exactOK, Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true] at hk
  obtain ⟨⟨hz, -⟩, o, hoo, hk⟩ := hk
  have hz : D.z = false := by simpa using hz
  refine ⟨o, hoo, bt, fun d hd e he => ?_⟩
  have hin := inB_of b δ e hg (by simpa using he)
  obtain ⟨x, hx, v, hv1, hv2⟩ : ∃ x ∈ es, DEOK D S d x := by
    clear hk hb hg hoo
    induction hes with
    | nil => simp at hd
    | cons h1 _ ih =>
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨_, by simp, h1⟩
      · obtain ⟨x, h2, h3⟩ := ih hd
        exact ⟨x, by simp [h2], h3⟩
  have k := exGo_sound h hz hv2 b bt [] x.1 e hb hc (fun p hp => by have := ho o hoo p hp; simpa [hz] using this) (fun i hi => by simp at hi)
    (by simpa using hin) (List.all_eq_true.1 hk x hx)
  have k2 := sumE_sound (D := D) (S := S) d (fun j => S.M D d j + v j) (b.map Prod.fst) bt e
  simp only [List.length_nil, zero_add] at k
  have h4 : S.massL D (b.map Prod.fst) d e ≤ ∑ j ∈ range 384, v j +
      ∑ j ∈ range 384, (S.mxl (b.map Prod.fst) e j - (S.M D d j + v j)) := by
    unfold Sem.massL
    rw [hz, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by simp only [Bool.false_eq_true, ite_false]; omega
  have k : x.1 + sumE D S d (fun j => S.M D d j + v j) (b.map Prod.fst) bt e + 384 * S.Xs D.z e o ≤ D.cap + 4644864 * o.length := k
  rw [hz] at hv1 k ⊢
  simp only [Bool.false_eq_true, ite_false, add_zero] at hv1
  rw [mul_add]
  omega

theorem leaf_sound {ds : List ℕ} {es : List DE} (hes : List.Forall₂ (DEOK D S) ds es) {b : Box}
    (hc : ∀ y ∈ b, y.1 < D.cls.length) (ho : OptsOK D b.length) (hk : leafOK D es b = true) {δ : ℕ → ℝ} (hg : Good b δ) :
    S.Concl D ds (b.map Prod.fst) δ := by
  rw [leafOK, Bool.and_eq_true, force_eq, force_eq, Bool.or_eq_true] at hk
  obtain ⟨hb, hk | hk⟩ := hk
  swap
  · exact exact_sound h hes hb hc ho hk hg
  rw [List.any_eq_true] at hk
  obtain ⟨o, hoo, hle⟩ := hk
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
theorem bad_sound (n : ℕ) : ∀ (b : Box) (δ : ℕ → ℝ), bad n b = true → Good b δ → Srt n (b.map Prod.fst) δ → False
  | [], _, h, _, _ => by simp [bad] at h
  | [(c, lo, w)], δ, h, hg, hs => by
      rw [bad, Nat.ble_eq] at h
      have h' : (n : ℝ) ≤ lo := by exact_mod_cast h
      have h1 := hg.1.1
      have h2 : δ 0 < n := hs
      linarith
  | (c, lo, w) :: (c', lo', w') :: b, δ, h, hg, hs => by
      rw [bad, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at h
      obtain ⟨h1, h2, h3⟩ := hs
      rcases h with (h | ⟨e, h⟩) | h
      · have h' : (n : ℝ) ≤ lo := by exact_mod_cast h
        have := hg.1.1
        linarith
      · have h' : (lo' : ℝ) + 2 ^ w' < lo := by exact_mod_cast h
        have := hg.1.1
        have := hg.2.1.2
        have := h2 e
        simp only [zero_add] at *
        linarith
      · exact bad_sound n ((c', lo', w') :: b) _ h hg.2 h3

omit h in
theorem half_fst (up : Bool) : ∀ (k : ℕ) (b : Box), (half up k b).map Prod.fst = b.map Prod.fst
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, (c, lo, w) :: b => rfl
  | k + 1, x :: b => by rw [half, List.map_cons, List.map_cons, half_fst up k b]

omit h in
theorem half_cover : ∀ (k : ℕ) (b : Box) (δ : ℕ → ℝ), Good b δ → Good (half false k b) δ ∨ Good (half true k b) δ
  | 0, [], _, h => Or.inl h
  | _ + 1, [], _, h => Or.inl h
  | 0, (c, lo, w) :: b, δ, ⟨⟨h1, h2⟩, h3⟩ => by
      cases w with
      | zero => exact Or.inl ⟨⟨h1, h2⟩, h3⟩
      | succ w =>
        by_cases hm : δ 0 ≤ lo + 2 ^ w
        · exact Or.inl ⟨⟨h1, hm⟩, h3⟩
        · refine Or.inr ⟨⟨?_, ?_⟩, h3⟩
          · show ((lo + 2 ^ w : ℕ) : ℝ) ≤ δ 0
            push_cast; exact (not_le.1 hm).le
          · show δ 0 ≤ ((lo + 2 ^ w : ℕ) : ℝ) + 2 ^ w
            rw [pow_succ] at h2
            push_cast; linarith
  | k + 1, (c, lo, w) :: b, δ, ⟨h1, h2⟩ => by
      rcases half_cover k b _ h2 with h | h
      exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨h1, h⟩]

theorem run_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 384) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
    (ho : OptsOK D cs.length) : ∀ (f s : ℕ) (ps : List (List DE)) (b : Box) (K : ℕ → List (List DE) → Bool),
      (∀ p ∈ ps, List.Forall₂ (DEOK D S) ds p) → b.map Prod.fst = cs → run D ds f s ps b K = true →
      (∀ δ, Good b δ → Srt D.lim cs δ → S.Concl D ds cs δ) ∧
        ∃ s' ps', (∀ p ∈ ps', List.Forall₂ (DEOK D S) ds p) ∧ K s' ps' = true
  | 0, _, _, _, _, _, _, hk => by simp [run] at hk
  | f + 1, s, ps, b, K, hps, hb, hk => by
      have hc : ∀ y ∈ b, y.1 < D.cls.length := fun y hy => hcs _ (hb ▸ List.mem_map_of_mem hy)
      have hl : b.length = cs.length := by rw [← hb, List.length_map]
      rw [run] at hk
      by_cases h0 : bad D.lim b = true
      · rw [ite_eq_left h0] at hk
        exact ⟨fun δ hg hs => (bad_sound D.lim b δ h0 hg (hb ▸ hs)).elim, s, ps, hps, hk⟩
      rw [ite_eq_right h0, force_eq, force_eq] at hk
      by_cases h1 : Nat.blt (s % 256) 5 = true
      · rw [ite_eq_left h1] at hk
        obtain ⟨g1, s1, ps1, v1, k1⟩ := run_sound hds hcs ho f _ _ _ _ hps ((half_fst _ _ _).trans hb) hk
        obtain ⟨g2, s2, ps2, v2, k2⟩ := run_sound hds hcs ho f _ _ _ _ v1 ((half_fst _ _ _).trans hb) k1
        exact ⟨fun δ hg hs => (half_cover _ b δ hg).elim (fun h => g1 δ h hs) fun h => g2 δ h hs, s2, ps2, v2, k2⟩
      rw [ite_eq_right h1] at hk
      by_cases h2 : Nat.blt (s % 256) 10 = true
      · rw [ite_eq_left h2] at hk
        obtain ⟨l, k1, k2⟩ := mkAll_sound h ds _ hds hk
        rw [Bool.and_eq_true] at k1
        refine ⟨fun δ hg _ => hb ▸ leaf_sound h k2 hc (hl ▸ ho) k1.1 hg, _, _, ?_, k1.2⟩
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        exacts [k2, hps p hp]
      rw [ite_eq_right h2] at hk
      split at hk
      · simp at hk
      · rename_i e r hr
        rw [Bool.and_eq_true] at hk
        have he : e ∈ ps := List.mem_of_mem_drop (i := s % 256 - 10) (by rw [hr]; simp)
        exact ⟨fun δ hg _ => hb ▸ leaf_sound h (hps e he) hc (hl ▸ ho) hk.1 hg, _, _, hps, hk.2⟩

/-- **A finished job.** -/
theorem job_sound {ds : List ℕ} (hds : ∀ d ∈ ds, d ≤ 384) {cs : List ℕ} (hcs : ∀ c ∈ cs, c < D.cls.length)
    (ho : OptsOK D cs.length) {s : ℕ} (hk : job D cs (ds, s) = true) {δ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ δ i)
    (h1 : ∀ i, δ i ≤ 2 ^ D.ex) (hs : Srt D.lim cs δ) : S.Concl D ds cs δ := by
  refine (run_sound h hds hcs ho 60 s [] (box0 D.ex cs) _ (by simp) (by simp [box0, Function.comp_def]) hk).1 δ ?_ hs
  have : ∀ (cs : List ℕ) (δ : ℕ → ℝ), (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ 2 ^ D.ex) → Good (box0 D.ex cs) δ := by
    intro cs
    induction cs with
    | nil => intros; trivial
    | cons c cs ih =>
      intro δ h0 h1
      refine ⟨⟨by simpa using h0 0, ?_⟩, ih _ (fun i => h0 _) fun i => h1 _⟩
      have := h1 0
      push_cast; linarith
  exact this cs δ h0 h1

end Leaf

end FourTiesColour
