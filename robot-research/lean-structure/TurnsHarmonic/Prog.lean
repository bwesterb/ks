import TurnsHarmonic.Statement
import TurnsHarmonic.Tables
import TurnsHarmonic.Sound

/-!
# Programs with the real tables
-/

namespace TurnsHarmonic

open WeightedWinners Real
open Finset hiding fold

set_option maxRecDepth 20000

/-- One problem: `cl` the classes (half a period of the table, multiplicity), `cs` the classes of the blockers. -/
structure Task where
  cen : Bool
  z : Bool
  cl : List (List ℕ × ℕ)
  cs : List ℕ
  opts : List (List (ℕ × ℕ))
  cap : ℕ
  /-- positions below `lim`, in the first box `[0, 2 ^ ex]` -/
  lim : ℕ := 384
  ex : ℕ := 9

/-- 768 entries, from 193 or from 97. -/
def dbl (H : List ℕ) : List ℕ := period H ++ period H
def qdl (H : List ℕ) : List ℕ := dbl H ++ dbl H

/-- The meaning of a problem. -/
def Task.sem (t : Task) : Sem where
  T c := tab 384 (t.cl.getD c ([], 0)).1
  mu c := (t.cl.getD c ([], 0)).2
  T0 := tab 384 tA
  L := tab 192 tL
  F := tab 192 tF
  J := tab 192 tJ
  Js := tab 192 tS
  X := tab 384 tX

/-- The parts of the data that have a meaning. -/
def Task.dat (t : Task) : Dat := ⟨t.cen, t.z, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], t.opts, t.cap, t.lim, t.ex, 0, 0, 0, 0, 0, 0⟩

def Task.prog (t : Task) (J : List (List ℕ × ℕ)) : Bool :=
  start t.cen t.z (dbl tA) (qdl tL) (qdl tF) (qdl tJ) (qdl tS) (dbl tX) (t.cl.map fun x => (dbl x.1, x.2)) t.opts t.cap t.lim t.ex
    fun D => J.all (job D t.cs)

structure GoodT (H : List ℕ) : Prop where
  pack : ofL (dbl H) = pk2 (tab 384 H)
  tame : Tame (tab 384 H) 8388608

theorem tame_tab {m : ℕ} (hm : m = 384 ∨ m = 192) {H : List ℕ} {B : ℕ} (hB : 0 < B) (h : (H.all fun x => Nat.blt x B) = true) :
    Tame (tab m H) B := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rcases hm with rfl | rfl
    · exact tab_per 384 H k
    · rw [show k + 384 = k + (192 : ℕ) + (192 : ℕ) by push_cast; ring, tab_per, tab_per]
  · unfold tab fold; congr 1; rcases hm with rfl | rfl <;> omega
  · unfold tab
    by_cases hi : fold m k < H.length
    · rw [List.getD_eq_getElem _ _ hi]
      have := List.all_eq_true.1 h _ (List.getElem_mem hi)
      rwa [Nat.blt_eq] at this
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact hB

theorem good_A : GoodT tA := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
theorem good_B : GoodT tB := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
theorem good_C : GoodT tC := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
theorem good_D : GoodT tD := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
theorem good_E : GoodT tE := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩

theorem pack_L : ofL (qdl tL) = pk2 (tab 192 tL) := by decide +kernel
theorem pack_F : ofL (qdl tF) = pk2 (tab 192 tF) := by decide +kernel
theorem pack_J : ofL (qdl tJ) = pk2 (tab 192 tJ) := by decide +kernel
theorem pack_S : ofL (qdl tS) = pk2 (tab 192 tS) := by decide +kernel
theorem pack_X : ofL (dbl tX ++ dbl tX) = pk 1536 fun i => tab 384 tX i := by decide +kernel

theorem startCls_eq (R HW : ℕ) : ∀ (l : List (List ℕ × ℕ)) (K : List (ℕ × ℕ × ℕ) → Bool),
    startCls R HW l K = K (l.map fun x => (ofL x.1, x.2, horner R (fun j => rot R (ofL x.1) j) + HW))
  | [], K => rfl
  | (l, m) :: r, K => by rw [startCls, force_eq, force_eq, startCls_eq R HW r]; rfl

/-- The wide table of a class. -/
theorem wide_tab {T : ℤ → ℕ} (hT : Tame T 8388608) : horner (BB ^ 384) (fun j => rot (BB ^ 384) (pk2 T) j) =
    pk (384 * 384) fun i => T ((i / 384 : ℕ) - (i % 384 : ℕ)) :=
  horner_pk (f := fun j a => T ((j : ℤ) - a)) fun j hj => by
    rw [hT.rot_eq (by norm_num [BB]) hj.le]
    exact pk_congr fun a _ => by rw [← hT.even]; congr 1; ring

def Task.good (t : Task) : Prop :=
  (∀ x ∈ t.cl, GoodT x.1 ∧ x.2 ≤ 2) ∧ (∀ c ∈ t.cs, c < t.cl.length) ∧
    ∀ o ∈ t.opts, ∀ p ∈ o, p.1 < (if t.z then 1 else 0) + t.cs.length ∧ p.2 < (if t.z then 1 else 0) + t.cs.length

theorem gsum_congr {D D' : Dat} (S : Sem) (h : D.cen = D'.cen) : ∀ (cs : List ℕ) (bt : ℕ) (e : ℕ → ℤ) (d : ℕ),
    Sem.Gsum D S cs bt e d = Sem.Gsum D' S cs bt e d
  | [], _, _, _ => rfl
  | c :: cs, bt, e, d => by rw [Sem.Gsum, Sem.Gsum, gsum_congr S h cs]; unfold Sem.G; rw [h]

theorem concl_congr {D D' : Dat} {S : Sem} (h1 : D.cen = D'.cen) (h2 : D.z = D'.z) (h3 : D.opts = D'.opts) (h4 : D.cap = D'.cap)
    {ds cs : List ℕ} {δ : ℕ → ℝ} (h : S.Concl D ds cs δ) : S.Concl D' ds cs δ := by
  obtain ⟨o, k1, bt, k2⟩ := h
  refine ⟨o, h3 ▸ k1, bt, fun d hd e he => ?_⟩
  have := k2 d hd e he
  unfold Sem.massL Sem.M Sem.cst at this ⊢
  rw [← h1, ← h2, ← h4, ← gsum_congr S h1]
  exact this

/-- **What a finished program proves.** -/
theorem prog_sound {t : Task} (ht : t.good) {J : List (List ℕ × ℕ)} (h : t.prog J = true) {j : List ℕ × ℕ} (hj : j ∈ J)
    (hd : ∀ d ∈ j.1, d ≤ 384) {δ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ δ i) (h1 : ∀ i, δ i ≤ 2 ^ t.ex) (hs : Srt t.lim t.cs δ) :
    t.sem.Concl t.dat j.1 t.cs δ := by
  obtain ⟨h2, h3, h4⟩ := ht
  unfold Task.prog start at h
  simp only [force_eq] at h
  obtain ⟨XL, h, hl, hX⟩ := allLevels_sound (N := 1536) (k := 7) (f := fun i => tab 384 tX i) (by norm_num) (fun i _ =>
    ((tame_tab (B := 65536) (H := tX) (Or.inl rfl) (by norm_num) (by decide +kernel)).lt i).trans (by norm_num))
    (by rw [← pack_X]; exact h)
  rw [startCls_eq] at h
  have job1 := List.all_eq_true.1 h j hj
  have ok : DatOK ⟨t.cen, t.z, hi31 384, hi31 768, BB ^ 384, pk 384 fun _ => 8388607, ofL (dbl tA), ofL (qdl tL),
      ofL (qdl tF), ofL (qdl tJ), ofL (qdl tS), XL, (t.cl.map fun x => (dbl x.1, x.2)).map fun x =>
        (ofL x.1, x.2, horner (BB ^ 384) (fun j => rot (BB ^ 384) (ofL x.1) j) +
          2147483648 * ((BB ^ (384 * 384) - 1) / (BB - 1))),
      t.opts, t.cap, t.lim, t.ex, (BB ^ (383 * 384) - 1) / (BB ^ 383 - 1),
      (BB - 1) * ((BB ^ (384 * 384) - 1) / (BB ^ 384 - 1)), (BB ^ 384 - 1) / (BB - 1),
      2147483648 * ((BB ^ (384 * 384) - 1) / (BB - 1)), BB ^ 384 - 1, pk 384 fun _ => 3221225472⟩ t.sem := by
    have cl1 : ∀ c, c < t.cl.length →
        GoodT (t.cl.getD c ([], 0)).1 ∧ (t.cl.getD c ([], 0)).2 ≤ 2 := by
      intro c hc
      rw [List.getD_eq_getElem _ _ hc]; exact h2 _ (List.getElem_mem hc)
    refine ⟨rfl, rfl, rfl, rfl, good_A.pack, pack_L, pack_F, pack_J, pack_S, hX, hl, fun c hc => ?_, wide_const, rfl,
      fun c hc => (cl1 c (by simpa using hc)).1.tame, fun c hc => (cl1 c (by simpa using hc)).2, good_A.tame, tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
    have hc' : c < t.cl.length := by simpa using hc
    have := (cl1 c hc').1.pack
    have hw := wide_tab (cl1 c hc').1.tame
    rw [List.getD_eq_getElem _ _ hc'] at this hw
    simp only [List.getD_eq_getElem _ _ hc, List.getElem_map, Task.sem, List.getD_eq_getElem _ _ hc', this]
    exact congrArg (fun y => (pk2 (tab 384 (t.cl[c]'hc').1), (t.cl[c]'hc').2, y + _)) hw
  have k := job_sound ok hd (fun c hc => by simpa using h3 c hc) h4 (cs := t.cs) (s := j.2) job1 h0 h1 hs
  exact concl_congr (by rfl) (by rfl) (by rfl) (by rfl) k

/-! ### The tables and the functions -/

theorem u_A : Up (fun x => 10 ^ 7 * |wave 1 (x * hh 384)|) (tab 384 tA) := by
  have := wave_tab (a := 1) (b := 1) (by norm_num) (by norm_num) (H := tA) (by decide +kernel) (by decide +kernel)
  simpa using this
theorem u_B : Up (fun x => 10 ^ 7 * |wave (1037 / 1000) (x * hh 384)|) (tab 384 tB) := by
  exact_mod_cast wave_tab (a := 1037) (b := 1000) (by norm_num) (by norm_num) (H := tB) (by decide +kernel) (by decide +kernel)
theorem u_C : Up (fun x => 10 ^ 7 * |wave (1055 / 1000) (x * hh 384)|) (tab 384 tC) := by
  exact_mod_cast wave_tab (a := 1055) (b := 1000) (by norm_num) (by norm_num) (H := tC) (by decide +kernel) (by decide +kernel)
theorem u_D : Up (fun x => 10 ^ 7 * |wave (1000 / 1037) (x * hh 384)|) (tab 384 tD) := by
  exact_mod_cast wave_tab (a := 1000) (b := 1037) (by norm_num) (by norm_num) (H := tD) (by decide +kernel) (by decide +kernel)
theorem u_E : Up (fun x => 10 ^ 7 * |wave (1000 / 1055) (x * hh 384)|) (tab 384 tE) := by
  exact_mod_cast wave_tab (a := 1000) (b := 1055) (by norm_num) (by norm_num) (H := tE) (by decide +kernel) (by decide +kernel)
theorem d_L : Dn (fun x => 10 ^ 7 * low (x * hh 384)) (tab 192 tL) := low_tab (by decide +kernel) (by decide +kernel)

theorem u_F : Up (fun x => 15675 * F2 (x * hh 384)) (tab 192 tF) := by
  have := pol_tab (p := 15675) (q := 0) (e := 2) (s := 2) (m := 192) (by norm_num) (H := tF) (by decide +kernel) (by decide +kernel)
    (by norm_num)
  simpa [F2] using this
theorem u_J : Up (fun x => 1200 * (jc (F2 (x * hh 384)) - jc 0)) (tab 192 tJ) := by
  have := pol_tab (p := 63000) (q := 10500) (e := 16) (s := 2) (m := 192) (by norm_num) (H := tJ.map (16 * ·)) (by decide +kernel)
    (by decide +kernel) (by norm_num)
  intro x
  have h := this x
  have e : ∀ k, tab 192 (tJ.map (16 * ·)) k = 16 * tab 192 tJ k := fun k => by
    unfold tab; rw [show (0 : ℕ) = 16 * 0 by norm_num, List.getD_map]
  simp only [lin, e] at h ⊢
  push_cast at h
  unfold F2 jc
  nlinarith
theorem u_S : Up (fun x => 1200 * js (F2 (x * hh 384))) (tab 192 tS) := by
  have := pol_tab (p := 5250) (q := 0) (e := 1) (s := 2) (m := 192) (by norm_num) (H := tS.map (· - 1050)) (by decide +kernel)
    (by decide +kernel) (by norm_num)
  intro x
  have h := this x
  have e : ∀ k, ((tab 192 (tS.map (· - 1050)) k : ℕ) : ℝ) = tab 192 tS k - 1050 := fun k => by
    unfold tab; rw [show (0 : ℕ) = 0 - 1050 by norm_num, List.getD_map, Nat.cast_sub]
    · norm_num
    · have i2 := fold_le (m := 192) k
      have hl : tS.length = 97 := by decide +kernel
      have hi : fold 192 k < tS.length := by omega
      rw [List.getD_eq_getElem _ _ hi]
      have := List.all_eq_true.1 (show (tS.all fun x => Nat.ble 1050 x) = true by decide +kernel) _ (List.getElem_mem hi)
      simpa using this
  simp only [lin, e] at h ⊢
  push_cast at h
  unfold F2 js
  nlinarith
theorem u_X : Up (fun x => 60000 * cos (x * hh 384) ^ 2) (tab 384 tX) := by
  have := pol_tab (p := 60000) (q := 0) (e := 2) (s := 1) (m := 384) (by norm_num) (H := tX) (by decide +kernel) (by decide +kernel)
    (by norm_num)
  simpa using this

/-- `a` and `b` lie in one block that is done. -/
def Task.OK (t : Task) (a b : ℕ) : Prop :=
  ∃ ds : List ℕ, a ∈ ds ∧ b ∈ ds ∧ ∀ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ 2 ^ t.ex) → Srt t.lim t.cs δ → t.sem.Concl t.dat ds t.cs δ

/-- The blocks of `J` are below 384 and cover the steps from `lo` to `hi`. -/
def covers (J : List (List ℕ × ℕ)) (lo hi : ℕ) : Bool :=
  (J.all fun j => j.1.all fun d => Nat.ble d 384) &&
    (List.range (hi - lo)).all fun i => J.any fun j => j.1.elem (lo + i) && j.1.elem (lo + i + 1)

theorem ok_of {t : Task} (ht : t.good) {J : List (List ℕ × ℕ)} (h : t.prog J = true) {lo hi : ℕ} (hc : covers J lo hi = true) :
    ∀ a, lo ≤ a → a < hi → t.OK a (a + 1) := by
  intro a h1 h2
  rw [covers, Bool.and_eq_true] at hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨j, hj, h3⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc.2 i (List.mem_range.2 (by omega)))
  rw [Bool.and_eq_true, List.elem_iff, List.elem_iff] at h3
  refine ⟨j.1, h3.1, h3.2, fun δ k1 k2 k3 => prog_sound ht h hj (fun d hd => ?_) k1 k2 k3⟩
  simpa using List.all_eq_true.1 (List.all_eq_true.1 hc.1 j hj) d hd

theorem ok_zero {t : Task} (ht : t.good) {s : ℕ} (h : t.prog [([0], s)] = true) : t.OK 0 0 :=
  ⟨[0], by simp, by simp, fun δ k1 k2 k3 => prog_sound ht h (j := ([0], s)) (by simp) (by simp) k1 k2 k3⟩

end TurnsHarmonic
