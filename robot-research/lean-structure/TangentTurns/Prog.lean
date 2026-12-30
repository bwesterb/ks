import TangentTurns.Statement
import TangentTurns.TanTables
import TangentTurns.Sound

/-!
# Programs with the real tables

Adapted from `TurnsHarmonic.Prog`.
-/

namespace TangentTurns

open TurnsHarmonic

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

/-- 768 entries, from 193 or from 97. -/
def dbl (H : List ℕ) : List ℕ := period H ++ period H
def qdl (H : List ℕ) : List ℕ := dbl H ++ dbl H

/-- The meaning of a problem. -/
def Task.sem (t : Task) : Sem where
  T c := tab 384 (t.cl.getD c ([], 0)).1
  mu c := (t.cl.getD c ([], 0)).2
  T0 := tab 384 tA
  L := tab 192 tL
  F := tab 192 tP
  J := tab 192 tK
  Js := tab 192 tU
  X := tab 384 tW

/-- The parts of the data that have a meaning. -/
def Task.dat (t : Task) : Dat := ⟨t.cen, t.z, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], ⟨0, 0, 0, 0, 0, 0⟩, t.opts, t.cap⟩

def Task.prog (t : Task) (J : List (List ℕ × Box × ℕ)) : Bool :=
  start t.cen t.z (dbl tA) (qdl tL) (qdl tP) (qdl tK) (qdl tU) (dbl tW) (t.cl.map fun x => (dbl x.1, x.2)) t.opts t.cap
    fun D => J.all (job D)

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
theorem good_B : GoodT tG := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
theorem good_D : GoodT tH := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩

theorem pack_L : ofL (qdl tL) = pk2 (tab 192 tL) := by decide +kernel
theorem pack_F : ofL (qdl tP) = pk2 (tab 192 tP) := by decide +kernel
theorem pack_J : ofL (qdl tK) = pk2 (tab 192 tK) := by decide +kernel
theorem pack_S : ofL (qdl tU) = pk2 (tab 192 tU) := by decide +kernel
theorem pack_X : ofL (dbl tW ++ dbl tW) = pk 1536 fun i => tab 384 tW i := by decide +kernel

theorem startCls_eq (g : Gc) (R : ℕ) : ∀ (l : List (List ℕ × ℕ)) (K : List (ℕ × ℕ × ℕ) → Bool),
    startCls g R l K = K (l.map fun x => (ofL x.1, x.2, rowsOf g R (ofL x.1)))
  | [], K => rfl
  | (l, m) :: r, K => by rw [startCls, force_eq, force_eq, startCls_eq g R r]; rfl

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
theorem prog_sound {t : Task} (ht : t.good) {J : List (List ℕ × Box × ℕ)} (h : t.prog J = true) {j : List ℕ × Box × ℕ} (hj : j ∈ J)
    (hd : ∀ d ∈ j.1, d ≤ 384) (hb : j.2.1.map Prod.fst = t.cs) {δ : ℕ → ℝ} (hg : Good j.2.1 δ) (hs : Srt t.cs δ) :
    t.sem.Concl t.dat j.1 t.cs δ := by
  obtain ⟨h2, h3, h4⟩ := ht
  unfold Task.prog start at h
  simp only [force_eq] at h
  obtain ⟨XL, h, hl, hX⟩ := lev8_sound (N := 1536) (f := fun i => tab 384 tW i) (by norm_num) (fun i _ =>
    ((tame_tab (B := 65536) (H := tW) (Or.inl rfl) (by norm_num) (by decide +kernel)).lt i).trans (by norm_num))
    (by rw [← pack_X]; exact h)
  obtain ⟨gc, gcOK, h⟩ := mkGc_sound h
  rw [startCls_eq] at h
  have job1 := List.all_eq_true.1 h j hj
  have ok : DatOK ⟨t.cen, t.z, hi31 384, hi31 768, 4294967296 ^ 384, pk 384 fun _ => 8388607, ofL (dbl tA), ofL (qdl tL),
      ofL (qdl tP), ofL (qdl tK), ofL (qdl tU), XL,
      (t.cl.map fun x => (dbl x.1, x.2)).map fun x => (ofL x.1, x.2, rowsOf gc (4294967296 ^ 384) (ofL x.1)),
      gc, t.opts, t.cap⟩ t.sem := by
    have cl1 : ∀ c, c < ((t.cl.map fun x => (dbl x.1, x.2)).map fun x => (ofL x.1, x.2, rowsOf gc (4294967296 ^ 384) (ofL x.1))).length →
        GoodT (t.cl.getD c ([], 0)).1 ∧ (t.cl.getD c ([], 0)).2 ≤ 2 := by
      intro c hc
      rw [List.length_map, List.length_map] at hc
      rw [List.getD_eq_getElem _ _ hc]; exact h2 _ (List.getElem_mem hc)
    refine ⟨rfl, rfl, rfl, rfl, good_A.pack, pack_L, pack_F, pack_J, pack_S, hX, hl, fun c hc => ?_, gcOK, fun c hc => (cl1 c hc).1.tame,
      fun c hc => (cl1 c hc).2, good_A.tame, tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
    have := (cl1 c hc).1.pack
    have hc' : c < t.cl.length := by simpa using hc
    rw [List.getD_eq_getElem _ _ hc'] at this
    simp only [List.getD_eq_getElem _ _ hc, List.getElem_map, Task.sem, List.getD_eq_getElem _ _ hc', this]
  have k := job_sound ok hd (fun c hc => by simpa using h3 c hc) h4 (cs := t.cs) hb (s := j.2.2) job1 hg hs
  exact concl_congr (by rfl) (by rfl) (by rfl) (by rfl) k

/-! ### The tables and the functions -/

theorem u_A : Up (fun x => 10 ^ 7 * |wave 1 (x * hh 384)|) (tab 384 tA) := by
  have := wave_tab (a := 1) (b := 1) (by norm_num) (by norm_num) (H := tA) (by decide +kernel) (by decide +kernel)
  simpa using this
theorem u_G : Up (fun x => 10 ^ 7 * |wave (21 / 20) (x * hh 384)|) (tab 384 tG) := by
  exact_mod_cast wave_tab (a := 21) (b := 20) (by norm_num) (by norm_num) (H := tG) (by decide +kernel) (by decide +kernel)
theorem u_H : Up (fun x => 10 ^ 7 * |wave (20 / 21) (x * hh 384)|) (tab 384 tH) := by
  exact_mod_cast wave_tab (a := 20) (b := 21) (by norm_num) (by norm_num) (H := tH) (by decide +kernel) (by decide +kernel)
theorem d_L : Dn (fun x => 10 ^ 7 * low (x * hh 384)) (tab 192 tL) := low_tab (by decide +kernel) (by decide +kernel)

theorem u_F : Up (fun x => 18000 * pen (x * hh 384)) (tab 192 tP) := pen_tab tP (by decide +kernel) (by decide +kernel)

theorem u_J : Up (fun x => 3000 * (jc (F2 (x * hh 384)) - jc 0)) (tab 192 tK) := by
  have := pol_tab (p := 157500) (q := 26250) (e := 16) (s := 2) (m := 192) (by norm_num) (H := tK.map (16 * ·)) (by decide +kernel)
    (by decide +kernel) (by norm_num)
  intro x
  have h := this x
  have e : ∀ k, tab 192 (tK.map (16 * ·)) k = 16 * tab 192 tK k := fun k => by
    unfold tab; rw [show (0 : ℕ) = 16 * 0 by norm_num, List.getD_map]
  simp only [lin, e] at h ⊢
  push_cast at h
  unfold F2 jc
  nlinarith
theorem u_S : Up (fun x => 3000 * js (F2 (x * hh 384))) (tab 192 tU) := by
  have := pol_tab (p := 13125) (q := 0) (e := 1) (s := 2) (m := 192) (by norm_num) (H := tU.map (· - 2625)) (by decide +kernel)
    (by decide +kernel) (by norm_num)
  intro x
  have h := this x
  have e : ∀ k, ((tab 192 (tU.map (· - 2625)) k : ℕ) : ℝ) = tab 192 tU k - 2625 := fun k => by
    unfold tab; rw [show (0 : ℕ) = 0 - 2625 by norm_num, List.getD_map, Nat.cast_sub]
    · norm_num
    · have i2 := fold_le (m := 192) k
      have hl : tU.length = 97 := by decide +kernel
      have hi : fold 192 k < tU.length := by omega
      rw [List.getD_eq_getElem _ _ hi]
      have := List.all_eq_true.1 (show (tU.all fun x => Nat.ble 2625 x) = true by decide +kernel) _ (List.getElem_mem hi)
      simpa using this
  simp only [lin, e] at h ⊢
  push_cast at h
  unfold F2 js
  nlinarith
theorem u_X : Up (fun x => 36000 * |cos (x * hh 384)|) (tab 384 tW) := cos_tab tW (by decide +kernel) (by decide +kernel)

/-- `a` and `b` lie in one block that is done. -/
def Task.OK (t : Task) (a b : ℕ) : Prop :=
  ∃ ds : List ℕ, a ∈ ds ∧ b ∈ ds ∧ ∀ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ 384) → Srt t.cs δ → t.sem.Concl t.dat ds t.cs δ

/-- The blocks and boxes of `P` are done. -/
def Task.Done (t : Task) (P : List (List ℕ × Box)) : Prop :=
  ∀ p ∈ P, (∀ d ∈ p.1, d ≤ 384) ∧ ∀ δ : ℕ → ℝ, Good p.2 δ → Srt t.cs δ → t.sem.Concl t.dat p.1 t.cs δ

theorem Task.Done.append {t : Task} {P Q : List (List ℕ × Box)} (h : t.Done P) (h' : t.Done Q) : t.Done (P ++ Q) := fun p hp =>
  (List.mem_append.1 hp).elim (h p) (h' p)

/-- A finished run. -/
theorem done_of {t : Task} (ht : t.good) {J : List (List ℕ × Box × ℕ)} (h : t.prog J = true)
    (hc : (J.all fun j => (j.1.all fun d => Nat.ble d 384) && (j.2.1.map Prod.fst == t.cs)) = true) {P : List (List ℕ × Box)}
    (hP : (J.map fun j => (j.1, j.2.1)) = P) : t.Done P := by
  subst hP
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  have := List.all_eq_true.1 hc j hj
  rw [Bool.and_eq_true, beq_iff_eq] at this
  have hd : ∀ d ∈ j.1, d ≤ 384 := fun d hd => by simpa using List.all_eq_true.1 this.1 d hd
  exact ⟨hd, fun δ hg hs => prog_sound ht h hj hd this.2 hg hs⟩

/-- The boxes of `P` for the block `ds` cover everything. -/
def full (cs ds : List ℕ) (P : List (List ℕ × Box)) : Bool :=
  cover ((P.filter fun p => p.1 == ds).map Prod.snd) 60 (box0 cs)

theorem full_sound {t : Task} {P : List (List ℕ × Box)} (h : t.Done P) {ds : List ℕ} (hf : full t.cs ds P = true) {δ : ℕ → ℝ}
    (h0 : ∀ i, 0 ≤ δ i) (h1 : ∀ i, δ i ≤ 384) (hs : Srt t.cs δ) : t.sem.Concl t.dat ds t.cs δ := by
  refine cover_sound (C := fun δ => t.sem.Concl t.dat ds t.cs δ) (fun b hb δ hg hs => ?_) 60 (box0 t.cs) (by simp [box0, Function.comp_def])
    hf δ (box0_good _ δ h0 h1) hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
  obtain ⟨hp, e⟩ := List.mem_filter.1 hp
  exact (beq_iff_eq.1 e) ▸ (h p hp).2 δ hg hs

/-- The blocks `B` cover the steps from `lo` to `hi`. -/
def covers (B : List (List ℕ)) (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun i => B.any fun j => j.elem (lo + i) && j.elem (lo + i + 1)

theorem ok_of {t : Task} {P : List (List ℕ × Box)} (h : t.Done P) (B : List (List ℕ)) (hB : (B.all fun ds => full t.cs ds P) = true)
    {lo hi : ℕ} (hc : covers B lo hi = true) : ∀ a, lo ≤ a → a < hi → t.OK a (a + 1) := by
  intro a h1 h2
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨j, hj, h3⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc i (List.mem_range.2 (by omega)))
  rw [Bool.and_eq_true, List.elem_iff, List.elem_iff] at h3
  exact ⟨j, h3.1, h3.2, fun δ k1 k2 k3 => full_sound h (List.all_eq_true.1 hB j hj) k1 k2 k3⟩

theorem ok_zero {t : Task} {P : List (List ℕ × Box)} (h : t.Done P) (hf : full t.cs [0] P = true) : t.OK 0 0 :=
  ⟨[0], by simp, by simp, fun δ k1 k2 k3 => full_sound h hf k1 k2 k3⟩

end TangentTurns
