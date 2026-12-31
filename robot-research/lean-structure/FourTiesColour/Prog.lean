import FourTiesColour.Statement
import FourTiesColour.Tables
import FourTiesColour.Sound

/-!
# Programs with the real tables
-/

namespace FourTiesColour

open WeightedWinners Real
open Finset hiding fold

set_option maxRecDepth 20000

/-- One problem: `cl` the classes (half a period of the table, multiplicity), `cs` the classes of the blockers. -/
structure Task where
  cen : Bool
  z : Bool := false
  /-- the heights to beat -/
  L : List ℕ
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
  L := tab 384 t.L
  F := tab 192 tF
  J := tab 192 tJ
  Js := tab 192 tS
  X := tab 384 tX

/-- The parts of the data that have a meaning. -/
def Task.dat (t : Task) : Dat := ⟨t.cen, t.z, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], 0, [], t.opts, t.cap, t.lim, t.ex⟩

def Task.prog (t : Task) (J : List (List ℕ × ℕ)) : Bool :=
  start t.cen t.z (dbl tA) (dbl t.L) (qdl tF) (qdl tJ) (qdl tS) (dbl tX) (t.cl.map fun x => (dbl x.1, x.2)) t.opts t.cap t.lim t.ex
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
theorem good_L : GoodT tL := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
theorem good_W : GoodT tW := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
theorem good_Z : GoodT tZ := ⟨by decide +kernel, tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩

theorem pack_F : ofL (qdl tF) = pk2 (tab 192 tF) := by decide +kernel
theorem pack_J : ofL (qdl tJ) = pk2 (tab 192 tJ) := by decide +kernel
theorem pack_S : ofL (qdl tS) = pk2 (tab 192 tS) := by decide +kernel
theorem pack_X : ofL (dbl tX ++ dbl tX) = pk 1536 fun i => tab 384 tX i := by decide +kernel

theorem startCls_eq : ∀ (l : List (List ℕ × ℕ)) (K : List (ℕ × ℕ) → Bool),
    startCls l K = K (l.map fun x => (ofL x.1, x.2))
  | [], K => rfl
  | (l, m) :: r, K => by rw [startCls, force_eq, startCls_eq r]; rfl

def Task.good (t : Task) : Prop :=
  GoodT t.L ∧ (∀ x ∈ t.cl, GoodT x.1 ∧ x.2 ≤ 2) ∧ (∀ c ∈ t.cs, c < t.cl.length) ∧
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

/-- What `start` hands over is a good record of tables. -/
theorem start_sound {t : Task} (ht : t.good) {K : Dat → Bool} (h : start t.cen t.z (dbl tA) (dbl t.L) (qdl tF) (qdl tJ) (qdl tS) (dbl tX)
    (t.cl.map fun x => (dbl x.1, x.2)) t.opts t.cap t.lim t.ex K = true) :
    ∃ D : Dat, K D = true ∧ DatOK D t.sem ∧ (∀ c ∈ t.cs, c < D.cls.length) ∧ OptsOK D t.cs.length ∧ D.cen = t.cen ∧ D.z = t.z ∧
      D.opts = t.opts ∧ D.cap = t.cap ∧ D.lim = t.lim ∧ D.ex = t.ex := by
  obtain ⟨hL, h2, h3, h4⟩ := ht
  unfold start at h
  simp only [force_eq] at h
  rw [pack_X] at h
  obtain ⟨XL, h, hl, hX⟩ := allLevels_sound (N := 1536) (k := 7) (f := fun i => tab 384 tX i) (by norm_num) (fun i _ =>
    ((tame_tab (B := 65536) (H := tX) (Or.inl rfl) (by norm_num) (by decide +kernel)).lt i).trans (by norm_num))
    h
  rw [startCls_eq] at h
  have ok : DatOK ⟨t.cen, t.z, hi31 384, hi31 768, 4294967296 ^ 384, pk 384 fun _ => 8388607, ofL (dbl tA), ofL (dbl t.L),
      ofL (qdl tF), ofL (qdl tJ), ofL (qdl tS), XL, pk 1536 fun i => tab 384 tX i, (t.cl.map fun x => (dbl x.1, x.2)).map fun x => (ofL x.1, x.2),
      t.opts, t.cap, t.lim, t.ex⟩ t.sem := by
    have cl1 : ∀ c, c < ((t.cl.map fun x => (dbl x.1, x.2)).map fun x => (ofL x.1, x.2)).length →
        GoodT (t.cl.getD c ([], 0)).1 ∧ (t.cl.getD c ([], 0)).2 ≤ 2 := by
      intro c hc
      rw [List.length_map, List.length_map] at hc
      rw [List.getD_eq_getElem _ _ hc]; exact h2 _ (List.getElem_mem hc)
    refine ⟨rfl, rfl, rfl, rfl, good_A.pack, hL.pack, pack_F, pack_J, pack_S, hX, hl, rfl, fun c hc => ?_, fun c hc => (cl1 c hc).1.tame,
      fun c hc => (cl1 c hc).2, good_A.tame, hL.tame,
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
    have := (cl1 c hc).1.pack
    have hc' : c < t.cl.length := by simpa using hc
    rw [List.getD_eq_getElem _ _ hc'] at this
    simp only [List.getD_eq_getElem _ _ hc, List.getElem_map, Task.sem, List.getD_eq_getElem _ _ hc', this]
  exact ⟨_, h, ok, fun c hc => by simpa using h3 c hc, h4, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **What a finished program proves.** -/
theorem prog_sound {t : Task} (ht : t.good) {J : List (List ℕ × ℕ)} (h : t.prog J = true) {j : List ℕ × ℕ} (hj : j ∈ J)
    (hd : ∀ d ∈ j.1, d ≤ 384) {δ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ δ i) (h1 : ∀ i, δ i ≤ 2 ^ t.ex) (hs : Srt t.lim t.cs δ) :
    t.sem.Concl t.dat j.1 t.cs δ := by
  obtain ⟨D, k, ok, h3, h4, e1, e2, e3, e4, e5, e6⟩ := start_sound ht h
  exact concl_congr e1 e2 e3 e4 (job_sound ok hd h3 h4 (s := j.2) (List.all_eq_true.1 k j hj) h0 (by rwa [e6]) (by rwa [e5]))

/-! ### The tables and the functions -/

theorem u_A : Up (fun x => 10 ^ 7 * |wave 1 (x * hh 384)|) (tab 384 tA) := by
  have := wave_tab (a := 1) (b := 1) (by norm_num) (H := tA) (Q := qA) (by decide +kernel)
  simpa using this
theorem u_B : Up (fun x => 10 ^ 7 * |wave (11 / 10) (x * hh 384)|) (tab 384 tB) := by
  exact_mod_cast wave_tab (a := 11) (b := 10) (by norm_num) (H := tB) (Q := qB) (by decide +kernel)
theorem u_C : Up (fun x => 10 ^ 7 * |wave (10 / 11) (x * hh 384)|) (tab 384 tC) := by
  exact_mod_cast wave_tab (a := 10) (b := 11) (by norm_num) (H := tC) (Q := qC) (by decide +kernel)
theorem d_L : Dn (fun x => 10 ^ 7 * PromotedCentres.glow 1 1 (x * hh 384)) (tab 384 tL) := by
  have := low_tab (a := 1) (b := 1) (a' := 1) (b' := 1) (by norm_num) (by norm_num) (H := tL) (by decide +kernel) (by decide +kernel)
  simpa using this
theorem d_W : Dn (fun x => 10 ^ 7 * PromotedCentres.glow (1000 / 953) 1 (x * hh 384)) (tab 384 tW) := by
  have := low_tab (a := 1000) (b := 953) (a' := 1) (b' := 1) (by norm_num) (by norm_num) (H := tW) (by decide +kernel) (by decide +kernel)
  simpa using this
theorem d_Z : Dn (fun x => 10 ^ 7 * PromotedCentres.glow (953 / 1000) (953 / 1000) (x * hh 384)) (tab 384 tZ) := by
  exact_mod_cast low_tab (a := 953) (b := 1000) (a' := 953) (b' := 1000) (by norm_num) (by norm_num) (H := tZ) (by decide +kernel)
    (by decide +kernel)

theorem u_F : Up (fun x => 12096 * MarkedComparisons.pen (x * hh 384)) (tab 192 tF) := pen_tab (by decide +kernel)
theorem u_J : Up (fun x => 2016 * (TurnsHarmonic.jc (TurnsHarmonic.F2 (x * hh 384)) - TurnsHarmonic.jc 0)) (tab 192 tJ) := by
  have := pol_tab (p := 13230) (q := 2205) (e := 2) (s := 2) (m := 192) (by norm_num) (H := tJ.map (2 * ·)) (by decide +kernel)
    (by decide +kernel) (by norm_num)
  intro x
  have h := this x
  have e : ∀ k, tab 192 (tJ.map (2 * ·)) k = 2 * tab 192 tJ k := fun k => by
    unfold tab; rw [show (0 : ℕ) = 2 * 0 by norm_num, List.getD_map]
  simp only [lin, e] at h ⊢
  push_cast at h
  unfold TurnsHarmonic.F2 TurnsHarmonic.jc
  nlinarith
theorem u_S : Up (fun x => 2016 * TurnsHarmonic.js (TurnsHarmonic.F2 (x * hh 384))) (tab 192 tS) := by
  have := pol_tab (p := 8820) (q := 0) (e := 1) (s := 2) (m := 192) (by norm_num) (H := tS.map (· - 1764)) (by decide +kernel)
    (by decide +kernel) (by norm_num)
  intro x
  have h := this x
  have e : ∀ k, ((tab 192 (tS.map (· - 1764)) k : ℕ) : ℝ) = tab 192 tS k - 1764 := fun k => by
    unfold tab; rw [show (0 : ℕ) = 0 - 1764 by norm_num, List.getD_map, Nat.cast_sub]
    · norm_num
    · have i2 := fold_le (m := 192) k
      have hl : tS.length = 97 := by decide +kernel
      have hi : fold 192 k < tS.length := by omega
      rw [List.getD_eq_getElem _ _ hi]
      have := List.all_eq_true.1 (show (tS.all fun x => Nat.ble 1764 x) = true by decide +kernel) _ (List.getElem_mem hi)
      simpa using this
  simp only [lin, e] at h ⊢
  push_cast at h
  unfold TurnsHarmonic.F2 TurnsHarmonic.js
  nlinarith
theorem u_X : Up (fun x => 24192 * |cos (x * hh 384)|) (tab 384 tX) := by
  exact_mod_cast cos_tab (p := 24192) (by norm_num) (H := tX) (by decide +kernel) (by decide +kernel)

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

/-! ### Long problems in pieces

One box of positions at a time: the pieces are separate theorems, and `BoxOK.split` puts them together. -/

/-- The bound for all positions in the box `b`. -/
def Task.BoxOK (t : Task) (ds : List ℕ) (b : Box) : Prop :=
  ∀ δ : ℕ → ℝ, Good b δ → Srt t.lim t.cs δ → t.sem.Concl t.dat ds t.cs δ

def Task.piece (t : Task) (ds : List ℕ) (b : Box) (s : ℕ) : Bool :=
  (ds.all fun d => Nat.ble d 384) && decide (b.map Prod.fst = t.cs) &&
  start t.cen t.z (dbl tA) (dbl t.L) (qdl tF) (qdl tJ) (qdl tS) (dbl tX) (t.cl.map fun x => (dbl x.1, x.2)) t.opts t.cap t.lim t.ex
    fun D => run D ds 60 s [] b fun _ _ => true

theorem box_run {t : Task} (ht : t.good) {ds : List ℕ} {b : Box} (s : ℕ) (h : t.piece ds b s = true) : t.BoxOK ds b := by
  rw [Task.piece, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hb⟩, h⟩ := h
  obtain ⟨D, k, ok, h3, h4, e1, e2, e3, e4, e5, e6⟩ := start_sound ht h
  exact fun δ hg hs => concl_congr e1 e2 e3 e4 ((run_sound ok (fun d hx => by simpa using List.all_eq_true.1 hd d hx) h3 h4 60 s [] b _
    (by simp) hb k).1 δ hg (by rwa [e5]))

/-- Several boxes with one start. -/
def Task.pieces (t : Task) (L : List (List ℕ × Box × ℕ)) : Bool :=
  (L.all fun p => (p.1.all fun d => Nat.ble d 384) && decide (p.2.1.map Prod.fst = t.cs)) &&
  start t.cen t.z (dbl tA) (dbl t.L) (qdl tF) (qdl tJ) (qdl tS) (dbl tX) (t.cl.map fun x => (dbl x.1, x.2)) t.opts t.cap t.lim t.ex
    fun D => L.all fun p => run D p.1 60 p.2.2 [] p.2.1 fun _ _ => true

def Task.AllOK (t : Task) : List (List ℕ × Box × ℕ) → Prop
  | [] => True
  | p :: L => t.BoxOK p.1 p.2.1 ∧ t.AllOK L

theorem all_ok {t : Task} : ∀ {L : List (List ℕ × Box × ℕ)}, (∀ p ∈ L, t.BoxOK p.1 p.2.1) → t.AllOK L
  | [], _ => trivial
  | p :: _, h => ⟨h p (by simp), all_ok fun q hq => h q (by simp [hq])⟩

theorem boxes_run {t : Task} (ht : t.good) (L : List (List ℕ × Box × ℕ)) (h : t.pieces L = true) : t.AllOK L := by
  rw [Task.pieces, Bool.and_eq_true] at h
  obtain ⟨D, k, ok, h3, h4, e1, e2, e3, e4, e5, e6⟩ := start_sound ht h.2
  refine all_ok fun p hp => ?_
  have a := List.all_eq_true.1 h.1 p hp
  rw [Bool.and_eq_true, decide_eq_true_eq] at a
  exact fun δ hg hs => concl_congr e1 e2 e3 e4 ((run_sound ok (fun d hx => by simpa using List.all_eq_true.1 a.1 d hx) h3 h4 60 p.2.2 []
    p.2.1 _ (by simp) a.2 (List.all_eq_true.1 k p hp)).1 δ hg (by rwa [e5]))

theorem box_bad {t : Task} {ds : List ℕ} {b : Box} (hb : b.map Prod.fst = t.cs) (h : bad t.lim b = true) : t.BoxOK ds b :=
  fun δ hg hs => (bad_sound t.lim b δ h hg (hb ▸ hs)).elim

theorem box_split {t : Task} {ds : List ℕ} {b : Box} (k : ℕ) (h1 : t.BoxOK ds (half false k b)) (h2 : t.BoxOK ds (half true k b)) :
    t.BoxOK ds b := fun δ hg hs => (half_cover k b δ hg).elim (fun h => h1 δ h hs) fun h => h2 δ h hs

theorem good_box0 (ex : ℕ) : ∀ (cs : List ℕ) (δ : ℕ → ℝ), (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ 2 ^ ex) → Good (box0 ex cs) δ
  | [], _, _, _ => trivial
  | _ :: cs, δ, h0, h1 => by
      refine ⟨⟨by simpa using h0 0, ?_⟩, good_box0 ex cs _ (fun i => h0 _) fun i => h1 _⟩
      have := h1 0
      push_cast; linarith

theorem ok_box {t : Task} {ds : List ℕ} (h : t.BoxOK ds (box0 t.ex t.cs)) {a b : ℕ} (ha : a ∈ ds) (hb : b ∈ ds) : t.OK a b :=
  ⟨ds, ha, hb, fun δ h0 h1 hs => h δ (good_box0 _ _ δ h0 h1) hs⟩

end FourTiesColour
