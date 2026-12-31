import AngleTables.Packed

/-!
# Programs with the real tables
-/

namespace AngleTables

open WeightedWinners Real
open Finset hiding fold
open TurnsHarmonic (F2 jc js)
open MarkedComparisons (pen)

set_option maxRecDepth 20000
set_option exponentiation.threshold 1000

/-- One problem: `cl` the classes, `sl` the blockers, `cs` their classes, `win` their windows, `mats` the matchings and their
bonuses. -/
structure Task where
  cen : Bool
  z : Bool
  cl : List Lab
  sl : List Lab
  cs : List ℕ
  win : List (ℕ × ℕ × ℕ)
  mats : List (List (ℕ × ℕ) × ℕ)
  cap : ℕ

namespace Task
/-- The meaning of a problem. -/
def sem (t : Task) : Sem where
  T c := tab 768 (t.cl.getD c .n).T
  mu c := (t.cl.getD c .n).mu
  T0 := tab 768 tN
  L := tab 384 tL
  F c := tab 384 (t.cl.getD c .n).F
  F0 := tab 384 tF
  J := tab 384 tJ
  Js := tab 384 tS
  X := tab 768 tX

/-- The parts of the data that have a meaning. -/
def dat (t : Task) : Dat := ⟨t.cen, t.z, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], t.mats, t.cap, t.win⟩

/-- What the program gets. -/
def datL (t : Task) : Dat := ⟨t.cen, t.z, lH1, lH2, lR, lK, lN, lL, lF, lJ, lS, lXL, t.cl.map fun x => (x.TL, x.FL, x.mu), t.mats, t.cap, t.win⟩

/-- One piece: the second bases `ds`, a box, a stream. -/
def prog (t : Task) (ds : List ℕ) (b : Box) (s : ℕ) : Bool :=
  (ds.all fun d => Nat.ble d 768) && decide (b.map Prod.fst = t.cs) && run t.datL ds 100 s [] b fun _ _ => true

/-- The number of points. -/
def N (t : Task) : ℕ := (if t.z then 1 else 0) + t.cs.length

/-- The window of a class. -/
def wof (t : Task) (l : Lab) : ℕ × ℕ × ℕ := t.win.getD (t.sl.idxOf l) (0, 0, 0)

end Task

/-- A matching of the points below `N`. -/
def okO (N : ℕ) (o : List (ℕ × ℕ)) : Bool :=
  (o.all fun p => Nat.blt p.1 N && Nat.blt p.2 N && !Nat.beq p.1 p.2) &&
    decide (o.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

/-- The reserves of the points. -/
def Task.rs (t : Task) : List ℕ := (if t.z then [0] else []) ++ t.sl.map Lab.res

/-- A matching with the right bonus: `768 (18000 - reserves)` for each pair. -/
def Task.okM (t : Task) (m : List (ℕ × ℕ) × ℕ) : Bool :=
  okO t.N m.1 && Nat.beq m.2 ((m.1.map fun p => 768 * (18000 - t.rs.getD p.1 0 - t.rs.getD p.2 0)).sum)

/-- The data are consistent. -/
def Task.good (t : Task) : Prop :=
  t.cs = t.sl.map (t.cl.idxOf ·) ∧ (∀ l ∈ t.sl, l ∈ t.cl) ∧ t.cs.Pairwise (· ≤ ·) ∧ t.win = t.sl.map t.wof ∧
    (∀ v ∈ t.win, v.2.1 ≤ 2 ^ v.2.2) ∧ (t.mats.all t.okM) = true

instance (t : Task) : Decidable t.good := by unfold Task.good; infer_instance

theorem low_L (k : ℤ) : 4194304 ≤ tab 384 tL k := by
  have i2 := fold_le (m := 384) k
  have hl : tL.length = 193 := by decide +kernel
  have hi : fold 384 k < tL.length := by omega
  unfold tab
  rw [List.getD_eq_getElem _ _ hi]
  have := List.all_eq_true.1 (show (tL.all fun x => Nat.ble 4194304 x) = true by decide +kernel) _ (List.getElem_mem hi)
  simpa using this

theorem startCls_eq : ∀ (l : List (List ℕ × List ℕ × ℕ)) (K : List (ℕ × ℕ × ℕ) → Bool),
    startCls l K = K (l.map fun x => (ofL x.1, ofL x.2.1, x.2.2))
  | [], K => rfl
  | (l, l', m) :: r, K => by rw [startCls, force_eq, force_eq, startCls_eq r]; rfl

theorem gsum_congr {D D' : Dat} (S : Sem) (h : D.cen = D'.cen) : ∀ (cs : List ℕ) (bt : ℕ) (e : ℕ → ℤ) (d : ℕ),
    Sem.Gsum D S cs bt e d = Sem.Gsum D' S cs bt e d
  | [], _, _, _ => rfl
  | c :: cs, bt, e, d => by rw [Sem.Gsum, Sem.Gsum, gsum_congr S h cs]; unfold Sem.G; rw [h]

theorem concl_congr {D D' : Dat} {S : Sem} (h1 : D.cen = D'.cen) (h2 : D.z = D'.z) (h3 : D.mats = D'.mats) (h4 : D.cap = D'.cap)
    {ds cs : List ℕ} {δ : ℕ → ℝ} (h : S.Concl D ds cs δ) : S.Concl D' ds cs δ := by
  obtain ⟨mi, k1, mj, k2, w, hw, bt, k3⟩ := h
  refine ⟨mi, h3 ▸ k1, mj, h3 ▸ k2, w, hw, bt, fun d hd e he => ?_⟩
  have := k3 d hd e he
  unfold Sem.massL Sem.M Sem.cst at this ⊢
  rw [← h1, ← h2, ← h4, ← gsum_congr S h1]
  exact this

theorem Task.good.mats {t : Task} (ht : t.good) {m : List (ℕ × ℕ) × ℕ} (hm : m ∈ t.mats) :
    okO t.N m.1 = true ∧ m.2 = (m.1.map fun p => 768 * (18000 - t.rs.getD p.1 0 - t.rs.getD p.2 0)).sum := by
  have := List.all_eq_true.1 ht.2.2.2.2.2 m hm
  rwa [Task.okM, Bool.and_eq_true, Nat.beq_eq] at this

theorem lXL_ok : lXL.length = 9 ∧ Lev 3072 (fun i => tab 768 tX i) lXL := by
  obtain ⟨l, h, hl, hX⟩ := allLevels_sound (N := 3072) (k := 8) (f := fun i => tab 768 tX i) (by norm_num) (fun i _ =>
    ((tame_tab (B := 65536) (H := tX) (Or.inl rfl) (by norm_num) (by decide +kernel)).lt i).trans (by norm_num))
    (by rw [← pack_X]; exact lXL_eq)
  obtain rfl := of_decide_eq_true h
  exact ⟨hl, hX⟩

theorem datL_ok (t : Task) : DatOK t.datL t.sem := by
  refine ⟨lH1_eq, lH2_eq, lR_eq, lK_eq, lN_eq.trans (pack_T .n), lL_eq.trans pack_L, lF_eq.trans (pack_F .n), lJ_eq.trans pack_J,
    lS_eq.trans pack_S, lXL_ok.2, lXL_ok.1, fun c hc => ?_, fun c _ => tame_T _,
    fun c _ => sum_T _, fun c _ => ?_, tame_T .n, tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), low_L, fun c _ => tame_F _, tame_F .n,
    tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
    tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
  · have hc' : c < t.cl.length := by simpa [Task.datL] using hc
    have hc2 : c < (t.cl.map fun x => (x.TL, x.FL, x.mu)).length := by simpa using hc'
    show (t.cl.map fun x => (x.TL, x.FL, x.mu)).getD c (0, 0, 0) = _
    rw [List.getD_eq_getElem _ _ hc2, List.getElem_map]
    simp only [Task.sem, List.getD_eq_getElem _ _ hc', TL_eq, FL_eq]
  · show (t.cl.getD c .n).mu ≤ 2
    cases t.cl.getD c .n <;> simp [Lab.mu]

/-- The bound for one box. -/
def Task.Hd (t : Task) (ds : List ℕ) (b : Box) : Prop := Holds t.dat t.sem ds t.cs b

/-- **What a finished program proves.** -/
theorem piece_ok {t : Task} (ht : t.good) {ds : List ℕ} {b : Box} {s : ℕ} (h : t.prog ds b s = true) : t.Hd ds b := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id ht
  rw [Task.prog, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨q1, q2⟩, h⟩ := h
  have hd : ∀ d ∈ ds, d ≤ 768 := fun d hd => by simpa using List.all_eq_true.1 q1 d hd
  intro δ k1 k2
  refine concl_congr ?_ ?_ ?_ ?_ (piece_sound (datL_ok t) hd (cs := t.cs) (fun c hc => ?_) (fun m hm p hp => ?_) (of_decide_eq_true q2) h δ k1 k2)
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [g1] at hc
    obtain ⟨l, hl1, rfl⟩ := List.mem_map.1 hc
    simpa [Task.datL] using List.idxOf_lt_length_of_mem (g2 l hl1)
  · have := (ht.mats hm).1
    rw [okO, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1

/-- `a` and `b` lie in one block that is done. -/
def Task.OK (t : Task) (a b : ℕ) : Prop :=
  ∃ ds : List ℕ, a ∈ ds ∧ b ∈ ds ∧ ∀ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) → Srt t.win t.cs δ → t.sem.Concl t.dat ds t.cs δ

/-- The pieces cover the first box, for the second bases `ds`. -/
def Task.covB (t : Task) (P : List (List ℕ × Box)) (ds : List ℕ) : Bool :=
  cov t.win ((P.filter fun p => decide (p.1 = ds)).map Prod.snd) 40 (box0 t.win t.cs)

theorem ok_ds {t : Task} (ht : t.good) {P : List (List ℕ × Box)} (hP : ∀ p ∈ P, t.Hd p.1 p.2) {ds : List ℕ} (h : t.covB P ds = true)
    (δ : ℕ → ℝ) (h0 : ∀ i, 0 ≤ δ i) (hs : Srt t.win t.cs δ) : t.sem.Concl t.dat ds t.cs δ := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id ht
  have hw : t.win.length = t.cs.length := by rw [g4, g1]; simp
  have hu : ∀ (vs : List (ℕ × ℕ × ℕ)) (cs : List ℕ) (δ : ℕ → ℝ), Srt vs cs δ → vs.length = cs.length →
      ∀ i (hi : i < vs.length), δ i ≤ vs[i].2.1 := by
    intro vs
    induction vs with
    | nil => intro cs δ _ _ i hi; simp at hi
    | cons v vs ih =>
      intro cs δ hs hl i hi
      cases cs with
      | nil => simp at hl
      | cons c cs =>
        obtain ⟨h1, -, h3⟩ := hs
        cases i with
        | zero => exact h1.2
        | succ i => exact ih cs _ h3 (by simpa using hl) i (by simpa using hi)
  obtain ⟨k1, k2⟩ := box0_good t.win t.cs δ hw h0 fun i hi => (hu _ _ δ hs hw i hi).trans (by exact_mod_cast g5 _ (List.getElem_mem hi))
  refine cov_sound (D := t.dat) (S := t.sem) (ds := ds) (fun b hb => ?_) 40 _ k2 h δ k1 hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
  obtain ⟨p1, p2⟩ := List.mem_filter.1 hp
  have := hP p p1
  rwa [of_decide_eq_true p2] at this

/-- The blocks `dss` of second bases reach from `lo` to `hi`, and each is covered. -/
def Task.covA (t : Task) (P : List (List ℕ × Box)) (dss : List (List ℕ)) (lo hi : ℕ) : Bool :=
  dss.all (t.covB P) && (List.range (hi - lo)).all fun i => dss.any fun j => j.elem (lo + i) && j.elem (lo + i + 1)

theorem ok_of {t : Task} (ht : t.good) {P : List (List ℕ × Box)} (hP : ∀ p ∈ P, t.Hd p.1 p.2) {dss : List (List ℕ)} {lo hi : ℕ}
    (hc : t.covA P dss lo hi = true) : ∀ a, lo ≤ a → a < hi → t.OK a (a + 1) := by
  intro a h1 h2
  rw [Task.covA, Bool.and_eq_true] at hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨j, hj, h3⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc.2 i (List.mem_range.2 (by omega)))
  rw [Bool.and_eq_true, List.elem_iff, List.elem_iff] at h3
  exact ⟨j, h3.1, h3.2, ok_ds ht hP (List.all_eq_true.1 hc.1 j hj)⟩

theorem ok_zero {t : Task} (ht : t.good) {P : List (List ℕ × Box)} (hP : ∀ p ∈ P, t.Hd p.1 p.2) (h : t.covB P [0] = true) : t.OK 0 0 :=
  ⟨[0], by simp, by simp, ok_ds ht hP h⟩

theorem fa_nil {t : Task} : ∀ p ∈ ([] : List (List ℕ × Box)), t.Hd p.1 p.2 := by simp
theorem fa {t : Task} {ds : List ℕ} {b : Box} {P : List (List ℕ × Box)} (h : t.Hd ds b) (hP : ∀ p ∈ P, t.Hd p.1 p.2) :
    ∀ p ∈ (ds, b) :: P, t.Hd p.1 p.2 := List.forall_mem_cons.2 ⟨h, hP⟩
theorem fa_app {t : Task} {P Q : List (List ℕ × Box)} (hP : ∀ p ∈ P, t.Hd p.1 p.2) (hQ : ∀ p ∈ Q, t.Hd p.1 p.2) :
    ∀ p ∈ P ++ Q, t.Hd p.1 p.2 := List.forall_mem_append.2 ⟨hP, hQ⟩

end AngleTables
