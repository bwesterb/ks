import FivePrices.DedTab
import FivePrices.Sound
import AngleTables.Prog

/-!
# Programs with the real tables

Adapted from `AngleTables.Prog` and `ManyMates.Prog`.
-/

namespace FivePrices

open AngleTables WeightedWinners Real
open Finset hiding fold
open TurnsHarmonic (F2 jc js)

set_option maxRecDepth 20000
set_option exponentiation.threshold 1000

/-- One problem.  `base`: the moving blockers (classes, order, windows), a problem of `AngleTables` whose other entries are not used; `a`, `sd`: the
fixed blockers; `ded`: with the deductions, `low`: also those of a private neighbour of a ray with the additional correction; `mul`: the
multiplicity of the moving blockers; `mats`: the matchings and their bonuses. -/
structure Task where
  base : AngleTables.Task
  a : ℕ
  sd : ℕ
  ded : Bool
  low : Bool
  mul : ℕ
  mats : List (List (ℕ × ℕ) × ℕ)
  cap : ℕ

namespace Task
def tp (t : Task) : List ℕ := if t.low then dPs else dP
def tq (t : Task) : List ℕ := if t.low then dQs else dQ
def lp (t : Task) : ℕ := if t.low then lDPs else lDP
def lq (t : Task) : ℕ := if t.low then lDQs else lDQ

/-- The meaning of a problem. -/
def sem (t : Task) : Sem where
  T c := tab 768 (t.base.cl.getD c .n).T
  T0 := tab 768 tN
  L := tab 384 tL
  F := tab 384 tF
  J := tab 384 tJ
  Js := tab 384 tS
  P := tab 384 t.tp
  Q := tab 384 t.tq
  X := tab 768 tX

/-- The parts of the data that have a meaning. -/
def dat (t : Task) : Dat := ⟨t.a, t.sd, t.ded, t.mul, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], t.mats, t.cap, t.base.win⟩

/-- What the program gets. -/
def datL (t : Task) : Dat :=
  ⟨t.a, t.sd, t.ded, t.mul, lH1, lH2, lR, lK, lN, lL, lF, lJ, lS, t.lp, t.lq, lXL, t.base.cl.map Lab.TL, t.mats, t.cap, t.base.win⟩

/-- One piece: the second bases `ds`, a box, a stream. -/
def prog (t : Task) (ds : List ℕ) (b : Box) (s : ℕ) : Bool :=
  (ds.all fun d => Nat.ble d 192) && decide (b.map Prod.fst = t.base.cs) && run t.datL ds 100 s [] b fun _ _ => true

/-- The number of points. -/
def N (t : Task) : ℕ := nf t.a t.sd + t.base.cs.length

/-- A matching with the right bonus, that never joins two mates of the first base. -/
def okM (t : Task) (m : List (ℕ × ℕ) × ℕ) : Bool :=
  okO t.N m.1 && (m.1.all fun p => Nat.ble t.a p.1 || Nat.ble t.a p.2) && Nat.beq m.2 (13824000 * m.1.length)

/-- The data are consistent. -/
def good (t : Task) : Prop := t.base.good ∧ t.sd ≤ 2 ∧ t.mul ≤ 2 ∧ (t.mats.all t.okM) = true

instance (t : Task) : Decidable t.good := by unfold good; infer_instance

theorem good.mats {t : Task} (ht : t.good) {m : List (ℕ × ℕ) × ℕ} (hm : m ∈ t.mats) :
    okO t.N m.1 = true ∧ (∀ p ∈ m.1, t.a ≤ p.1 ∨ t.a ≤ p.2) ∧ m.2 = 13824000 * m.1.length := by
  have := List.all_eq_true.1 ht.2.2.2 m hm
  rw [okM, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at this
  exact ⟨this.1.1, fun p hp => by simpa using List.all_eq_true.1 this.1.2 p hp, this.2⟩

end Task

/-! ### The tables with the deductions -/

theorem k_P : lDP = pk2 (tab 384 dP) := by decide +kernel
theorem k_Q : lDQ = pk2 (tab 384 dQ) := by decide +kernel
theorem k_Ps : lDPs = pk2 (tab 384 dPs) := by decide +kernel
theorem k_Qs : lDQs = pk2 (tab 384 dQs) := by decide +kernel

theorem pack_P (t : Task) : t.lp = pk2 (tab 384 t.tp) := by
  unfold Task.lp Task.tp; cases t.low
  exacts [k_P, k_Ps]
theorem pack_Q (t : Task) : t.lq = pk2 (tab 384 t.tq) := by
  unfold Task.lq Task.tq; cases t.low
  exacts [k_Q, k_Qs]
theorem lt_P (t : Task) : (t.tp.all fun x => Nat.blt x 65536) = true := by unfold Task.tp; cases t.low <;> decide +kernel
theorem lt_Q (t : Task) : (t.tq.all fun x => Nat.blt x 65536) = true := by unfold Task.tq; cases t.low <;> decide +kernel

/-- A table for a polynomial in `cos² 2x`, with a constant added. -/
theorem up_pol {p c : ℕ} {G H : List ℕ} (hG : H = G.map (· + c)) (hl : G.length = 193) (hp : p ≤ 185000)
    (h : chk (polOK p 26250 4) 2 (G.map (16 * ·)) = true) :
    Up (fun x => p / 16 * F2 (x * hh 768) + 26250 / 16 * F2 (x * hh 768) ^ 2 + c) (tab 384 H) := by
  have hp' : (p : ℝ) ≤ 185000 := by exact_mod_cast hp
  have := pol_tab (p := p) (q := 26250) (e := 4) (s := 2) (m := 384) (by norm_num) (H := G.map (16 * ·)) (by simp [hl]) h
    (by norm_num; linarith)
  intro x
  have h := this x
  have e : ∀ k, tab 384 (G.map (16 * ·)) k = 16 * tab 384 G k := fun k => by
    unfold tab; rw [show (0 : ℕ) = 16 * 0 by norm_num, List.getD_map]
  have e2 : ∀ k, tab 384 H k = tab 384 G k + c := fun k => by
    unfold tab
    have i2 := fold_le (m := 384) k
    have hi : fold 384 k < G.length := by omega
    rw [hG, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
  simp only [lin, e, e2] at h ⊢
  push_cast at h ⊢
  unfold F2
  nlinarith

/-- The two tables of a problem: with `X = cos² 2x` at the farther base and at the nearer one. -/
theorem u_P (t : Task) : Up (fun x => 3000 * (jc (F2 (x * hh 768)) - jc 0) + 1640 * F2 (x * hh 768) + 820
    + (if t.low then 525 - 1312 * F2 (x * hh 768) else 0)) (tab 384 t.tp) := by
  unfold Task.tp
  cases t.low
  · have := up_pol (p := 183740) (c := 820) (G := dP.map (· - 820)) (H := dP) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
    intro x; refine le_trans (le_of_eq ?_) (this x)
    simp only [Bool.false_eq_true, ite_false]; unfold jc; push_cast; ring
  · have := up_pol (p := 162748) (c := 1345) (G := dPs.map (· - 1345)) (H := dPs) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
    intro x; refine le_trans (le_of_eq ?_) (this x)
    simp only [ite_true]; unfold jc; push_cast; ring

theorem u_Q (t : Task) : Up (fun x => 3000 * (jc (F2 (x * hh 768)) - jc 0) - 1640 * F2 (x * hh 768)
    - (if t.low then 1312 * F2 (x * hh 768) else 0)) (tab 384 t.tq) := by
  unfold Task.tq
  cases t.low
  · have := up_pol (p := 131260) (c := 0) (G := dQ) (H := dQ) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
    intro x; refine le_trans (le_of_eq ?_) (this x)
    simp only [Bool.false_eq_true, ite_false]; unfold jc; push_cast; ring
  · have := up_pol (p := 110268) (c := 0) (G := dQs) (H := dQs) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
    intro x; refine le_trans (le_of_eq ?_) (this x)
    simp only [ite_true]; unfold jc; push_cast; ring

/-! ### From a program to the bound at the grid points -/

theorem gsum_congr {D D' : Dat} (S : Sem) (h : D.ded = D'.ded) (h' : D.mul = D'.mul) : ∀ (cs : List ℕ) (bt : ℕ) (e : ℕ → ℤ) (d : ℕ),
    Sem.Gsum D S cs bt e d = Sem.Gsum D' S cs bt e d
  | [], _, _, _ => rfl
  | c :: cs, bt, e, d => by rw [Sem.Gsum, Sem.Gsum, gsum_congr S h h' cs]; unfold Sem.G; rw [h, h']

theorem concl_congr {D D' : Dat} {S : Sem} (h1 : D.a = D'.a) (h2 : D.sd = D'.sd) (h5 : D.ded = D'.ded) (h6 : D.mul = D'.mul)
    (h3 : D.mats = D'.mats) (h4 : D.cap = D'.cap) {ds cs : List ℕ} {δ : ℕ → ℝ} (h : S.Concl D ds cs δ) : S.Concl D' ds cs δ := by
  obtain ⟨mi, k1, mj, k2, w, hw, bt, k3⟩ := h
  refine ⟨mi, h3 ▸ k1, mj, h3 ▸ k2, w, hw, bt, fun d hd e he => ?_⟩
  have := k3 d hd e he
  unfold Sem.massL Sem.cst at this ⊢
  rw [← h1, ← h2, ← h4, ← gsum_congr S h5 h6]
  exact this

theorem datL_ok {t : Task} (ht : t.good) : DatOK t.datL t.sem := by
  refine ⟨lH1_eq, lH2_eq, lR_eq, lK_eq, lN_eq.trans (pack_T .n), lL_eq.trans pack_L, lF_eq.trans (pack_F .n), lJ_eq.trans pack_J,
    lS_eq.trans pack_S, pack_P t, pack_Q t, lXL_ok.2, lXL_ok.1, fun c hc => ?_, fun c _ => tame_T _,
    fun c _ => sum_T _, ht.2.2.1, tame_T .n, tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), low_L, tame_F .n,
    tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
    tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inr rfl) (by norm_num) (lt_P t),
    tame_tab (Or.inr rfl) (by norm_num) (lt_Q t), tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel), ht.2.1⟩
  have hc' : c < t.base.cl.length := by simpa [Task.datL] using hc
  have hc2 : c < (t.base.cl.map Lab.TL).length := by simpa using hc'
  show (t.base.cl.map Lab.TL).getD c 0 = _
  rw [List.getD_eq_getElem _ _ hc2, List.getElem_map]
  simp only [Task.sem, List.getD_eq_getElem _ _ hc', TL_eq]

/-- The bound for one box. -/
def Task.Hd (t : Task) (ds : List ℕ) (b : Box) : Prop := Holds t.dat t.sem ds t.base.cs b

/-- **What a finished program proves.** -/
theorem piece_ok {t : Task} (ht : t.good) {ds : List ℕ} {b : Box} {s : ℕ} (h : t.prog ds b s = true) : t.Hd ds b := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id ht.1
  rw [Task.prog, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨q1, q2⟩, h⟩ := h
  have hd : ∀ d ∈ ds, d ≤ 192 := fun d hd => by simpa using List.all_eq_true.1 q1 d hd
  intro δ k1 k2
  refine concl_congr ?_ ?_ ?_ ?_ ?_ ?_ (piece_sound (datL_ok ht) hd (cs := t.base.cs) (fun c hc => ?_) (fun m hm p hp => ?_) (of_decide_eq_true q2) h δ k1 k2)
  · rfl
  · rfl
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
  ∃ ds : List ℕ, a ∈ ds ∧ b ∈ ds ∧ ∀ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) → Srt t.base.win t.base.cs δ → t.sem.Concl t.dat ds t.base.cs δ

/-- The pieces cover the first box, for the second bases `ds`. -/
def Task.covB (t : Task) (P : List (List ℕ × Box)) (ds : List ℕ) : Bool :=
  cov t.base.win ((P.filter fun p => decide (p.1 = ds)).map Prod.snd) 40 (box0 t.base.win t.base.cs)

theorem ok_ds {t : Task} (ht : t.good) {P : List (List ℕ × Box)} (hP : ∀ p ∈ P, t.Hd p.1 p.2) {ds : List ℕ} (h : t.covB P ds = true)
    (δ : ℕ → ℝ) (h0 : ∀ i, 0 ≤ δ i) (hs : Srt t.base.win t.base.cs δ) : t.sem.Concl t.dat ds t.base.cs δ := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id ht.1
  have hw : t.base.win.length = t.base.cs.length := by rw [g4, g1]; simp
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
  obtain ⟨k1, k2⟩ := box0_good t.base.win t.base.cs δ hw h0 fun i hi => (hu _ _ δ hs hw i hi).trans (by exact_mod_cast g5 _ (List.getElem_mem hi))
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

theorem fa_nil {t : Task} : ∀ p ∈ ([] : List (List ℕ × Box)), t.Hd p.1 p.2 := by simp
theorem fa {t : Task} {ds : List ℕ} {b : Box} {P : List (List ℕ × Box)} (h : t.Hd ds b) (hP : ∀ p ∈ P, t.Hd p.1 p.2) :
    ∀ p ∈ (ds, b) :: P, t.Hd p.1 p.2 := List.forall_mem_cons.2 ⟨h, hP⟩
theorem fa_app {t : Task} {P Q : List (List ℕ × Box)} (hP : ∀ p ∈ P, t.Hd p.1 p.2) (hQ : ∀ p ∈ Q, t.Hd p.1 p.2) :
    ∀ p ∈ P ++ Q, t.Hd p.1 p.2 := List.forall_mem_append.2 ⟨hP, hQ⟩

end FivePrices
