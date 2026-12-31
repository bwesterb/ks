import ManyMates.DedTab
import ManyMates.Sound
import TangentTurns.Prog

/-!
# Programs with the real tables

Adapted from `TangentTurns.Prog` (M43).
-/

namespace ManyMates

open TurnsHarmonic
open TangentTurns (mkGc Box ofL rowsOf startCls box0 pk2 Tame GcOK Good Srt cover period dbl qdl GoodT tame_tab good_A good_D pack_L pack_F pack_J
  pack_S pack_X tG tH tP tK tU tW startCls_eq lev8_sound box0_good cover_sound mkGc_sound covers half_fst)
open WeightedWinners Real
open Finset hiding fold

set_option maxRecDepth 20000

/-- One problem: `a`, `sd` the fixed blockers, `ded`: with the deductions, `sat`: also those of a saturated centre; `cl` the classes
(half a period of the table, multiplicity), `cs` the classes of the moving blockers. -/
structure Task where
  a : ℕ
  sd : ℕ
  ded : Bool
  sat : Bool
  cl : List (List ℕ × ℕ)
  cs : List ℕ
  opts : List (List (ℕ × ℕ))
  cap : ℕ

def Task.tp (t : Task) : List ℕ := if t.sat then dPs else dP
def Task.tq (t : Task) : List ℕ := if t.sat then dQs else dQ

/-- The meaning of a problem. -/
def Task.sem (t : Task) : Sem where
  T c := tab 384 (t.cl.getD c ([], 0)).1
  mu c := (t.cl.getD c ([], 0)).2
  T0 := tab 384 tA
  L := tab 192 tL
  F := tab 192 tP
  J := tab 192 tK
  Js := tab 192 tU
  P := tab 192 t.tp
  Q := tab 192 t.tq
  X := tab 384 tW

/-- The parts of the data that have a meaning. -/
def Task.dat (t : Task) : Dat := ⟨t.a, t.sd, t.ded, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], [], ⟨0, 0, 0, 0, 0, 0⟩, t.opts, t.cap⟩

def Task.prog (t : Task) (J : List (List ℕ × Box × ℕ)) : Bool :=
  start t.a t.sd t.ded (dbl tA) (qdl tL) (qdl tP) (qdl tK) (qdl tU) (qdl t.tp) (qdl t.tq) (dbl tW) (t.cl.map fun x => (dbl x.1, x.2))
    t.opts t.cap fun D => J.all (job D)

theorem pack_P (t : Task) : ofL (qdl t.tp) = pk2 (tab 192 t.tp) := by
  unfold Task.tp; cases t.sat
  · show ofL (qdl dP) = pk2 (tab 192 dP); decide +kernel
  · show ofL (qdl dPs) = pk2 (tab 192 dPs); decide +kernel
theorem pack_Q (t : Task) : ofL (qdl t.tq) = pk2 (tab 192 t.tq) := by
  unfold Task.tq; cases t.sat
  · show ofL (qdl dQ) = pk2 (tab 192 dQ); decide +kernel
  · show ofL (qdl dQs) = pk2 (tab 192 dQs); decide +kernel
theorem lt_P (t : Task) : (t.tp.all fun x => Nat.blt x 65536) = true := by unfold Task.tp; cases t.sat <;> decide +kernel
theorem lt_Q (t : Task) : (t.tq.all fun x => Nat.blt x 65536) = true := by unfold Task.tq; cases t.sat <;> decide +kernel

def Task.good (t : Task) : Prop :=
  t.sd ≤ 2 ∧ (∀ x ∈ t.cl, GoodT x.1 ∧ x.2 ≤ 2) ∧ (∀ c ∈ t.cs, c < t.cl.length) ∧
    ∀ o ∈ t.opts, ∀ p ∈ o, p.1 < nf t.a t.sd + t.cs.length ∧ p.2 < nf t.a t.sd + t.cs.length

theorem gsum_congr {D D' : Dat} (S : Sem) (h : D.ded = D'.ded) : ∀ (cs : List ℕ) (bt : ℕ) (e : ℕ → ℤ) (d : ℕ),
    Sem.Gsum D S cs bt e d = Sem.Gsum D' S cs bt e d
  | [], _, _, _ => rfl
  | c :: cs, bt, e, d => by rw [Sem.Gsum, Sem.Gsum, gsum_congr S h cs]; unfold Sem.G; rw [h]

theorem concl_congr {D D' : Dat} {S : Sem} (h1 : D.a = D'.a) (h2 : D.sd = D'.sd) (h5 : D.ded = D'.ded) (h3 : D.opts = D'.opts)
    (h4 : D.cap = D'.cap) {ds cs : List ℕ} {δ : ℕ → ℝ} (h : S.Concl D ds cs δ) : S.Concl D' ds cs δ := by
  obtain ⟨o, k1, bt, k2⟩ := h
  refine ⟨o, h3 ▸ k1, bt, fun d hd e he => ?_⟩
  have := k2 d hd e he
  unfold Sem.massL Sem.cst at this ⊢
  rw [← h1, ← h2, ← h4, ← gsum_congr S h5]
  exact this

set_option exponentiation.threshold 1000 in
/-- **What a finished program proves.** -/
theorem prog_sound {t : Task} (ht : t.good) {J : List (List ℕ × Box × ℕ)} (h : t.prog J = true) {j : List ℕ × Box × ℕ} (hj : j ∈ J)
    (hd : ∀ d ∈ j.1, d ≤ 96) (hb : j.2.1.map Prod.fst = t.cs) {δ : ℕ → ℝ} (hg : Good j.2.1 δ) (hs : Srt t.cs δ) :
    t.sem.Concl t.dat j.1 t.cs δ := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  unfold Task.prog start at h
  simp only [force_eq] at h
  obtain ⟨XL, h, hl, hX⟩ := lev8_sound (N := 1536) (f := fun i => tab 384 tW i) (by norm_num) (fun i _ =>
    ((tame_tab (B := 65536) (H := tW) (Or.inl rfl) (by norm_num) (by decide +kernel)).lt i).trans (by norm_num))
    (by rw [← pack_X]; exact h)
  obtain ⟨gc, gcOK, h⟩ := mkGc_sound h
  rw [startCls_eq] at h
  have job1 := List.all_eq_true.1 h j hj
  have ok : DatOK ⟨t.a, t.sd, t.ded, hi31 384, hi31 768, 4294967296 ^ 384, pk 384 fun _ => 8388607, ofL (dbl tA), ofL (qdl tL),
      ofL (qdl tP), ofL (qdl tK), ofL (qdl tU), ofL (qdl t.tp), ofL (qdl t.tq), XL,
      (t.cl.map fun x => (dbl x.1, x.2)).map fun x => (ofL x.1, x.2, rowsOf gc (4294967296 ^ 384) (ofL x.1)),
      gc, t.opts, t.cap⟩ t.sem := by
    have cl1 : ∀ c, c < ((t.cl.map fun x => (dbl x.1, x.2)).map fun x => (ofL x.1, x.2, rowsOf gc (4294967296 ^ 384) (ofL x.1))).length →
        GoodT (t.cl.getD c ([], 0)).1 ∧ (t.cl.getD c ([], 0)).2 ≤ 2 := by
      intro c hc
      rw [List.length_map, List.length_map] at hc
      rw [List.getD_eq_getElem _ _ hc]; exact h2 _ (List.getElem_mem hc)
    refine ⟨rfl, rfl, rfl, rfl, good_A.pack, pack_L, pack_F, pack_J, pack_S, pack_P t, pack_Q t, hX, hl, fun c hc => ?_, gcOK,
      fun c hc => (cl1 c hc).1.tame,
      fun c hc => (cl1 c hc).2, good_A.tame, tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inr rfl) (by norm_num) (lt_P t),
      tame_tab (Or.inr rfl) (by norm_num) (lt_Q t), tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel), h1⟩
    have := (cl1 c hc).1.pack
    have hc' : c < t.cl.length := by simpa using hc
    rw [List.getD_eq_getElem _ _ hc'] at this
    simp only [List.getD_eq_getElem _ _ hc, List.getElem_map, Task.sem, List.getD_eq_getElem _ _ hc', this]
  have k := job_sound ok hd (fun c hc => by simpa using h3 c hc) h4 (cs := t.cs) hb (s := j.2.2) job1 hg hs
  exact concl_congr (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) k

/-! ### The tables with the deductions -/

/-- A table for a polynomial in `cos² 2x`, with a constant added. -/
theorem up_pol {p c : ℕ} {G H : List ℕ} (hG : H = G.map (· + c)) (hl : G.length = 97) (hp : p ≤ 185000)
    (h : TurnsHarmonic.chk (polOK p 26250 16) 2 (G.map (16 * ·)) = true) :
    Up (fun x => p / 16 * F2 (x * hh 384) + 26250 / 16 * F2 (x * hh 384) ^ 2 + c) (tab 192 H) := by
  have hp' : (p : ℝ) ≤ 185000 := by exact_mod_cast hp
  have := pol_tab (p := p) (q := 26250) (e := 16) (s := 2) (m := 192) (by norm_num) (H := G.map (16 * ·)) (by simp [hl]) h
    (by norm_num; linarith)
  intro x
  have h := this x
  have e : ∀ k, tab 192 (G.map (16 * ·)) k = 16 * tab 192 G k := fun k => by
    unfold tab; rw [show (0 : ℕ) = 16 * 0 by norm_num, List.getD_map]
  have e2 : ∀ k, tab 192 H k = tab 192 G k + c := fun k => by
    unfold tab
    have i2 := fold_le (m := 192) k
    have hi : fold 192 k < G.length := by omega
    rw [hG, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
  simp only [lin, e, e2] at h ⊢
  push_cast at h ⊢
  unfold F2
  nlinarith

/-- The two tables of a problem: with `X = cos² 2x` at the farther base and at the nearer one. -/
theorem u_P (t : Task) : Up (fun x => 3000 * (jc (F2 (x * hh 384)) - jc 0) + 1640 * F2 (x * hh 384) + 820
    + (if t.sat then 525 - 1312 * F2 (x * hh 384) else 0)) (tab 192 t.tp) := by
  unfold Task.tp
  cases t.sat
  · have := up_pol (p := 183740) (c := 820) (G := dP.map (· - 820)) (H := dP) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
    intro x; refine le_trans (le_of_eq ?_) (this x)
    simp only [Bool.false_eq_true, ite_false]; unfold jc; push_cast; ring
  · have := up_pol (p := 162748) (c := 1345) (G := dPs.map (· - 1345)) (H := dPs) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
    intro x; refine le_trans (le_of_eq ?_) (this x)
    simp only [ite_true]; unfold jc; push_cast; ring

theorem u_Q (t : Task) : Up (fun x => 3000 * (jc (F2 (x * hh 384)) - jc 0) - 1640 * F2 (x * hh 384)
    - (if t.sat then 1312 * F2 (x * hh 384) else 0)) (tab 192 t.tq) := by
  unfold Task.tq
  cases t.sat
  · have := up_pol (p := 131260) (c := 0) (G := dQ) (H := dQ) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
    intro x; refine le_trans (le_of_eq ?_) (this x)
    simp only [Bool.false_eq_true, ite_false]; unfold jc; push_cast; ring
  · have := up_pol (p := 110268) (c := 0) (G := dQs) (H := dQs) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
    intro x; refine le_trans (le_of_eq ?_) (this x)
    simp only [ite_true]; unfold jc; push_cast; ring

/-- `a` and `b` lie in one block that is done. -/
def Task.OK (t : Task) (a b : ℕ) : Prop :=
  ∃ ds : List ℕ, a ∈ ds ∧ b ∈ ds ∧ ∀ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ 384) → Srt t.cs δ → t.sem.Concl t.dat ds t.cs δ

/-- The blocks and boxes of `P` are done. -/
def Task.Done (t : Task) (P : List (List ℕ × Box)) : Prop :=
  ∀ p ∈ P, (∀ d ∈ p.1, d ≤ 96) ∧ ∀ δ : ℕ → ℝ, Good p.2 δ → Srt t.cs δ → t.sem.Concl t.dat p.1 t.cs δ

theorem Task.Done.append {t : Task} {P Q : List (List ℕ × Box)} (h : t.Done P) (h' : t.Done Q) : t.Done (P ++ Q) := fun p hp =>
  (List.mem_append.1 hp).elim (h p) (h' p)

/-- A finished run. -/
theorem done_of {t : Task} (ht : t.good) {J : List (List ℕ × Box × ℕ)} (h : t.prog J = true)
    (hc : (J.all fun j => (j.1.all fun d => Nat.ble d 96) && (j.2.1.map Prod.fst == t.cs)) = true) {P : List (List ℕ × Box)}
    (hP : (J.map fun j => (j.1, j.2.1)) = P) : t.Done P := by
  subst hP
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  have := List.all_eq_true.1 hc j hj
  rw [Bool.and_eq_true, beq_iff_eq] at this
  have hd : ∀ d ∈ j.1, d ≤ 96 := fun d hd => by simpa using List.all_eq_true.1 this.1 d hd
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

theorem ok_of {t : Task} {P : List (List ℕ × Box)} (h : t.Done P) (B : List (List ℕ)) (hB : (B.all fun ds => full t.cs ds P) = true)
    {lo hi : ℕ} (hc : covers B lo hi = true) : ∀ a, lo ≤ a → a < hi → t.OK a (a + 1) := by
  intro a h1 h2
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨j, hj, h3⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc i (List.mem_range.2 (by omega)))
  rw [Bool.and_eq_true, List.elem_iff, List.elem_iff] at h3
  exact ⟨j, h3.1, h3.2, fun δ k1 k2 k3 => full_sound h (List.all_eq_true.1 hB j hj) k1 k2 k3⟩

end ManyMates
