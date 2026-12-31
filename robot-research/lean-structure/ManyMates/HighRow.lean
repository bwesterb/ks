import ManyMates.Prog
import TangentTurns.Table

/-!
# One more private row: two extra neighbours, one of them a centre with `k = 4`

The row `(m, q) = (2, 1)` of math-model 040c (`TangentTurns.Table`, M43) with the term `2625 cos² 2β` of 040d for the centre.  The
program is that of M43 with another table for the contacts: `3000 (j(X) - j(0)) + 1312.5 X`, so `2625 X` for the centre, which
has two bases, and `1312.5 X` more than needed for the private neighbour.
-/

namespace ManyMatesHigh

open TurnsHarmonic
open TangentTurns hiding tK
open WeightedWinners Real
open Finset hiding fold

set_option maxRecDepth 20000

def dH : List ℕ := [
  12798, 12795, 12783, 12764, 12737, 12702, 12660, 12610, 12553, 12488, 12416, 12337, 12251, 12158, 12058, 11952, 11839,
  11719, 11593, 11462, 11324, 11181, 11032, 10878, 10719, 10555, 10387, 10214, 10037, 9856, 9671, 9483, 9292, 9097, 8900,
  8700, 8498, 8295, 8089, 7882, 7673, 7464, 7254, 7043, 6832, 6621, 6410, 6200, 5990, 5781, 5573, 5367, 5162, 4958, 4757,
  4558, 4361, 4167, 3975, 3787, 3601, 3419, 3240, 3065, 2893, 2725, 2562, 2402, 2247, 2096, 1949, 1808, 1670, 1538, 1411,
  1289, 1172, 1060, 953, 852, 756, 666, 581, 502, 428, 361, 299, 242, 192, 147, 109, 76, 49, 28, 13, 4, 2]

theorem pack_H : ofL (qdl dH) = pk2 (tab 192 dH) := by decide +kernel

theorem u_H' : Up (fun x => 3000 * (jc (F2 (x * hh 384)) - jc 0) + 1312.5 * F2 (x * hh 384)) (tab 192 dH) := by
  have := ManyMates.up_pol (p := 178500) (c := 0) (G := dH) (H := dH) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel)
  intro x; refine le_trans (le_of_eq ?_) (this x)
  unfold jc; push_cast; ring

/-- The meaning, with the other table. -/
def semH (t : TangentTurns.Task) : TangentTurns.Sem := { t.sem with J := tab 192 dH }

def progH (t : TangentTurns.Task) (J : List (List ℕ × Box × ℕ)) : Bool :=
  TangentTurns.start t.cen t.z (dbl tA) (qdl tL) (qdl tP) (qdl dH) (qdl tU) (dbl tW) (t.cl.map fun x => (dbl x.1, x.2)) t.opts t.cap
    fun D => J.all (TangentTurns.job D)

set_option exponentiation.threshold 1000 in
theorem progH_sound {t : TangentTurns.Task} (ht : t.good) {J : List (List ℕ × Box × ℕ)} (h : progH t J = true) {j : List ℕ × Box × ℕ} (hj : j ∈ J)
    (hd : ∀ d ∈ j.1, d ≤ 384) (hb : j.2.1.map Prod.fst = t.cs) {δ : ℕ → ℝ} (hg : Good j.2.1 δ) (hs : Srt t.cs δ) :
    (semH t).Concl t.dat j.1 t.cs δ := by
  obtain ⟨h2, h3, h4⟩ := ht
  unfold progH start at h
  simp only [force_eq] at h
  obtain ⟨XL, h, hl, hX⟩ := lev8_sound (N := 1536) (f := fun i => tab 384 tW i) (by norm_num) (fun i _ =>
    ((tame_tab (B := 65536) (H := tW) (Or.inl rfl) (by norm_num) (by decide +kernel)).lt i).trans (by norm_num))
    (by rw [← pack_X]; exact h)
  obtain ⟨gc, gcOK, h⟩ := mkGc_sound h
  rw [startCls_eq] at h
  have job1 := List.all_eq_true.1 h j hj
  have ok : DatOK ⟨t.cen, t.z, hi31 384, hi31 768, 4294967296 ^ 384, pk 384 fun _ => 8388607, ofL (dbl tA), ofL (qdl tL),
      ofL (qdl tP), ofL (qdl dH), ofL (qdl tU), XL,
      (t.cl.map fun x => (dbl x.1, x.2)).map fun x => (ofL x.1, x.2, rowsOf gc (4294967296 ^ 384) (ofL x.1)),
      gc, t.opts, t.cap⟩ (semH t) := by
    have cl1 : ∀ c, c < ((t.cl.map fun x => (dbl x.1, x.2)).map fun x => (ofL x.1, x.2, rowsOf gc (4294967296 ^ 384) (ofL x.1))).length →
        GoodT (t.cl.getD c ([], 0)).1 ∧ (t.cl.getD c ([], 0)).2 ≤ 2 := by
      intro c hc
      rw [List.length_map, List.length_map] at hc
      rw [List.getD_eq_getElem _ _ hc]; exact h2 _ (List.getElem_mem hc)
    refine ⟨rfl, rfl, rfl, rfl, good_A.pack, pack_L, pack_F, pack_H, pack_S, hX, hl, fun c hc => ?_, gcOK, fun c hc => (cl1 c hc).1.tame,
      fun c hc => (cl1 c hc).2, good_A.tame, tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel),
      tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel), tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)⟩
    have := (cl1 c hc).1.pack
    have hc' : c < t.cl.length := by simpa using hc
    rw [List.getD_eq_getElem _ _ hc'] at this
    simp only [List.getD_eq_getElem _ _ hc, List.getElem_map, semH, Task.sem, List.getD_eq_getElem _ _ hc', this]
  have k := job_sound ok hd (fun c hc => by simpa using h3 c hc) h4 (cs := t.cs) hb (s := j.2.2) job1 hg hs
  exact concl_congr (by rfl) (by rfl) (by rfl) (by rfl) k

def OKH (t : TangentTurns.Task) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ 384) → Srt t.cs δ → (semH t).Concl t.dat [0] t.cs δ

section
variable {t : TangentTurns.Task} {m : ℕ}

theorem mxl_H (t : TangentTurns.Task) : ∀ (cs : List ℕ) (e : ℕ → ℤ) (j : ℤ), (semH t).mxl cs e j = t.sem.mxl cs e j
  | [], _, _ => rfl
  | c :: cs, e, j => by rw [Sem.mxl, Sem.mxl, mxl_H t cs]; rfl

theorem massL_H (t : TangentTurns.Task) (cs : List ℕ) (d : ℕ) (e : ℕ → ℤ) :
    (semH t).massL t.dat cs d e = t.sem.massL t.dat cs d e := by
  unfold Sem.massL; simp only [mxl_H]; rfl

/-- **Private rays**, from a finished problem. -/
theorem private_of_taskH [NeZero m] (hcen : t.cen = false) (hz : t.z = false) {k : Fin m → Nbr} {cap : ℝ}
    {c : Fin m → ℕ} (hT : ∀ i, Up (fun x => 10 ^ 7 * |wave (nRatio (k i)) (x * hh 384)|) ((semH t).T (c i)))
    (hmu : ∀ i, ((semH t).mu (c i) : ℝ) = nMult (k i))
    (hcs : ∀ σ : Equiv.Perm (Fin m), Monotone (c ∘ σ) → List.ofFn (c ∘ σ) = t.cs)
    (hopt : ∀ o ∈ t.opts, okO m o = true) (hok : OKH t) (hcap : (t.cap : ℝ) = 384 * cap + 1386000 * ∑ i, nMult (k i)) :
    ∀ a b c : TriangleRules.E, Polygon.Frame a b c → ∀ θ : Fin m → ℝ, ∃ M : Finset (Fin m × Fin m), Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => nRatio (k i))
      + 18000 * ∑ i, pen (θ i) + 3000 * ∑ i, nMult (k i) * jc (F2 (θ i)) + 1312.5 * ∑ i, nMult (k i) * F2 (θ i)
      - 18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2) ≤ cap := by
  intro a b c' hF θ
  have hp := hh_pos (n := 384) (by norm_num)
  obtain ⟨σ, δ, w, s1, s2, s3, s4, s5⟩ := sorting hcs (ε := 1) fun i => θ i / hh 384
  have hl : t.cs.length = m := by rw [← s1, List.length_ofFn]
  have g : ∀ i : Fin m, t.cs.getD i 0 = c (σ i) := fun j => by
    rw [← s1, List.getD_eq_getElem _ _ (by simp)]; simp
  have h0 : 0 ∈ [0] := by simp
  obtain ⟨o, ho, bt, key⟩ := hok δ s2 s3 s4
  obtain ⟨br, hbr⟩ := gains_eq t.dat (semH t) t.cs bt
  let pt : ℕ → Fin m := fun i => if h : i < m then σ ⟨i, h⟩ else σ 0
  have pt1 : ∀ i (h : i < m), pt i = σ ⟨i, h⟩ := fun i h => dite_eq_left h
  obtain ⟨M, m1, m2⟩ := pairs (N := m) (pt := pt) (a := 0) (fun i hi j hj e => by
    rw [pt1 i hi, pt1 j hj] at e; simpa using σ.injective e) (hopt o ho) θ
  refine ⟨M, m1, ?_⟩
  have pF : ∀ i, PenOK 0 (fun k => θ k / hh 384) (18000 * pen (θ i) + nMult (k i) * (3000 * (jc (F2 (θ i)) - jc 0) + 1312.5 * F2 (θ i)))
      fun _ e => (tab 192 tP (e i) : ℝ) + (semH t).mu (c i) * tab 192 dH (e i) := fun i => by
    have a1 := PenOK.pos (a := 0) (t := fun k => θ k / hh 384) u_F i
    have a2 := PenOK.pos (a := 0) (t := fun k => θ k / hh 384) u_H' i
    simp only [div_mul_cancel₀ _ hp.ne'] at a1 a2
    rw [← hmu]
    exact a1.add (a2.mul (Nat.cast_nonneg _))
  have pnl := (PenOK.sum univ fun i _ => pF i).add m2
  have pTs : ∀ i, PE 384 ((semH t).T (c i)) := fun i => pe384_tab _
  have L := lattice (n := 384) (by norm_num) (r := fun i => nRatio (k i)) (T := fun i => (semH t).T (c i)) pTs (pe_double (pe192 tL)) hT d_L
    hF (fun _ : Fin 1 => (0 : ℝ)) (α := 0) (fun _ => Or.inl rfl) θ (C := cap + 28875 / 8 * ∑ i, nMult (k i)) (by rw [zero_div]; exact pnl) (fun d e hd he => ?_)
  · have j0 : jc 0 = -77 / 64 := by unfold jc; norm_num
    have e : ∑ i, nMult (k i) * (3000 * (jc (F2 (θ i)) - jc 0) + 1312.5 * F2 (θ i)) =
        3000 * ∑ i, nMult (k i) * jc (F2 (θ i)) + 28875 / 8 * ∑ i, nMult (k i) + 1312.5 * ∑ i, nMult (k i) * F2 (θ i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [j0]; ring
    rw [Finset.sum_add_distrib, e, ← Finset.mul_sum] at L
    linarith
  · have hd0 : d = 0 := by
      rw [zero_div, sub_zero] at hd
      have : |d| < 1 := by exact_mod_cast hd
      exact Int.abs_lt_one_iff.1 this
    subst hd0
    let e1 : ℕ → ℤ := fun i => if h : i < m then e (σ ⟨i, h⟩) + 384 * w (σ ⟨i, h⟩) else 0
    have e1' : ∀ i : Fin m, e1 i = e (σ i) + 384 * w (σ i) := fun i => by simp [e1]
    have K := key 0 h0 e1 fun i hi => by
      have := near_sgn (ε := 1) (Or.inl rfl) (he (σ ⟨i, hl ▸ hi⟩)) (384 * w (σ ⟨i, hl ▸ hi⟩))
      have q1 := e1' ⟨i, hl ▸ hi⟩
      have q2 := s5 ⟨i, hl ▸ hi⟩
      simp only at q1 q2
      rw [q1, q2]; simpa using this
    have hm := mass_le_L (t := t) (N := m) (pt := pt) (T := fun i => (semH t).T (c i)) (e := e) (e1 := e1) (ε := 1) (Or.inl rfl)
      (by rw [hz, hl]; simp) (fun k => ⟨σ.symm k, (σ.symm k).2, by rw [pt1 _ (σ.symm k).2]; simp⟩)
      (fun i hi => by rw [pt1 i hi, hz]; simp only [Sem.at', Bool.false_eq_true, ite_false]; rw [g ⟨i, hi⟩]; rfl) pTs
      (fun i hi => ⟨w (σ ⟨i, hi⟩), by rw [pt1 i hi, hz, one_mul]; exact e1' ⟨i, hi⟩⟩) (d := 0) (d1 := 0) (q := 0) (by simp) (fun _ => rfl)
    have hG : Sem.Gsum t.dat (semH t) t.cs bt e1 0 = ∑ i, (tab 192 tP (e i) + (semH t).mu (c i) * tab 192 dH (e i)) := by
      rw [hbr, hl, ← Equiv.sum_comp σ, ← Fin.sum_univ_eq_sum_range (fun i => (semH t).G t.dat (t.cs.getD i 0) 0 (br i) (e1 i))]
      refine sum_congr rfl fun i _ => ?_
      rw [g i, e1' i]
      unfold Sem.G
      rw [ite_eq_right (show ¬ t.dat.cen = true by simp [Task.dat, hcen])]
      have h1 : ∀ H, tab 192 H (e (σ i) + 384 * w (σ i)) = tab 192 H (e (σ i)) := fun H => by
        rw [← PEmv (pe192 H) (Or.inl rfl) (e (σ i)) (2 * w (σ i))]; congr 1; push_cast; ring
      show tab 192 tP _ + _ * tab 192 dH _ = _
      rw [h1, h1]
    have hX : (semH t).Xs t.dat.z e1 o = (o.map fun p => tab 384 tW (e (pt p.1) - e (pt p.2))).sum := by
      rw [xs_eq]; congr 1
      refine List.map_congr_left fun p hp => ?_
      have := hopt o ho
      rw [okO, Bool.and_eq_true] at this
      have := List.all_eq_true.1 this.1 p hp
      simp only [Bool.and_eq_true, Nat.blt_eq] at this
      obtain ⟨⟨p1, p2⟩, -⟩ := this
      have q1 := e1' ⟨p.1, p1⟩
      have q2 := e1' ⟨p.2, p2⟩
      simp only at q1 q2
      rw [show t.dat.z = false from hz]
      show tab 384 tW (e1 p.1 - e1 p.2) = _
      rw [q1, q2, pt1 _ p1, pt1 _ p2, ← PEmv (pe384_tab tW) (Or.inl rfl) (e (σ ⟨p.1, p1⟩) - e (σ ⟨p.2, p2⟩)) (w (σ ⟨p.1, p1⟩) - w (σ ⟨p.2, p2⟩))]
      congr 1; push_cast; ring
    have hcst : (semH t).cst t.dat 0 = 0 := by unfold Sem.cst; rw [ite_eq_right (show ¬ t.dat.cen = true by simp [Task.dat, hcen])]
    rw [hG, hX, hcst, add_zero] at K
    have K' := (Nat.add_le_add_right (hm.trans_eq (massL_H t _ _ _).symm) _).trans K
    have K2 : ((mass 384 (fun i => (semH t).T (c i)) (tab 192 tL) 0 e : ℕ) : ℝ) + 384 * ((∑ i, ((tab 192 tP (e i) : ℝ) + (semH t).mu (c i) * tab 192 dH (e i))) +
        ((o.map fun p => tab 384 tW (e (pt p.1) - e (pt p.2))).sum : ℕ)) ≤ t.cap + 6912000 * o.length := by exact_mod_cast K'
    push_cast at K2 ⊢
    rw [hcap] at K2
    linarith

end

/-! ### The run -/

def h21 : TangentTurns.Task := ⟨false, false, [(tA, 2), (tA, 1)], [0, 1], o2, 384 * 286200 + 1386000 * 3⟩

theorem h21_good : h21.good := good_of (by simp [h21, good_A]) (by decide +kernel) (by decide +kernel)

def h21_job : List ℕ × Box × ℕ := ([0], [(0, 0, 10), (1, 0, 10)],
  0x80801080801000100080901080809090901000108080909010909080901000100010808080801080001080001000100010009090909090909000100010009090900090909010001090909000109090009090109090900010001000909090100090909010001090900090900010909010909010009090109090100010009090009010909010909010009090901000100010001000909090009010909010909000901000909000100090100010001000901090909090001090909000100010909090100090909000109090100010009090009090009090109850100010909010909010085850185850100010001090900090901090901008585018585010001090901090085850109850100010001008585018585010085850185850100018585018585010085850185850100010085850185850100090901850901000185850185850100858501858501000100018585018585010085850185850100018585018585010085850185850100010085850185850100858501858501000185850185850100858501858501000100010001090900090900098501090901000109090900010001090900090900090901098501000109090901008585018585010001000100858501098501008585018585010001090901090901000909010985010001008585018585010085090109090100010909010909010009090109090100010001858501858501008585018585010001858501858501008585018585010001008585018585010085090185850100018585018585010085850185850100010001000100090909010009010909010909010009090001000909010909010001090901090901000909000109090109090100090900010009090109090100010009090009010909000901000109090109000901090900090100090900010909010909010009090001090901090901000909000100090901090901000100090900090109090901000909000100010001090900090901090901008585018585010001090901090901008585018585010001000109090009090085850109850100010909090109000100010085850185850100858501858501000185850185850100858501858501000100858501858501008585018585010001858501858501008585018585010001000185850185850100858501858501000185850109090100858501858501000100858501858501008585018585010001858501850901008509010909010001000100010909090109000109000909010900090901090901000109090100090901090901000909010900010909010001090909010900010001008509018509010009090001850901850901000909010900010009090109090100010909010909010009090001090901090009010009090109090100010009090109090100090900010909010900090100010909010909010009010909010009090109000100010001090909010009090109090901090901000100010909090901000109090009090109090100010009090109090100090909090100010909000909010909010001000109090109090100090909010009850109850100010909000985010984010001000100010009090901000901090901090909010009090109090100010009090109090109090100090909010001000100090909090100090100010909010985010009850185850100018585018585010085850185850100010085850185850100090901858501000185850185850100858501858501000100018585018585010085850185850100018585018585010085850185850100010085850185850100858501858501000185850185850100858501858501000100010009090901000901850901858501000909000100090900018585018585010009090109090100018585018585010009090109090100010009090001000100010808000808010800010808080001000808010808010008080008080108080100010808000808010808010001000108080008080800010808080801000100010001080808000108080800010008080108080100080800080801080801000108080008080108080100010001080801080801000808000808010808010001080808010800010001000100848401848401008484018484010001848401088401008484018484010001008484018484010084840184840100018484018484010084840184840100010001080801080801000808010808010001080801088401008484018484010001008408010808010008080108080100018484018484010084080184840100010001008484018484010008080108000184080108080100080800010008080001080800080108080184080100080800010008080001000184840184840100848401848401000184840184840100848401848401000100848401848401008484018484010001848401848401008484018484010001000184840184840100848401848401000108840108080100848401848401000100848401848401008484018484010001848401848401008484018484010001000100840801848401000808080100018484018484010008080108080100010008080001848401848401000808010808010001840801080801000808000100080800010001000100090901090900090100090901090001080800080108080008010008010001000909090901000901000901090901090009010909010009010008010908010800080100010001000108080805010800010808080808080808000100010008080800080808010001080808000108080008080108080800010001000808080100080808010001080800080800010808010808010008080108080100010008080008010808010808010008080801000100010001000808080008010808010808000801000808000100080100010001000100010808080801000108080808010808080801000100010808080801080001080001000100080808080001080808000100010808080100080808000108080100010008080008080008080108840100010808010808010084840184840100010001080800080801080801008484018484010001080801080084840108840100010001008484018484010084840184840100018484018484010084840184840100010084840184840100080801840801000184840184840100848401848401000100018484018484010084840184840100018484018484010084840184840100010084840184840100848401848401000184840184840100848401848401000100010001080800080800088401080801000108080800010001080800080800080801088401000108080801008484018484010001000100848401088401008484018484010001080801080801000808010884010001008484018484010084080108080100010808010808010008080108080100010001848401848401008484018484010001848401848401008484018484010001008484018484010084080184840100018484018484010084840184840100010001000100080808010008010808010808010008080001000808010808010001080801080801000808000108080108080100080800010008080108080100010008080008010808000801000108080108000801080800080100080800010808010808010008080001080801080801000808000100080801080801000100080800080108080801000808000100010001080800080801080801008484018484010001080801080801008484018484010001000108080008080084840108840100010808080108000100010084840184840100848401848401000184840184840100848401848401000100848401848401008484018484010001848401848401008484018484010001000184840184840100848401848401000184840108080100848401848401000100848401848401008484018484010001848401840801008408010808010001000100010808080108000108000808010800080801080801000108080100080801080801000808010800010808010001080808010800010001008408018408010008080001840801840801000808010800010008080108080100010808010808010008080001080801080008010008080108080100010008080108080100080800010808010800080100010808010808010008010808010008080108000100010001080808010008080108080801080801000100010808080801000108080008080108080100010008080108080100080808080100010808000808010808010001000108080108080100080808010008840108840100010808000884010884010001000100010008080801000801080801080808010008080108080100010008080108080108080100080808010001000100080808080100080100010808010884010008840184840100018484018484010084840184840100010084840184840100080801848401000184840184840100848401848401000100018484018484010084840184840100018484018484010084840184840100010084840184840100848401848401000184840184840100848401848401000100010008080801000801840801848401000808000100080800018484018484010008080108080100018484018484010008080108080100010008080001000100010808000808010800010808080001000808010808010008080008080108080100010808000808010808010001000108080008080800010808080801000100010001080808000108080800010008080108080100080800080801080801000108080008080108080100010001080801080801000808000808010808010001080808010800010001000100848401848401008484018484010001848401088401008484018484010001008484018484010084840184840100018484018484010084840184840100010001080801080801000808010808010001080801088401008484018484010001008408010808010008080108080100018484018484010084080184840100010001008484018484010008080108000184080108080100080800010008080001080800080108080184080100080800010008080001000184840184840100848401848401000184840184840100848401848401000100848401848401008484018484010001848401848401008484018484010001000184840184840100848401848401000108840108080100848401848401000100848401848401008484018484010001848401848401008484018484010001000100840801848401000808080100018484018484010008080108080100010008080001848401848401000808010808010001840801080801000808000100080800010001000100080801080800080100080801080001080800080108080008010008010001000108080808000808080001080801000108080800010001080008080108000808010808010001080808000100080801080801000808010808010001080800080800010001080801080008080108000100080800080108080100080800010808000801000108080108000808000100010800080800080108000801080001080001000100080801080801000808080008080800010808010001080808000100010800080801080008080108080100010808080001000808010808010008080108080100010808000808000100010808010800080801080001000808000801080801000808000108080008010001080801080008080001000108000808000801080008010800010800080109080100010808080801000801000801080801080008010808010008010008010808010805000801000801080801080008010008080108080808050100010001000100)

set_option maxRecDepth 100000 in
theorem h21_run : progH h21 [h21_job] = true := by decide +kernel

theorem h21_ok : OKH h21 := fun δ h0 h1 hs =>
  progH_sound h21_good h21_run (j := h21_job) (by simp) (by decide) rfl (box0_good h21.cs δ h0 h1) hs

/-- **The row.** -/
theorem row_h21 (k : Fin 2 → Nbr) (ot : ∀ i, k i = .priv ∨ k i = .high) (hq : cntN k = 1) :
    ∀ a b c : TriangleRules.E, Polygon.Frame a b c → ∀ θ : Fin 2 → ℝ, ∃ M : Finset (Fin 2 × Fin 2), Pairing M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => nRatio (k i))
      + 18000 * ∑ i, pen (θ i) + 3000 * ∑ i, nMult (k i) * jc (F2 (θ i)) + 1312.5 * ∑ i, nMult (k i) * F2 (θ i)
      - 18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2) ≤ 286200 := by
  let s : Fin 2 → Bool := fun i => decide (k i ≠ .priv)
  have hs : cnt s = 1 := by rw [← hq]; unfold cnt cntN; congr 1; ext i; simp [s]
  have k1 : ∀ i, s i = true → k i = .high := fun i h => (ot i).resolve_left (by simpa [s] using h)
  have k0 : ∀ i, s i = false → k i = .priv := fun i h => by simpa [s] using h
  have mu : ∀ i, nMult (k i) = if s i = true then 2 else 1 := fun i => by
    cases h : s i
    · rw [k0 i h]; rfl
    · rw [k1 i h]; rfl
  have hp : PermOK 2 1 h21.cs := by unfold PermOK; decide +kernel
  refine private_of_taskH (t := h21) rfl rfl (c := fun i => K 1 (s i)) (fun i => ?_) (fun i => ?_)
    (fun σ h => sorted_of hp.1 (hp.2 s (by rw [← cnt_eq, hs])) σ h) (fun o ho => List.all_eq_true.1 (show (h21.opts.all fun o => okO 2 o) = true by decide +kernel) o ho) h21_ok
    (by simp only [mu]; rw [sum_two, hs]; norm_num [h21])
  · cases h : s i
    · rw [k0 i h]; exact u_A
    · rw [k1 i h]; exact u_A
  · rw [mu]
    cases h : s i
    · show ((1 : ℕ) : ℝ) = _; norm_num
    · show ((2 : ℕ) : ℝ) = _; norm_num

end ManyMatesHigh
