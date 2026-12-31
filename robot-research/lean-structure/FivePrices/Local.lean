import FivePrices.Bridge
import HigherCounts.Prices
import ManyMates.Grid

/-!
# A finished problem gives a price of a shared ray

Adapted from `ManyMates.Grid` (040d, grid of 384 steps) and `AngleTables.Local`.  The first base is at `0`, the second at `α`.  By the symmetries of
the grid (the turn by `90°` of one base, the reflection) `α` may be taken in `[0, 45°]`, but then the one centre mate of the second base is at
`α` or at `α + 90°`: two problems, `sd = 1` and `sd = 2`.
-/

namespace FivePrices

open AngleTables WeightedWinners Real
open Finset hiding fold
open Polygon
open TurnsHarmonic (F2 jc js Pairing cnt)
open MarkedComparisons (pen rew)
open ManyMates (Blk azi Apart ded ded_nonneg ded_low)
open HigherCounts (rat CentrePrice)

theorem u_F' : Up (fun x => 18000 * pen (x * hh 768)) (tab 384 tF) := fun x =>
  (by have := le_max_right 0 (18000 * pen (x * hh 768) - (0 : ℕ)); simpa using this : _ ≤ max 0 (18000 * pen (x * hh 768) - (0 : ℕ))).trans (uF_F x)

theorem fpt_lo {a i : ℕ} (ha : a ≤ 2) (hi : i < a) (sd d : ℕ) : (fpt a sd d).getD i 0 = 384 * i := by
  unfold fpt
  interval_cases a <;> interval_cases i <;> simp

theorem fpt_hi {a sd : ℕ} (ha : a ≤ 2) (hs : sd ≠ 0) (d : ℕ) : (fpt a sd d).getD (a + 0) 0 = d + 384 * (sd - 1) := by
  unfold fpt
  interval_cases a <;> simp [hs]

/-! ### Pairs -/

/-- `AngleTables.pairs`, with the remark where the pairs come from. -/
theorem pairs' {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} {pt : ℕ → κ} (hi : ∀ i < N, ∀ j < N, pt i = pt j → i = j)
    {o : List (ℕ × ℕ)} (ho : okO N o = true) {a : ℝ} (θ : κ → ℝ) :
    ∃ M : Finset (κ × κ), Pairing M ∧ (∀ p ∈ M, ∃ q ∈ o, p = (pt q.1, pt q.2)) ∧
      PenOK a (fun k => θ k / hh 768) (-(18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2)))
      fun _ e => ((o.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum : ℝ) - 18000 * o.length := by
  rw [okO, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨h1, h2⟩ := ho
  have h1 : ∀ p ∈ o, p.1 < N ∧ p.2 < N ∧ p.1 ≠ p.2 := fun p hp => by
    have := List.all_eq_true.1 h1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1, this.1.2, Nat.ne_of_beq_eq_false this.2⟩
  have hp := hh_pos (n := 768) (by norm_num)
  let f : ℕ × ℕ → κ × κ := fun p => (pt p.1, pt p.2)
  have dis : ∀ p ∈ o, ∀ q ∈ o, p ≠ q → (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := fun p hp q hq hne => by
    have : Std.Symm fun p q : ℕ × ℕ => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 :=
      ⟨fun p q h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩⟩
    exact h2.forall hp hq hne
  have nd : (o.map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine h2.imp_of_mem fun {p q} hp hq h he => h.1 (hi _ (h1 p hp).1 _ (h1 q hq).1 (congrArg Prod.fst he))
  refine ⟨(o.map f).toFinset, ⟨fun p hp => ?_, fun p hp q hq hne => ?_⟩, fun p hp => ?_, ?_⟩
  · obtain ⟨p, hpo, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact fun h => (h1 p hpo).2.2 (hi _ (h1 p hpo).1 _ (h1 p hpo).2.1 h)
  · obtain ⟨p, hpo, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    obtain ⟨q, hqo, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
    have d := dis p hpo q hqo fun h => hne (h ▸ rfl)
    exact ⟨fun h => d.1 (hi _ (h1 p hpo).1 _ (h1 q hqo).1 h), fun h => d.2.1 (hi _ (h1 p hpo).1 _ (h1 q hqo).2.1 h),
      fun h => d.2.2.1 (hi _ (h1 p hpo).2.1 _ (h1 q hqo).1 h), fun h => d.2.2.2 (hi _ (h1 p hpo).2.1 _ (h1 q hqo).2.1 h)⟩
  · obtain ⟨p, hpo, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact ⟨p, hpo, rfl⟩
  · have one : ∀ p ∈ (o.map f).toFinset, PenOK a (fun k => θ k / hh 768) (-(18000 * rew (θ p.1) (θ p.2)))
        fun _ e => (tab 768 tX (e p.1 - e p.2) : ℝ) + (-18000) := fun p _ => by
      refine ((PenOK.two u_X p.1 p.2).add (PenOK.const (-18000 : ℝ))).mono ?_
      have e : (θ p.1 / hh 768 - θ p.2 / hh 768) * hh 768 = θ p.1 - θ p.2 := by field_simp
      simp only [e]
      have := le_max_right (0 : ℝ) (1 - 2 * |cos (θ p.1 - θ p.2)|)
      unfold rew MarkedComparisons.gg; linarith
    have := PenOK.sum _ one
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at this
    refine (congrArg (PenOK a _ _) ?_).mp this
    funext _ e
    rw [List.sum_toFinset (fun p : κ × κ => (tab 768 tX (e p.1 - e p.2) : ℝ) + (-18000)) nd, List.map_map]
    clear this one nd dis h1 h2
    induction o with
    | nil => simp
    | cons p o ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp, f] at ih ⊢; rw [ih (by rw [List.all_cons, Bool.and_eq_true] at h1; exact h1.2)]; push_cast; ring

/-! ### The branches -/

section
variable {t : Task} {a b m : ℕ}

/-- What a branch pays for. -/
noncomputable def brv (t : Task) (v : ℕ) (x y : ℝ) (p q : ℝ) : ℝ :=
  if (t.ded && Nat.ble 2 v) = true then
    if Nat.beq v 2 = true then 18000 * p + t.mul * ((3000 * (jc x - jc 0) + 1640 * x + 820 + if t.low then 525 - 1312 * x else 0) +
      (3000 * (jc y - jc 0) - 1640 * y - if t.low then 1312 * y else 0))
    else 18000 * q + t.mul * ((3000 * (jc x - jc 0) - 1640 * x - if t.low then 1312 * x else 0) +
      (3000 * (jc y - jc 0) + 1640 * y + 820 + if t.low then 525 - 1312 * y else 0))
  else (if Nat.beq (v % 2) 0 = true then 18000 * p else 18000 * q) + t.mul * (3000 * (jc x - jc 0) + 3000 * (jc y - jc 0))

/-- The tangent of the deduction for a centre. -/
theorem ded_two (sat : Bool) (x y : ℝ) : 2 * (820 * (2 * (y - x) - 1)) ≤ ded sat true x y := by
  unfold ded
  simp only [ite_true, Bool.true_eq_false, and_false, ite_false, add_zero]
  nlinarith [sq_nonneg (y - x - 1)]

theorem ded_symm (sat s : Bool) (x y : ℝ) : ded sat s y x = ded sat s x y := by
  unfold ded; rw [add_comm y x, show (y - x) ^ 2 = (x - y) ^ 2 by ring]

theorem brv_ge (t : Task) {sat : Bool} (s : Bool) (v : ℕ) (hmu : (t.mul : ℝ) = if s then 2 else 1) (hl : t.low = true → sat = true ∧ s = false)
    (x y p q : ℝ) :
    18000 * min p q + (if s then 2 else 1) * (3000 * (jc x + jc y)) - (if s then 2 else 1) * (6000 * jc 0) - ded sat s x y ≤
      brv t v x y p q := by
  have m1 := min_le_left p q
  have m2 := min_le_right p q
  have d0 := ded_nonneg sat s x y
  unfold brv
  rw [hmu]
  by_cases h1 : (t.ded && Nat.ble 2 v) = true
  · rw [ite_eq_left h1]
    have k3 := ded_symm sat s x y
    cases s
    · have k1 := ded_low sat x y
      have k2 := ded_low sat y x
      rw [k3] at k2
      have z1 := ded_nonneg sat false x y
      cases hh : t.low
      · have k1' : 820 * (2 * (y - x) - 1) ≤ ded sat false x y := by
          refine le_trans ?_ (show 820 * (x - y) ^ 2 ≤ _ from ?_)
          · nlinarith [sq_nonneg (y - x - 1)]
          · unfold ded; simp only [Bool.false_eq_true, ite_false]
            refine le_add_of_nonneg_right ?_
            split_ifs
            exacts [le_max_left _ _, le_rfl]
        have k2' : 820 * (2 * (x - y) - 1) ≤ ded sat false x y := by
          refine le_trans ?_ (show 820 * (x - y) ^ 2 ≤ _ from ?_)
          · nlinarith [sq_nonneg (x - y - 1)]
          · unfold ded; simp only [Bool.false_eq_true, ite_false]
            refine le_add_of_nonneg_right ?_
            split_ifs
            exacts [le_max_left _ _, le_rfl]
        simp only [Bool.false_eq_true, ite_false]
        split_ifs <;> linarith
      · obtain ⟨rfl, -⟩ := hl hh
        simp only [Bool.false_eq_true, ite_false, ite_true] at k1 k2 ⊢
        split_ifs <;> linarith
    · have hh : t.low = false := by
        by_contra h; have := (hl (by simpa using h)).2; simp at this
      have k1 := ded_two sat x y
      have k2 := ded_two sat y x
      rw [k3] at k2
      rw [hh]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      split_ifs <;> linarith
  · rw [ite_eq_right h1]
    split_ifs <;> linarith

set_option maxHeartbeats 1600000 in
/-- **Centres**, when the reduction of the second base is known. -/
theorem price_at (ha : a ≤ 2) (hb : b ≤ 1) [Nonempty (Blk a b m)] [NeZero m] (ht : t.good) (h1 : t.a = a) {lab : Fin m → Lab}
    (hperm : (List.ofFn lab).Perm t.base.sl) (hw : ∀ v ∈ t.base.win, v.1 = 0 ∧ v.2.1 = 768)
    {s : Fin m → Bool} {sat : Bool} {ρ : Fin m → ℝ} {cap : ℝ}
    (hr : ∀ i, (lab i).ratio = ρ i) (hmu : ∀ i, (t.mul : ℝ) = if s i then 2 else 1) (hlow : t.low = true → sat = true ∧ ∀ i, s i = false)
    (hok : ∀ a, 0 ≤ a → a < 192 → t.OK a (a + 1))
    (hcap : (t.cap : ℝ) = 768 * cap + 2772000 * ((a + b) + 2 * ∑ i, if s i then 2 else 1))
    {u v' w' : TriangleRules.E} (hF : Polygon.Frame u v' w') (α : ℝ) (θ : Fin m → ℝ)
    {ε q : ℤ} (hε : ε = 1 ∨ ε = -1) (q0 : 0 ≤ ε * (α / hh 768) + 384 * q) (q1 : ε * (α / hh 768) + 384 * q ≤ 192)
    (hsd : t.sd = if b = 0 then 0 else if Even q then 1 else 2) :
    ∃ M : Finset (Blk a b m × Blk a b m), Pairing M ∧ Apart M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss u v' w' ![0, α] (azi a b α θ) (rat a b ρ))
      + 18000 * (((a : ℝ) + b) * pen α + ∑ i, min (pen (θ i)) (pen (θ i - α)))
      + 3000 * (js (F2 α) + ((a : ℝ) + b) * jc (F2 α)
          + ∑ i, (if s i then 2 else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
      - 18000 * ∑ p ∈ M, rew (azi a b α θ p.1) (azi a b α θ p.2)
      - ∑ i, ded sat (s i) (F2 (θ i)) (F2 (θ i - α)) ≤ cap := by
  have hp := hh_pos (n := 768) (by norm_num)
  set y := (ε : ℝ) * (α / hh 768) + 384 * q with hy
  choose w w0 w1 using fun i => norm_theta (ε * (θ i / hh 768))
  have hwof : ∀ i, (t.base.wof (lab i)).1 = 0 ∧ (t.base.wof (lab i)).2.1 = 768 := fun i => hw _ (by
    rw [ht.1.2.2.2.1]; exact List.mem_map_of_mem (lab_mem hperm i))
  obtain ⟨σ, δ, s1, s2, s4, s5⟩ := sorting ht.1 hperm (fun i => ε * (θ i / hh 768) + 768 * w i) fun k => by
    rw [(hwof k).1, (hwof k).2]; push_cast; exact ⟨w0 k, (w1 k).le⟩
  have hlm : t.base.sl.length = m := by rw [← s1, List.length_ofFn]
  have hl : t.base.cs.length = m := by rw [ht.1.1, List.length_map, hlm]
  have gs : ∀ i (hi : i < m) (hi' : i < t.base.sl.length), t.base.sl[i] = lab (σ ⟨i, hi⟩) := fun i hi hi' => by
    simp only [← s1, List.getElem_ofFn, Function.comp]
  have g : ∀ i : Fin m, t.base.cs.getD i 0 = t.base.cl.idxOf (lab (σ i)) := fun j => by
    have hj := j.2
    rw [List.getD_eq_getElem _ _ (by omega)]
    have : t.base.cs[(j : ℕ)]'(by omega) = (t.base.sl.map (t.base.cl.idxOf ·))[(j : ℕ)]'(by rw [List.length_map]; omega) := by congr 1; exact ht.1.1
    rw [this, List.getElem_map, gs j hj]
  have gl : ∀ i, t.base.cl.getD (t.base.cl.idxOf (lab i)) .n = lab i := fun i => ht.1.getD_cl (lab_mem hperm i)
  have hnf : nf t.a t.sd = a + b := by
    rw [h1, hsd]; unfold nf
    interval_cases a <;> interval_cases b <;> simp <;> split_ifs <;> simp_all
  -- the block
  let n0 : ℕ := min ⌊y⌋₊ 191
  have hblock : ∀ d1 : ℤ, |(d1 : ℝ) - y| < 1 → d1 = n0 ∨ d1 = n0 + 1 := by
    intro d1 h
    have h := abs_lt.1 h
    have f1 := Nat.floor_le q0
    have f2 := Nat.lt_floor_add_one y
    by_cases h95 : ⌊y⌋₊ ≤ 191
    · have e : n0 = ⌊y⌋₊ := min_eq_left h95
      rw [e]
      have a1 : (d1 : ℝ) < ((⌊y⌋₊ + 2 : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((⌊y⌋₊ - 1 : ℤ) : ℝ) < d1 := by push_cast; linarith
      have a1 : d1 < ⌊y⌋₊ + 2 := by exact_mod_cast a1
      have a2 : (⌊y⌋₊ : ℤ) - 1 < d1 := by exact_mod_cast a2
      omega
    · have e : n0 = 191 := min_eq_right (by omega)
      have h96 : (192 : ℝ) ≤ y := (show (192 : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast (show 192 ≤ ⌊y⌋₊ by omega)).trans f1
      rw [e]
      have a1 : (d1 : ℝ) < ((193 : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((191 : ℤ) : ℝ) < d1 := by push_cast; linarith
      have a1 : d1 < 193 := by exact_mod_cast a1
      have a2 : 191 < d1 := by exact_mod_cast a2
      push_cast; omega
  obtain ⟨ds, h0, h1', key⟩ := hok n0 (Nat.zero_le _) (by have : n0 ≤ 191 := min_le_right _ _; omega)
  obtain ⟨mi, hi, mj, hj, v, hv, bt, key⟩ := key δ s2 s4
  obtain ⟨br, hbr⟩ := gains_eq t.dat t.sem t.base.cs bt
  let br' : Fin m → ℕ := fun i => br (σ.symm i)
  -- the points
  let pt : ℕ → Blk a b m := fun i => if h : i < a then .inl (.inl ⟨i, h⟩) else if h : i - a < b then .inl (.inr ⟨i - a, h⟩) else
    if h : i - (a + b) < m then .inr (σ ⟨i - (a + b), h⟩) else Classical.arbitrary _
  have pt0 : ∀ i (h : i < a), pt i = .inl (.inl ⟨i, h⟩) := fun i h => dite_eq_left h
  have ptb : ∀ i (h : i < b), pt (a + i) = .inl (.inr ⟨i, h⟩) := fun i h => by
    simp only [pt]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 3; simp
  have pt1 : ∀ i (h : i < m), pt (a + b + i) = .inr (σ ⟨i, h⟩) := fun i h => by
    simp only [pt]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 3; simp
  have split : ∀ i < a + b + m, i < a ∨ (∃ j < b, i = a + j) ∨ ∃ j < m, i = a + b + j := fun i hi => by
    by_cases h : i < a
    · exact Or.inl h
    by_cases h' : i < a + b
    exacts [Or.inr (Or.inl ⟨i - a, by omega, by omega⟩), Or.inr (Or.inr ⟨i - (a + b), by omega, by omega⟩)]
  have inj : ∀ i < a + b + m, ∀ j < a + b + m, pt i = pt j → i = j := by
    intro i hi j hj e
    rcases split i hi with h | ⟨i', h, rfl⟩ | ⟨i', h, rfl⟩ <;> rcases split j hj with h' | ⟨j', h', rfl⟩ | ⟨j', h', rfl⟩
    · rw [pt0 i h, pt0 j h'] at e
      simpa using e
    · rw [pt0 i h, ptb j' h'] at e; cases e
    · rw [pt0 i h, pt1 j' h'] at e; cases e
    · rw [ptb i' h, pt0 j h'] at e; cases e
    · omega
    · rw [ptb i' h, pt1 j' h'] at e; cases e
    · rw [pt1 i' h, pt0 j h'] at e; cases e
    · rw [pt1 i' h, ptb j' h'] at e; cases e
    · rw [pt1 i' h, pt1 j' h'] at e
      have := σ.injective (Sum.inr.inj e)
      simp at this; omega
  have hN : t.N = a + b + m := by unfold Task.N; rw [hnf, hl]
  have mat : ∀ o ∈ t.mats, ∃ M : Finset (Blk a b m × Blk a b m), (Pairing M ∧ Apart M) ∧
      (∀ p ∈ o.1, p.1 < a + b + m ∧ p.2 < a + b + m) ∧ o.2 = 13824000 * o.1.length ∧
      PenOK (α / hh 768) (fun k => azi a b α θ k / hh 768) (-(18000 * ∑ p ∈ M, rew (azi a b α θ p.1) (azi a b α θ p.2)))
        fun _ e => ((o.1.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum : ℝ) - 18000 * o.1.length := by
    intro o ho
    obtain ⟨o1, o2, o3⟩ := ht.mats ho
    rw [hN] at o1
    rw [h1] at o2
    obtain ⟨M, m1, m3, m2⟩ := pairs' (N := a + b + m) (pt := pt) (a := α / hh 768) inj o1 (azi a b α θ)
    have bnd : ∀ p ∈ o.1, p.1 < a + b + m ∧ p.2 < a + b + m := fun p hp => by
      have := o1
      rw [okO, Bool.and_eq_true] at this
      have := List.all_eq_true.1 this.1 p hp
      simp only [Bool.and_eq_true, Nat.blt_eq] at this
      exact this.1
    refine ⟨M, ⟨m1, fun p hp => ⟨fun i j e => ?_, fun i j e => ?_⟩⟩, bnd, o3, m2⟩
    · obtain ⟨p', hp', rfl⟩ := m3 p hp
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      rw [← pt0 i i.2] at e1
      rw [← pt0 j j.2] at e2
      have b1 := inj _ (bnd _ hp').1 _ (by omega) e1
      have b2 := inj _ (bnd _ hp').2 _ (by omega) e2
      have := o2 _ hp'
      omega
    · refine m1.1 p hp ?_
      rw [e]
      have : i = j := Fin.ext (by omega)
      rw [this]
  obtain ⟨Mi, mi1, bi, li, mi2⟩ := mat mi hi
  obtain ⟨Mj, mj1, bj, lj, mj2⟩ := mat mj hj
  set Ri := 18000 * ∑ p ∈ Mi, rew (azi a b α θ p.1) (azi a b α θ p.2) with hRi
  set Rj := 18000 * ∑ p ∈ Mj, rew (azi a b α θ p.1) (azi a b α θ p.2) with hRj
  set t' : Blk a b m → ℝ := fun k => azi a b α θ k / hh 768 with ht'
  have ti : ∀ i, t' (.inr i) * hh 768 = θ i := fun i => div_mul_cancel₀ _ hp.ne'
  have ta : α / hh 768 * hh 768 = α := div_mul_cancel₀ _ hp.ne'
  have tr : ∀ i, (t' (.inr i) - α / hh 768) * hh 768 = θ i - α := fun i => by rw [sub_mul, ti, ta]
  -- the penalties
  have p0 : PenOK (α / hh 768) t' (3000 * js (F2 α) + ((a + b : ℕ) : ℝ) * (18000 * pen α + 3000 * (jc (F2 α) - jc 0)))
      fun d _ => (tab 384 tS d : ℝ) + ((a + b : ℕ) : ℝ) * (tab 384 tF d + tab 384 tJ d) := by
    have a1 := PenOK.base (a := α / hh 768) (t := t') u_S
    have a2 := PenOK.base (a := α / hh 768) (t := t') u_F'
    have a3 := PenOK.base (a := α / hh 768) (t := t') u_J
    simp only [ta] at a1 a2 a3
    exact a1.add ((a2.add a3).mul (Nat.cast_nonneg (a + b)))
  let Gv : Fin m → ℤ → (Blk a b m → ℤ) → ℝ := fun i d e =>
    if (t.ded && Nat.ble 2 (br' i)) = true then
      if Nat.beq (br' i) 2 = true then (tab 384 tF (e (.inr i)) : ℝ) + t.mul * (tab 384 t.tp (e (.inr i)) + tab 384 t.tq (e (.inr i) - d))
      else (tab 384 tF (e (.inr i) - d) : ℝ) + t.mul * (tab 384 t.tq (e (.inr i)) + tab 384 t.tp (e (.inr i) - d))
    else (if Nat.beq (br' i % 2) 0 = true then (tab 384 tF (e (.inr i)) : ℝ) else tab 384 tF (e (.inr i) - d)) +
      t.mul * (tab 384 tJ (e (.inr i)) + tab 384 tJ (e (.inr i) - d))
  have pi : ∀ i, PenOK (α / hh 768) t' (brv t (br' i) (F2 (θ i)) (F2 (θ i - α)) (pen (θ i)) (pen (θ i - α))) (Gv i) := fun i => by
    have a1 := PenOK.pos (a := α / hh 768) (t := t') u_F' (.inr i)
    have a2 := PenOK.pos (a := α / hh 768) (t := t') u_J (.inr i)
    have a3 := PenOK.rel (a := α / hh 768) (t := t') u_F' (.inr i)
    have a4 := PenOK.rel (a := α / hh 768) (t := t') u_J (.inr i)
    have a5 := PenOK.pos (a := α / hh 768) (t := t') (u_P t) (.inr i)
    have a6 := PenOK.rel (a := α / hh 768) (t := t') (u_P t) (.inr i)
    have a7 := PenOK.pos (a := α / hh 768) (t := t') (u_Q t) (.inr i)
    have a8 := PenOK.rel (a := α / hh 768) (t := t') (u_Q t) (.inr i)
    simp only [ti, tr] at a1 a2 a3 a4 a5 a6 a7 a8
    simp only [Gv, brv]
    by_cases A : (t.ded && Nat.ble 2 (br' i)) = true
    · simp only [ite_eq_left A]
      by_cases B : Nat.beq (br' i) 2 = true
      · simp only [ite_eq_left B]; exact a1.add ((a5.add a8).mul (Nat.cast_nonneg _))
      · simp only [ite_eq_right B]; exact a3.add ((a7.add a6).mul (Nat.cast_nonneg _))
    · simp only [ite_eq_right A]
      by_cases B : Nat.beq (br' i % 2) 0 = true
      · simp only [ite_eq_left B]; exact a1.add ((a2.add a4).mul (Nat.cast_nonneg _))
      · simp only [ite_eq_right B]; exact a3.add ((a2.add a4).mul (Nat.cast_nonneg _))
  have pnl := (p0.add (PenOK.sum univ fun i _ => pi i)).add ((mi2.mul (c := (v : ℝ) / 4) (by positivity)).add
    (mj2.mul (c := ((4 - v : ℕ) : ℝ) / 4) (by positivity)))
  let T : Blk a b m → ℤ → ℕ := Sum.elim (fun _ => tab 768 tN) fun i => tab 768 (lab i).T
  have pTs : ∀ k, PE 768 (T k) := fun k => by cases k <;> exact pe768_tab _
  have uT : ∀ k, Up (fun x => 10 ^ 7 * |wave (rat a b ρ k) (x * hh 768)|) (T k) := fun k => by
    rcases k with k | k
    · exact uT_N
    · have := u_T (lab k); rw [hr] at this; exact this
  have hv4 : (v : ℝ) + ((4 - v : ℕ) : ℝ) = 4 := by rw [Nat.cast_sub hv]; push_cast; ring
  have L := lattice_same (n := 768) (by norm_num) (r := rat a b ρ) (T := T) pTs (pe_double (pe384 tL)) uT d_L
    hF ![0, α] (α := α) (fun i => by fin_cases i <;> simp) (azi a b α θ) (C := cap + 2772000 / 768 * ((a + b) + 2 * ∑ i, if s i then 2 else 1))
    pnl (fun d e hd he hsame => ?_)
  · have low : ∑ i, (18000 * min (pen (θ i)) (pen (θ i - α)) + (if s i then (2 : ℝ) else 1) * (3000 * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
          - (if s i then 2 else 1) * (6000 * jc 0) - ded sat (s i) (F2 (θ i)) (F2 (θ i - α))) ≤
        ∑ i, brv t (br' i) (F2 (θ i)) (F2 (θ i - α)) (pen (θ i)) (pen (θ i - α)) :=
      sum_le_sum fun i _ => brv_ge t (s i) _ (hmu i) (fun h => ⟨(hlow h).1, (hlow h).2 i⟩) _ _ _ _
    have j0 : jc 0 = -77 / 64 := by unfold jc; norm_num
    have e2 : ∑ i, (if s i then (2 : ℝ) else 1) * (3000 * (jc (F2 (θ i)) + jc (F2 (θ i - α)))) =
        3000 * ∑ i, (if s i then (2 : ℝ) else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, ← Finset.mul_sum, ← Finset.sum_mul] at low
    rw [j0] at L low
    push_cast at L
    set Z := 10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss u v' w' ![0, α] (azi a b α θ) (rat a b ρ))
      + 18000 * (((a : ℝ) + b) * pen α + ∑ i, min (pen (θ i)) (pen (θ i - α)))
      + 3000 * (js (F2 α) + ((a : ℝ) + b) * jc (F2 α)
          + ∑ i, (if s i then 2 else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
      - ∑ i, ded sat (s i) (F2 (θ i)) (F2 (θ i - α)) with hZ
    have := mix_le hv (x := Z - Ri) (y := Z - Rj) (C := cap) (by
      have : (v : ℝ) / 4 * (Z - Ri) + ((4 - v : ℕ) : ℝ) / 4 * (Z - Rj) =
        (v + ((4 - v : ℕ) : ℝ)) / 4 * Z + (v / 4 * -Ri + ((4 - v : ℕ) : ℝ) / 4 * -Rj) := by ring
      rw [this, hv4, hZ]
      linarith)
    rcases this with h | h
    · exact ⟨Mi, mi1.1, mi1.2, by linarith⟩
    · exact ⟨Mj, mj1.1, mj1.2, by linarith⟩
  · have hd1 := near_sgn hε hd (384 * q)
    have hd2 := hblock (ε * d + 384 * q) (by rw [hy]; push_cast at hd1 ⊢; exact hd1)
    obtain ⟨d1, hd3, hd4⟩ : ∃ d1 : ℕ, d1 ∈ ds ∧ (d1 : ℤ) = ε * d + 384 * q := by
      rcases hd2 with h | h
      exacts [⟨n0, h0, h.symm⟩, ⟨n0 + 1, h1', by rw [h]; push_cast; ring⟩]
    let e1 : ℕ → ℤ := fun i => if h : i < m then ε * e (.inr (σ ⟨i, h⟩)) + 768 * w (σ ⟨i, h⟩) else 0
    have e1' : ∀ i (h : i < m), e1 i = ε * e (.inr (σ ⟨i, h⟩)) + 768 * w (σ ⟨i, h⟩) := fun i h => dite_eq_left h
    have ez : ∀ i : Fin a, e (.inl (.inl i)) = 384 * (i : ℕ) := fun i => by
      have := he (.inl (.inl i))
      have h0 : azi a b α θ (.inl (.inl i)) = ((i : ℕ) : ℝ) * (Real.pi / 2) := rfl
      have h2 : ((i : ℕ) : ℝ) * (Real.pi / 2) / hh 768 = 384 * (i : ℕ) := by
        rw [div_eq_iff hp.ne', hh768]; ring
      rw [h0, h2] at this
      have h3 : |e (.inl (.inl i)) - 384 * (i : ℕ)| < 1 := by exact_mod_cast this
      have := Int.abs_lt_one_iff.1 h3
      omega
    have eb : ∀ i : Fin b, e (.inl (.inr i)) = d := fun i => hsame _ (by
      have : (i : ℕ) = 0 := by omega
      show α + ((i : ℕ) : ℝ) * (Real.pi / 2) = α
      rw [this]; simp)
    have K := key d1 hd3 e1 fun i hi => by
      have hi := hl ▸ hi
      have := near_sgn hε (he (.inr (σ ⟨i, hi⟩))) (768 * w (σ ⟨i, hi⟩))
      have q2 := s5 ⟨i, hi⟩
      simp only at q2
      rw [e1' i hi, q2]; push_cast at this ⊢; exact this
    -- the fixed points
    have lenF : ∀ d1, (fpt t.a t.sd d1).length = a + b := fun d1 => by rw [fpt_length, hnf]
    have peh : ∀ j (h : j < m), Sem.pe (fpt t.a t.sd d1) e1 (a + b + j) = e1 j := fun j h => by
      unfold Sem.pe
      rw [ite_eq_right (by rw [lenF]; omega), lenF]; congr 1; omega
    have E : ∀ i < a + b + m, ∃ w : ℤ, Sem.pe (fpt t.a t.sd d1) e1 i = ε * e (pt i) + 768 * w := fun i hi => by
      rcases split i hi with h | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩
      · rw [pt0 i h, ez]
        unfold Sem.pe
        rw [ite_eq_left (by rw [lenF]; omega), h1]
        rw [fpt_lo ha h]
        rcases hε with rfl | rfl
        · exact ⟨0, by push_cast; ring⟩
        · exact ⟨i, by push_cast; ring⟩
      · obtain rfl : j = 0 := by omega
        obtain rfl : b = 1 := by omega
        rw [ptb 0 h, eb]
        unfold Sem.pe
        rw [ite_eq_left (by rw [lenF]; omega), h1]
        rw [fpt_hi ha (by rw [hsd, ite_eq_right (by norm_num)]; split_ifs <;> norm_num)]
        rcases Int.even_or_odd q with hq | hq
        · have : t.sd = 1 := by rw [hsd, ite_eq_right (by norm_num), ite_eq_left hq]
          obtain ⟨k, rfl⟩ := hq
          exact ⟨k, by rw [this]; push_cast; rw [hd4]; ring⟩
        · have : t.sd = 2 := by rw [hsd, ite_eq_right (by norm_num), ite_eq_right (Int.not_even_iff_odd.2 hq)]
          obtain ⟨k, rfl⟩ := hq
          exact ⟨k + 1, by rw [this]; push_cast; rw [hd4]; ring⟩
      · exact ⟨w (σ ⟨j, h⟩), by rw [pt1 j h, peh j h, e1' j h]⟩
    have hm := mass_le_L (t := t) (N := a + b + m) (pt := pt) (T := T) (e := e) (e1 := e1) hε
      (by rw [hnf, hl])
      (fun k => by
        rcases k with (i | i) | i
        · exact ⟨i, by omega, pt0 i i.2⟩
        · exact ⟨a + i, by omega, ptb i i.2⟩
        · exact ⟨a + b + σ.symm i, by omega, by rw [pt1 _ (σ.symm i).2]; simp⟩)
      (fun i hi => by
        unfold Sem.at'
        rw [hnf]
        rcases split i hi with h | ⟨j, h, rfl⟩ | ⟨j, h, rfl⟩
        · rw [pt0 i h, ite_eq_left (by omega)]; rfl
        · rw [ptb j h, ite_eq_left (by omega)]; rfl
        · rw [pt1 j h, ite_eq_right (by omega), show a + b + j - (a + b) = j by omega, g ⟨j, h⟩]
          show _ = tab 768 (t.base.cl.getD _ .n).T
          rw [gl]; rfl) pTs E hd4
    have mvd : ∀ H, tab 384 H d1 = tab 384 H d := fun H => by rw [hd4]; exact (pe384 H).mv hε d q
    have mve : ∀ H i, tab 384 H (ε * e (.inr i) + 768 * w i) = tab 384 H (e (.inr i)) := fun H i => by
      rw [← (pe384 H).mv hε (e (.inr i)) (2 * w i)]; congr 1; push_cast; ring
    have mvr : ∀ H i, tab 384 H (ε * e (.inr i) + 768 * w i - d1) = tab 384 H (e (.inr i) - d) := fun H i => by
      rw [← (pe384 H).mv hε (e (.inr i) - d) (2 * w i - q), hd4]; congr 1; push_cast; ring
    have hG : ((Sem.Gsum t.dat t.sem t.base.cs bt e1 d1 : ℕ) : ℝ) = ∑ i, Gv i d e := by
      rw [hbr, hl, ← Equiv.sum_comp σ, ← Fin.sum_univ_eq_sum_range (fun i => t.sem.G t.dat d1 (br i) (e1 i))]
      rw [Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [e1' i i.2]
      have bi : br' (σ i) = br i := by simp [br']
      simp only [Gv, bi]
      show ((if (t.ded && Nat.ble 2 (br i)) = true then
        if Nat.beq (br i) 2 = true then tab 384 tF _ + t.mul * (tab 384 t.tp _ + tab 384 t.tq _) else tab 384 tF _ + t.mul * (tab 384 t.tq _ + tab 384 t.tp _)
        else (if Nat.beq (br i % 2) 0 = true then tab 384 tF _ else tab 384 tF _) + t.mul * (tab 384 tJ _ + tab 384 tJ _) : ℕ) : ℝ) = _
      simp only [mve, mvr]
      split_ifs <;> push_cast <;> rfl
    have hX : ∀ o : List (ℕ × ℕ), (∀ p ∈ o, p.1 < a + b + m ∧ p.2 < a + b + m) →
        t.sem.Xs (fpt t.a t.sd d1) e1 o = (o.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum := fun o bnd => by
      rw [xs_eq]; congr 1
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨w1, E1⟩ := E _ (bnd p hp).1
      obtain ⟨w2, E2⟩ := E _ (bnd p hp).2
      rw [E1, E2]
      show tab 768 tX _ = _
      rw [← (pe768_tab tX).mv hε (e (pt p.1) - e (pt p.2)) (w1 - w2)]
      congr 1; push_cast; ring
    have hcst : t.sem.cst t.dat d1 = 768 * (tab 384 tS d + (a + b) * (tab 384 tF d + tab 384 tJ d)) := by
      unfold Sem.cst
      show 768 * (tab 384 tS _ + nf t.a t.sd * (tab 384 tF _ + tab 384 tJ _)) = _
      rw [mvd, mvd, mvd, hnf]
    have x1 : t.sem.Xs (fpt t.dat.a t.dat.sd d1) e1 mi.1 = _ := hX _ bi
    have x2 : t.sem.Xs (fpt t.dat.a t.dat.sd d1) e1 mj.1 = _ := hX _ bj
    rw [x1, x2, li, lj] at K
    have hm' := Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.add_le_add_right hm (768 * Sem.Gsum t.dat t.sem t.base.cs bt e1 d1)) (t.sem.cst t.dat d1))
    have K' := (Nat.add_le_add_right hm' _).trans K
    have K2 : (4 : ℝ) * (((mass 768 T (tab 384 tL) d e : ℕ) : ℝ) + 768 * ((Sem.Gsum t.dat t.sem t.base.cs bt e1 d1 : ℕ) : ℝ) + ((t.sem.cst t.dat d1 : ℕ) : ℝ)) +
        768 * (v * (mi.1.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum + ((4 - v : ℕ) : ℝ) * (mj.1.map fun p => tab 768 tX (e (pt p.1) - e (pt p.2))).sum) ≤
        4 * t.cap + (v * (13824000 * mi.1.length) + ((4 - v : ℕ) : ℝ) * (13824000 * mj.1.length)) := by exact_mod_cast K'
    rw [hG, hcst, hcap] at K2
    push_cast at K2 ⊢
    linarith

/-- **Centres.**  `T true`: the centre mate of the second base at `α`, `T false`: at `α + 90°`; without such a mate the two may be equal. -/
theorem price_of_task (T : Bool → Task) (ha : a ≤ 2) (hb : b ≤ 1) [NeZero m] {lab : Fin m → Lab}
    {s : Fin m → Bool} {sat : Bool} {ρ : Fin m → ℝ} {cap : ℝ}
    (h : ∀ p, (T p).good ∧ (T p).a = a ∧ ((T p).sd = if b = 0 then 0 else if p then 1 else 2) ∧ (List.ofFn lab).Perm (T p).base.sl ∧
      (∀ v ∈ (T p).base.win, v.1 = 0 ∧ v.2.1 = 768) ∧ (∀ i, ((T p).mul : ℝ) = if s i then 2 else 1) ∧
      ((T p).low = true → sat = true ∧ ∀ i, s i = false) ∧ (∀ a, 0 ≤ a → a < 192 → (T p).OK a (a + 1)) ∧
      ((T p).cap : ℝ) = 768 * cap + 2772000 * ((a + b) + 2 * ∑ i, if s i then 2 else 1))
    (hr : ∀ i, (lab i).ratio = ρ i) : CentrePrice a b s sat ρ cap := by
  intro u v w hF α θ
  have : Nonempty (Blk a b m) := ⟨.inr 0⟩
  obtain ⟨ε, q, hε, q0, q1⟩ := norm_alpha (α / hh 768)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h (decide (Even q))
  exact price_at ha hb h0 h1 h3 h4 hr h5 h6 h7 h8 hF α θ hε q0 q1 (by rw [h2]; simp)

end

end FivePrices
