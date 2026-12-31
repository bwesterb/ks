import ManyMates.Bridge
import ManyMates.Local

/-!
# A finished problem gives a bound for a centre with several centre mates

Adapted from `TangentTurns.Local` (M43).  The first base is at `0`, the second at `α`.  By the symmetries of the grid (the turn by
`90°` of one base, the reflection) `α` may be taken in `[0, 45°]`, but then the one centre mate of the second base is at `α` or at
`α + 90°`: two problems, `sd = 1` and `sd = 2`.
-/

namespace ManyMates

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates
open TangentTurns (PEmv pe192 pe384_tab pe_double okO tP tK tU tW u_A u_F u_J u_S u_X d_L norm_alpha near_sgn sorting Srt)
open WeightedWinners hiding One
open EndPrices Polygon Mates
open MarkedComparisons (pen rew)
open Real
open Finset hiding fold

theorem u_F' : Up (fun x => 18000 * pen (x * hh 384)) (tab 192 tP) := u_F

theorem fpt_lo {a i : ℕ} (ha : a ≤ 2) (hi : i < a) (sd d : ℕ) : (fpt a sd d).getD i 0 = 192 * i := by
  unfold fpt
  interval_cases a <;> interval_cases i <;> simp

theorem fpt_hi {a sd : ℕ} (ha : a ≤ 2) (hs : sd ≠ 0) (d : ℕ) : (fpt a sd d).getD (a + 0) 0 = d + 192 * (sd - 1) := by
  unfold fpt
  interval_cases a <;> simp [hs]

/-! ### Pairs -/

/-- `TangentTurns.pairs`, with the remark where the pairs come from. -/
theorem pairs' {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} {pt : ℕ → κ} (hi : ∀ i < N, ∀ j < N, pt i = pt j → i = j)
    {o : List (ℕ × ℕ)} (ho : okO N o = true) {a : ℝ} (θ : κ → ℝ) :
    ∃ M : Finset (κ × κ), Pairing M ∧ (∀ p ∈ M, ∃ q ∈ o, p = (pt q.1, pt q.2)) ∧
      PenOK a (fun k => θ k / hh 384) (-(18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2)))
      fun _ e => ((o.map fun p => tab 384 tW (e (pt p.1) - e (pt p.2))).sum : ℝ) - 18000 * o.length := by
  rw [okO, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨h1, h2⟩ := ho
  have h1 : ∀ p ∈ o, p.1 < N ∧ p.2 < N ∧ p.1 ≠ p.2 := fun p hp => by
    have := List.all_eq_true.1 h1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1, this.1.2, Nat.ne_of_beq_eq_false this.2⟩
  have hp := hh_pos (n := 384) (by norm_num)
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
  · have one : ∀ p ∈ (o.map f).toFinset, PenOK a (fun k => θ k / hh 384) (-(18000 * rew (θ p.1) (θ p.2)))
        fun _ e => (tab 384 tW (e p.1 - e p.2) : ℝ) + (-18000) := fun p _ => by
      refine ((PenOK.two u_X p.1 p.2).add (PenOK.const (-18000 : ℝ))).mono ?_
      have e : (θ p.1 / hh 384 - θ p.2 / hh 384) * hh 384 = θ p.1 - θ p.2 := by field_simp
      simp only [e]
      have := le_max_right (0 : ℝ) (1 - 2 * |cos (θ p.1 - θ p.2)|)
      unfold rew MarkedComparisons.gg; linarith
    have := PenOK.sum _ one
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at this
    refine (congrArg (PenOK a _ _) ?_).mp this
    funext _ e
    rw [List.sum_toFinset (fun p : κ × κ => (tab 384 tW (e p.1 - e p.2) : ℝ) + (-18000)) nd, List.map_map]
    clear this one nd dis h1 h2
    induction o with
    | nil => simp
    | cons p o ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp, f] at ih ⊢; rw [ih (by rw [List.all_cons, Bool.and_eq_true] at h1; exact h1.2)]; push_cast; ring

/-! ### The two tangents -/

/-- The branches with the deductions. -/
theorem ded_low (sat : Bool) (x y : ℝ) : 820 * (2 * (y - x) - 1) + (if sat then 1312 * (x + y) - 525 else 0) ≤ ded sat false x y := by
  have h := sq_nonneg (y - x - 1)
  unfold ded
  cases sat
  · simp; nlinarith
  · have := le_max_right (0 : ℝ) (1312 * (x + y) - 525)
    simp only [Bool.false_eq_true, ite_false, ite_true, true_and]
    nlinarith

section
variable {t : Task} {a b m : ℕ}

/-- What a branch pays for. -/
noncomputable def brv (t : Task) (mu v : ℕ) (x y : ℝ) (p q : ℝ) : ℝ :=
  if (t.ded && Nat.beq mu 1 && Nat.ble 2 v) = true then
    if Nat.beq v 2 = true then 18000 * p + ((3000 * (jc x - jc 0) + 1640 * x + 820 + if t.sat then 525 - 1312 * x else 0) +
      (3000 * (jc y - jc 0) - 1640 * y - if t.sat then 1312 * y else 0))
    else 18000 * q + ((3000 * (jc x - jc 0) - 1640 * x - if t.sat then 1312 * x else 0) +
      (3000 * (jc y - jc 0) + 1640 * y + 820 + if t.sat then 525 - 1312 * y else 0))
  else (if Nat.beq (v % 2) 0 = true then 18000 * p else 18000 * q) + mu * (3000 * (jc x - jc 0) + 3000 * (jc y - jc 0))

theorem brv_ge (t : Task) (s : Bool) (mu v : ℕ) (hmu : (mu : ℝ) = if s then 2 else 1) (x y p q : ℝ) :
    18000 * min p q + (if s then 2 else 1) * (3000 * (jc x + jc y)) - (if s then 2 else 1) * (6000 * jc 0) - ded t.sat s x y ≤
      brv t mu v x y p q := by
  have m1 := min_le_left p q
  have m2 := min_le_right p q
  have d0 := ded_nonneg t.sat s x y
  unfold brv
  by_cases h1 : (t.ded && Nat.beq mu 1 && Nat.ble 2 v) = true
  · have hs : s = false := by
      cases s
      · rfl
      · rw [Bool.and_eq_true, Bool.and_eq_true] at h1
        have := Nat.eq_of_beq_eq_true h1.1.2
        rw [this] at hmu; norm_num at hmu
    subst hs
    have k1 := ded_low t.sat x y
    have k2 := ded_low t.sat y x
    have k3 : ded t.sat false y x = ded t.sat false x y := by unfold ded; rw [add_comm y x, show (y - x) ^ 2 = (x - y) ^ 2 by ring]
    rw [k3] at k2
    rw [ite_eq_left h1]
    cases hh : t.sat <;> rw [hh] at k1 k2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] at k1 k2 ⊢ <;>
      by_cases h2 : Nat.beq v 2 = true
    all_goals first
      | (rw [ite_eq_left h2]; linarith)
      | (rw [ite_eq_right h2]; linarith)
  · rw [ite_eq_right h1, hmu]
    split_ifs <;> linarith

/-- **Centres**, when the reduction of the second base is known. -/
theorem centre_at (ha : a ≤ 2) (hb : b ≤ 1) [Nonempty (Blk a b m)] (h1 : t.a = a)
    {s : Fin m → Bool} {r cap : ℝ} {c : Fin m → ℕ}
    (hsat : t.sat = decide (a + b + m + cnt s = 4))
    (hT : ∀ i, Up (fun x => 10 ^ 7 * |wave (if s i then 1 else 1 / r) (x * hh 384)|) (t.sem.T (c i)))
    (hmu : ∀ i, (t.sem.mu (c i) : ℝ) = if s i then 2 else 1)
    (hcs : ∀ σ : Equiv.Perm (Fin m), Monotone (c ∘ σ) → List.ofFn (c ∘ σ) = t.cs)
    (hopt : ∀ o ∈ t.opts, okO (a + b + m) o = true ∧ ∀ p ∈ o, a ≤ p.1 ∨ a ≤ p.2) (hok : ∀ a, 0 ≤ a → a < 96 → t.OK a (a + 1))
    (hcap : (t.cap : ℝ) = 384 * cap + 1386000 * ((a + b) + 2 * ∑ i, if s i then 2 else 1))
    {u v' w' : TriangleRules.E} (hF : Polygon.Frame u v' w') (α : ℝ) (θ : Fin m → ℝ)
    {ε q : ℤ} (hε : ε = 1 ∨ ε = -1) (q0 : 0 ≤ ε * (α / hh 384) + 192 * q) (q1 : ε * (α / hh 384) + 192 * q ≤ 96)
    (hsd : t.sd = if b = 0 then 0 else if Even q then 1 else 2) :
    ∃ M : Finset (Blk a b m × Blk a b m), Pairing M ∧ Apart M ∧
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss u v' w' ![0, α] (azi a b α θ) (rat a b s r))
      + 18000 * (((a : ℝ) + b) * pen α + ∑ i, min (pen (θ i)) (pen (θ i - α)))
      + 3000 * (js (F2 α) + ((a : ℝ) + b) * jc (F2 α)
          + ∑ i, (if s i then 2 else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
      - 18000 * ∑ p ∈ M, rew (azi a b α θ p.1) (azi a b α θ p.2)
      - ∑ i, ded (decide (a + b + m + cnt s = 4)) (s i) (F2 (θ i)) (F2 (θ i - α)) ≤ cap := by
  have hp := hh_pos (n := 384) (by norm_num)
  set y := (ε : ℝ) * (α / hh 384) + 192 * q with hy
  obtain ⟨σ, δ, w, s1, s2, s3, s4, s5⟩ := sorting (t := ⟨false, false, [], t.cs, [], 0⟩) hcs (ε := ε) fun i => θ i / hh 384
  change List.ofFn (c ∘ σ) = t.cs at s1
  change Srt t.cs δ at s4
  have hl : t.cs.length = m := by rw [← s1, List.length_ofFn]
  have g : ∀ i : Fin m, t.cs.getD i 0 = c (σ i) := fun j => by
    rw [← s1, List.getD_eq_getElem _ _ (by simp)]; simp
  have hnf : nf t.a t.sd = a + b := by
    rw [h1, hsd]; unfold nf
    interval_cases a <;> interval_cases b <;> simp <;> split_ifs <;> simp_all
  -- the block
  let n0 : ℕ := min ⌊y⌋₊ 95
  have hblock : ∀ d1 : ℤ, |(d1 : ℝ) - y| < 1 → d1 = n0 ∨ d1 = n0 + 1 := by
    intro d1 h
    have h := abs_lt.1 h
    have f1 := Nat.floor_le q0
    have f2 := Nat.lt_floor_add_one y
    by_cases h95 : ⌊y⌋₊ ≤ 95
    · have e : n0 = ⌊y⌋₊ := min_eq_left h95
      rw [e]
      have a1 : (d1 : ℝ) < ((⌊y⌋₊ + 2 : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((⌊y⌋₊ - 1 : ℤ) : ℝ) < d1 := by push_cast; linarith
      have a1 : d1 < ⌊y⌋₊ + 2 := by exact_mod_cast a1
      have a2 : (⌊y⌋₊ : ℤ) - 1 < d1 := by exact_mod_cast a2
      omega
    · have e : n0 = 95 := min_eq_right (by omega)
      have h96 : (96 : ℝ) ≤ y := (show (96 : ℝ) ≤ (⌊y⌋₊ : ℝ) by exact_mod_cast (show 96 ≤ ⌊y⌋₊ by omega)).trans f1
      rw [e]
      have a1 : (d1 : ℝ) < ((97 : ℤ) : ℝ) := by push_cast; linarith
      have a2 : ((95 : ℤ) : ℝ) < d1 := by push_cast; linarith
      have a1 : d1 < 97 := by exact_mod_cast a1
      have a2 : 95 < d1 := by exact_mod_cast a2
      push_cast; omega
  obtain ⟨ds, h0, h1', key⟩ := hok n0 (Nat.zero_le _) (by have : n0 ≤ 95 := min_le_right _ _; omega)
  obtain ⟨o, ho, bt, key⟩ := key δ s2 s3 s4
  obtain ⟨br, hbr⟩ := gains_eq t.dat t.sem t.cs bt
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
  obtain ⟨M, m1, m3, m2⟩ := pairs' (N := a + b + m) (pt := pt) (a := α / hh 384) inj (hopt o ho).1 (azi a b α θ)
  have bnd : ∀ p ∈ o, p.1 < a + b + m ∧ p.2 < a + b + m := fun p hp => by
    have := (hopt o ho).1
    rw [okO, Bool.and_eq_true] at this
    have := List.all_eq_true.1 this.1 p hp
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1
  refine ⟨M, m1, fun p hp => ⟨fun i j e => ?_, fun i j e => ?_⟩, ?_⟩
  · obtain ⟨p', hp', rfl⟩ := m3 p hp
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    rw [← pt0 i i.2] at e1
    rw [← pt0 j j.2] at e2
    have b1 := inj _ (bnd _ hp').1 _ (by omega) e1
    have b2 := inj _ (bnd _ hp').2 _ (by omega) e2
    have := (hopt o ho).2 _ hp'
    omega
  · refine m1.1 p hp ?_
    rw [e]
    have : i = j := Fin.ext (by omega)
    rw [this]
  set t' : Blk a b m → ℝ := fun k => azi a b α θ k / hh 384 with ht'
  have ti : ∀ i, t' (.inr i) * hh 384 = θ i := fun i => div_mul_cancel₀ _ hp.ne'
  have ta : α / hh 384 * hh 384 = α := div_mul_cancel₀ _ hp.ne'
  have tr : ∀ i, (t' (.inr i) - α / hh 384) * hh 384 = θ i - α := fun i => by rw [sub_mul, ti, ta]
  -- the penalties
  have p0 : PenOK (α / hh 384) t' (3000 * js (F2 α) + ((a + b : ℕ) : ℝ) * (18000 * pen α + 3000 * (jc (F2 α) - jc 0)))
      fun d _ => (tab 192 tU d : ℝ) + ((a + b : ℕ) : ℝ) * (tab 192 tP d + tab 192 tK d) := by
    have a1 := PenOK.base (a := α / hh 384) (t := t') u_S
    have a2 := PenOK.base (a := α / hh 384) (t := t') u_F'
    have a3 := PenOK.base (a := α / hh 384) (t := t') u_J
    simp only [ta] at a1 a2 a3
    exact a1.add ((a2.add a3).mul (Nat.cast_nonneg (a + b)))
  let Gv : Fin m → ℤ → (Blk a b m → ℤ) → ℝ := fun i d e =>
    if (t.ded && Nat.beq (t.sem.mu (c i)) 1 && Nat.ble 2 (br' i)) = true then
      if Nat.beq (br' i) 2 = true then (tab 192 tP (e (.inr i)) : ℝ) + (tab 192 t.tp (e (.inr i)) + tab 192 t.tq (e (.inr i) - d))
      else (tab 192 tP (e (.inr i) - d) : ℝ) + (tab 192 t.tq (e (.inr i)) + tab 192 t.tp (e (.inr i) - d))
    else (if Nat.beq (br' i % 2) 0 = true then (tab 192 tP (e (.inr i)) : ℝ) else tab 192 tP (e (.inr i) - d)) +
      t.sem.mu (c i) * (tab 192 tK (e (.inr i)) + tab 192 tK (e (.inr i) - d))
  have pi : ∀ i, PenOK (α / hh 384) t' (brv t (t.sem.mu (c i)) (br' i) (F2 (θ i)) (F2 (θ i - α)) (pen (θ i)) (pen (θ i - α))) (Gv i) := fun i => by
    have a1 := PenOK.pos (a := α / hh 384) (t := t') u_F' (.inr i)
    have a2 := PenOK.pos (a := α / hh 384) (t := t') u_J (.inr i)
    have a3 := PenOK.rel (a := α / hh 384) (t := t') u_F' (.inr i)
    have a4 := PenOK.rel (a := α / hh 384) (t := t') u_J (.inr i)
    have a5 := PenOK.pos (a := α / hh 384) (t := t') (u_P t) (.inr i)
    have a6 := PenOK.rel (a := α / hh 384) (t := t') (u_P t) (.inr i)
    have a7 := PenOK.pos (a := α / hh 384) (t := t') (u_Q t) (.inr i)
    have a8 := PenOK.rel (a := α / hh 384) (t := t') (u_Q t) (.inr i)
    simp only [ti, tr] at a1 a2 a3 a4 a5 a6 a7 a8
    simp only [Gv, brv]
    by_cases A : (t.ded && Nat.beq (t.sem.mu (c i)) 1 && Nat.ble 2 (br' i)) = true
    · simp only [ite_eq_left A]
      by_cases B : Nat.beq (br' i) 2 = true
      · simp only [ite_eq_left B]; exact a1.add (a5.add a8)
      · simp only [ite_eq_right B]; exact a3.add (a7.add a6)
    · simp only [ite_eq_right A]
      by_cases B : Nat.beq (br' i % 2) 0 = true
      · simp only [ite_eq_left B]; exact a1.add ((a2.add a4).mul (Nat.cast_nonneg _))
      · simp only [ite_eq_right B]; exact a3.add ((a2.add a4).mul (Nat.cast_nonneg _))
  have pnl := (p0.add (PenOK.sum univ fun i _ => pi i)).add m2
  let T : Blk a b m → ℤ → ℕ := Sum.elim (fun _ => tab 384 tA) fun i => t.sem.T (c i)
  have pTs : ∀ k, PE 384 (T k) := fun k => by cases k <;> exact pe384_tab _
  have uT : ∀ k, Up (fun x => 10 ^ 7 * |wave (rat a b s r k) (x * hh 384)|) (T k) := fun k => by
    cases k
    exacts [u_A, hT _]
  have L := lattice_same (n := 384) (by norm_num) (r := rat a b s r) (T := T) pTs (pe_double (pe192 tL)) uT d_L
    hF ![0, α] (α := α) (fun i => by fin_cases i <;> simp) (azi a b α θ) (C := cap + 28875 / 8 * ((a + b) + 2 * ∑ i, if s i then 2 else 1))
    pnl (fun d e hd he hsame => ?_)
  · have low : ∑ i, (18000 * min (pen (θ i)) (pen (θ i - α)) + (if s i then (2 : ℝ) else 1) * (3000 * (jc (F2 (θ i)) + jc (F2 (θ i - α))))
          - (if s i then 2 else 1) * (6000 * jc 0) - ded t.sat (s i) (F2 (θ i)) (F2 (θ i - α))) ≤
        ∑ i, brv t (t.sem.mu (c i)) (br' i) (F2 (θ i)) (F2 (θ i - α)) (pen (θ i)) (pen (θ i - α)) :=
      sum_le_sum fun i _ => brv_ge t (s i) _ _ (hmu i) _ _ _ _
    have j0 : jc 0 = -77 / 64 := by unfold jc; norm_num
    have e2 : ∑ i, (if s i then (2 : ℝ) else 1) * (3000 * (jc (F2 (θ i)) + jc (F2 (θ i - α)))) =
        3000 * ∑ i, (if s i then (2 : ℝ) else 1) * (jc (F2 (θ i)) + jc (F2 (θ i - α))) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, ← Finset.mul_sum, ← Finset.sum_mul, hsat] at low
    rw [j0] at L low
    push_cast at L
    linarith
  · have hd1 := near_sgn hε hd (192 * q)
    have hd2 := hblock (ε * d + 192 * q) (by rw [hy]; push_cast at hd1 ⊢; exact hd1)
    obtain ⟨d1, hd3, hd4⟩ : ∃ d1 : ℕ, d1 ∈ ds ∧ (d1 : ℤ) = ε * d + 192 * q := by
      rcases hd2 with h | h
      exacts [⟨n0, h0, h.symm⟩, ⟨n0 + 1, h1', by rw [h]; push_cast; ring⟩]
    let e1 : ℕ → ℤ := fun i => if h : i < m then ε * e (.inr (σ ⟨i, h⟩)) + 384 * w (σ ⟨i, h⟩) else 0
    have e1' : ∀ i (h : i < m), e1 i = ε * e (.inr (σ ⟨i, h⟩)) + 384 * w (σ ⟨i, h⟩) := fun i h => dite_eq_left h
    have ez : ∀ i : Fin a, e (.inl (.inl i)) = 192 * (i : ℕ) := fun i => by
      have := he (.inl (.inl i))
      have h0 : azi a b α θ (.inl (.inl i)) = ((i : ℕ) : ℝ) * (Real.pi / 2) := rfl
      have h2 : ((i : ℕ) : ℝ) * (Real.pi / 2) / hh 384 = 192 * (i : ℕ) := by
        rw [div_eq_iff hp.ne', hh384]; ring
      rw [h0, h2] at this
      have h3 : |e (.inl (.inl i)) - 192 * (i : ℕ)| < 1 := by exact_mod_cast this
      have := Int.abs_lt_one_iff.1 h3
      omega
    have eb : ∀ i : Fin b, e (.inl (.inr i)) = d := fun i => hsame _ (by
      have : (i : ℕ) = 0 := by omega
      show α + ((i : ℕ) : ℝ) * (Real.pi / 2) = α
      rw [this]; simp)
    have K := key d1 hd3 e1 fun i hi => by
      have hi := hl ▸ hi
      have := near_sgn hε (he (.inr (σ ⟨i, hi⟩))) (384 * w (σ ⟨i, hi⟩))
      have q2 := s5 ⟨i, hi⟩
      simp only at q2
      rw [e1' i hi, q2]; push_cast at this ⊢; exact this
    -- the fixed points
    have lenF : ∀ d1, (fpt t.a t.sd d1).length = a + b := fun d1 => by rw [fpt_length, hnf]
    have peh : ∀ j (h : j < m), Sem.pe (fpt t.a t.sd d1) e1 (a + b + j) = e1 j := fun j h => by
      unfold Sem.pe
      rw [ite_eq_right (by rw [lenF]; omega), lenF]; congr 1; omega
    have E : ∀ i < a + b + m, ∃ w : ℤ, Sem.pe (fpt t.a t.sd d1) e1 i = ε * e (pt i) + 384 * w := fun i hi => by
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
        · rw [pt1 j h, ite_eq_right (by omega), show a + b + j - (a + b) = j by omega, g ⟨j, h⟩]; rfl) pTs E hd4
    have mvd : ∀ H, tab 192 H d1 = tab 192 H d := fun H => by rw [hd4]; exact PEmv (pe192 H) hε d q
    have mve : ∀ H i, tab 192 H (ε * e (.inr i) + 384 * w i) = tab 192 H (e (.inr i)) := fun H i => by
      rw [← PEmv (pe192 H) hε (e (.inr i)) (2 * w i)]; congr 1; push_cast; ring
    have mvr : ∀ H i, tab 192 H (ε * e (.inr i) + 384 * w i - d1) = tab 192 H (e (.inr i) - d) := fun H i => by
      rw [← PEmv (pe192 H) hε (e (.inr i) - d) (2 * w i - q), hd4]; congr 1; push_cast; ring
    have hG : ((Sem.Gsum t.dat t.sem t.cs bt e1 d1 : ℕ) : ℝ) = ∑ i, Gv i d e := by
      rw [hbr, hl, ← Equiv.sum_comp σ, ← Fin.sum_univ_eq_sum_range (fun i => t.sem.G t.dat (t.cs.getD i 0) d1 (br i) (e1 i))]
      rw [Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [g i, e1' i i.2]
      have bi : br' (σ i) = br i := by simp [br']
      simp only [Gv, bi]
      show ((if (t.ded && Nat.beq (t.sem.mu (c (σ i))) 1 && Nat.ble 2 (br i)) = true then
        if Nat.beq (br i) 2 = true then tab 192 tP _ + (tab 192 t.tp _ + tab 192 t.tq _) else tab 192 tP _ + (tab 192 t.tq _ + tab 192 t.tp _)
        else (if Nat.beq (br i % 2) 0 = true then tab 192 tP _ else tab 192 tP _) + t.sem.mu (c (σ i)) * (tab 192 tK _ + tab 192 tK _) : ℕ) : ℝ) = _
      simp only [mve, mvr]
      split_ifs <;> push_cast <;> rfl
    have hX : t.sem.Xs (fpt t.a t.sd d1) e1 o = (o.map fun p => tab 384 tW (e (pt p.1) - e (pt p.2))).sum := by
      rw [xs_eq]; congr 1
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨w1, E1⟩ := E _ (bnd p hp).1
      obtain ⟨w2, E2⟩ := E _ (bnd p hp).2
      rw [E1, E2]
      show tab 384 tW _ = _
      rw [← PEmv (pe384_tab tW) hε (e (pt p.1) - e (pt p.2)) (w1 - w2)]
      congr 1; push_cast; ring
    have hcst : t.sem.cst t.dat d1 = 384 * (tab 192 tU d + (a + b) * (tab 192 tP d + tab 192 tK d)) := by
      unfold Sem.cst
      show 384 * (tab 192 tU _ + nf t.a t.sd * (tab 192 tP _ + tab 192 tK _)) = _
      rw [mvd, mvd, mvd, hnf]
    have K' := (Nat.add_le_add_right (Nat.add_le_add_right hm _) _).trans K
    have K2 : ((mass 384 T (tab 192 tL) d e : ℕ) : ℝ) +
        384 * (((Sem.Gsum t.dat t.sem t.cs bt e1 d1 : ℕ) : ℝ) + ((t.sem.Xs (fpt t.a t.sd d1) e1 o : ℕ) : ℝ)) +
        ((t.sem.cst t.dat d1 : ℕ) : ℝ) ≤ t.cap + 6912000 * o.length := by exact_mod_cast K'
    rw [hG, hX, hcst, hcap] at K2
    push_cast at K2 ⊢
    linarith

/-- **Centres.** -/
theorem centre_of_task (T : Bool → Task) (ha : a ≤ 2) (hb : b ≤ 1) [Nonempty (Blk a b m)] {s : Fin m → Bool} {r cap : ℝ} {c : Fin m → ℕ}
    (h : ∀ p, (T p).a = a ∧ ((T p).sd = if b = 0 then 0 else if p then 1 else 2) ∧ (T p).sat = decide (a + b + m + cnt s = 4) ∧
      (∀ i, Up (fun x => 10 ^ 7 * |wave (if s i then 1 else 1 / r) (x * hh 384)|) ((T p).sem.T (c i))) ∧
      (∀ i, ((T p).sem.mu (c i) : ℝ) = if s i then 2 else 1) ∧
      (∀ σ : Equiv.Perm (Fin m), Monotone (c ∘ σ) → List.ofFn (c ∘ σ) = (T p).cs) ∧
      (∀ o ∈ (T p).opts, okO (a + b + m) o = true ∧ ∀ p ∈ o, a ≤ p.1 ∨ a ≤ p.2) ∧ (∀ a, 0 ≤ a → a < 96 → (T p).OK a (a + 1)) ∧
      ((T p).cap : ℝ) = 384 * cap + 1386000 * ((a + b) + 2 * ∑ i, if s i then 2 else 1)) : CentreBound a b s r cap := by
  intro u v w hF α θ
  obtain ⟨ε, q, hε, q0, q1⟩ := norm_alpha (α / hh 384)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h (decide (Even q))
  exact centre_at ha hb h1 h3 h4 h5 h6 h7 h8 h9 hF α θ hε q0 q1 (by rw [h2]; simp)

end

end ManyMates
