import ManyMates.Grid
import ManyMates.Runs
import TangentTurns.Table

/-!
# The table for the centres

The rows with at most one centre mate, except `(1, 0, 3, 0)`, are those of math-model 040c, proved in `TangentTurns.Table` (M43).
The other eight are finished runs of the checker.
-/

namespace ManyMates

open TurnsHarmonic hiding rat azi cost cost_private cost_centre CentreBound PrivateBound capC capP CentreTable PrivateTable
  LocalEstimates
open TangentTurns (K PermOK sorted_of cnt_eq cnt_pos cnt_lt sum_two w_A' w_H u_A okO tH)
open MarkedComparisons (cratio)
open WeightedWinners hiding One
open Real
open Finset hiding fold

/-- What a class must hold: a table for the factor `r`, and the multiplicity. -/
def ClassOK (t : Task) (c : ℕ) (r : ℝ) (mu : ℕ) : Prop :=
  ∃ H, t.cl.getD c ([], 0) = (H, mu) ∧ Up (fun x => 10 ^ 7 * |wave r (x * hh 384)|) (tab 384 H)

theorem ClassOK.up {t : Task} {c : ℕ} {r : ℝ} {mu : ℕ} (h : ClassOK t c r mu) :
    Up (fun x => 10 ^ 7 * |wave r (x * hh 384)|) (t.sem.T c) := by
  obtain ⟨H, h1, h2⟩ := h
  show Up _ (tab 384 (t.cl.getD c ([], 0)).1)
  rw [h1]; exact h2

theorem ClassOK.mul {t : Task} {c : ℕ} {r : ℝ} {mu : ℕ} (h : ClassOK t c r mu) : t.sem.mu c = mu := by
  obtain ⟨H, h1, h2⟩ := h
  show (t.cl.getD c ([], 0)).2 = mu
  rw [h1]

/-- What is checked for a problem. -/
structure RowOK (t : Task) (a b m q : ℕ) (r cap : ℝ) (sd : ℕ) : Prop where
  ha : t.a = a
  hsd : t.sd = sd
  hsat : t.sat = decide (a + b + m + q = 4)
  c1 : 0 < q → ClassOK t (K q true) 1 2
  c0 : q < m → ClassOK t (K q false) (1 / r) 1
  perm : PermOK m q t.cs
  opts : (t.opts.all fun o => okO (a + b + m) o && o.all fun p => Nat.ble a p.1 || Nat.ble a p.2) = true
  ok : ∀ a, 0 ≤ a → a < 96 → t.OK a (a + 1)
  hcap : (t.cap : ℝ) = 384 * cap + 1386000 * ((a + b) + 2 * (m + q))

/-- From the runs to a row; `t`, `t'`: the centre mate in the second base at `α`, at `α + 90°`. -/
theorem centre_row {t t' : Task} {a b m q : ℕ} {r cap : ℝ} (ha : a ≤ 2) (hb : b ≤ 1) (hm : 0 < m)
    (h : RowOK t a b m q r cap (if b = 0 then 0 else 1)) (h' : RowOK t' a b m q r cap (if b = 0 then 0 else 2))
    (s : Fin m → Bool) (hs : cnt s = q) : CentreBound a b s r cap := by
  have : Nonempty (Blk a b m) := ⟨.inr ⟨0, hm⟩⟩
  refine centre_of_task (fun p => if p then t else t') ha hb (c := fun i => K q (s i)) fun p => ?_
  have key : ∀ {t : Task} {sd}, RowOK t a b m q r cap sd → (t.a = a ∧ t.sd = sd ∧ t.sat = decide (a + b + m + cnt s = 4) ∧
      (∀ i, Up (fun x => 10 ^ 7 * |wave (if s i then 1 else 1 / r) (x * hh 384)|) (t.sem.T (K q (s i)))) ∧
      (∀ i, (t.sem.mu (K q (s i)) : ℝ) = if s i then 2 else 1) ∧
      (∀ σ : Equiv.Perm (Fin m), Monotone ((fun i => K q (s i)) ∘ σ) → List.ofFn ((fun i => K q (s i)) ∘ σ) = t.cs) ∧
      (∀ o ∈ t.opts, okO (a + b + m) o = true ∧ ∀ p ∈ o, a ≤ p.1 ∨ a ≤ p.2) ∧ (∀ a, 0 ≤ a → a < 96 → t.OK a (a + 1)) ∧
      (t.cap : ℝ) = 384 * cap + 1386000 * ((a + b) + 2 * ∑ i, if s i then 2 else 1)) := by
    intro t sd h
    refine ⟨h.ha, h.hsd, by rw [h.hsat, hs], fun i => ?_, fun i => ?_, fun σ e => sorted_of h.perm.1 (h.perm.2 s (by rw [← cnt_eq, hs])) σ e,
      fun o ho => ?_, h.ok, by rw [h.hcap, sum_two, hs]⟩
    · cases e : s i
      · simpa using (h.c0 (hs ▸ cnt_lt e)).up
      · simpa using (h.c1 (hs ▸ cnt_pos e)).up
    · cases e : s i
      · simp [(h.c0 (hs ▸ cnt_lt e)).mul]
      · simp [(h.c1 (hs ▸ cnt_pos e)).mul]
    · have := List.all_eq_true.1 h.opts o ho
      rw [Bool.and_eq_true] at this
      refine ⟨this.1, fun p hp => ?_⟩
      have := List.all_eq_true.1 this.2 p hp
      rw [Bool.or_eq_true] at this
      exact this.imp Nat.le_of_ble_eq_true Nat.le_of_ble_eq_true
  cases p
  · have := key h'
    refine ⟨this.1, this.2.1.trans (by simp), this.2.2⟩
  · have := key h
    refine ⟨this.1, this.2.1.trans (by simp), this.2.2⟩

/-! ### The eight rows -/

theorem ok2010 : RowOK t2010 2 0 1 0 (21 / 20) 425350 0 :=
  ⟨rfl, rfl, rfl, fun h => absurd h (by norm_num), fun _ => ⟨tH, rfl, w_H⟩, by unfold PermOK; decide +kernel, by decide +kernel, t2010_ok, by norm_num [t2010]⟩
theorem ok2011 : RowOK t2011 2 0 1 1 1 474000 0 :=
  ⟨rfl, rfl, rfl, fun _ => ⟨tA, rfl, u_A⟩, fun h => absurd h (by norm_num), by unfold PermOK; decide +kernel, by decide +kernel, t2011_ok, by norm_num [t2011]⟩
theorem ok2020 : RowOK t2020 2 0 2 0 1 608180 0 :=
  ⟨rfl, rfl, rfl, fun h => absurd h (by norm_num), fun _ => ⟨tA, rfl, w_A'⟩, by unfold PermOK; decide +kernel, by decide +kernel, t2020_ok, by norm_num [t2020]⟩
theorem ok1110u : RowOK t1110u 1 1 1 0 (21 / 20) 485000 1 :=
  ⟨rfl, rfl, rfl, fun h => absurd h (by norm_num), fun _ => ⟨tH, rfl, w_H⟩, by unfold PermOK; decide +kernel, by decide +kernel, t1110u_ok, by norm_num [t1110u]⟩
theorem ok1110v : RowOK t1110v 1 1 1 0 (21 / 20) 485000 2 :=
  ⟨rfl, rfl, rfl, fun h => absurd h (by norm_num), fun _ => ⟨tH, rfl, w_H⟩, by unfold PermOK; decide +kernel, by decide +kernel, t1110v_ok, by norm_num [t1110v]⟩
theorem ok1111u : RowOK t1111u 1 1 1 1 1 540000 1 :=
  ⟨rfl, rfl, rfl, fun _ => ⟨tA, rfl, u_A⟩, fun h => absurd h (by norm_num), by unfold PermOK; decide +kernel, by decide +kernel, t1111u_ok, by norm_num [t1111u]⟩
theorem ok1111v : RowOK t1111v 1 1 1 1 1 540000 2 :=
  ⟨rfl, rfl, rfl, fun _ => ⟨tA, rfl, u_A⟩, fun h => absurd h (by norm_num), by unfold PermOK; decide +kernel, by decide +kernel, t1111v_ok, by norm_num [t1111v]⟩
theorem ok2110u : RowOK t2110u 2 1 1 0 1 604000 1 :=
  ⟨rfl, rfl, rfl, fun h => absurd h (by norm_num), fun _ => ⟨tA, rfl, w_A'⟩, by unfold PermOK; decide +kernel, by decide +kernel, t2110u_ok, by norm_num [t2110u]⟩
theorem ok2110v : RowOK t2110v 2 1 1 0 1 604000 2 :=
  ⟨rfl, rfl, rfl, fun h => absurd h (by norm_num), fun _ => ⟨tA, rfl, w_A'⟩, by unfold PermOK; decide +kernel, by decide +kernel, t2110v_ok, by norm_num [t2110v]⟩
theorem ok1120u : RowOK t1120u 1 1 2 0 1 596900 1 :=
  ⟨rfl, rfl, rfl, fun h => absurd h (by norm_num), fun _ => ⟨tA, rfl, w_A'⟩, by unfold PermOK; decide +kernel, by decide +kernel, t1120u_ok, by norm_num [t1120u]⟩
theorem ok1120v : RowOK t1120v 1 1 2 0 1 596900 2 :=
  ⟨rfl, rfl, rfl, fun h => absurd h (by norm_num), fun _ => ⟨tA, rfl, w_A'⟩, by unfold PermOK; decide +kernel, by decide +kernel, t1120v_ok, by norm_num [t1120v]⟩
theorem ok1030 : RowOK t1030 1 0 3 0 1 607160 0 :=
  ⟨rfl, rfl, rfl, fun h => absurd h (by norm_num), fun _ => ⟨tA, rfl, w_A'⟩, by unfold PermOK; decide +kernel, by decide +kernel, t1030_ok, by norm_num [t1030]⟩

/-- The rows of 040c. -/
theorem centre_old {a m : ℕ} {s : Fin m → Bool} (ha : a ≤ 1) (h : a + m + cnt s ≤ 4) :
    CentreBound a 0 s (cratio (a + m + cnt s)) (TangentTurns.capC a m (cnt s)) := by
  have h1 := TangentTurns.centreTable a m s ha h
  have h2 : MarkedComparisons.CentreBound a s (TangentTurns.cratio (a + m + cnt s)) (TangentTurns.capC a m (cnt s)) := by
    generalize TangentTurns.cratio _ = r at *
    generalize TangentTurns.capC _ _ _ = c at *
    exact h1
  exact centre_of_marked ha h2

theorem CentreBound.cast {a b m : ℕ} {s : Fin m → Bool} {r r' c c' : ℝ} (h : CentreBound a b s r c) (h1 : r = r') (h2 : c = c') :
    CentreBound a b s r' c' := h1 ▸ h2 ▸ h

/-- **All rows for the centres** with at least one extra neighbour. -/
theorem centre_rest (a b m : ℕ) (s : Fin m → Bool) (hm : 1 ≤ m) (hb : b ≤ 1) (hba : b ≤ a) (ha : a ≤ 2) (h : a + b + m + cnt s ≤ 4) :
    CentreBound a b s (cratio (a + b + m + cnt s)) (capC a b m (cnt s)) := by
  have hq : cnt s ≤ m := by
    have := card_filter_le (univ : Finset (Fin m)) fun i => s i = true
    rwa [card_univ, Fintype.card_fin] at this
  have hm4 : m ≤ 4 := by omega
  by_cases new : (a = 1 ∧ b = 0 ∧ m = 3) ∨ b = 1 ∨ a = 2
  · obtain ⟨q, hs⟩ : ∃ q, cnt s = q := ⟨_, rfl⟩
    rw [hs] at h hq ⊢
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, rfl⟩ : (a = 1 ∧ b = 0 ∧ m = 3) ∨ (a = 1 ∧ b = 1 ∧ m ≤ 2) ∨
        (a = 2 ∧ b = 0 ∧ m ≤ 2) ∨ (a = 2 ∧ b = 1 ∧ m = 1) := by
      rcases new with h1 | rfl | rfl
      · exact Or.inl h1
      · obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
        · exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))
      · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))
    · obtain rfl : q = 0 := by omega
      exact (centre_row (by norm_num) (by norm_num) (by norm_num) ok1030 ok1030 s hs).cast (by norm_num [cratio]) (by norm_num [capC])
    · obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
      · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
        · exact (centre_row (by norm_num) (by norm_num) (by norm_num) ok1110u ok1110v s hs).cast (by norm_num [cratio]) (by norm_num [capC])
        · exact (centre_row (by norm_num) (by norm_num) (by norm_num) ok1111u ok1111v s hs).cast (by norm_num [cratio]) (by norm_num [capC])
      · obtain rfl : q = 0 := by omega
        exact (centre_row (by norm_num) (by norm_num) (by norm_num) ok1120u ok1120v s hs).cast (by norm_num [cratio]) (by norm_num [capC])
    · obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
      · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
        · exact (centre_row (by norm_num) (by norm_num) (by norm_num) ok2010 ok2010 s hs).cast (by norm_num [cratio]) (by norm_num [capC])
        · exact (centre_row (by norm_num) (by norm_num) (by norm_num) ok2011 ok2011 s hs).cast (by norm_num [cratio]) (by norm_num [capC])
      · obtain rfl : q = 0 := by omega
        exact (centre_row (by norm_num) (by norm_num) (by norm_num) ok2020 ok2020 s hs).cast (by norm_num [cratio]) (by norm_num [capC])
    · obtain rfl : q = 0 := by omega
      exact (centre_row (by norm_num) (by norm_num) (by norm_num) ok2110u ok2110v s hs).cast (by norm_num [cratio]) (by norm_num [capC])
  · obtain rfl : b = 0 := by omega
    have ha1 : a ≤ 1 := by omega
    refine (centre_old ha1 (s := s) (by omega)).mono (le_of_eq ?_)
    have hc : cnt s ≤ 2 := by omega
    generalize cnt s = q at *
    interval_cases a <;> interval_cases m <;> interval_cases q <;>
      first | omega | norm_num [capC, MarkedComparisons.capC, TangentTurns.capC]

/-! ### What remains -/

/-- **The only remaining hypothesis**: the rows of the private rays with at least two extra neighbours (042c, with the term
`2625 cos² 2β` for the centres with `k = 4`). -/
def PrivateRest : Prop :=
  ∀ (m : ℕ) (k : Fin m → MarkedComparisons.Nbr), 2 ≤ m → m + MarkedComparisons.cnum k ≤ 5 →
    (∀ i, k i = .high → m + MarkedComparisons.cnum k ≤ 3) → PrivateBound k (MarkedComparisons.capP m (MarkedComparisons.cnum k))

/-- **The table for the centres of section 2**, without hypotheses. -/
theorem centreTable : CentreTable := by
  intro a b m s hb hba ha h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hc : cnt s = 0 := by simp [cnt]
    rw [hc]
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · obtain rfl : b = 0 := by omega
      exact centre_of_marked (by norm_num) (MarkedComparisons.centre_zero s _)
    have key := fun r => centre_none ha0 ha hba s r single_one (by norm_num)
    interval_cases a <;> interval_cases b <;> first | omega | exact (key _).mono (by norm_num [capC, MarkedComparisons.capC])
  · exact centre_rest a b m s hm hb hba ha h

theorem localBounds' (H : PrivateRest) : LocalBounds := localBounds ⟨centre_rest, H⟩

end ManyMates
