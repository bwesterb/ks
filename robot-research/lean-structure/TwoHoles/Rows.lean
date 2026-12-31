import TwoHoles.Sound

/-! # The integer check of 052d, section 4: the rows -/

set_option linter.deprecated false

namespace TwoHoles.Check

/-- The integer conditions of 052d, section 4 (`T = 12`, at least 29 rays). -/
structure Row (r e a f κ : Fin 5 → ℕ) : Prop where
  /-- numbered so that `r 0` is the largest -/
  top : ∀ i, r i ≤ r 0
  /-- read in the direction with `r 4 ≤ r 1` -/
  dir : r 4 ≤ r 1
  r1 : ∀ i, 1 ≤ r i
  edge : ∀ i, 2 < r i + r (i + 1)
  e1 : ∀ i, e i ≤ 1
  two : ∀ i, e i + e (i + 4) ≤ r i
  ae : ∀ i, a i ≤ e i
  sum : ∑ i, r i ≤ 12
  kap : ∀ i, κ i = (r (i + 1) - e i) + (r (i + 4) - e (i + 4)) + a i + a (i + 4) + f i
  low : ∀ i, 2 + (r (i + 1) - e i) ≤ κ i ∧ 2 + (r (i + 4) - e (i + 4)) ≤ κ i
  cap : ∀ i, κ i + r i + 4 ≤ 12 ∧ (r i ≤ 2 → κ i + r i + 5 ≤ 12)
  pair : ∀ i, e i = 0 → κ i + κ (i + 1) ≤ 8
  shared : ∑ i, a i + ∑ i, r i ≤ 12
  nine : ∑ i, f i + ∑ i, a i ≤ (12 - ∑ i, r i + ∑ i, e i) + (12 - ∑ i, r i)
  ten : ∑ i, (f i - 2 * (r i - e i - e (i + 4)) - (lim r e κ i - κ i)) ≤ 12 - ∑ i, r i + ∑ i, e i

lemma imp {b c : Bool} (h : (!b || c) = true) (hb : b = true) : c = true := by subst hb; simpa using h

/-- **The check**: no row is compatible with (3) and (4). -/
theorem no_row {r e a f κ : Fin 5 → ℕ} (h : Row r e a f κ) {t : Fin 5 → ℝ} (hs : Sys (fun i => r (i + 1) - e i) (fun i => r (i + 4) - e (i + 4)) a f t) : False := by
  obtain ⟨top, dir, r1, edge, e1, two, ae, sum, kap, low, cap, pair, shared, nine, ten⟩ := h
  have r6 : ∀ i, r i ≤ 6 := fun i => by have := (cap i).1; have := (low i).1; omega
  simp only [Fin.sum_univ_five] at sum shared nine ten
  have c := chkR_all (r 0) (e 0) (e 1) (e 2) (r1 0) (r6 0) (e1 0) (e1 1) (e1 2)
  have ed : ∀ i, Nat.blt 2 (r i + r (i + 1)) = true := fun i => by rw [Nat.blt_eq]; exact edge i
  have st : ∀ (i : Fin 5) (n : ℕ) (_ : r i ≤ n) (p : ℕ → Bool), allB n 1 p = true → p (r i) = true := fun i n hn p hp =>
    allB_spec _ _ _ hp _ (r1 i) (by (clear nine ten; omega))
  unfold chkR at c
  replace c := st 1 _ (top 1) _ c; beta_reduce at c
  replace c := st 2 _ (top 2) _ (imp c (ed 0)); beta_reduce at c
  replace c := st 3 _ (top 3) _ (imp c (ed 1)); beta_reduce at c
  replace c := st 4 _ dir _ (imp c (ed 2)); beta_reduce at c
  rw [Bool.or_assoc, Bool.or_assoc] at c
  replace c := imp (imp (imp c (ed 3)) (ed 4)) (by rw [Nat.ble_eq]; exact sum)
  rw [tup_eq] at c
  have st : ∀ (i : Fin 5) (p : ℕ → Bool), allB 2 0 p = true → p (e i) = true := fun i p hp => allB_spec _ _ _ hp _ (Nat.zero_le _) (by have := e1 i; (clear nine ten; omega))
  replace c := st 3 _ c; beta_reduce at c
  replace c := st 4 _ c; beta_reduce at c
  rw [tup_eq] at c
  unfold chkA at c
  replace c := imp c (by rw [all5_iff]; intro i; rw [Nat.ble_eq]; exact two i)
  rw [force_eq, force_eq, seq_eq, seq_eq] at c
  have st : ∀ (i : Fin 5) (p : ℕ → Bool), allB (e i + 1) 0 p = true → p (a i) = true := fun i p hp =>
    allB_spec _ _ _ hp _ (Nat.zero_le _) (by have := ae i; (clear nine ten; omega))
  replace c := st 0 _ c; beta_reduce at c
  replace c := st 1 _ c; beta_reduce at c
  replace c := st 2 _ c; beta_reduce at c
  replace c := st 3 _ c; beta_reduce at c
  replace c := st 4 _ c; beta_reduce at c
  rw [tup_eq] at c
  replace c := imp c (by rw [Nat.ble_eq]; exact Nat.le_sub_of_add_le shared)
  rw [force_eq] at c
  unfold chkF at c
  rw [force_eq, force_eq] at c
  generalize hb : (fun i => r (i + 1) - e i + (r (i + 4) - e (i + 4)) + a i + a (i + 4)) = b at c
  generalize hp : (fun i => r (i + 1) - e i) = p at c hs
  generalize hq : (fun i => r (i + 4) - e (i + 4)) = q at c hs
  have eb : ∀ i, b i = p i + q i + a i + a (i + 4) := fun i => by rw [← hb, ← hp, ← hq]
  have ep : ∀ i, p i = r (i + 1) - e i := fun i => by rw [← hp]
  have eq : ∀ i, q i = r (i + 4) - e (i + 4) := fun i => by rw [← hq]
  have ek : ∀ i, κ i = b i + f i := fun i => by rw [kap i, eb, ep, eq]
  have ck : ∀ i, κ i ≤ capk (r i) := fun i => by have := cap i; unfold capk; split_ifs <;> (clear nine ten; omega)
  have st : ∀ (i : Fin 5) (g : ℕ → Bool), allB (capk (r i) + 1 - b i - (2 + max (p i) (q i) - b i)) (2 + max (p i) (q i) - b i) g = true → g (f i) = true :=
    fun i g hg => by
      have h1 := ek i; have h2 := low i; have h3 := ck i
      rw [← ep, ← eq] at h2
      exact allB_spec _ _ _ hg _ (by (clear nine ten; omega)) (by (clear nine ten; omega))
  have pr : ∀ i, ((e i).beq 1 || (b i + f i + (b (i + 1) + f (i + 1))).ble 8) = true := fun i => by
    rw [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, ← ek i, ← ek (i + 1)]
    have := e1 i
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · exact .inr (pair i h)
    · left; (clear nine ten; omega)
  replace c := st 0 _ c; beta_reduce at c
  replace c := st 1 _ c; beta_reduce at c
  replace c := st 2 _ (imp c (pr 0)); beta_reduce at c
  replace c := st 3 _ (imp c (pr 1)); beta_reduce at c
  replace c := st 4 _ (imp c (pr 2)); beta_reduce at c
  rw [tup_eq, force_eq, show (fun i => b i + f i) = κ from funext fun i => (ek i).symm] at c
  have fit : fits r e a f κ (12 - (r 0 + r 1 + r 2 + r 3 + r 4)) (12 - (r 0 + r 1 + r 2 + r 3 + r 4) + (e 0 + e 1 + e 2 + e 3 + e 4)) = true := by
    unfold fits
    rw [Bool.and_eq_true, Bool.and_eq_true, all5_iff, Nat.ble_eq, Nat.ble_eq]
    refine ⟨nine, fun i => ?_, ten⟩
    have := pr i; rwa [← ek, ← ek] at this
  replace c := imp c fit
  exact dead_sound hs 4 _ _ (fun i => by have := hs.t0 i; simp; linarith) (fun i => by have := hs.t1 i; rw [cS]; linarith) (fun _ => le_refl _) c

end TwoHoles.Check
