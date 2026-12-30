import TangentTurns.Local
import TangentTurns.Runs

/-!
# The tables of section 3 (math-model 040c)

Every row is one finished run of the checker; the rows without a blocker are by hand.
-/

namespace TangentTurns

open TurnsHarmonic WeightedWinners Real
open Finset hiding fold

/-! ### From a run to a row -/

theorem sorted_of {m : ℕ} {c : Fin m → ℕ} {cs : List ℕ} (hs : cs.Pairwise (· ≤ ·)) (hp : (List.ofFn c).Perm cs)
    (σ : Equiv.Perm (Fin m)) (h : Monotone (c ∘ σ)) : List.ofFn (c ∘ σ) = cs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (List.pairwise_ofFn.2 fun _ _ hij => h hij.le) hs
    ((Equiv.Perm.ofFn_comp_perm σ c).trans hp)

theorem cnt_eq {m : ℕ} (s : Fin m → Bool) : cnt s = ∑ i, if s i = true then 1 else 0 := by
  unfold cnt; rw [Finset.card_filter]

theorem sum_two {m : ℕ} (s : Fin m → Bool) : ∑ i, (if s i = true then (2 : ℝ) else 1) = m + cnt s := by
  have : ∀ i, (if s i = true then (2 : ℝ) else 1) = 1 + if s i = true then 1 else 0 := fun i => by split_ifs <;> norm_num
  simp only [this, sum_add_distrib, cnt_eq]
  simp

/-- The class of a blocker: the centres come first. -/
def K (q : ℕ) (b : Bool) : ℕ := if b then 0 else if Nat.beq q 0 then 0 else 1

/-- The class lists are those of the sorted blockers. -/
def PermOK (m q : ℕ) (cs : List ℕ) : Prop :=
  cs.Pairwise (· ≤ ·) ∧ ∀ s : Fin m → Bool, (∑ i, if s i = true then 1 else 0) = q → (List.ofFn fun i => K q (s i)).Perm cs

theorem cnt_pos {m : ℕ} {s : Fin m → Bool} {i : Fin m} (h : s i = true) : 0 < cnt s :=
  card_pos.2 ⟨i, by simp [h]⟩

theorem cnt_lt {m : ℕ} {s : Fin m → Bool} {i : Fin m} (h : s i = false) : cnt s < m := by
  have h1 : univ.filter (fun i => s i = true) ⊂ (univ : Finset (Fin m)) := by
    rw [Finset.ssubset_univ_iff]
    intro e
    have h2 := e ▸ mem_univ i
    rw [Finset.mem_filter, h] at h2
    exact absurd h2.2 (by simp)
  have := card_lt_card h1
  rwa [card_univ, Fintype.card_fin] at this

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

theorem centre_row {t : Task} {z m q : ℕ} {r cap : ℝ} (hz1 : z ≤ 1) (hne : 0 < z + m) (hcen : t.cen = true) (hz : t.z = decide (z = 1))
    (h1 : 0 < q → ClassOK t (K q true) 1 2)
    (h0 : q < m → ClassOK t (K q false) (1 / r) 1)
    (hp : PermOK m q t.cs) (hopt : (t.opts.all fun o => okO (z + m) o) = true) (hok : ∀ a, 0 ≤ a → a < 96 → t.OK a (a + 1))
    (hcap : (t.cap : ℝ) = 384 * cap + 1386000 * (z + 2 * (m + q))) (s : Fin m → Bool) (hs : cnt s = q) : CentreBound z s r cap := by
  have : Nonempty (Fin z ⊕ Fin m) := by
    rcases Nat.eq_zero_or_pos z with rfl | h
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
    · exact ⟨Sum.inl ⟨0, h⟩⟩
  refine centre_of_task (t := t) hz1 hcen hz (c := fun i => K q (s i)) (fun i => ?_) (fun i => ?_)
    (fun σ h => sorted_of hp.1 (hp.2 s (by rw [← cnt_eq, hs])) σ h) (fun o ho => List.all_eq_true.1 hopt o ho) hok
    (by rw [hcap, sum_two, hs])
  · cases h : s i
    · simpa using (h0 (hs ▸ cnt_lt h)).up
    · simpa using (h1 (hs ▸ cnt_pos h)).up
  · cases h : s i
    · simp [(h0 (hs ▸ cnt_lt h)).mul]
    · simp [(h1 (hs ▸ cnt_pos h)).mul]

theorem private_row {t : Task} {m q : ℕ} {g : Nbr} (hg : g ≠ .priv) {cap : ℝ} (hm : 0 < m) (hcen : t.cen = false) (hz : t.z = false)
    (h1 : 0 < q → ClassOK t (K q true) (nRatio g) 2)
    (h0 : q < m → ClassOK t (K q false) 1 1)
    (hp : PermOK m q t.cs) (hopt : (t.opts.all fun o => okO m o) = true) (hok : t.OK 0 0)
    (hcap : (t.cap : ℝ) = 384 * cap + 1386000 * (m + q)) (k : Fin m → Nbr) (hk : ∀ i, k i = .priv ∨ k i = g) (hq : cntN k = q) :
    PrivateBound k cap := by
  have : NeZero m := ⟨hm.ne'⟩
  let s : Fin m → Bool := fun i => decide (k i ≠ .priv)
  have hs : cnt s = q := by rw [← hq]; unfold cnt cntN; congr 1; ext i; simp [s]
  have k1 : ∀ i, s i = true → k i = g := fun i h => (hk i).resolve_left (by simpa [s] using h)
  have k0 : ∀ i, s i = false → k i = .priv := fun i h => by simpa [s] using h
  have mg : nMult g = 2 := by cases g <;> first | rfl | exact absurd rfl hg
  have mu : ∀ i, nMult (k i) = if s i = true then 2 else 1 := fun i => by
    cases h : s i
    · rw [k0 i h]; rfl
    · rw [k1 i h, mg]; rfl
  refine private_of_task (t := t) hcen hz (c := fun i => K q (s i)) (fun i => ?_) (fun i => ?_)
    (fun σ h => sorted_of hp.1 (hp.2 s (by rw [← cnt_eq, hs])) σ h) (fun o ho => List.all_eq_true.1 hopt o ho) hok
    (by simp only [mu]; rw [hcap, sum_two, hs])
  · cases h : s i
    · rw [k0 i h]; exact (h0 (hs ▸ cnt_lt h)).up
    · rw [k1 i h]; exact (h1 (hs ▸ cnt_pos h)).up
  · rw [mu]
    cases h : s i
    · simp [(h0 (hs ▸ cnt_lt h)).mul]
    · simp [(h1 (hs ▸ cnt_pos h)).mul]

/-! ### Rows without a blocker -/

theorem pairing_empty {κ : Type} : Pairing (∅ : Finset (κ × κ)) := ⟨by simp, by simp⟩

theorem wloss_empty {ι κ : Type*} [IsEmpty κ] (a b c : TriangleRules.E) (Φ : ι → ℝ) (Θ r : κ → ℝ) : WLoss a b c Φ Θ r = ∅ := by
  ext p; simp [WLoss]

theorem centre_empty (s : Fin 0 → Bool) (r : ℝ) : CentreBound 0 s r 15750 := by
  intro a b c _ α θ
  refine ⟨∅, pairing_empty, ?_⟩
  rw [wloss_empty]
  have h : F2 α ≤ 1 := by unfold F2; exact cos_sq_le_one _
  simp only [MeasureTheory.measureReal_empty, univ_eq_empty, sum_empty, js]
  push_cast
  linarith

theorem private_empty (k : Fin 0 → Nbr) : PrivateBound k 0 := by
  intro a b c _ θ
  refine ⟨∅, pairing_empty, ?_⟩
  rw [wloss_empty]
  simp

/-! ### The rows -/

theorem w_A' : Up (fun x => 10 ^ 7 * |wave (1 / 1) (x * hh 384)|) (tab 384 tA) := by simpa using u_A
theorem w_H : Up (fun x => 10 ^ 7 * |wave (1 / (21 / 20)) (x * hh 384)|) (tab 384 tH) := by
  rw [show (1 : ℝ) / (21 / 20) = 20 / 21 by norm_num]; exact u_H

theorem row_c100 : ∀ s : Fin 0 → Bool, cnt s = 0 → CentreBound 1 s (cratio 1) (capC 1 0 0) :=
  centre_row (t := c100) (by norm_num) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun h => absurd h (by norm_num)) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c100_ok (by norm_num [c100, capC])
theorem row_c010b : ∀ s : Fin 1 → Bool, cnt s = 0 → CentreBound 0 s (21 / 20) (capC 0 1 0) :=
  centre_row (t := c010b) (by norm_num) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tH, rfl, w_H⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c010b_ok (by norm_num [c010b, capC])
theorem row_c011 : ∀ s : Fin 1 → Bool, cnt s = 1 → CentreBound 0 s (cratio 2) (capC 0 1 1) :=
  centre_row (t := c011) (by norm_num) (by norm_num) rfl rfl (fun _ => ⟨tA, rfl, u_A⟩) (fun h => absurd h (by norm_num)) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c011_ok (by norm_num [c011, capC])
theorem row_c110b : ∀ s : Fin 1 → Bool, cnt s = 0 → CentreBound 1 s (21 / 20) (capC 1 1 0) :=
  centre_row (t := c110b) (by norm_num) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tH, rfl, w_H⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c110b_ok (by norm_num [c110b, capC])
theorem row_c111 : ∀ s : Fin 1 → Bool, cnt s = 1 → CentreBound 1 s (cratio 3) (capC 1 1 1) :=
  centre_row (t := c111) (by norm_num) (by norm_num) rfl rfl (fun _ => ⟨tA, rfl, u_A⟩) (fun h => absurd h (by norm_num)) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c111_ok (by norm_num [c111, capC])
theorem row_c020b : ∀ s : Fin 2 → Bool, cnt s = 0 → CentreBound 0 s (21 / 20) (capC 0 2 0) :=
  centre_row (t := c020b) (by norm_num) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tH, rfl, w_H⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c020b_ok (by norm_num [c020b, capC])
theorem row_c021b : ∀ s : Fin 2 → Bool, cnt s = 1 → CentreBound 0 s (21 / 20) (capC 0 2 1) :=
  centre_row (t := c021b) (by norm_num) (by norm_num) rfl rfl (fun _ => ⟨tA, rfl, u_A⟩) (fun _ => ⟨tH, rfl, w_H⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c021b_ok (by norm_num [c021b, capC])
theorem row_c022 : ∀ s : Fin 2 → Bool, cnt s = 2 → CentreBound 0 s (cratio 4) (capC 0 2 2) :=
  centre_row (t := c022) (by norm_num) (by norm_num) rfl rfl (fun _ => ⟨tA, rfl, u_A⟩) (fun h => absurd h (by norm_num)) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c022_ok (by norm_num [c022, capC])
theorem row_c120b : ∀ s : Fin 2 → Bool, cnt s = 0 → CentreBound 1 s (21 / 20) (capC 1 2 0) :=
  centre_row (t := c120b) (by norm_num) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tH, rfl, w_H⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c120b_ok (by norm_num [c120b, capC])
theorem row_c121 : ∀ s : Fin 2 → Bool, cnt s = 1 → CentreBound 1 s 1 (capC 1 2 1) :=
  centre_row (t := c121) (by norm_num) (by norm_num) rfl rfl (fun _ => ⟨tA, rfl, u_A⟩) (fun _ => ⟨tA, rfl, w_A'⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c121_ok (by norm_num [c121, capC])
theorem row_c031 : ∀ s : Fin 3 → Bool, cnt s = 1 → CentreBound 0 s 1 (capC 0 3 1) :=
  centre_row (t := c031) (by norm_num) (by norm_num) rfl rfl (fun _ => ⟨tA, rfl, u_A⟩) (fun _ => ⟨tA, rfl, w_A'⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c031_ok (by norm_num [c031, capC])
theorem row_c130 : ∀ s : Fin 3 → Bool, cnt s = 0 → CentreBound 1 s 1 (capC 1 3 0) :=
  centre_row (t := c130) (by norm_num) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tA, rfl, w_A'⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c130_ok (by norm_num [c130, capC])
theorem row_c030b : ∀ s : Fin 3 → Bool, cnt s = 0 → CentreBound 0 s (21 / 20) (capC 0 3 0) :=
  centre_row (t := c030b) (by norm_num) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tH, rfl, w_H⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c030b_ok (by norm_num [c030b, capC])
theorem row_c040 : ∀ s : Fin 4 → Bool, cnt s = 0 → CentreBound 0 s 1 (capC 0 4 0) :=
  centre_row (t := c040) (by norm_num) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tA, rfl, w_A'⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    c040_ok (by norm_num [c040, capC])

theorem row_p10 : ∀ k : Fin 1 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 0 → PrivateBound k (capP 1 + 43400 * ((0 : ℕ) : ℝ)) :=
  private_row (t := p10) (by simp) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p10_ok (by norm_num [p10, capP])
theorem row_p11 : ∀ k : Fin 1 → Nbr, (∀ i, k i = .priv ∨ k i = .high) → cntN k = 1 → PrivateBound k (capP 1) :=
  private_row (t := p11) (by simp) (by norm_num) rfl rfl (fun _ => ⟨tA, rfl, u_A⟩) (fun h => absurd h (by norm_num)) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p11_ok (by norm_num [p11, capP])
theorem row_p11b : ∀ k : Fin 1 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 1 → PrivateBound k (capP 1 + 43400 * ((1 : ℕ) : ℝ)) :=
  private_row (t := p11b) (by simp) (by norm_num) rfl rfl (fun _ => ⟨tG, rfl, u_G⟩) (fun h => absurd h (by norm_num)) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p11b_ok (by norm_num [p11b, capP])
theorem row_p20 : ∀ k : Fin 2 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 0 → PrivateBound k (capP 2 + 43400 * ((0 : ℕ) : ℝ)) :=
  private_row (t := p20) (by simp) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p20_ok (by norm_num [p20, capP])
theorem row_p21 : ∀ k : Fin 2 → Nbr, (∀ i, k i = .priv ∨ k i = .high) → cntN k = 1 → PrivateBound k (capP 2) :=
  private_row (t := p21) (by simp) (by norm_num) rfl rfl (fun _ => ⟨tA, rfl, u_A⟩) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p21_ok (by norm_num [p21, capP])
theorem row_p21b : ∀ k : Fin 2 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 1 → PrivateBound k (capP 2 + 43400 * ((1 : ℕ) : ℝ)) :=
  private_row (t := p21b) (by simp) (by norm_num) rfl rfl (fun _ => ⟨tG, rfl, u_G⟩) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p21b_ok (by norm_num [p21b, capP])
theorem row_p22b : ∀ k : Fin 2 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 2 → PrivateBound k (capP 2 + 43400 * ((2 : ℕ) : ℝ)) :=
  private_row (t := p22b) (by simp) (by norm_num) rfl rfl (fun _ => ⟨tG, rfl, u_G⟩) (fun h => absurd h (by norm_num)) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p22b_ok (by norm_num [p22b, capP])
theorem row_p30 : ∀ k : Fin 3 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 0 → PrivateBound k (capP 3 + 43400 * ((0 : ℕ) : ℝ)) :=
  private_row (t := p30) (by simp) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p30_ok (by norm_num [p30, capP])
theorem row_p31b : ∀ k : Fin 3 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 1 → PrivateBound k (capP 3 + 43400 * ((1 : ℕ) : ℝ)) :=
  private_row (t := p31b) (by simp) (by norm_num) rfl rfl (fun _ => ⟨tG, rfl, u_G⟩) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p31b_ok (by norm_num [p31b, capP])
theorem row_p32b : ∀ k : Fin 3 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 2 → PrivateBound k (capP 3 + 43400 * ((2 : ℕ) : ℝ)) :=
  private_row (t := p32b) (by simp) (by norm_num) rfl rfl (fun _ => ⟨tG, rfl, u_G⟩) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p32b_ok (by norm_num [p32b, capP])
theorem row_p40 : ∀ k : Fin 4 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 0 → PrivateBound k (capP 4 + 43400 * ((0 : ℕ) : ℝ)) :=
  private_row (t := p40) (by simp) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p40_ok (by norm_num [p40, capP])
theorem row_p41b : ∀ k : Fin 4 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 1 → PrivateBound k (capP 4 + 43400 * ((1 : ℕ) : ℝ)) :=
  private_row (t := p41b) (by simp) (by norm_num) rfl rfl (fun _ => ⟨tG, rfl, u_G⟩) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p41b_ok (by norm_num [p41b, capP])
theorem row_p50 : ∀ k : Fin 5 → Nbr, (∀ i, k i = .priv ∨ k i = .low) → cntN k = 0 → PrivateBound k (capP 5 + 43400 * ((0 : ℕ) : ℝ)) :=
  private_row (t := p50) (by simp) (by norm_num) rfl rfl (fun h => absurd h (by norm_num)) (fun _ => ⟨tA, rfl, u_A⟩) (by unfold PermOK; decide +kernel) (by decide +kernel)
    p50_ok (by norm_num [p50, capP])

/-! ### The tables -/

theorem centreTable : CentreTable := by
  intro z m s hz hk
  have hc : cnt s ≤ m := (card_le_univ _).trans (by simp)
  generalize hq : cnt s = q at *
  have r3 : ∀ {k}, k ≤ 3 → cratio k = 21 / 20 := fun h => ite_eq_left h
  have r4 : ∀ {k}, ¬ k ≤ 3 → cratio k = 1 := fun h => ite_eq_right h
  obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (m = 0 ∧ q = 0) ∨ (m = 1 ∧ q = 0) ∨ (m = 1 ∧ q = 1) ∨ (m = 2 ∧ q = 0) ∨ (m = 2 ∧ q = 1) ∨ (m = 2 ∧ q = 2) ∨ (m = 3 ∧ q = 1) ∨ (m = 3 ∧ q = 0) ∨ (m = 4 ∧ q = 0) := by omega
    · exact centre_empty s _
    · rw [r3 (by norm_num)]; exact row_c010b s hq
    · exact row_c011 s hq
    · rw [r3 (by norm_num)]; exact row_c020b s hq
    · rw [r3 (by norm_num)]; exact row_c021b s hq
    · exact row_c022 s hq
    · rw [r4 (by norm_num)]; exact row_c031 s hq
    · rw [r3 (by norm_num)]; exact row_c030b s hq
    · rw [r4 (by norm_num)]; exact row_c040 s hq
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (m = 0 ∧ q = 0) ∨ (m = 1 ∧ q = 0) ∨ (m = 1 ∧ q = 1) ∨ (m = 2 ∧ q = 0) ∨ (m = 2 ∧ q = 1) ∨ (m = 3 ∧ q = 0) := by omega
    · exact row_c100 s hq
    · rw [r3 (by norm_num)]; exact row_c110b s hq
    · exact row_c111 s hq
    · rw [r3 (by norm_num)]; exact row_c120b s hq
    · rw [r4 (by norm_num)]; exact row_c121 s hq
    · rw [r4 (by norm_num)]; exact row_c130 s hq

theorem sum_nSur {m : ℕ} {k : Fin m → Nbr} (h : ∀ i, k i = .priv ∨ k i = .low) : ∑ i, nSur (k i) = 43400 * cntN k := by
  have : ∀ i, nSur (k i) = if k i ≠ .priv then 43400 else 0 := fun i => by
    rcases h i with h | h <;> rw [h] <;> simp [nSur]
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cntN, mul_comm]

theorem privateTable : PrivateTable := by
  intro m k hk hh
  have hc : cntN k ≤ m := (card_le_univ _).trans (by simp)
  by_cases hi : ∃ i, k i = .high
  · -- one centre with `k = 4`
    obtain ⟨i, hi⟩ := hi
    have h3 := hh i hi
    have mi := i.2
    have pos : 0 < cntN k := card_pos.2 ⟨i, by simp [hi]⟩
    have one : cntN k = 1 := by omega
    have ot : ∀ j, k j = .priv ∨ k j = .high := fun j => by
      by_contra hn
      push Not at hn
      have := card_le_one.1 one.le i (by simp [hi]) j (by simp [hn.1])
      exact hn.2 (this ▸ hi)
    have s0 : ∑ i, nSur (k i) = 0 := sum_eq_zero fun j _ => by rcases ot j with h | h <;> rw [h] <;> rfl
    rw [s0, add_zero]
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · exact row_p11 k ot one
    · exact row_p21 k ot one
  · have ot : ∀ j, k j = .priv ∨ k j = .low := fun j => by
      have := fun h => hi ⟨j, h⟩
      cases h : k j <;> simp_all
    rw [sum_nSur ot]
    generalize hq : cntN k = q at *
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (m = 0 ∧ q = 0) ∨ (m = 1 ∧ q = 0) ∨ (m = 1 ∧ q = 1) ∨ (m = 2 ∧ q = 0) ∨ (m = 2 ∧ q = 1) ∨ (m = 2 ∧ q = 2) ∨
      (m = 3 ∧ q = 0) ∨ (m = 3 ∧ q = 1) ∨ (m = 3 ∧ q = 2) ∨ (m = 4 ∧ q = 0) ∨ (m = 4 ∧ q = 1) ∨ (m = 5 ∧ q = 0) := by omega
    · have := private_empty k
      simpa [capP] using this
    · exact row_p10 k ot hq
    · exact row_p11b k ot hq
    · exact row_p20 k ot hq
    · exact row_p21b k ot hq
    · exact row_p22b k ot hq
    · exact row_p30 k ot hq
    · exact row_p31b k ot hq
    · exact row_p32b k ot hq
    · exact row_p40 k ot hq
    · exact row_p41b k ot hq
    · exact row_p50 k ot hq

/-- **The local estimates of section 3 hold.** -/
theorem localEstimates : LocalEstimates := ⟨centreTable, privateTable⟩

end TangentTurns
