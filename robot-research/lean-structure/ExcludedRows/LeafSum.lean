import ExcludedRows.LeafTwoB

/-!
# The leaves

`LFT j` is a lower bound of `17·120000 G + 8 H` at a leaf, whatever the angle between its two bases.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace ExcludedRows

set_option maxRecDepth 100000

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner BlockedCandidates TwentyFiveExtra
open PatternRule (dir)

lemma lft_ok {j : ℕ} (hj : j < 147) {k : ℕ} (hk : k < 240) : lftOk j k = true := by
  have key : ∀ a, lftAt a = true → a ≤ j → j < a + 3 → lftOk j k = true := fun a h h1 h2 => by
    have := List.all_eq_true.1 (List.all_eq_true.1 h (j - a) (List.mem_range.2 (by omega))) k (List.mem_range.2 hk)
    rwa [Nat.add_sub_cancel' h1] at this
  obtain ⟨c, hc, e⟩ : ∃ c < 49, j / 3 = c := ⟨_, by omega, rfl⟩
  interval_cases c
  · exact key 0 lft_0 (by omega) (by omega)
  · exact key 3 lft_1 (by omega) (by omega)
  · exact key 6 lft_2 (by omega) (by omega)
  · exact key 9 lft_3 (by omega) (by omega)
  · exact key 12 lft_4 (by omega) (by omega)
  · exact key 15 lft_5 (by omega) (by omega)
  · exact key 18 lft_6 (by omega) (by omega)
  · exact key 21 lft_7 (by omega) (by omega)
  · exact key 24 lft_8 (by omega) (by omega)
  · exact key 27 lft_9 (by omega) (by omega)
  · exact key 30 lft_10 (by omega) (by omega)
  · exact key 33 lft_11 (by omega) (by omega)
  · exact key 36 lft_12 (by omega) (by omega)
  · exact key 39 lft_13 (by omega) (by omega)
  · exact key 42 lft_14 (by omega) (by omega)
  · exact key 45 lft_15 (by omega) (by omega)
  · exact key 48 lft_16 (by omega) (by omega)
  · exact key 51 lft_17 (by omega) (by omega)
  · exact key 54 lft_18 (by omega) (by omega)
  · exact key 57 lft_19 (by omega) (by omega)
  · exact key 60 lft_20 (by omega) (by omega)
  · exact key 63 lft_21 (by omega) (by omega)
  · exact key 66 lft_22 (by omega) (by omega)
  · exact key 69 lft_23 (by omega) (by omega)
  · exact key 72 lft_24 (by omega) (by omega)
  · exact key 75 lft_25 (by omega) (by omega)
  · exact key 78 lft_26 (by omega) (by omega)
  · exact key 81 lft_27 (by omega) (by omega)
  · exact key 84 lft_28 (by omega) (by omega)
  · exact key 87 lft_29 (by omega) (by omega)
  · exact key 90 lft_30 (by omega) (by omega)
  · exact key 93 lft_31 (by omega) (by omega)
  · exact key 96 lft_32 (by omega) (by omega)
  · exact key 99 lft_33 (by omega) (by omega)
  · exact key 102 lft_34 (by omega) (by omega)
  · exact key 105 lft_35 (by omega) (by omega)
  · exact key 108 lft_36 (by omega) (by omega)
  · exact key 111 lft_37 (by omega) (by omega)
  · exact key 114 lft_38 (by omega) (by omega)
  · exact key 117 lft_39 (by omega) (by omega)
  · exact key 120 lft_40 (by omega) (by omega)
  · exact key 123 lft_41 (by omega) (by omega)
  · exact key 126 lft_42 (by omega) (by omega)
  · exact key 129 lft_43 (by omega) (by omega)
  · exact key 132 lft_44 (by omega) (by omega)
  · exact key 135 lft_45 (by omega) (by omega)
  · exact key 138 lft_46 (by omega) (by omega)
  · exact key 141 lft_47 (by omega) (by omega)
  · exact key 144 lft_48 (by omega) (by omega)

theorem leaf_ge {j : ℕ} (hj : j < NB) {g s ε β : ℝ} (hf : Fold s g ε) (g0 : 0 ≤ g) (g1 : g ≤ π / 4) (b0 : 0 ≤ β) (b1 : β ≤ ((BL.getD j 0 : ℕ) : ℝ) * hE) :
    ((LFT.getD j 0 : ℕ) : ℝ) ≤ 2040000 * gF (cos (2 * g) ^ 2) + H8 s β := by
  have hπ := pi_pos
  have p := hE_pos'
  have d := hE480
  obtain ⟨k, hk, k0, k1⟩ : ∃ k : ℕ, k < 240 ∧ (k : ℝ) * hE ≤ g ∧ g ≤ ((k + 1 : ℕ) : ℝ) * hE := by
    rcases lt_or_ge g (240 * hE) with h | h
    · refine ⟨⌊g / hE⌋₊, ?_, ?_, ?_⟩
      · exact (Nat.floor_lt (by positivity)).2 (by rw [div_lt_iff₀ p]; exact_mod_cast h)
      · rw [← le_div_iff₀ p]; exact Nat.floor_le (by positivity)
      · rw [← div_le_iff₀ p]; push_cast; exact (Nat.lt_floor_add_one _).le
    · exact ⟨239, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  have ok := lft_ok hj hk
  have low := mark_low hj b0 b1 hf k0 k1 (by omega)
  have w : Wd.length ≤ 240 := by decide +kernel
  have e : ((goN k (k + 1) 0 Wd (Rows.getD j []) : ℕ) : ℝ) = (Hs (Rows.getD j []) k (k + 1 : ℕ) : ℝ) := by
    unfold Hs; rw [← goN_eq k (k + 1) Wd (Rows.getD j []) 0 (by omega)]; push_cast; rfl
  unfold lftOk at ok
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at ok
  have ok : Nat.beq (LFT.getD j 0) 0 = true ∨ LFT.getD j 0 ≤ 2040000 * gk k / 10 ^ 15 + goN k (k + 1) 0 Wd (Rows.getD j []) * 12028 / 10 ^ 12 := by
    rcases ok with (ok | ok) | ok
    exacts [Or.inl ok, Or.inr (ok.trans (Nat.le_add_right _ _)), Or.inr ok]
  rcases ok with ok | ok
  · rw [Nat.eq_of_beq_eq_true ok]
    have := H8_nonneg s β
    have : 0 ≤ gF (cos (2 * g) ^ 2) := by unfold gF; positivity
    push_cast; linarith
  have ok : ((LFT.getD j 0 : ℕ) : ℝ) ≤ ((2040000 * gk k / 10 ^ 15 : ℕ) : ℝ) + ((goN k (k + 1) 0 Wd (Rows.getD j []) * 12028 / 10 ^ 12 : ℕ) : ℝ) := by exact_mod_cast ok
  refine ok.trans (add_le_add ?_ ((fdiv_le _ _).trans (le_trans (le_of_eq ?_) low)))
  swap
  · push_cast; rw [e]; push_cast; ring
  refine (fdiv_le _ _).trans ?_
  obtain ⟨m, hm⟩ : ∃ m, m = (CL.getD (k + 1) 0).toNat := ⟨_, rfl⟩
  have c0 : 0 ≤ cos (2 * g) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have mc : (m : ℝ) / 10 ^ 15 ≤ cos (2 * g) := by
    rcases le_total (CL.getD (k + 1) 0) 0 with h | h
    · rw [hm, Int.toNat_of_nonpos h]; simpa using c0
    have hm' : (m : ℝ) = (CL.getD (k + 1) 0 : ℤ) := by rw [hm]; exact_mod_cast Int.toNat_of_nonneg h
    have a := (lists_checked.1 (k + 1) (by omega)).1
    have a : ((CL.getD (k + 1) 0 : ℤ) : ℝ) ≤ lc (2 * (k + 1)) := by exact_mod_cast a
    have b := lc_le (2 * (k + 1))
    have c : Cc (2 * (k + 1)) ≤ cos (2 * g) := by
      unfold Cc
      refine cos_le_cos_of_nonneg_of_le_pi (by linarith) ?_ (by push_cast at k1 ⊢; linarith)
      have : ((2 * (k + 1) : ℕ) : ℝ) * hE ≤ 480 * hE := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 * (k + 1) ≤ 480)) p.le
      linarith
    rw [hm', div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 10 ^ 15)
    linarith
  have q2 := pow_le_pow_left₀ (by positivity) mc 2
  have q4 := pow_le_pow_left₀ (by positivity) mc 4
  have gg : ((gk k : ℕ) : ℝ) / 10 ^ 15 ≤ gF (cos (2 * g) ^ 2) := by
    unfold gk gF; rw [← hm]
    rw [div_le_iff₀ (by positivity)]
    refine (fdiv_le _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_pow] at q2 q4
    rw [div_le_iff₀ (by positivity)] at q2 q4
    push_cast; norm_num at q2 q4 ⊢; nlinarith
  push_cast
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) gg) (by norm_num)
  norm_num

end ExcludedRows
