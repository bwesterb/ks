import TwoChoices.Turn

/-!
# The table of math-model 009

`table N U` (millionths) for `N` = 7, ..., 12 and `U` = 1, ..., 6.  The angles below were found by the script
`gen_table.py`; the kernel checks them with `sin θ ≥ θ - θ³/6 + θ⁵/120 - θ⁷/5040`.
-/

open Real TriangleRules

namespace TwoChoices

theorem below {f g f' g' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (h0 : f 0 = g 0) (h : ∀ s, 0 ≤ s → f' s ≤ g' s) : ∀ s, 0 ≤ s → f s ≤ g s := by
  have hm : MonotoneOn (fun s => g s - f s) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun s _ => ((hg s).sub (hf s)).continuousAt.continuousWithinAt
    · exact fun s _ => ((hg s).sub (hf s)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have e : deriv (fun s => g s - f s) s = g' s - f' s := ((hg s).sub (hf s)).deriv
      rw [e]; linarith [h s (le_of_lt hs)]
  intro s hs
  have := hm (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.2 le_rfl) (show s ∈ Set.Ici 0 from hs) hs
  simp only [h0, sub_self] at this; linarith

theorem sin_ge {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ sin t := by
  have p : ∀ (n : ℕ) (s : ℝ), HasDerivAt (fun s : ℝ => s ^ n) (n * s ^ (n - 1)) s := fun n s => hasDerivAt_pow n s
  have c : ∀ s : ℝ, HasDerivAt (fun s => -cos s) (sin s) s := fun s => by
    have := (hasDerivAt_cos s).neg
    rw [neg_neg] at this; exact this
  have a1 : ∀ s : ℝ, 0 ≤ s → -cos s ≤ s ^ 2 / 2 - 1 := below (f' := sin) (g' := fun s => s) c
    (fun s => by convert ((p 2 s).div_const 2).sub_const 1 using 1; simp) (by simp) (fun s hs => sin_le hs)
  have a2 : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 6 ≤ sin s := below (f' := fun s => 1 - s ^ 2 / 2) (g' := cos)
    (fun s => by convert (hasDerivAt_id' s).sub ((p 3 s).div_const 6) using 1; push_cast; ring) hasDerivAt_sin
    (by simp) (fun s hs => by linarith [a1 s hs])
  have a3 : ∀ s : ℝ, 0 ≤ s → s ^ 2 / 2 - s ^ 4 / 24 - 1 ≤ -cos s :=
    below (f' := fun s => s - s ^ 3 / 6) (g' := sin)
    (fun s => by convert (((p 2 s).div_const 2).sub ((p 4 s).div_const 24)).sub_const 1 using 1; push_cast; ring) c
    (by simp) a2
  have a4 : ∀ s : ℝ, 0 ≤ s → sin s ≤ s - s ^ 3 / 6 + s ^ 5 / 120 :=
    below (f' := cos) (g' := fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24) hasDerivAt_sin
    (fun s => by
      convert ((hasDerivAt_id' s).sub ((p 3 s).div_const 6)).add ((p 5 s).div_const 120) using 1; push_cast; ring)
    (by simp) (fun s hs => by linarith [a3 s hs])
  have a5 : ∀ s : ℝ, 0 ≤ s → -cos s ≤ s ^ 2 / 2 - s ^ 4 / 24 + s ^ 6 / 720 - 1 :=
    below (f' := sin) (g' := fun s => s - s ^ 3 / 6 + s ^ 5 / 120) c
    (fun s => by
      convert ((((p 2 s).div_const 2).sub ((p 4 s).div_const 24)).add ((p 6 s).div_const 720)).sub_const 1 using 1
      push_cast; ring) (by simp) a4
  exact below (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) (g := sin)
    (f' := fun s => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) (g' := cos)
    (fun s => by
      convert (((hasDerivAt_id' s).sub ((p 3 s).div_const 6)).add ((p 5 s).div_const 120)).sub
        ((p 7 s).div_const 5040) using 1
      push_cast; ring) hasDerivAt_sin (by simp) (fun s hs => by linarith [a5 s hs]) t ht

theorem turn_lt {y θ : ℝ} (h0 : 0 ≤ θ ∧ θ ≤ 1)
    (h : y ≤ (θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040) ^ 2) : turn y ≤ θ := by
  refine turn_le h0.1 (by linarith [pi_gt_three, h0.2]) (h.trans ?_)
  have h1 : 0 ≤ θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 := by
    have a := pow_le_pow_of_le_one h0.1 h0.2 (by norm_num : 1 ≤ 3)
    have b := pow_le_pow_of_le_one h0.1 h0.2 (by norm_num : 5 ≤ 7)
    have c := pow_nonneg h0.1 5
    rw [pow_one] at a; linarith [h0.1]
  exact pow_le_pow_left₀ h1 (sin_ge h0.1) 2

theorem entry {u n y z : ℝ} (hpi : 3.141592 < π) (α β : ℝ)
    (h1 : (0 ≤ u ∧ 0 ≤ α ∧ α ≤ 1) ∧ y ≤ (α - α ^ 3 / 6 + α ^ 5 / 120 - α ^ 7 / 5040) ^ 2)
    (h2 : (0 ≤ n ∧ 0 ≤ β ∧ β ≤ 1) ∧ z ≤ (β - β ^ 3 / 6 + β ^ 5 / 120 - β ^ 7 / 5040) ^ 2)
    (h3 : u * α + n * β ≤ 3.141592 / 2) : u * turn y + n * turn z < π / 2 := by
  have a := mul_le_mul_of_nonneg_left (turn_lt h1.1.2 h1.2) h1.1.1
  have b := mul_le_mul_of_nonneg_left (turn_lt h2.1.2 h2.2) h2.1.1
  linarith

/-- The table of math-model 009 (millionths): row `N` = 7, ..., 12, column `U` = 1, ..., 6. -/
def table : ℕ → ℕ → ℕ
  | 7, 1 => 181186
  | 7, 2 => 147690
  | 7, 3 => 127540
  | 7, 4 => 113499
  | 7, 5 => 102929
  | 7, 6 => 94577
  | 8, 1 => 164918
  | 8, 2 => 135506
  | 8, 3 => 117679
  | 8, 4 => 105175
  | 8, 5 => 95711
  | 8, 6 => 88198
  | 9, 1 => 151501
  | 9, 2 => 125363
  | 9, 3 => 109410
  | 9, 4 => 98155
  | 9, 5 => 89595
  | 9, 6 => 82773
  | 10, 1 => 140229
  | 10, 2 => 116768
  | 10, 3 => 102357
  | 10, 4 => 92136
  | 10, 5 => 84330
  | 10, 6 => 78086
  | 11, 1 => 130612
  | 11, 2 => 109377
  | 11, 3 => 96257
  | 11, 4 => 86907
  | 11, 5 => 79738
  | 11, 6 => 73986
  | 12, 1 => 122302
  | 12, 2 => 102945
  | 12, 3 => 90920
  | 12, 4 => 82313
  | 12, 5 => 75690
  | 12, 6 => 70361
  | _, _ => 0

theorem table_check : ∀ N ∈ Finset.Icc 7 12, ∀ U ∈ Finset.Icc 1 6,
    U * turn (table N U / 10 ^ 6 / U) + N * turn (table N U / 10 ^ 6 / N) < π / 2 := by
  have hpi := pi_gt_d6
  intro N hN U hU
  fin_cases hN <;> fin_cases hU
  · exact entry hpi (439690573 / 1000000000) (1615864219 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (86001607 / 312500000) (1457691581 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (2076772489 / 10000000000) (1353947719 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1692550223 / 10000000000) (79800879 / 625000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1439744081 / 10000000000) (243119593 / 2000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (50352929 / 400000000) (582500889 / 5000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (836366603 / 2000000000) (1440763147 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (2633267537 / 10000000000) (1305172721 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1993746319 / 10000000000) (151979507 / 1250000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (407181557 / 2500000000) (1149125577 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1388005903 / 10000000000) (1095987833 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (121541201 / 1000000000) (525963521 / 5000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (39979693 / 100000000) (1301105559 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1265274533 / 5000000000) (295744627 / 2500000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1921514633 / 10000000000) (1104818997 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (786481657 / 5000000000) (104623091 / 1000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1342649063 / 10000000000) (249852589 / 2500000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (588629969 / 5000000000) (960486029 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (239891797 / 625000000) (1186968491 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (488086043 / 2000000000) (541353269 / 5000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (92890063 / 500000000) (1013450303 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (380895823 / 2500000000) (240338781 / 2500000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1302370263 / 10000000000) (919609287 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (228658577 / 2000000000) (884816923 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (3697719687 / 10000000000) (1091838541 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (2360414921 / 10000000000) (99882413 / 1000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (90048357 / 500000000) (936818059 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1479390071 / 10000000000) (890029843 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (253243787 / 2000000000) (170487451 / 2000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (3477329 / 31250000) (6414407 / 78125000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (357269043 / 1000000000) (1011268873 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (2288683383 / 10000000000) (463772427 / 5000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1749796523 / 10000000000) (435771721 / 5000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (1439478199 / 10000000000) (414582869 / 5000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (616745677 / 5000000000) (79503499 / 1000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)
  · exact entry hpi (542516401 / 5000000000) (766479783 / 10000000000) (by norm_num [table]) (by norm_num [table]) (by norm_num)

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

/-- **The table of math-model 009**: the listed bases force `v` to 0, at most `U₀ ≤ 6` of them are untouched,
`N = min(T, U(1+d))` is at most `N₀`, `7 ≤ N₀ ≤ 12`.  Then `M` is more than the entry. -/
theorem table_bound (hF : Realizes x F) {v : V} (hv : x v ≠ 0)
    (hf : Cutting.Forces x (F : Set (Finset V)) v) {d : ℕ} (hd : PathsAtMost x (x v) F d) {N₀ U₀ : ℕ}
    (hU : untouched x (x v) F ≤ U₀) (hU₀ : U₀ ≤ 6) (hN : min F.card (untouched x (x v) F * (1 + d)) ≤ N₀)
    (hN₀ : N₀ ∈ Finset.Icc 7 12) : (table N₀ U₀ / 10 ^ 6 : ℝ) < ∑ t ∈ F, least x (x v) t := by
  obtain ⟨h1, h2, h3⟩ := turn_budget hF hv hf hd rfl rfl rfl
  exact lower_of_check h1 hU (le_min untouched_le (Nat.le_mul_of_pos_right _ (by omega))) hN
    (Finset.sum_nonneg fun t _ => least_nonneg _ _) (sum_least_le hv hF) (h2.trans h3)
    (table_check N₀ hN₀ U₀ (Finset.mem_Icc.2 ⟨by omega, hU₀⟩))

/-- The table with `T` in place of `N`: nothing about paths is needed. -/
theorem table_bound_T (hF : Realizes x F) {v : V} (hv : x v ≠ 0)
    (hf : Cutting.Forces x (F : Set (Finset V)) v) {T₀ U₀ : ℕ}
    (hU : untouched x (x v) F ≤ U₀) (hU₀ : U₀ ≤ 6) (hT : F.card ≤ T₀)
    (hT₀ : T₀ ∈ Finset.Icc 7 12) : (table T₀ U₀ / 10 ^ 6 : ℝ) < ∑ t ∈ F, least x (x v) t := by
  obtain ⟨h1, h2, h3⟩ := turn_budget_T hF hv hf rfl rfl rfl
  exact lower_of_check h1 hU untouched_le hT
    (Finset.sum_nonneg fun t _ => least_nonneg _ _) (sum_least_le hv hF) (h2.trans h3)
    (table_check T₀ hT₀ U₀ (Finset.mem_Icc.2 ⟨by omega, hU₀⟩))

/-- The example in the text: nine bases, at most four of them untouched: `M > 0.098155`. -/
theorem nine_four (hF : Realizes x F) {v : V} (hv : x v ≠ 0)
    (hf : Cutting.Forces x (F : Set (Finset V)) v) (h9 : F.card ≤ 9) (h4 : untouched x (x v) F ≤ 4) :
    0.098155 < ∑ t ∈ F, least x (x v) t := by
  have := table_bound_T hF hv hf h4 (by norm_num) h9 (by norm_num)
  norm_num [table] at this ⊢; exact this

end TwoChoices
