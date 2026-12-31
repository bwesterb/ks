/- Copied from the library SwitchCycles (M175, math-model 051m); only the namespace and the imports are changed. -/
import WindingNumber.Switch.Duality
import Mathlib.Data.ZMod.Basic

/-! Rays in groups with colours in `ZMod m`: the simultaneous bound (2), and the explicit colouring from a dual. -/

open Classical
set_option linter.unusedSectionVars false

namespace WindingNumber

variable {R G : Type} [Fintype R] [Fintype G] {m : ℕ} [NeZero m] {grp : R → G} {adj : R → R → Prop} {k : R → ZMod m}
  {T : Finset (Finset R)}

/-- The bases of the list without a ray of colour `j`. -/
noncomputable def missing (T : Finset (Finset R)) (k : R → ZMod m) (j : ZMod m) : ℕ := {t ∈ T | ∀ u ∈ t, k u ≠ j}.card

theorem sum_times (S : Finset R) : ∑ u ∈ S, times T u = ∑ t ∈ T, {u ∈ t | u ∈ S}.card := by
  unfold times
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp only [← Finset.card_eq_sum_ones]
  congr 1; ext u; simp [and_comm]

theorem sum_times_univ : ∑ u, times T u = ∑ t ∈ T, t.card := by rw [sum_times]; simp

/-- `T` consists of sets of pairwise joined rays. -/
def Cliques (adj : R → R → Prop) (T : Finset (Finset R)) : Prop := ∀ t ∈ T, ∀ u ∈ t, ∀ w ∈ t, u ≠ w → adj u w

theorem missing_add (hT : Cliques adj T) (hk : ProperOn adj k) (j : ZMod m) :
    missing T k j + ∑ u with k u = j, times T u = T.card := by
  rw [sum_times]
  unfold missing
  rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs with c
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu h => c u hu (by simpa using h))]
  · push Not at c
    obtain ⟨u, hu, e⟩ := c
    rw [zero_add]
    refine Finset.card_eq_one.2 ⟨u, ?_⟩
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and]
    refine ⟨fun hw => ?_, by rintro rfl; exact ⟨hu, e⟩⟩
    by_contra n
    exact hk w u (hT t ht w hw.1 u hu n) (hw.2.trans e.symm)

theorem sum_wt (i : ZMod m) : ∑ g, wt grp k T g i = ∑ u with k u = i, times T u := by
  unfold wt
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases e : k u = i <;> simp [e]

theorem wt_shifted (h : G → ℤ) (g : G) (i : ZMod m) : wt grp (shifted grp k h) T g i = wt grp k T g (i + (h g : ZMod m)) := by
  unfold wt shifted
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun e => ?_
  rw [e, sub_eq_iff_eq_add]

/-- **The demand does not change under a shift.** -/
theorem demand_shifted (h : G → ℤ) (g : G) : demand grp (shifted grp k h) T g = demand grp k T g := by
  unfold demand
  simp only [wt_shifted]
  rw [← Equiv.sum_comp (Equiv.addRight (h g : ZMod m)) fun i => wt grp k T g (i + 1) - wt grp k T g i]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight]; rw [add_right_comm]

/-- **Properness**: with a dual `h`, `z` every group with `z = 1` can independently be shifted by one more. -/
theorem dual_proper (sym : ∀ u w, adj u w → adj w u) (hk : ProperOn adj k) {h z : G → ℤ}
    (hd : IsDual (from' (grp := grp) (adj := adj)) to' (stepCost k) h z) {v : G → ℤ} (h0 : ∀ g, 0 ≤ v g) (h1 : ∀ g, v g ≤ z g) :
    ProperOn adj (shifted grp k fun g => h g + v g) := by
  intro x y a e
  unfold shifted at e
  by_cases c : grp x = grp y
  · rw [c, sub_left_inj] at e; exact hk x y a e
  have a1 := hd.arrow ⟨(x, y), a, c⟩
  have a2 := hd.arrow ⟨(y, x), sym x y a, Ne.symm c⟩
  simp only [from', to', stepCost, step] at a1 a2
  have n : k y - k x ≠ 0 := sub_ne_zero.2 (hk x y a).symm
  have nn : ((k x - k y).val : ℤ) = m - (k y - k x).val := by
    rw [← neg_sub (k y) (k x), ZMod.neg_val, ite_eq_right n, Nat.cast_sub (ZMod.val_lt _).le]
  rw [nn] at a2
  have b1 := h0 (grp x); have b2 := h0 (grp y); have b3 := h1 (grp x); have b4 := h1 (grp y)
  have key : (((h (grp y) + v (grp y)) - (h (grp x) + v (grp x)) - ((k y - k x).val : ℤ) : ℤ) : ZMod m) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    push_cast at e
    linear_combination e
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 key
  have mp : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have q1 : q < 0 := by by_contra! hc; have := mul_nonneg mp.le hc; linarith
  have q2 : -1 < q := by by_contra! hc; have := mul_le_mul_of_nonneg_left hc mp.le; linarith
  omega

/-- The extra shift for the colour `i`: one more in the groups with `z = 1` in which colour `i + 1` weighs more than `i`. -/
noncomputable def extra (grp : R → G) (k : R → ZMod m) (T : Finset (Finset R)) (z : G → ℤ) (i : ZMod m) (g : G) : ℤ :=
  if z g = 1 ∧ wt grp k T g i < wt grp k T g (i + 1) then 1 else 0

/-- **The explicit colouring.**  If the value `∑ c z` of a dual is larger than `∑ (m - |t|) - m`, then one of the `m` shifts
`h + extra i` keeps the colours proper and has a ray of colour `i` in every base. -/
theorem explicit (sym : ∀ u w, adj u w → adj w u) (hT : Cliques adj T) (hk : ProperOn adj k) {h z : G → ℤ}
    (hd : IsDual (from' (grp := grp) (adj := adj)) to' (stepCost k) h z)
    (big : (m : ℤ) * T.card < ∑ g, (demand grp k T g : ℤ) * z g + m + ∑ t ∈ T, (t.card : ℤ)) :
    ∃ i, ProperOn adj (shifted grp k fun g => h g + extra grp (shifted grp k h) T z i g) ∧
      ∀ t ∈ T, ∃ u ∈ t, shifted grp k (fun g => h g + extra grp (shifted grp k h) T z i g) u = i := by
  have z01 : ∀ g, z g = 0 ∨ z g = 1 := fun g => by have := hd.zero_le g; have := hd.le_one g; omega
  have pr : ∀ i, ProperOn adj (shifted grp k fun g => h g + extra grp (shifted grp k h) T z i g) := fun i =>
    dual_proper sym hk hd (fun g => by unfold extra; split_ifs <;> norm_num) fun g => by
      unfold extra; split_ifs with c
      · exact c.1.ge
      · exact hd.zero_le g
  by_contra! hc
  have pos : ∀ i, 1 ≤ missing T (shifted grp k fun g => h g + extra grp (shifted grp k h) T z i g) i := by
    intro i
    obtain ⟨t, ht, h⟩ := hc i (pr i)
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩
  have one : ∀ i, (1 : ℤ) + ∑ g, (wt grp (shifted grp k h) T g i : ℤ) +
      ∑ g, ((wt grp (shifted grp k h) T g (i + 1) - wt grp (shifted grp k h) T g i : ℕ) : ℤ) * z g ≤ T.card := by
    intro i
    rw [← missing_add hT (pr i) i, ← sum_wt (grp := grp), add_assoc, ← Finset.sum_add_distrib]
    push_cast
    refine add_le_add (by exact_mod_cast pos i) (Finset.sum_le_sum fun g _ => ?_)
    have e : wt grp (shifted grp k fun g => h g + extra grp (shifted grp k h) T z i g) T g i =
        wt grp (shifted grp k h) T g (i + (extra grp (shifted grp k h) T z i g : ZMod m)) := by
      rw [wt_shifted, wt_shifted]; push_cast; congr 1; ring
    rw [e]
    unfold extra
    rcases z01 g with c | c
    · simp [c]
    · simp only [c, true_and, mul_one]
      split_ifs with q
      · push_cast [Nat.cast_sub q.le]; simp
      · rw [Nat.sub_eq_zero_of_le (not_lt.1 q)]; simp
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at s
  have s1 : ∑ i : ZMod m, ∑ g, (wt grp (shifted grp k h) T g i : ℤ) = ∑ t ∈ T, (t.card : ℤ) := by
    have : ∑ i : ZMod m, ∑ g, wt grp (shifted grp k h) T g i = ∑ t ∈ T, t.card := by
      simp only [sum_wt]
      rw [← sum_times_univ, Finset.sum_fiberwise]
    exact_mod_cast this
  have s2 : ∑ i : ZMod m, ∑ g, ((wt grp (shifted grp k h) T g (i + 1) - wt grp (shifted grp k h) T g i : ℕ) : ℤ) * z g =
      ∑ g, (demand grp k T g : ℤ) * z g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← demand_shifted h g, ← Finset.sum_mul]
    unfold demand; push_cast; rfl
  rw [s1, s2] at s
  linarith

/-- **Inequality (2)** for any dual: `∑ c z ≤ ∑ (m - |t|) - m`, if no shift gives a colour that meets every base. -/
theorem dual_bound (sym : ∀ u w, adj u w → adj w u) (hT : Cliques adj T) (hk : ProperOn adj k) (hS : Stuck grp adj k T)
    {h z : G → ℤ} (hd : IsDual (from' (grp := grp) (adj := adj)) to' (stepCost k) h z) :
    ∑ g, (demand grp k T g : ℤ) * z g + m + ∑ t ∈ T, (t.card : ℤ) ≤ m * T.card := by
  by_contra! big
  obtain ⟨i, p, h⟩ := explicit sym hT hk hd big
  obtain ⟨t, ht, n⟩ := hS _ p i
  obtain ⟨u, hu, e⟩ := h t ht
  exact n u hu e

theorem stepCost_nonneg (hk : ProperOn adj k) (e : Arrow grp adj) : 0 ≤ stepCost k e := by
  have : (k e.1.2 - k e.1.1).val ≠ 0 := by
    rw [Ne, ZMod.val_eq_zero, sub_eq_zero]; exact (hk _ _ e.2.1).symm
  unfold stepCost step; omega

/-- **Section 3**: a cover of the demands by simple cycles, of total cost at most `∑ (m - |t|) - m`; and it is as cheap as
possible, with a dual of the same value. -/
theorem board_cover (sym : ∀ u w, adj u w → adj w u) (hT : Cliques adj T) (hk : ProperOn adj k) (hS : Stuck grp adj k T) :
    ∃ L : List (List (Arrow grp adj ⊕ G)), IsCover (src from') (tgt to') (demand grp k T) L ∧
      totalCost (price (stepCost k)) L + m + ∑ t ∈ T, (t.card : ℤ) ≤ m * T.card := by
  obtain ⟨L, h, z, h1, h2, h3⟩ := strong (from' (grp := grp) (adj := adj)) to' (stepCost k) (demand grp k T) (stepCost_nonneg hk)
  exact ⟨L, h1, by rw [h3]; exact dual_bound sym hT hk hS h2⟩

end WindingNumber
