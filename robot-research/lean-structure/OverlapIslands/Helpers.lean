import OverlapIslands.Moments
import OverlapIslands.Statement

/-!
# Helpers: occupied sectors cost supporting bases

`blocker2`: the blocker of an axis can be taken from a base disjoint from the failing base.  `slots`: different
helpers of `A` use different disjoint bases.  `base_charge`: the islands of one base `A` with `t` occupied sectors have at
most the share `α t + β s`, `s` the number of bases disjoint from `A`.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands

namespace OverlapIslands

open StarBases (sh)
open Independent (atn atn_le le_atn)

/-! ### Numbers -/

/-- Two lines above `third`. -/
lemma third_lines (n : ℕ) : third n ≤ 0.0040274 + n * 0.0028159 ∧ third n ≤ 0.0071629 + n * 0.0006970 := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  obtain ⟨c1, c2⟩ := c_bounds
  have n0 : (0:ℝ) ≤ n := n.cast_nonneg
  constructor
  · have h := third_le (m := 2 / 3) (s := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (s0_le (by norm_num) (by norm_num)) n
    have e := arctan_third
    rw [show (1 / 3 : ℝ) / (2 / 3) = 1 / 2 by norm_num, arcsin_eq (m := 2 / 3) (by norm_num) (by norm_num),
      show (1 / 3 : ℝ) / (2 / 3) = 1 / 2 by norm_num] at h
    have b1 : (0.32175055:ℝ) ≤ Real.arctan (1 / 3) :=
      le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 8) (by decide) (by norm_num))
    have b2 : Real.arctan (1 / 3) ≤ (0.32175056:ℝ) :=
      (le_atn (n := 9) (by decide) (by norm_num)).trans (by norm_num [atn, Finset.sum_range_succ])
    have b3 : (0.3398368:ℝ) ≤ Real.arctan (1 / 2 * (1 / √2)) := by
      refine le_trans ?_ (Real.arctan_mono (show (0.35355339:ℝ) ≤ _ by linarith))
      exact le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 8) (by decide) (by norm_num))
    have b4 := mul_le_mul c1.le b3 (by norm_num) (by positivity)
    rw [show Real.arctan (1 / 2 * (1 / √2)) / √2 = 1 / √2 * Real.arctan (1 / 2 * (1 / √2)) by ring] at h
    rw [one_div_mul_eq_div, le_div_iff₀ hπ] at h
    have k1 : Real.pi / 4 * (2 / 3) - Real.pi / 6 - 2 / 3 * Real.arctan (1 / 2) + Real.arctan (1 / 3) ≤ 0.0040274 * Real.pi := by
      linarith
    have k2 : Real.arctan (1 / 2) - 2 / 3 * Real.arctan (1 / 3) - 1 / √2 * Real.arctan (1 / 2 * (1 / √2)) ≤ 0.0028159 * Real.pi := by
      linarith
    have k3 := mul_le_mul_of_nonneg_left k2 n0
    refine le_of_mul_le_mul_right (?_ : _ * Real.pi ≤ _ * Real.pi) hπ
    linarith
  · have h := third_le (m := 56 / 81) (s := 17 / 81) (by norm_num) (by norm_num) (by norm_num)
      (s0_le (by norm_num) (by norm_num)) n
    rw [show (17 / 81 : ℝ) / (56 / 81) = 17 / 56 by norm_num, arcsin_eq (m := 56 / 81) (by norm_num) (by norm_num),
      show (17 / 81 : ℝ) / (56 / 81) = 17 / 56 by norm_num] at h
    have b1 : (0.20687394:ℝ) ≤ Real.arctan (17 / 81) :=
      le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 6) (by decide) (by norm_num))
    have b1' : Real.arctan (17 / 81) ≤ (0.20687395:ℝ) :=
      (le_atn (n := 7) (by decide) (by norm_num)).trans (by norm_num [atn, Finset.sum_range_succ])
    have b2 : Real.arctan (17 / 56) ≤ (0.29473011:ℝ) :=
      (le_atn (n := 9) (by decide) (by norm_num)).trans (by norm_num [atn, Finset.sum_range_succ])
    have b2' : (0.29473010:ℝ) ≤ Real.arctan (17 / 56) :=
      le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 8) (by decide) (by norm_num))
    have b3 : (0.2114486:ℝ) ≤ Real.arctan (17 / 56 * (1 / √2)) := by
      refine le_trans ?_ (Real.arctan_mono (show (0.21465741:ℝ) ≤ _ by linarith))
      exact le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 8) (by decide) (by norm_num))
    have b4 := mul_le_mul c1.le b3 (by norm_num) (by positivity)
    rw [show Real.arctan (17 / 56 * (1 / √2)) / √2 = 1 / √2 * Real.arctan (17 / 56 * (1 / √2)) by ring] at h
    rw [one_div_mul_eq_div, le_div_iff₀ hπ] at h
    have k1 : Real.pi / 4 * (56 / 81) - Real.pi / 6 - 56 / 81 * Real.arctan (17 / 56) + Real.arctan (17 / 81) ≤ 0.0071629 * Real.pi := by
      linarith
    have k2 : Real.arctan (17 / 56) - 56 / 81 * Real.arctan (17 / 81) - 1 / √2 * Real.arctan (17 / 56 * (1 / √2)) ≤ 0.0006970 * Real.pi := by
      linarith
    have k3 := mul_le_mul_of_nonneg_left k2 n0
    refine le_of_mul_le_mul_right (?_ : _ * Real.pi ≤ _ * Real.pi) hπ
    linarith

/-- The line through the values at 1 and 2, and the second line. -/
lemma third_chord {n : ℕ} (h : 1 ≤ n) : third n ≤ 0.0051298 + n * 0.0017136 ∧ third n ≤ 0.0071629 + n * 0.0006970 := by
  obtain ⟨h1, h2⟩ := third_lines n
  refine ⟨?_, h2⟩
  rcases Nat.lt_or_ge n 2 with h' | h'
  · have : n = 1 := by omega
    subst this; push_cast at h1 ⊢; linarith
  · have : (2:ℝ) ≤ n := by exact_mod_cast h'
    linarith

/-- **The cost of occupied sectors.**  `k i ε`: helpers of the axis `i` with the sign `ε`; a sector is a pair of
signs `q`, and uses the slots `(0, q₁ = q₂)`, `(1, q₁)`, `(2, q₂)`.  With at most `s ≤ N` helpers the used slots pay at
most `α` a sector and `β` a helper. -/
def Cost (N : ℕ) (α β : ℝ) : Prop := ∀ (k : Fin 3 × Bool → ℕ) (O : Finset (Bool × Bool)) (s : ℕ),
    (∀ q ∈ O, 1 ≤ k (0, q.1 == q.2) ∧ 1 ≤ k (1, q.1) ∧ 1 ≤ k (2, q.2)) → ∑ j, k j ≤ s → s ≤ N →
    ∑ q ∈ O, (third (k (0, q.1 == q.2)) + third (k (1, q.1)) + third (k (2, q.2))) ≤ α * O.card + β * s

lemma cost9 : Cost 9 0.020531 0.0011425 := by
  intro k O s hk hs hs'
  have e1 : ∑ q ∈ O, (third (k (0, q.1 == q.2)) + third (k (1, q.1)) + third (k (2, q.2))) =
      ∑ q : Bool × Bool, if q ∈ O then third (k (0, q.1 == q.2)) + third (k (1, q.1)) + third (k (2, q.2)) else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext q; simp
  have e2 : (O.card : ℝ) = ∑ q : Bool × Bool, if q ∈ O then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext q; simp
  have hs1 : (∑ j, (k j : ℝ)) ≤ s := by exact_mod_cast hs
  have hs2 : (s:ℝ) ≤ 9 := by exact_mod_cast hs'
  have nn : ∀ j, (0:ℝ) ≤ k j := fun j => (k j).cast_nonneg
  have n1 := nn (0, true); have n2 := nn (0, false); have n3 := nn (1, true); have n4 := nn (1, false)
  have n5 := nn (2, true); have n6 := nn (2, false)
  have s0 : (0:ℝ) ≤ s := s.cast_nonneg
  rw [e1, e2]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, beq_self_eq_true] at hs1 ⊢
  have b : ∀ q ∈ O, _ := fun q hq => And.intro (third_chord (hk q hq).1) (And.intro (third_chord (hk q hq).2.1) (third_chord (hk q hq).2.2))
  have d1 : (true == false) = false := rfl
  have d2 : (false == true) = false := rfl
  by_cases h1 : (true, true) ∈ O <;> by_cases h2 : (true, false) ∈ O <;> by_cases h3 : (false, true) ∈ O <;>
    by_cases h4 : (false, false) ∈ O <;> simp only [h1, h2, h3, h4, d1, d2, ite_true, ite_false] <;>
    (try have b1 := b _ h1) <;> (try have b2 := b _ h2) <;> (try have b3 := b _ h3) <;> (try have b4 := b _ h4) <;>
    simp only [beq_self_eq_true, d1, d2] at * <;> linarith

lemma cost10 : Cost 10 0.022245 0.0006855 := by
  intro k O s hk hs hs'
  have e1 : ∑ q ∈ O, (third (k (0, q.1 == q.2)) + third (k (1, q.1)) + third (k (2, q.2))) =
      ∑ q : Bool × Bool, if q ∈ O then third (k (0, q.1 == q.2)) + third (k (1, q.1)) + third (k (2, q.2)) else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext q; simp
  have e2 : (O.card : ℝ) = ∑ q : Bool × Bool, if q ∈ O then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext q; simp
  have hs1 : (∑ j, (k j : ℝ)) ≤ s := by exact_mod_cast hs
  have hs2 : (s:ℝ) ≤ 10 := by exact_mod_cast hs'
  have nn : ∀ j, (0:ℝ) ≤ k j := fun j => (k j).cast_nonneg
  have n1 := nn (0, true); have n2 := nn (0, false); have n3 := nn (1, true); have n4 := nn (1, false)
  have n5 := nn (2, true); have n6 := nn (2, false)
  have s0 : (0:ℝ) ≤ s := s.cast_nonneg
  rw [e1, e2]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, beq_self_eq_true] at hs1 ⊢
  have b : ∀ q ∈ O, _ := fun q hq => And.intro (third_chord (hk q hq).1) (And.intro (third_chord (hk q hq).2.1) (third_chord (hk q hq).2.2))
  have d1 : (true == false) = false := rfl
  have d2 : (false == true) = false := rfl
  by_cases h1 : (true, true) ∈ O <;> by_cases h2 : (true, false) ∈ O <;> by_cases h3 : (false, true) ∈ O <;>
    by_cases h4 : (false, false) ∈ O <;> simp only [h1, h2, h3, h4, d1, d2, ite_true, ite_false] <;>
    (try have b1 := b _ h1) <;> (try have b2 := b _ h2) <;> (try have b3 := b _ h3) <;> (try have b4 := b _ h4) <;>
    simp only [beq_self_eq_true, d1, d2] at * <;> linarith

lemma cost11 : Cost 11 0.023262 0.0005652 := by
  intro k O s hk hs hs'
  have e1 : ∑ q ∈ O, (third (k (0, q.1 == q.2)) + third (k (1, q.1)) + third (k (2, q.2))) =
      ∑ q : Bool × Bool, if q ∈ O then third (k (0, q.1 == q.2)) + third (k (1, q.1)) + third (k (2, q.2)) else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext q; simp
  have e2 : (O.card : ℝ) = ∑ q : Bool × Bool, if q ∈ O then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext q; simp
  have hs1 : (∑ j, (k j : ℝ)) ≤ s := by exact_mod_cast hs
  have hs2 : (s:ℝ) ≤ 11 := by exact_mod_cast hs'
  have nn : ∀ j, (0:ℝ) ≤ k j := fun j => (k j).cast_nonneg
  have n1 := nn (0, true); have n2 := nn (0, false); have n3 := nn (1, true); have n4 := nn (1, false)
  have n5 := nn (2, true); have n6 := nn (2, false)
  have s0 : (0:ℝ) ≤ s := s.cast_nonneg
  rw [e1, e2]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, beq_self_eq_true] at hs1 ⊢
  have b : ∀ q ∈ O, _ := fun q hq => And.intro (third_chord (hk q hq).1) (And.intro (third_chord (hk q hq).2.1) (third_chord (hk q hq).2.2))
  have d1 : (true == false) = false := rfl
  have d2 : (false == true) = false := rfl
  by_cases h1 : (true, true) ∈ O <;> by_cases h2 : (true, false) ∈ O <;> by_cases h3 : (false, true) ∈ O <;>
    by_cases h4 : (false, false) ∈ O <;> simp only [h1, h2, h3, h4, d1, d2, ite_true, ite_false] <;>
    (try have b1 := b _ h1) <;> (try have b2 := b _ h2) <;> (try have b3 := b _ h3) <;> (try have b4 := b _ h4) <;>
    simp only [beq_self_eq_true, d1, d2] at * <;> linarith

lemma cost12 : Cost 12 0.024279 0.0004648 := by
  intro k O s hk hs hs'
  have e1 : ∑ q ∈ O, (third (k (0, q.1 == q.2)) + third (k (1, q.1)) + third (k (2, q.2))) =
      ∑ q : Bool × Bool, if q ∈ O then third (k (0, q.1 == q.2)) + third (k (1, q.1)) + third (k (2, q.2)) else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext q; simp
  have e2 : (O.card : ℝ) = ∑ q : Bool × Bool, if q ∈ O then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext q; simp
  have hs1 : (∑ j, (k j : ℝ)) ≤ s := by exact_mod_cast hs
  have hs2 : (s:ℝ) ≤ 12 := by exact_mod_cast hs'
  have nn : ∀ j, (0:ℝ) ≤ k j := fun j => (k j).cast_nonneg
  have n1 := nn (0, true); have n2 := nn (0, false); have n3 := nn (1, true); have n4 := nn (1, false)
  have n5 := nn (2, true); have n6 := nn (2, false)
  have s0 : (0:ℝ) ≤ s := s.cast_nonneg
  rw [e1, e2]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, beq_self_eq_true] at hs1 ⊢
  have b : ∀ q ∈ O, _ := fun q hq => And.intro (third_chord (hk q hq).1) (And.intro (third_chord (hk q hq).2.1) (third_chord (hk q hq).2.2))
  have d1 : (true == false) = false := rfl
  have d2 : (false == true) = false := rfl
  by_cases h1 : (true, true) ∈ O <;> by_cases h2 : (true, false) ∈ O <;> by_cases h3 : (false, true) ∈ O <;>
    by_cases h4 : (false, false) ∈ O <;> simp only [h1, h2, h3, h4, d1, d2, ite_true, ite_false] <;>
    (try have b1 := b _ h1) <;> (try have b2 := b _ h2) <;> (try have b3 := b _ h3) <;> (try have b4 := b _ h4) <;>
    simp only [beq_self_eq_true, d1, d2] at * <;> linarith

end OverlapIslands
