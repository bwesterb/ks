import ForcedTwentyEight.Sep
import ForcedTwentyEight.Terminal
import VirtualContact.TwentySeven

/-!
# 28 rays: the count (057e, section 4)

Units: twice the mass, so one ordered pair of bases is `52480`.
-/

set_option linter.unusedSectionVars false

open scoped InnerProductSpace
open Classical TriangleRules

namespace ForcedTwentyEight

open Exchange Cutting
open FlatBudget
open VirtualContact
open VirtualContact.Pair
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass ex)
open HighMultiplicity (mult zz occ mates mem_mates card_mates)

variable {V : Type} [Fintype V] {T : Finset (Finset V)} {x : V → E} {a b : V}

/-- What extra right angles between shared rays use besides. -/
noncomputable def besides (x : V → E) (T : Finset (Finset V)) : ℤ := ∑ v, ∑ u ∈ ext (orthGraph x) T v, ((mult T v : ℤ) - 1) * (mult T u - 1)

lemma terms_nonneg (S : Pair x T a b) (v u : V) : 0 ≤ ((mult T v : ℤ) - 1) * (mult T u - 1) := by
  have h1 : (1:ℤ) ≤ mult T v := by exact_mod_cast S.one_le v
  have h2 : (1:ℤ) ≤ mult T u := by exact_mod_cast S.one_le u
  exact mul_nonneg (by linarith) (by linarith)

lemma besides_nonneg (S : Pair x T a b) : 0 ≤ besides x T := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => terms_nonneg S v u

/-- Two shared rays at a right angle in no common base. -/
lemma two_besides (S : Pair x T a b) {c d : V} (hc : mult T c = 2) (hd : mult T d = 2) (h : (orthGraph x).Adj c d) (sep : ∀ t ∈ T, ¬(c ∈ t ∧ d ∈ t)) :
    2 ≤ besides x T := by
  have one : ∀ {c d : V}, mult T c = 2 → mult T d = 2 → (orthGraph x).Adj c d → (∀ t ∈ T, ¬(c ∈ t ∧ d ∈ t)) →
      1 ≤ ∑ u ∈ ext (orthGraph x) T c, ((mult T c : ℤ) - 1) * (mult T u - 1) := fun {c d} hc hd h sep => by
    have m : d ∈ ext (orthGraph x) T c := mem_ext.2 ⟨⟨h, fun t ht h1 h2 => sep t ht ⟨h1, h2⟩⟩, S.cov _, S.cov _⟩
    refine le_trans ?_ (Finset.single_le_sum (fun u _ => terms_nonneg S c u) m)
    rw [hc, hd]; norm_num
  have h1 := one hc hd h sep
  have h2 := one hd hc h.symm fun t ht k => sep t ht ⟨k.2, k.1⟩
  unfold besides
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({c, d} : Finset V)) (f := fun v => ∑ u ∈ ext (orthGraph x) T v, ((mult T v : ℤ) - 1) * (mult T u - 1))
    fun v _ _ => Finset.sum_nonneg fun u _ => terms_nonneg S v u
  rw [Finset.sum_pair h.ne] at this
  linarith

lemma sum_missing (S : Pair x T a b) : ∑ v, use x T v + besides x T + (missing x T).card ≤ 90 := by
  have := budget_missing S.rays S.base S.lin
  unfold use besides
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [S.ten] at this; norm_num at this ⊢; linarith

/-- **The sum**, for any prices `f` of the shared rays. -/
theorem total (S : Pair x T a b) (f : V → ℤ) (hf : ∀ v, Shared T v → 2 * ch x T a b v ≤ ((f v + 52480 * use x T v : ℤ) : ℝ)) :
    (20000000 : ℤ) ≤ ∑ v with Shared T v, f v + 517136 * (Fintype.card V - h T) + 476164 * (2 - ∑ v with Shared T v, te a b v)
      + 52480 * (90 - besides x T - (missing x T).card) := by
  have a1 := S.sum_ch
  rw [Pair.split (T := T)] at a1
  have a2 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) => hf v (Finset.mem_filter.1 hv).2
  have a3 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter fun v => ¬Shared T v) => S.ch_priv (Finset.mem_filter.1 hv).2
  rw [← Finset.mul_sum, ← Int.cast_sum] at a2 a3
  have a4 : ((20000000 : ℤ) : ℝ) ≤ ((∑ v with Shared T v, (f v + 52480 * use x T v) +
      ∑ v with ¬Shared T v, (517136 + 476164 * te a b v + 52480 * use x T v) : ℤ) : ℝ) := by
    rw [Int.cast_add]; push_cast at a2 a3 ⊢; linarith
  have a5 := Int.cast_le.1 a4
  refine a5.trans ?_
  have b1 := Finset.sum_filter_add_sum_filter_not Finset.univ (Shared T) fun v => te a b v
  have b2 := Finset.sum_filter_add_sum_filter_not Finset.univ (Shared T) fun v => use x T v
  rw [S.sum_te] at b1
  have b3 := sum_missing S
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [card_priv]
  linarith

/-- A shared ray that is no terminal. -/
lemma other_le (S : Pair x T a b) {v : V} (hv : Shared T v) (ht : ¬(v = a ∨ v = b)) :
    2 * ch x T a b v ≤ ((U2 (mult T v) (occ T 2 v) (occ T 3 v) (ex (orthGraph x) T v) : ℤ) : ℝ) ∧
      use x T v = bud (mult T v) (occ T 2 v + 2 * occ T 3 v) (ex (orthGraph x) T v) := by
  rw [ch_other ht]
  exact ⟨(lo_U2 S.pos S.base S.lin hv).trans (by push_cast; exact le_rfl), use_shared S.base hv⟩

lemma three_table : (List.range 31).all (fun m => decide (90 < bud 3 0 m ∨ (U2 3 0 0 m : ℤ) ≤ 361000 + 52480 * bud 3 0 m)) = true := by decide +kernel

/-- **One ray in three bases.** -/
theorem no_three (S : Pair x T a b) (hV : Fintype.card V = 28) {c : V} (hc : mult T c = 3) (only : ∀ v, Shared T v ↔ v = c) : False := by
  have sc : Shared T c := (only c).2 rfl
  have e : Finset.univ.filter (Shared T) = {c} := by ext v; simp [only v]
  have nt : ¬(c = a ∨ c = b) := by
    rintro (rfl | rfl)
    · have := S.twice.1; omega
    · have := S.twice.2; omega
  have z : zz T c = 0 := by
    rw [← card_mates S.lin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨t, -, -, -, h3, h4⟩ := mem_mates.1 hu
    exact h3 ((only u).1 h4)
  have z' := (HighMultiplicity.zz_eq S.base sc).1
  obtain ⟨p1, p2⟩ := other_le S sc nt
  have o2 : occ T 2 c = 0 := by omega
  have o3 : occ T 3 c = 0 := by omega
  rw [hc, o2, o3] at p1 p2
  have u90 := S.use_le c
  rw [p2] at u90
  have m30 : ex (orthGraph x) T c < 31 := by unfold bud at u90; push_cast at u90; omega
  have k := List.all_eq_true.1 three_table _ (List.mem_range.2 m30)
  rw [decide_eq_true_eq] at k
  have k := k.resolve_left (not_lt.2 u90)
  have t := total S (fun _ => 361000) fun v hv => by
    obtain rfl := (only v).1 hv
    rw [p2]; exact p1.trans (Int.cast_le.2 k)
  have h1 : h T = 1 := by unfold Pair.h; rw [e]; simp
  have := besides_nonneg S
  have te0 : te a b c = 0 := ite_eq_right nt
  rw [e, Finset.sum_singleton, Finset.sum_singleton, te0, h1, hV] at t
  push_cast at t; linarith

/-- **What 28 rays leave**: one ray in three bases, or two rays in two. -/
theorem shapes (S : Pair x T a b) (hV : Fintype.card V = 28) : (∃ c, mult T c = 3 ∧ ∀ v, Shared T v ↔ v = c) ∨
    ∃ c d, c ≠ d ∧ mult T c = 2 ∧ mult T d = 2 ∧ ∀ v, Shared T v ↔ v = c ∨ v = d := by
  have s := S.sum_excess
  rw [hV] at s
  have ge : ∀ v ∈ Finset.univ.filter (Shared T), (1:ℤ) ≤ (mult T v : ℤ) - 1 := fun v hv => by
    have : (2:ℤ) ≤ mult T v := by exact_mod_cast NoFourfold.shared_iff.1 (Finset.mem_filter.1 hv).2
    linarith
  have h1 := Finset.sum_le_sum ge
  rw [s, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : (Finset.univ.filter (Shared T)).card ≤ 2 := by push_cast at h1; omega
  have mem : ∀ v, Shared T v ↔ v ∈ Finset.univ.filter (Shared T) := fun v => by simp
  interval_cases hh : (Finset.univ.filter (Shared T)).card
  · rw [Finset.card_eq_zero.1 hh] at s; norm_num at s
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hh
    rw [hc, Finset.sum_singleton] at s
    exact Or.inl ⟨c, by push_cast at s; omega, fun v => by rw [mem, hc]; simp⟩
  · obtain ⟨c, d, hne, hc⟩ := Finset.card_eq_two.1 hh
    have gc := ge c (by rw [hc]; simp)
    have gd := ge d (by rw [hc]; simp)
    rw [hc, Finset.sum_pair hne] at s
    exact Or.inr ⟨c, d, hne, by push_cast at s; omega, by push_cast at s; omega, fun v => by rw [mem, hc]; simp⟩

end ForcedTwentyEight
