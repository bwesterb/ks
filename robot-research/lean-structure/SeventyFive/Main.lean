import SeventyFive.Statement
import SeventyFive.Sums
import SeventyTwo.Main

/-!
# From arrangements to right angles (104d, section 5)
-/

open Finset TriangleRules SeventyTwo
open scoped InnerProductSpace
open Classical

namespace SeventyFive

/-- The sum over the vertices, every vertex counted together with its antipode. -/
theorem six {L : Type} [Fintype L] [DecidableEq L] (A : Arr L) (S : Sep A) (H : A.Heavy2) :
    ∑ v ∈ Hv A, (wt (zer v).card + 168 * ((zer v).card : ℤ) - 540) ≤
      22 * ((Fintype.card L : ℤ) * (Fintype.card L - 1)) - 500 := by
  have h := arrangement S H
  have h1 := pairs_count A
  have e : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℤ) = k * (k - 1) := by
    intro k; cases k <;> simp
  have h2 : (∑ v ∈ A.V, ((zer v).card : ℤ) * ((zer v).card - 1)) =
      2 * ((Fintype.card L : ℤ) * (Fintype.card L - 1)) := by
    rw [← e, ← sum_congr rfl fun v _ => e _]; exact_mod_cast h1
  rw [← sum_filter_add_sum_filter_not A.V (fun v => Arr.Od v)] at h2
  have h3 : (∑ v ∈ A.V.filter (fun v => Arr.Od v), ((zer v).card : ℤ) * ((zer v).card - 1)) =
      2 * A.nt := by
    rw [Arr.nt, sum_congr rfl fun v hv => ?_, sum_const, nsmul_eq_mul, mul_comm]
    have := (mem_filter.1 hv).2
    unfold Arr.Od at this; rw [this]; norm_num
  have h4 : ∑ v ∈ Hv A, (wt (zer v).card + 168 * ((zer v).card : ℤ) - 540) =
      11 * ∑ v ∈ Hv A, ((zer v).card : ℤ) * ((zer v).card - 1) + 2 * ∑ v ∈ Hv A, (29 * ((zer v).card : ℤ) - 105 -
        5 * (if (zer v).card = 4 then 1 else 0) - 10 * (if (zer v).card = 3 then 1 else 0)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by unfold wt; ring
  have h2' : (∑ v ∈ A.V.filter (fun v => Arr.Od v), ((zer v).card : ℤ) * ((zer v).card - 1)) +
      ∑ v ∈ Hv A, ((zer v).card : ℤ) * ((zer v).card - 1) = 2 * ((Fintype.card L : ℤ) * (Fintype.card L - 1)) := h2
  rw [h4]; linarith

theorem wt_nonneg (d : ℕ) : 0 ≤ wt d := by
  unfold wt
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ 6 ≤ d) with rfl | rfl | rfl | rfl | rfl | rfl | h
  any_goals norm_num
  have h' : (6 : ℤ) ≤ d := by exact_mod_cast h
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  nlinarith

variable {V : Type} [Fintype V] {x : V → E}

theorem weightedBound : WeightedBound := by
  intro V _ _ x h h3
  have h6 := six (arr (good h h3)) (sep (good h h3)) (heavy h h3)
  set A := arr (good h h3) with hA
  let p : V → Sg V := fun v => sg (co x) (co x v)
  have hpV : ∀ v, p v ∈ A.V := ray_vert h h3
  have hc : ∀ v, (zer (p v)).card = deg x v := card_zer_co h
  have i1 : Function.Injective p := fun v w e => ray_inj h h3 (by
    change zer (p v) = zer (p w); rw [e])
  have i2 : Function.Injective fun v => -p v := fun v w e => i1 (neg_injective e)
  have hdis : Disjoint (univ.image p) (univ.image fun v => -p v) := by
    rw [disjoint_left]; intro s hs ht
    obtain ⟨v, -, rfl⟩ := mem_image.1 hs
    obtain ⟨w, -, e⟩ := mem_image.1 ht
    have hwv : w = v := ray_inj h h3 (by
      change zer (p w) = zer (p v); rw [← e, zer_neg])
    subst hwv
    obtain ⟨k, hk⟩ := A.V_ne _ (hpV w)
    exact neg_ne hk (congrFun e k)
  have hsub : univ.image p ∪ univ.image (fun v => -p v) ⊆ Hv A := by
    intro s hs
    rcases mem_union.1 hs with hs | hs <;> obtain ⟨v, -, rfl⟩ := mem_image.1 hs
    · refine mem_filter.2 ⟨hpV v, ?_⟩
      have := h3 v; rw [← hc] at this; unfold Arr.Od; omega
    · refine mem_filter.2 ⟨A.V_neg _ (hpV v), ?_⟩
      have := h3 v; rw [← hc] at this; unfold Arr.Od; rw [zer_neg]; omega
  have hle := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun v => wt (zer v).card + 168 * ((zer v).card : ℤ) - 540) fun v hv _ => by
      have h2 := A.V_two v (mem_filter.1 hv).1
      have := (mem_filter.1 hv).2
      unfold Arr.Od at this
      have w := wt_nonneg (zer v).card
      rcases (by omega : (zer v).card = 3 ∨ 4 ≤ (zer v).card) with k | k
      · rw [k]; norm_num [wt]
      · have : (4 : ℤ) ≤ (zer v).card := by exact_mod_cast k
        linarith
  rw [sum_union hdis, sum_image fun a _ b _ e => i1 e, sum_image fun a _ b _ e => i2 e] at hle
  simp only [zer_neg, hc] at hle
  have hs : (∑ v, (deg x v : ℤ)) = 2 * angles x := by exact_mod_cast sum_deg
  have e : ∑ v, (wt (deg x v) + 168 * (deg x v : ℤ) - 540) = ∑ v, wt (deg x v) + 168 * ∑ v, (deg x v : ℤ)
      - 540 * Fintype.card V := by
    rw [mul_sum, show (540 : ℤ) * Fintype.card V = ∑ _v : V, (540 : ℤ) by
      simp [mul_comm], ← sum_add_distrib, ← sum_sub_distrib]
  rw [e, hs] at hle
  linarith

/-- The bound holds from one ray on. -/
theorem bound_pos (V : Type) [Fintype V] (x : V → E) (h : Rays x) (hn : 1 ≤ Fintype.card V) :
    (336 * angles x : ℤ) ≤ 11 * (Fintype.card V : ℤ) ^ 2 + 529 * Fintype.card V - 250 := by
  induction hk : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ k ih =>
    by_cases h7 : k ≤ 7
    · have hc := cauchy h
      rw [hk] at hc hn
      have hm : (0 : ℤ) ≤ angles x := by positivity
      generalize (angles x : ℤ) = m at hc hm ⊢
      interval_cases k <;> push_cast at hc ⊢ <;> nlinarith
    · by_cases h3 : ∀ v, 3 ≤ deg x v
      · have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
        have hw := weightedBound V x h h3
        have : (0 : ℤ) ≤ ∑ v, wt (deg x v) := sum_nonneg fun v _ => wt_nonneg _
        rw [hk] at hw; linarith
      · push Not at h3
        obtain ⟨v, hv⟩ := h3
        have hcard : Fintype.card ({v}ᶜ : Set V) = k - 1 := by
          rw [Fintype.card_compl_set, hk]; simp
        have := ih (k - 1) (by omega) ({v}ᶜ : Set V) (fun w => x w)
          ⟨fun w => h.ne_zero w, fun a b hab => h.not_parallel a b fun e => hab (Subtype.ext e)⟩
          (by omega) hcard
        have hd := drop (x := x) v
        have hk1 : ((k - 1 : ℕ) : ℤ) = k - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
        rw [hk1] at this
        have hd' : (angles x : ℤ) ≤ angles (fun w : ({v}ᶜ : Set V) => x w) + 2 := by
          exact_mod_cast hd.trans (by omega)
        have h8 : (8 : ℤ) ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
        nlinarith

theorem bound : Bound := fun V _ x h hn => bound_pos V x h (by omega)

/-- The table of 104d. -/
theorem table : AtMost 26 62 ∧ AtMost 27 65 ∧ AtMost 28 69 ∧ AtMost 29 72 ∧ AtMost 30 75 ∧
    AtMost 31 79 := by
  have key : ∀ n m : ℕ, 4 ≤ n → (11 * (n : ℤ) ^ 2 + 529 * n - 250 < 336 * (m + 1)) → AtMost n m := by
    intro n m hn hm V _ x h hc
    have := bound V x h (by omega)
    rw [hc] at this
    have : (angles x : ℤ) < m + 1 := by linarith
    exact_mod_cast Int.lt_add_one_iff.1 this
  refine ⟨key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_,
    key _ _ ?_ ?_⟩ <;> norm_num

end SeventyFive
