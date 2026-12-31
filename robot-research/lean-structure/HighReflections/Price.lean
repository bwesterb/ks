import HighReflections.Offer
import HighMultiplicity.Table

/-!
# The first inequality with the reflection savings, and prices

`C2 s L r b c m`: twice the cost of a shared ray with what it pays (`s = true`) or without (`s = false`).  `offer_raw` is inequality (1) with these costs,
`pO s L r b c` the largest value of `C2 - 2 (155524 + 71000 s) m`, and `offer_budget` the inequality with these prices, without the numbers `m`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace HighReflections

open TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule HighMultiplicity
open ReflectedRepairs (mass cm ex priv pay need Star pOne surplus vv us uu)

/-- The largest value of `C2 - 2 (155524 + 71000 s) m` for `m < k`, and a bound for `m ≥ 10`. -/
def topO (s : Bool) (L r b c : ℕ) : ℕ → ℤ
  | 0 => 2 * (116430 * r + 118508 * (10 + (b + 2 * c))) - 2 * sl s * 10 + sv s * most2 L r b
  | m + 1 => max (topO s L r b c m) (C2 s L r b c m - 2 * sl s * m)

/-- Twice the price of a type. -/
def pO (s : Bool) (L r b c : ℕ) : ℤ := if r = 2 then 2 * kN s b c + (if b = 1 ∧ c = 0 then sv s else 0) else topO s L r b c 10

lemma topO_ge (s : Bool) (L r b c : ℕ) {m k : ℕ} (h : m < k) : C2 s L r b c m - 2 * sl s * m ≤ topO s L r b c k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

lemma topO_zero (s : Bool) (L r b c k : ℕ) : topO s L r b c 0 ≤ topO s L r b c k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

/-- **The price of a type.** -/
theorem price_O (s : Bool) {L r b c m : ℕ} (hr : 2 ≤ r) (hbc : b + c ≤ r) (hm : r = 2 → b + 2 * c = 1 → 1 ≤ m) :
    C2 s L r b c m ≤ 2 * sl s * m + pO s L r b c := by
  unfold pO
  by_cases h : r = 2
  · rw [ite_eq_left h]
    subst h
    have p := price_two s hbc (hm rfl)
    have u : ((uu (jj b c) (b + 2 * c - jj b c) m : ℕ) : ℝ) ≤ (ReflectedRepairs.uplus (jj b c) (b + 2 * c - jj b c) m : ℕ) :=
      Nat.cast_le.2 (Nat.le_add_right _ _)
    unfold pN at p; rw [ite_eq_left rfl] at p
    have q : 2 * (uu (jj b c) (b + 2 * c - jj b c) m : ℤ) ≤ 2 * sl s * m + 2 * kN s b c := by
      have : 2 * ((uu (jj b c) (b + 2 * c - jj b c) m : ℕ) : ℝ) ≤ 2 * sl s * m + 2 * kN s b c := by push_cast at p ⊢; linarith
      exact_mod_cast this
    unfold C2; rw [ite_eq_left rfl]; linarith
  · rw [ite_eq_right h]
    rcases Nat.lt_or_ge m 10 with hm | hm
    · have := topO_ge s L r b c hm; omega
    · have h1 := topO_zero s L r b c 10
      have h2 := hN_le r (b + 2 * c) (jj b c) m
      have h3 := sl_ge s
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      have h4 : (155524 : ℤ) * k ≤ sl s * k := mul_le_mul_of_nonneg_right (by exact_mod_cast h3) (by positivity)
      have h2' : (hN r (b + 2 * c) (jj b c) (10 + k) : ℤ) ≤ 2 * (116430 * r + 118508 * (10 + k + (b + 2 * c))) := by exact_mod_cast h2
      have h5 : cond s (most2 L r b * share r b c (10 + k) (max 2 (most2 L r b))) 0 ≤ (sv s : ℤ) * most2 L r b := by
        cases s
        · simp [sv]
        · have := mul_le_mul_of_nonneg_left (share_le r b c (10 + k) (max 2 (most2 L r b))) (Nat.cast_nonneg (α := ℤ) (most2 L r b))
          simp only [sv, Bool.cond_true]; push_cast; linarith
      unfold C2; rw [ite_eq_right h]
      have z : topO s L r b c 0 = 2 * (116430 * r + 118508 * (10 + (b + 2 * c))) - 2 * sl s * 10 + sv s * most2 L r b := rfl
      rw [z] at h1
      push_cast
      linarith

section
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- What a shared ray costs, and pays. -/
lemma cost_two (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hA : Active G T) {v : V} (hv : Shared T v) :
    2 * (mass (Star G T x v) + ∑ s ∈ through T v, part G T x v s) ≤ C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) := by
  obtain ⟨e1, e2⟩ := type_of hT hv
  have h2 : 2 ≤ mult T v := shared_iff.1 hv
  unfold C2
  by_cases h : mult T v = 2
  · rw [ite_eq_left h]
    have := two_pays hx hT hL h (hA.2 v h)
    rw [e2, e1] at this
    have t : (2 * tenth (jj (occ T 2 v) (occ T 3 v)) (occ T 2 v + 2 * occ T 3 v - jj (occ T 2 v) (occ T 3 v)) : ℤ) ≤
        if occ T 2 v = 1 ∧ occ T 3 v = 0 then (sv true : ℤ) else 0 := by
      have hb := (zz_eq hT hv).2
      rw [h] at hb
      generalize occ T 2 v = b at *
      generalize occ T 3 v = c at *
      have : b ≤ 2 := by omega
      have : c ≤ 2 := by omega
      interval_cases b <;> interval_cases c <;> first | omega | norm_num [tenth, jj, sv]
    have t' : (2 * tenth (jj (occ T 2 v) (occ T 3 v)) (occ T 2 v + 2 * occ T 3 v - jj (occ T 2 v) (occ T 3 v)) : ℝ) ≤
        ((if occ T 2 v = 1 ∧ occ T 3 v = 0 then (sv true : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast t
    push_cast at t' ⊢
    linarith
  · rw [ite_eq_right h]
    have b1 := both_le hL hv
    have b2 := both_le_occ (T := T) v
    have b3 : both T v ≤ most2 (excess T) (mult T v) (occ T 2 v) := by unfold most2; omega
    have := high_offer (G := G) hx hT hL (v := v) (by omega) (le_max_left 2 (most2 (excess T) (mult T v) (occ T 2 v))) (b3.trans (le_max_right _ _))
    refine this.trans ?_
    simp only [Bool.cond_true]
    have s0 : (0:ℝ) ≤ share (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) (max 2 (most2 (excess T) (mult T v) (occ T 2 v))) := by
      exact_mod_cast share_nonneg _ _ _ _ _
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 b3) s0
    push_cast at this ⊢; linarith

/-- The raw cost of a shared ray. -/
lemma cost_raw (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V} (hv : Shared T v) (L : ℕ) :
    2 * mass (Lo G T x v) ≤ C2 false L (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) := by
  obtain ⟨e1, e2⟩ := type_of hT hv
  unfold C2
  split_ifs with h h'
  all_goals try
    obtain ⟨s, t, hst, e, f1, f2, hle⟩ := two_type h
    have tb := ReflectedRepairs.table ReflectedRepairs.two_centre_bounds hx hT hL hst e
    change mass _ ≤ ((us (cm T s v) (cm T t v) (ex G T v) : ℕ) : ℝ) at tb
    unfold us at tb
    rw [max_eq_left hle, min_eq_right hle, f1, f2, e2, e1] at tb
    norm_num [sv]; linarith
  have := lo_high cN_bound hx hT hL hv
  rw [high_cN, e1, e2] at this
  simp only [Bool.cond_false, add_zero]; push_cast; linarith

/-- **Inequality (1) with the reflection savings at the high rays**, twice. -/
theorem offer_raw (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hG : GraphUncolourable G T) (hA : Active G T)
    (s : Bool) : 2 * 10 ^ 7 + 2 * 129284 * (surplus G T : ℤ) + 2 * sv s * pOne G T ≤ 2 * 155524 * ∑ v ∈ priv T, (ex G T v : ℤ) +
      ∑ v with Shared T v, C2 s (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) := by
  have key : (2 * 10 ^ 7 + 2 * 129284 * (surplus G T : ℝ) + 2 * sv s * pOne G T : ℝ) ≤ 2 * 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, (C2 s (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℝ) := by
    cases s with
    | true =>
      have h := part_total hx hT hL hG (C := fun v => (C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) : ℝ) / 2) fun v hv => by
        have := cost_two hx hT hL hA hv; linarith
      rw [ReflectedRepairs.sum_pay, sum_vv, ← Finset.sum_div] at h
      norm_num [sv]; linarith
    | false =>
      have h := cover hx hT hG
      have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (Lo G T x v) := by unfold mass; rw [← Finset.mul_sum]; linarith
      rw [ReflectedRepairs.sum_split] at h1
      have p1 := Finset.sum_le_sum fun v (hv : v ∈ priv T) => ReflectedRepairs.lo_private hx hT hL (ReflectedRepairs.mem_priv.1 hv)
      have p2 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) => cost_raw hx hT hL (Finset.mem_filter.1 hv).2 (excess T)
      have p3 := sum_vv (G := G) (T := T)
      change _ ≤ ∑ v ∈ priv T, (vv (ex G T v) : ℝ) at p1
      rw [← Finset.mul_sum] at p2
      norm_num [sv]; linarith
  exact_mod_cast key

omit [Fintype V] in
lemma one_ray {m : ℕ} (h : 1 ≤ m) : m + (if m = 1 then 1 else 0) = 2 + (m - 2) := by split_ifs <;> omega

/-- `d + p₁ = 2p + H`. -/
lemma sum_priv_ex (hA : Active G T) : ∑ v ∈ priv T, ex G T v + pOne G T = 2 * (priv T).card + surplus G T := by
  have h := Finset.sum_congr rfl fun v (hv : v ∈ priv T) => one_ray (hA.1 v hv)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_comm] at h
  exact h

/-- **The inequality with prices.** -/
theorem offer_budget (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (hG : GraphUncolourable G T) (hA : Active G T)
    (s : Bool) : 2 * 10 ^ 7 + 4 * (sv s : ℤ) * (priv T).card ≤ 4 * sl s * numExtra G T +
      ∑ v with Shared T v, pO s (excess T) (mult T v) (occ T 2 v) (occ T 3 v) := by
  have h := offer_raw hx hT hL hG hA s
  have p := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) =>
    price_O s (L := excess T) (r := mult T v) (b := occ T 2 v) (c := occ T 3 v) (m := ex G T v) (shared_iff.1 (Finset.mem_filter.1 hv).2)
      (zz_eq hT (Finset.mem_filter.1 hv).2).2 (fun h h' => hA.2 v h (by rw [(type_of hT (Finset.mem_filter.1 hv).2).1]; exact h'))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at p
  have e : (∑ v ∈ priv T, (ex G T v : ℤ) + ∑ v with Shared T v, (ex G T v : ℤ)) = 2 * numExtra G T := by
    have := ReflectedRepairs.sum_ex (G := G) (T := T); exact_mod_cast this
  have q : (∑ v ∈ priv T, (ex G T v : ℤ) + pOne G T) = 2 * (priv T).card + surplus G T := by exact_mod_cast sum_priv_ex hA
  have H0 : (0:ℤ) ≤ surplus G T := Nat.cast_nonneg _
  have es : (sl s : ℤ) = 155524 + sv s := by unfold sl; push_cast; rfl
  have sv1 : (sv s : ℤ) = 0 ∨ (sv s : ℤ) = 71000 := by cases s <;> simp [sv]
  rw [es] at p ⊢
  rcases sv1 with g | g <;> rw [g] at h p ⊢ <;> linarith

end

end HighReflections
