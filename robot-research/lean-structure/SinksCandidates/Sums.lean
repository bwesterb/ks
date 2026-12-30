import SinksCandidates.Save

/-!
# The inequalities (1), (2) and the two families of section 4

(1) is `1373314 ·` (2) of 046 `+ 71000 ·` (2), divided by `3148314`; the ends `M` of extra pairs at centres cancel.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace SinksCandidates

open Classical TriangleRules ReflectedRepairs
open NoFourfold (Covered Shared through)
open FlatBudget
open SharedOnce (numEnds room most)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma ends_sum : (numEnds G T : ℝ) = ∑ v with Shared T v, (ex G T v : ℝ) := by
  unfold numEnds; push_cast
  exact Finset.sum_congr rfl fun v _ => by rw [← SharedOnce.card_ext]; rfl

/-- `∑ m` over the private rays. -/
lemma private_sum : ∑ v ∈ priv T, (ex G T v : ℝ) = 2 * numExtra G T - numEnds G T := by
  rw [ends_sum]; linarith [sum_ex (G := G) (T := T)]

lemma sum_payJ : ∑ v ∈ priv T, payJ (ex G T v) =
    25 * (145450 * (2 * numExtra G T - numEnds G T) - 2540 * surplus G T) - 1207000 * pOne G T := by
  rw [← private_sum]
  unfold payJ pOne surplus
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast; ring

lemma sum_vv : ∑ v ∈ priv T, (vv (ex G T v) : ℝ) = 155524 * (2 * numExtra G T - numEnds G T) - 129284 * surplus G T := by
  rw [← private_sum, Finset.sum_congr rfl fun v _ => vv_lin _, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold surplus; push_cast; rfl

/-- `p₁ = 2p + H - 2E + M`. -/
lemma pOne_eq : (pOne G T : ℝ) = 2 * pActive G T + surplus G T - (2 * numExtra G T - numEnds G T) := by
  rw [← private_sum]
  unfold pOne pActive surplus
  have h1 : (((priv T).filter fun v => ex G T v = 1).card : ℝ) = ∑ v ∈ priv T, if ex G T v = 1 then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (((priv T).filter fun v => 1 ≤ ex G T v).card : ℝ) = ∑ v ∈ priv T, if 1 ≤ ex G T v then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2]; push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases Nat.lt_or_ge (ex G T v) 2 with h | h
  · have : ex G T v = 0 ∨ ex G T v = 1 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.cast_sub h]; push_cast; ring

omit [Fintype V] in
/-- Types for all centres at once. -/
lemma types (hF : Flat T) : ∃ a b : V → ℕ, ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v := by
  have ty : ∀ v, ∃ p : ℕ × ℕ, Shared T v → OfType T v p.1 p.2 ∧ p.2 ≤ p.1 := fun v => by
    by_cases h : Shared T v
    · obtain ⟨a, b, h⟩ := exists_type hF h; exact ⟨(a, b), fun _ => h⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose p hp using ty
  exact ⟨fun v => (p v).1, fun v => (p v).2, hp⟩

omit [Fintype V] in
lemma most_eq {v : V} {a b : ℕ} (h : OfType T v a b) (hab : b ≤ a) : most T v = a := by
  obtain ⟨s, t, hst, h, rfl, rfl⟩ := h
  have sh : Shared T v := shared_iff.2 (by rw [h, Finset.card_pair hst])
  have hs : s ∈ through T v := by rw [h]; simp
  have ht : t ∈ through T v := by rw [h]; simp
  change (mt T t v).card ≤ (mt T s v).card at hab
  show _ = (mt T s v).card
  unfold most
  rw [h, Finset.sup_insert, Finset.sup_singleton, ← card_mt hs sh, ← card_mt ht sh]
  exact sup_eq_left.2 hab

section
variable (hT : ∀ t ∈ T, G.IsNClique 3 t) {a b : V → ℕ} (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v)
include hab

/-- `∑ (i + j) = 2W`. -/
lemma sum_types : ∑ v with Shared T v, ((a v : ℝ) + b v) = 2 * numPairs T := by
  have : (∑ v with Shared T v, (Z T v : ℝ)) = 2 * numPairs T := by exact_mod_cast sum_Z (T := T)
  rw [← this]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Z_eq (hab v (Finset.mem_filter.1 hv).2).1]; push_cast; rfl

lemma sum_slack : ∑ v with Shared T v, (slack (a v) (b v) : ℝ) = 13 * cen T 0 0 + 7 * cen T 1 0 + 10992 * cen T 1 1 := by
  rw [cen_sum _ _ hab le_rfl, cen_sum _ _ hab zero_le_one, cen_sum _ _ hab le_rfl, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  generalize a v = i
  generalize b v = j
  unfold slack; split <;> (try split_ifs) <;> simp_all

include hT

lemma sum_room : ∑ v with Shared T v, (2 - (a v : ℝ)) = room T := by
  unfold room; push_cast
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := hab v (Finset.mem_filter.1 hv).2
  rw [most_eq h1 h2, Nat.cast_sub (type_le hT h1).1]; norm_num

/-- `∑ U⁺ ≤ A M + Q`, with `Q = 311048 W + 79420 L - 13 c₀₀ - 7 c₁₀ - 10992 c₁₁`. -/
lemma sum_uplus : ∑ v with Shared T v, (uplus (a v) (b v) (ex G T v) : ℝ) ≤ 155524 * numEnds G T + 311048 * numPairs T +
    79420 * room T - 13 * cen T 0 0 - 7 * cen T 1 0 - 10992 * cen T 1 1 := by
  have h := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) =>
    show (uplus (a v) (b v) (ex G T v) : ℝ) ≤ 155524 * ex G T v + 155524 * ((a v : ℝ) + b v) + 79420 * (2 - a v) - slack (a v) (b v) by
      have := centre_one (m := ex G T v) (type_le hT (hab v (Finset.mem_filter.1 hv).2).1).1 (hab v (Finset.mem_filter.1 hv).2).2
      linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_types hab, sum_room hT hab, sum_slack hab, ← ends_sum] at h
  linarith

end

/-- **(2)**, with `o` the number of odd rings and `46429`. -/
theorem joint_rings (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (a b : V → ℕ)
    (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) :
    25 * 10 ^ 7 + 25 * 145450 * numEnds G T + 25 * 2540 * surplus G T + 25 * 48280 * pOne G T ≤
      25 * 145450 * (2 * numExtra G T) +
      ∑ v with Shared T v, (17 * uplus (a v) (b v) (ex G T v) + 8 * (446582 * ex G T v + 122963 * (a v + b v))) +
      25 * 46429 * (OddCycles.oddRings T).card := by
  have h := joint_real hx hT hF unc a b hab
  rw [sum_payJ] at h
  have : (25 * 10 ^ 7 + 25 * 145450 * numEnds G T + 25 * 2540 * surplus G T + 25 * 48280 * pOne G T : ℝ) ≤
      25 * 145450 * (2 * numExtra G T) +
      ∑ v with Shared T v, (17 * (uplus (a v) (b v) (ex G T v) : ℝ) + 8 * (446582 * ex G T v + 122963 * (a v + b v))) +
      25 * 46429 * (OddCycles.oddRings T).card := by linarith
  exact_mod_cast this

/-- **Inequality (2).** -/
theorem joint_inequality : JointInequality := fun x G T hx hT hF unc a b hab => by
  have := joint_rings hx hT hF unc a b hab
  have := OddCycles.rings_le_cycles (T := T)
  omega

/-- **Inequality (1)**, with what is proved. -/
theorem main_sharper : MainInequalitySharper := by
  intro V _ x G T hx hT hF unc
  obtain ⟨a, b, hab⟩ := types hF
  have h1 := local_real two_centre_bounds reflection_estimates (pos_of hx) hT (linear_of_embedding hx hT) unc a b hab
  have h2 := joint_real hx hT hF unc a b hab
  have u := sum_uplus (G := G) hT hab
  have z := sum_types hab
  rw [sum_pay, sum_vv] at h1
  rw [sum_payJ] at h2
  have e : ∑ v with Shared T v, (17 * (uplus (a v) (b v) (ex G T v) : ℝ) + 8 * (446582 * ex G T v + 122963 * (a v + b v))) =
      17 * ∑ v with Shared T v, (uplus (a v) (b v) (ex G T v) : ℝ) + 8 * (446582 * numEnds G T + 122963 * (2 * numPairs T)) := by
    rw [← z, ends_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e] at h2
  rw [pOne_eq] at h1 h2
  have q1 : (0:ℝ) ≤ numExtra G T := Nat.cast_nonneg _
  have q2 : (0:ℝ) ≤ numPairs T := Nat.cast_nonneg _
  have q3 : (0:ℝ) ≤ room T := Nat.cast_nonneg _
  have q4 : (0:ℝ) ≤ (OddCycles.oddRings T).card := Nat.cast_nonneg _
  have q5 : (0:ℝ) ≤ pActive G T := Nat.cast_nonneg _
  have q6 : (0:ℝ) ≤ surplus G T := Nat.cast_nonneg _
  have q7 : (0:ℝ) ≤ cen T 0 0 := Nat.cast_nonneg _
  have q8 : (0:ℝ) ≤ cen T 1 0 := Nat.cast_nonneg _
  have q9 : (0:ℝ) ≤ cen T 1 1 := Nat.cast_nonneg _
  have : (10 ^ 7 + 116381 * pActive G T + 116017 * surplus G T + 10 * cen T 0 0 + 5 * cen T 1 0 + 9008 * cen T 1 1 : ℝ) ≤
      416070 * numExtra G T + 299300 * numPairs T + 65092 * room T + 26177 * (OddCycles.oddRings T).card := by linarith
  exact_mod_cast this

/-- **Inequality (1).** -/
theorem main_inequality : MainInequality := fun x G T hx hT hF unc => by
  have := main_sharper x G T hx hT hF unc
  have := OddCycles.rings_le_cycles (T := T)
  omega

/-! ### Section 4 -/

lemma payF {t : ℝ} (h0 : -129284 ≤ t) (h1 : t ≤ 71000) {m : ℕ} (hm : 1 ≤ m) : pay m ≤ (155524 + t) * m - 2 * t := by
  unfold pay
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    norm_num [vv]; linarith
  · rw [ite_eq_right (by omega), vv_lin, Nat.cast_sub h]
    have : (2:ℝ) ≤ m := by exact_mod_cast h
    push_cast; nlinarith

lemma payJF {t : ℝ} (h0 : -2540 ≤ t) (h1 : t ≤ 48280) {m : ℕ} (hm : 1 ≤ m) : payJ m ≤ 25 * ((145450 + t) * m - 2 * t) := by
  unfold payJ
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    norm_num; linarith
  · rw [ite_eq_right (by omega), Nat.cast_sub h]
    have : (2:ℝ) ≤ m := by exact_mod_cast h
    push_cast; nlinarith

/-- `∑ K_ij(r) = Q(r)`. -/
lemma sum_kk (hT : ∀ t ∈ T, G.IsNClique 3 t) {a b : V → ℕ} (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) (r : ℝ) :
    ∑ v with Shared T v, kk r (a v) (b v) = qq T r := by
  unfold qq
  rw [cen_sum _ _ hab le_rfl, cen_sum _ _ hab zero_le_one, cen_sum _ _ hab le_rfl, cen_sum _ _ hab (Nat.zero_le 2),
    cen_sum _ _ hab one_le_two, cen_sum _ _ hab le_rfl]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨t1, t2⟩ := hab v (Finset.mem_filter.1 hv).2
  have t3 := (type_le hT t1).1
  generalize a v = i at *
  generalize b v = j at *
  interval_cases i <;> interval_cases j <;> simp

/-- **The two families of section 4.** -/
theorem search_inequalities : SearchInequalities := by
  intro V _ x G T hx hT hF unc hc r r0 r1
  obtain ⟨a, b, hab⟩ := types hF
  have h1 := local_real two_centre_bounds reflection_estimates (pos_of hx) hT (linear_of_embedding hx hT) unc a b hab
  have h2 := joint_real hx hT hF unc a b hab
  have u := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) =>
    centre_crit r0 r1 (m := ex G T v) (type_le hT (hab v (Finset.mem_filter.1 hv).2).1).1
      (hab v (Finset.mem_filter.1 hv).2).2 fun e => centre_pos hT unc hc
        (by have := (hab v (Finset.mem_filter.1 hv).2).1; rwa [e.1, e.2] at this)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_kk hT hab, ← ends_sum] at u
  have z := sum_types hab
  have e : ∑ v with Shared T v, (17 * (uplus (a v) (b v) (ex G T v) : ℝ) + 8 * (446582 * ex G T v + 122963 * (a v + b v))) =
      17 * ∑ v with Shared T v, (uplus (a v) (b v) (ex G T v) : ℝ) + 8 * (446582 * numEnds G T + 122963 * (2 * numPairs T)) := by
    rw [← z, ends_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e] at h2
  constructor
  · intro t t0 t1
    have s := Finset.sum_le_sum fun v (hv : v ∈ priv T) => payF t0 t1 (private_pos unc hc (mem_priv.1 hv))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, private_sum] at s
    linarith
  · intro t t0 t1
    have s := Finset.sum_le_sum fun v (hv : v ∈ priv T) => payJF t0 t1 (private_pos unc hc (mem_priv.1 hv))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, private_sum] at s
    have o : ((OddCycles.oddRings T).card : ℝ) ≤ (OddCycles.oddCycles T).card := by exact_mod_cast OddCycles.rings_le_cycles (T := T)
    have o0 : (0:ℝ) ≤ (OddCycles.oddRings T).card := Nat.cast_nonneg _
    linarith

end SinksCandidates
