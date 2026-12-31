import ModularRank.Statement
import EvenBases.High

/-!
# Section 2 of 057zzav: the density inequality

`star_ge`, `row_bound` (3), `density` (2) in the general form with a lower bound `μ` for all multiplicities; `card_add_five`: independent rows, so `t ≤ n - 5`.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace ModularRank

open EvenBases

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)} {μ : ℕ}

theorem mate_eq : mate T = mates T := rfl

/-- Entries of a weighted sum of rows, summed against any function. -/
theorem sum_rel {R : Type*} [CommRing R] (T : Finset (Finset V)) (c : Finset V → R) (g : V → R) :
    ∑ v ∈ used T, rel T c v * g v = ∑ t ∈ T, c t * ∑ v ∈ t, g v := by
  simp only [rel, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have e : (used T).filter (fun v => v ∈ t) = t := by
    ext v; rw [mem_filter, mem_used]; exact ⟨fun k => k.2, fun k => ⟨⟨t, ht, k⟩, k⟩⟩
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, e, mul_sum]

theorem rel_one (v : V) : rel T (fun _ => (1 : ℤ)) v = mult T v := by simp [rel, mult]

theorem rel_unused {R : Type*} [AddCommMonoid R] (c : Finset V → R) {v : V} (hv : v ∉ used T) : rel T c v = 0 := by
  unfold rel; rw [filter_eq_empty_iff.2 fun t ht k => hv (mem_used.2 ⟨t, ht, k⟩), sum_empty]

section
variable (h : Unit x T)
include h

/-- The other rays of the bases through `v`, base by base. -/
theorem sum_mates {R : Type*} [AddCommMonoid R] (v : V) (g : V → R) : ∑ y ∈ mates T v, g y = ∑ t ∈ T.filter (fun t => v ∈ t), ∑ y ∈ t.erase v, g y := by
  rw [mates, sum_biUnion]
  intro t ht t' ht' ne
  rw [mem_coe, mem_filter] at ht ht'
  refine disjoint_left.2 fun w hw hw' => ne ?_
  rw [mem_erase] at hw hw'
  exact h.eq_of ht.1 ht'.1 hw.1 hw.2 ht.2 hw'.2 ht'.2

theorem outer_mu (lo : ∀ v ∈ used T, μ ≤ mult T v) (one : 1 ≤ μ) (v : V) : (outer T v).card = 2 * (μ - 1) * mult T v + dsum μ T v := by
  rw [h.card_outer, dsum, mate_eq, sum_congr rfl fun y hy => (?_ : mult T y - 1 = (μ - 1) + exc μ T y), sum_add_distrib, sum_const, h.card_mates, smul_eq_mul]
  · ring
  · have := lo y (used_of_mate hy); unfold exc; omega

/-- **`n ≥ 1 + 6 r + 2 d`**; in general `n ≥ 1 + 2 r + 2 (2 (μ - 1) r + d)`. -/
theorem star_ge (lo : ∀ v ∈ used T, μ ≤ mult T v) (one : 1 ≤ μ) {v : V} (hv : v ∈ used T) :
    1 + 2 * mult T v + 2 * (2 * (μ - 1) * mult T v + dsum μ T v) ≤ (used T).card := by
  rw [← outer_mu h lo one]; exact h.card_star hv

theorem star_two (lo : ∀ v ∈ used T, 2 ≤ mult T v) {v : V} (hv : v ∈ used T) : 1 + 6 * mult T v + 2 * dsum 2 T v ≤ (used T).card := by
  have := star_ge h lo (by norm_num) hv; omega

/-- The quadratic form of `H = Σ s(z) P_z` at the ray `v`. -/
noncomputable def form (x : V → E) (T : Finset (Finset V)) (μ : ℕ) (v : V) : ℝ := ∑ z ∈ used T, (exc μ T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2

omit h in
theorem exc_cast (lo : ∀ v ∈ used T, μ ≤ mult T v) {v : V} (hv : v ∈ used T) : (exc μ T v : ℝ) = mult T v - μ := by
  unfold exc; rw [Nat.cast_sub (lo v hv)]

/-- **(3)**: `s(v) ≤ H(v) ≤ t - μ (1 + 2 (μ - 1) r + d)`. -/
theorem row_bound (lo : ∀ v ∈ used T, μ ≤ mult T v) (one : 1 ≤ μ) {v : V} (hv : v ∈ used T) :
    (exc μ T v : ℝ) ≤ form x T μ v ∧ form x T μ v ≤ T.card - μ * (1 + (2 * (μ - 1) * mult T v + dsum μ T v)) := by
  have self : ⟪x v, x v⟫_ℝ ^ 2 = 1 := by rw [real_inner_self_eq_norm_sq, h.one]; norm_num
  constructor
  · unfold form
    rw [← add_sum_erase _ _ hv, self, mul_one]
    exact le_add_of_nonneg_right (sum_nonneg fun z _ => by positivity)
  · have t := h.tight (h.one v)
    have e : form x T μ v = T.card - μ * ∑ z ∈ used T, ⟪x v, x z⟫_ℝ ^ 2 := by
      unfold form
      rw [← t, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun z hz => by rw [exc_cast lo hz]; ring
    have sub : insert v (ends T v) ⊆ used T := fun z hz => by
      rcases mem_insert.1 hz with rfl | hz
      · exact hv
      · obtain ⟨t, ht, k⟩ := mem_biUnion.1 hz; exact mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩
    have low : 1 + ((outer T v).card : ℝ) ≤ ∑ z ∈ used T, ⟪x v, x z⟫_ℝ ^ 2 := by
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub fun z _ _ => sq_nonneg _)
      rw [sum_insert fun k => (h.ends_adj k).1 rfl, self, h.sum_ends]
    have oc : ((outer T v).card : ℝ) = 2 * (μ - 1) * mult T v + dsum μ T v := by
      rw [outer_mu h lo one]; push_cast [Nat.cast_sub one]; ring
    rw [e, ← oc]
    have := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) μ)
    linarith

/-- In particular `t ≥ 5 r + 2 d`. -/
theorem card_ge (lo : ∀ v ∈ used T, 2 ≤ mult T v) {v : V} (hv : v ∈ used T) : 5 * mult T v + 2 * dsum 2 T v ≤ T.card := by
  have := row_bound h lo (by norm_num) hv
  have r := this.1.trans this.2
  rw [exc_cast lo hv] at r
  have : (5 * mult T v + 2 * dsum 2 T v : ℝ) ≤ T.card := by push_cast at r ⊢; linarith
  exact_mod_cast this

/-- Equality `r + 2 w = t` (`w` outer bases): the star of `v` contains all rays (the argument of M413, for all multiplicities at least two). -/
theorem eq_card (lo : ∀ v ∈ used T, 2 ≤ mult T v) {v : V} (hv : v ∈ used T) (eq : mult T v + 2 * (outer T v).card = T.card) :
    (used T).card = 1 + 2 * mult T v + 2 * (outer T v).card ∧ ∀ z ∈ ends T v, mult T z = 2 := by
  have s := h.split hv
  have e := h.sum_ends v
  have eq' : (mult T v : ℝ) + 2 * (outer T v).card = T.card := by exact_mod_cast eq
  have ge : ∀ z ∈ ends T v, 2 ≤ mult T z := fun z hz => by
    obtain ⟨t, ht, k⟩ := mem_biUnion.1 hz
    exact lo z (mem_used.2 ⟨t, (mem_filter.1 ht).1, (mem_sdiff.1 k).1⟩)
  have a : ∀ z ∈ ends T v, 0 ≤ ((mult T z : ℝ) - 2) * ⟪x v, x z⟫_ℝ ^ 2 := fun z hz => mul_nonneg (by have : (2 : ℝ) ≤ mult T z := by exact_mod_cast ge z hz
                                                                                                     linarith) (sq_nonneg _)
  have b : ∀ z ∈ ((used T).erase v) \ ends T v, 0 ≤ (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 := fun z _ => by positivity
  have sa := sum_nonneg a; have sb := sum_nonneg b
  have ra : ∑ z ∈ ends T v, ((mult T z : ℝ) - 2) * ⟪x v, x z⟫_ℝ ^ 2 = ∑ z ∈ ends T v, (mult T z : ℝ) * ⟪x v, x z⟫_ℝ ^ 2 - 2 * (outer T v).card := by
    rw [← e, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun z _ => by ring
  have za := (sum_eq_zero_iff_of_nonneg a).1 (by linarith)
  have zb := (sum_eq_zero_iff_of_nonneg b).1 (by linarith)
  refine ⟨?_, fun z hz => ?_⟩
  · -- a ray outside the star is at a right angle to `v`, and so are its mates
    have all : used T ⊆ insert v (mates T v) ∪ ends T v := by
      intro z hz
      by_contra no
      simp only [mem_union, mem_insert, not_or] at no
      obtain ⟨⟨n1, n2⟩, n3⟩ := no
      have perp : ∀ w ∈ used T, w ≠ v → w ∉ ends T v → ⟪x v, x w⟫_ℝ = 0 := fun w hw wv we => by
        have := zb w (mem_sdiff.2 ⟨mem_erase.2 ⟨wv, hw⟩, we⟩)
        have m : (mult T w : ℝ) ≠ 0 := by exact_mod_cast mult_pos.1 hw
        exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left m)
      obtain ⟨t, ht, zt⟩ := mem_used.1 hz
      have pz := perp z hz n1 n3
      have vt : v ∉ t := fun k => n2 (mem_mates.2 ⟨t, ht, k, zt, n1⟩)
      have mt : ∀ y ∈ t, y ∉ mates T v := fun y hy m => n3 (mem_biUnion.2 ⟨t, mem_filter.2 ⟨ht, vt, y, hy, m⟩, mem_sdiff.2 ⟨zt, n2⟩⟩)
      have et : ∀ y ∈ t, y ∉ ends T v := fun y hy k => by
        obtain ⟨yv, -, m, hm, a⟩ := h.ends_adj k
        have yz : y ≠ z := fun e => n3 (e ▸ k)
        have := h.sq v y z m yv.symm ⟨Ne.symm n1, pz⟩ (h.adj ht hy zt yz) (h.adj_mate hm) a.symm
        exact n2 (this ▸ hm)
      have := h.sum_base ht (h.one v)
      rw [sum_congr rfl fun y hy => (by rw [perp y (mem_used.2 ⟨t, ht, hy⟩) (fun e => vt (e ▸ hy)) (et y hy)]; norm_num : _ = (0 : ℝ)), sum_const_zero] at this
      exact zero_ne_one this
    have := card_le_card all
    have u1 := card_union_le (insert v (mates T v)) (ends T v); have u2 := card_insert_le v (mates T v)
    rw [h.card_mates] at u2; rw [h.card_ends] at u1
    have := h.card_star hv
    omega
  · have := (mul_eq_zero.1 (za z hz)).resolve_right (pow_ne_zero 2 (h.ends_ne hz))
    have : (mult T z : ℝ) = 2 := by linarith
    exact_mod_cast this

/-- Equality needs `n = 1 + 6 r + 2 d`. -/
theorem card_eq_imp (lo : ∀ v ∈ used T, 2 ≤ mult T v) {v : V} (hv : v ∈ used T) (e : T.card = 5 * mult T v + 2 * dsum 2 T v) :
    (used T).card = 1 + 6 * mult T v + 2 * dsum 2 T v := by
  have oc := outer_mu h lo (by norm_num) v
  have := (eq_card h lo hv (by omega)).1
  omega

/-- `Σ s(v) d(v) = 2 A`. -/
theorem sum_exc_dsum : ∑ v ∈ used T, (exc μ T v : ℝ) * dsum μ T v = 2 * pairSum μ T := by
  unfold pairSum dsum
  rw [mate_eq, mul_div_cancel₀ _ two_ne_zero]
  have e : ∀ v ∈ used T, (exc μ T v : ℝ) * (∑ y ∈ mates T v, exc μ T y : ℕ) = ∑ t ∈ T.filter (fun t => v ∈ t), ∑ y ∈ t.erase v, (exc μ T v * exc μ T y : ℝ) := fun v _ => by
    rw [Nat.cast_sum, sum_mates h, mul_sum]; exact sum_congr rfl fun t _ => mul_sum _ _ _
  rw [sum_congr rfl e]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_filter]
  have e' : (used T).filter (fun v => v ∈ t) = t := by
    ext v; rw [mem_filter, mem_used]; exact ⟨fun k => k.2, fun k => ⟨⟨t, ht, k⟩, k⟩⟩
  rw [e', sum_sigma']
  refine sum_nbij' (fun p => (p.1, p.2)) (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ k; rw [mem_sigma, mem_erase] at k; rw [mem_offDiag]; exact ⟨k.1, k.2.2, k.2.1.symm⟩
  · rintro ⟨a, b⟩ k; rw [mem_offDiag] at k; rw [mem_sigma, mem_erase]; exact ⟨k.1, k.2.2.symm, k.2.1⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

theorem total_eq (lo : ∀ v ∈ used T, μ ≤ mult T v) : (total μ T : ℝ) = 3 * T.card - μ * (used T).card := by
  have := EvenBases.sum_mult h
  have e : ((∑ v ∈ used T, mult T v : ℕ) : ℝ) = 3 * T.card := by rw [this]; push_cast; ring
  unfold total
  rw [Nat.cast_sum, sum_congr rfl fun v hv => exc_cast lo hv, sum_sub_distrib, ← Nat.cast_sum, e]; simp; ring
end

/-- Cauchy for the trace of the square of a sum of projectors. -/
theorem trace_sq (S : Finset V) (x : V → E) (one : ∀ v, ‖x v‖ = 1) (s : V → ℝ) :
    (∑ v ∈ S, s v) ^ 2 / 3 ≤ ∑ v ∈ S, s v * ∑ z ∈ S, s z * ⟪x v, x z⟫_ℝ ^ 2 := by
  have ip : ∀ a b : E, ⟪a, b⟫_ℝ = ∑ i, a i * b i := fun a b => by simp [PiLp.inner_apply, mul_comm]
  have e : ∑ v ∈ S, s v * ∑ z ∈ S, s z * ⟪x v, x z⟫_ℝ ^ 2 = ∑ i, ∑ j, (∑ v ∈ S, s v * (x v i * x v j)) ^ 2 := by
    have l : ∀ v ∈ S, s v * ∑ z ∈ S, s z * ⟪x v, x z⟫_ℝ ^ 2 = ∑ i, ∑ j, ∑ z ∈ S, (s v * (x v i * x v j)) * (s z * (x z i * x z j)) := fun v _ => by
      rw [mul_sum, Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [ip, pow_two, sum_mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl l, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [pow_two, sum_mul_sum]
  have tr : ∑ v ∈ S, s v = ∑ i, ∑ v ∈ S, s v * (x v i * x v i) := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sum, ← ip, real_inner_self_eq_norm_sq, one]; norm_num
  rw [e, tr]
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg ((∑ v ∈ S, s v * (x v 0 * x v 0)) - ∑ v ∈ S, s v * (x v 1 * x v 1)), sq_nonneg ((∑ v ∈ S, s v * (x v 0 * x v 0)) - ∑ v ∈ S, s v * (x v 2 * x v 2)),
    sq_nonneg ((∑ v ∈ S, s v * (x v 1 * x v 1)) - ∑ v ∈ S, s v * (x v 2 * x v 2)), sq_nonneg (∑ v ∈ S, s v * (x v 0 * x v 1)), sq_nonneg (∑ v ∈ S, s v * (x v 0 * x v 2)),
    sq_nonneg (∑ v ∈ S, s v * (x v 1 * x v 0)), sq_nonneg (∑ v ∈ S, s v * (x v 1 * x v 2)), sq_nonneg (∑ v ∈ S, s v * (x v 2 * x v 0)), sq_nonneg (∑ v ∈ S, s v * (x v 2 * x v 1))]

/-- **(2) with a lower bound `μ`**: `6 ((μ - 1) Σ s² + A) ≤ (n - 3 - 6 μ (μ - 1)) E`. -/
theorem density (h : Unit x T) (lo : ∀ v ∈ used T, μ ≤ mult T v) (one : 1 ≤ μ) :
    6 * ((μ - 1) * ∑ v ∈ used T, (exc μ T v : ℝ) ^ 2 + pairSum μ T) ≤ ((used T).card - 3 - 6 * μ * (μ - 1)) * total μ T := by
  have c := trace_sq (used T) x h.one fun v => (exc μ T v : ℝ)
  have up : ∑ v ∈ used T, (exc μ T v : ℝ) * form x T μ v ≤ ∑ v ∈ used T, (exc μ T v : ℝ) * (T.card - μ * (1 + (2 * (μ - 1) * mult T v + dsum μ T v))) :=
    sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (row_bound h lo one hv).2 (Nat.cast_nonneg _)
  have e : ∑ v ∈ used T, (exc μ T v : ℝ) * (T.card - μ * (1 + (2 * (μ - 1) * mult T v + dsum μ T v))) =
      (T.card - μ - 2 * μ ^ 2 * (μ - 1)) * total μ T - 2 * μ * (μ - 1) * ∑ v ∈ used T, (exc μ T v : ℝ) ^ 2 - 2 * μ * pairSum μ T := by
    have k := sum_exc_dsum (μ := μ) h
    unfold total
    rw [mul_assoc 2 (μ : ℝ) (pairSum μ T), mul_left_comm 2 (μ : ℝ) (pairSum μ T), ← k, Nat.cast_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have := exc_cast lo hv
    rw [show (mult T v : ℝ) = exc μ T v + μ by linarith]; ring
  have te := total_eq (μ := μ) h lo
  have all := (c.trans up).trans_eq e
  have eq : (∑ v ∈ used T, (exc μ T v : ℝ)) = total μ T := by unfold total; rw [Nat.cast_sum]
  rw [eq] at all
  have t3 : (T.card : ℝ) = (total μ T + μ * (used T).card) / 3 := by linarith
  rw [t3] at all
  have m0 : (0 : ℝ) < μ := by exact_mod_cast one
  refine le_of_mul_le_mul_left ?_ m0
  linarith [all]

/-- **(2)**. -/
theorem density_two (h : Unit x T) (lo : ∀ v ∈ used T, 2 ≤ mult T v) :
    6 * (∑ v ∈ used T, (exc 2 T v : ℝ) ^ 2 + pairSum 2 T) ≤ ((used T).card - 15) * total 2 T := by
  have := density h lo (by norm_num); push_cast at this; linarith

end ModularRank
