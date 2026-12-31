import CubicSystem.Mask
import CriticalFields.Main

/-!
# Arithmetic, and the exact right angles

* `val_eq_zero`: `a + b s + c s² = 0` only for `a = b = c = 0`, if `s³ = 2` in a field of characteristic 0.
* `orth_iff`: the 87 listed right angles are all right angles of the 39 vectors.
* `model_not_parallel`: no two of the vectors are parallel.
-/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField RealEmbeddings Polynomial

namespace CubicSystem

section Field
variable {K : Type*} [Field K] {s : K}

theorem val_mul (h : s ^ 3 = 2) (x y : Cub) : val s (x.mul y) = val s x * val s y := by
  simp only [val, Cub.mul]; push_cast
  linear_combination (-(x.2.1 : K) * y.2.2 - x.2.2 * y.2.1 - x.2.2 * y.2.2 * s) * h

theorem val_add (x y : Cub) : val s (x + y) = val s x + val s y := by
  simp only [val, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem val_sub (x y : Cub) : val s (x - y) = val s x - val s y := by
  simp only [val, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

@[simp] theorem val_zero : val s 0 = 0 := by simp [val]

theorem irr : Irreducible (X ^ 3 - Polynomial.C 2 : ℚ[X]) := by
  rw [X_pow_sub_C_irreducible_iff_of_prime Nat.prime_three]
  intro b hb
  have : Irrational (2 ^ (1 / 3 : ℝ) : ℝ) := by
    have h3 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (2 : ℤ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    refine irrational_nrt_of_notint_nrt 3 2 h3 ?_ (by norm_num)
    rintro ⟨y, hy⟩
    rw [hy] at h3
    have h3' : y ^ 3 = 2 := by exact_mod_cast h3
    have a : 0 < y := by by_contra h; have : y ^ 3 ≤ 0 := by
                            have := mul_nonneg (sq_nonneg y) (neg_nonneg.2 (not_lt.1 h)); nlinarith
                         omega
    have b : y < 2 := by by_contra h; have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 3; omega
    have : y = 1 := by omega
    rw [this] at h3'; norm_num at h3'
  refine this ⟨b, ?_⟩
  have hb' : (b : ℝ) ^ 3 = 2 := by exact_mod_cast hb
  have b0 : (0 : ℝ) ≤ b := by
    by_contra h
    have := mul_nonneg (sq_nonneg (b : ℝ)) (neg_nonneg.2 (not_le.1 h).le); nlinarith
  rw [← hb', ← Real.rpow_natCast, ← Real.rpow_mul b0]; norm_num

theorem minpoly_eq [Algebra ℚ K] (h : s ^ 3 = 2) : minpoly ℚ s = X ^ 3 - Polynomial.C 2 := by
  refine (minpoly.eq_of_irreducible_of_monic irr ?_ (monic_X_pow_sub_C _ (by norm_num))).symm
  simp [h]

theorem three_le_natDegree [Algebra ℚ K] (h : s ^ 3 = 2) {f : ℚ[X]} (f0 : f ≠ 0) (hf : aeval s f = 0) :
    3 ≤ f.natDegree := by
  have := natDegree_le_of_dvd (minpoly.dvd ℚ s hf) f0
  rwa [minpoly_eq h, natDegree_X_pow_sub_C] at this

/-- `1, s, s²` are independent over the whole numbers. -/
theorem val_eq_zero [CharZero K] (h : s ^ 3 = 2) {x : Cub} : val s x = 0 ↔ x = 0 := by
  refine ⟨fun hx => ?_, by rintro rfl; exact val_zero⟩
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  let f : ℚ[X] := Polynomial.C (x.1 : ℚ) + Polynomial.C (x.2.1 : ℚ) * X + Polynomial.C (x.2.2 : ℚ) * X ^ 2
  have hf : f = 0 := by
    by_contra f0
    have d := three_le_natDegree h f0 (by
      simp only [f, map_add, map_mul, aeval_X, map_pow, map_intCast]; exact hx)
    have : f.natDegree ≤ 2 := by simp only [f]; compute_degree
    omega
  have c : ∀ n, f.coeff n = 0 := fun n => by rw [hf, coeff_zero]
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  simp only [f, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at c0 c1 c2
  norm_num at c0 c1 c2
  exact Prod.ext c0 (Prod.ext c1 c2)

end Field

theorem t_cube : t ^ 3 = 2 := by
  unfold t; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem t_pos : 0 < t := by unfold t; positivity

theorem eq_t {a : ℝ} (h : a ^ 3 = 2) : a = t := by
  have : Odd 3 := by decide
  exact this.strictMono_pow.injective (h.trans t_cube.symm)

/-! ### Products of the coordinates -/

/-- The dot product of the coordinates. -/
def cdot (v w : Ray) : Cub := (coef v 0).mul (coef w 0) + (coef v 1).mul (coef w 1) + (coef v 2).mul (coef w 2)

/-- A coordinate of the cross product. -/
def cdet (v w : Ray) (i j : Fin 3) : Cub := (coef v i).mul (coef w j) - (coef v j).mul (coef w i)

theorem model_dot {K : Type*} [Field K] {s : K} (h : s ^ 3 = 2) (v w : Ray) :
    ∑ j, model s v j * model s w j = val s (cdot v w) := by
  simp only [Fin.sum_univ_three, cdot, val_add, val_mul h, model]

set_option maxRecDepth 100000 in
/-- Kernel: the products that are 0 are the listed ones. -/
theorem table : ∀ k i l j, ((k, i) : Ray) ≠ (l, j) → (cdot (k, i) (l, j) = 0 ↔ Listed (k, i) (l, j)) := by decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel: no two of the vectors have cross product 0. -/
theorem cross_table : ∀ k i l j, ((k, i) : Ray) ≠ (l, j) → cdet (k, i) (l, j) 0 1 ≠ 0 ∨ cdet (k, i) (l, j) 0 2 ≠ 0 ∨
    cdet (k, i) (l, j) 1 2 ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem not_listed_self : ∀ k i, ¬Listed (k, i) (k, i) := by decide +kernel

theorem Listed.ne {v w : Ray} (h : Listed v w) : v ≠ w := by rintro rfl; exact not_listed_self _ _ h

theorem Listed.symm {v w : Ray} (h : Listed v w) : Listed w v := Or.symm h

section Field
variable {K : Type*} [Field K] [CharZero K] {s : K}

theorem model_orth (h : s ^ 3 = 2) {v w : Ray} (hv : v ≠ w) : ∑ j, model s v j * model s w j = 0 ↔ Listed v w := by
  rw [model_dot h, val_eq_zero h]; exact table _ _ _ _ hv

theorem model_not_parallel (h : s ^ 3 = 2) (v w : Ray) (hv : v ≠ w) (a : K) : model s w ≠ a • model s v := by
  intro e
  have z : ∀ i j, cdet v w i j = 0 := fun i j => by
    rw [← val_eq_zero h, cdet, val_sub, val_mul h, val_mul h]
    have ei := congrFun e i
    have ej := congrFun e j
    simp only [model, Pi.smul_apply, smul_eq_mul] at ei ej
    rw [ei, ej]; ring
  rcases cross_table v.1 v.2 w.1 w.2 hv with c | c | c <;> exact c (z _ _)

end Field

theorem inner_ray (v w : Ray) : ⟪ray v, ray w⟫_ℝ = ∑ j, model t v j * model t w j := CriticalFields.inner_toE' _ _

/-- **All right angles of the 39 vectors are the 87 listed ones.** -/
theorem orth_iff {v w : Ray} (hv : v ≠ w) : ⟪ray v, ray w⟫_ℝ = 0 ↔ Listed v w := by
  rw [inner_ray]; exact model_orth t_cube hv

theorem not_parallel (v w : Ray) (hv : v ≠ w) (a : ℝ) : ray w ≠ a • ray v := by
  intro h
  exact model_not_parallel t_cube v w hv a (by ext i; exact congrFun (congrArg WithLp.ofLp h) i)

theorem ne_zero (v : Ray) : ray v ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne v
  intro h; exact not_parallel w v hw 0 (by rw [h, zero_smul])

theorem ray_eq_or_orth {v w : Ray} (h : ⟪ray v, ray w⟫_ℝ = 0) : Listed v w := by
  refine (orth_iff ?_).1 h
  rintro rfl
  exact ne_zero v (inner_self_eq_zero.1 h)

theorem orthGraph_adj_iff {v w : Ray} : (orthGraph ray).Adj v w ↔ Listed v w :=
  ⟨fun h => (orth_iff h.1).1 h.2, fun h => ⟨h.ne, (orth_iff h.ne).2 h⟩⟩

/-! ### Counts -/

set_option maxRecDepth 100000 in
theorem counts : Fintype.card Ray = 39 ∧ bases.length = 16 ∧ extra.length = 39 ∧ pairs.length = 87 ∧ core.length = 75 := by
  refine ⟨by simp, ?_⟩; decide +kernel

set_option maxRecDepth 100000 in
/-- No right angle is listed twice, in either order. -/
theorem pairs_nodup : (pairs ++ pairs.map Prod.swap).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem core_sub : core.Nodup ∧ ∀ a ∈ core, Listed a.1 a.2 := by decide +kernel

/-- There are 87 right angles between different rays (`(v,w)` and `(w,v)` are both counted: 174). -/
theorem right_angles : {a : Ray × Ray | a.1 ≠ a.2 ∧ ⟪ray a.1, ray a.2⟫_ℝ = 0}.ncard = 2 * 87 := by
  have : {a : Ray × Ray | a.1 ≠ a.2 ∧ ⟪ray a.1, ray a.2⟫_ℝ = 0} = ((pairs ++ pairs.map Prod.swap).toFinset : Set _) := by
    ext ⟨v, w⟩
    simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨h, h'⟩
      rcases (orth_iff h).1 h' with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(w, v), h, rfl⟩
    · intro h
      have : Listed v w := by
        rcases h with h | ⟨⟨a, b⟩, h, e⟩
        · exact Or.inl h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact Or.inr h
      exact ⟨this.ne, (orth_iff this.ne).2 this⟩
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup pairs_nodup, List.length_append, List.length_map, counts.2.2.2.1]

set_option maxRecDepth 100000 in
theorem tri_table : ∀ a ∈ pairs, ∀ l j, Listed a.1 (l, j) → Listed a.2 (l, j) →
    ∃ b ∈ bases, (∃ i, b i = a.1) ∧ (∃ i, b i = a.2) ∧ ∃ i, b i = (l, j) := by decide +kernel

/-- **Three different pairwise orthogonal rays are one of the sixteen bases.** -/
theorem triangle {u v w : Ray} (h1 : Listed u v) (h2 : Listed u w) (h3 : Listed v w) :
    ∃ b ∈ bases, (∃ i, b i = u) ∧ (∃ i, b i = v) ∧ ∃ i, b i = w := by
  rcases h1 with h | h
  · exact tri_table _ h w.1 w.2 h2 h3
  · obtain ⟨b, hb, h1, h2, h3⟩ := tri_table _ h w.1 w.2 h3 h2
    exact ⟨b, hb, h2, h1, h3⟩

theorem base_listed : ∀ b ∈ bases, ∀ i j, i ≠ j → Listed (b i) (b j) := by
  intro b hb i j ij
  have h : ∀ a ∈ pairsOf b, a ∈ pairs := fun a ha => List.mem_append_left _ (List.mem_flatMap.2 ⟨b, hb, ha⟩)
  have h01 := h (b 0, b 1) (by simp [pairsOf])
  have h02 := h (b 0, b 2) (by simp [pairsOf])
  have h12 := h (b 1, b 2) (by simp [pairsOf])
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl ij | exact Or.inl h01 | exact Or.inl h02 | exact Or.inl h12 | exact Or.inr h01 |
    exact Or.inr h02 | exact Or.inr h12

/-- The slopes `-u_{i+2}/u_{i+1}` of the seven rays `p P q Q r R s` of plane `i`, as printed in section 1. -/
theorem slopes (i : Fin 3) : (fun k : Fin 7 => -model t (⟨k + 6, by omega⟩, i) (i + 2) / model t (⟨k + 6, by omega⟩, i) (i + 1)) =
    ![t, -1 / t, 1 / t ^ 2, -t ^ 2, t ^ 2 / (t - 1), -(t - 1) / t ^ 2, -1] := by
  have h : ∀ k (m : Fin 3), model t (k, i) (i + m) = val t (seed k m) := fun k m => by simp [model, coef]
  have t0 := t_pos.ne'
  funext k
  rw [h, h]
  fin_cases k <;> simp [seed, val]
  all_goals ring

end CubicSystem
