import OddRings.Equality
import OddRings.Negative

/-!
# The turning budget of an odd ring of right angles: theorems (math-model 060d)

No hypothesis beyond "`r` is an odd ring".  Definitions: `Statement.lean`.  First any real inner product space, for a product of the signed
diagonals that is at least 0; then three-space, for every ring.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open Real Finset

namespace OddRings
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

/-! ### From `ZMod m` to sequences with period `m` -/

lemma sum_zmod {M : Type*} [AddCommMonoid M] [NeZero m] (G : ZMod m → M) : ∑ i, G i = ∑ j ∈ range m, G (j + 1 : ℕ) := by
  have a : ∀ H : ZMod m → M, ∑ i, H i = ∑ j ∈ range m, H (j : ℕ) := fun H => by
    refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.2 (ZMod.val_lt i)) (fun i _ j _ h => ZMod.val_injective m h) (fun j hj => ?_) (fun i _ => ?_)
    · exact ⟨(j : ZMod m), mem_univ _, ZMod.val_cast_of_lt (mem_range.1 hj)⟩
    · rw [ZMod.natCast_zmod_val]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) G, a]
  exact sum_congr rfl fun j _ => by simp

lemma prod_zmod [NeZero m] (G : ZMod m → ℝ) : ∏ i, G i = ∏ j ∈ range m, G (j + 1 : ℕ) := sum_zmod (M := Additive ℝ) G

variable {r : ZMod m → F}

namespace IsRing

lemma seq (h : IsRing m r) : Seq m fun i : ℕ => r i :=
  ⟨fun i => by push_cast; rw [ZMod.natCast_self, add_zero], fun i => h.unit _, fun i => by push_cast; exact h.orth _⟩

lemma ne (h : IsRing m r) : NeZero m := ⟨h.odd.pos.ne'⟩

/-- A ring has at least three places. -/
theorem three_le (h : IsRing m r) : 3 ≤ m := by
  obtain ⟨n, e, k⟩ := h.seq.pos h.odd; omega

end IsRing

lemma D_diag (r : ZMod m → F) (i : ℕ) : D (fun i : ℕ => r i) i = diag r (i + 1 : ℕ) := by
  simp only [D, diag]; push_cast; congr 2 <;> ring

lemma W_turn (r : ZMod m → F) (i : ℕ) : W (fun i : ℕ => r i) i = turn r (i + 1 : ℕ) := by rw [W_eq, D_diag]; rfl

lemma cos_turn (h : IsRing m r) (i : ZMod m) : cos (turn r i) = |diag r i| := by
  have := h.ne
  have k := cos_W h.seq (i - 1).val
  rw [D_diag, W_turn] at k
  have e : (((i - 1).val + 1 : ℕ) : ZMod m) = i := by push_cast; rw [ZMod.natCast_zmod_val]; ring
  rwa [e] at k

lemma turn_mem (r : ZMod m → F) (i : ZMod m) : turn r i ∈ Set.Icc 0 (π / 2) := ⟨arccos_nonneg _, arccos_le_pi_div_two.2 (abs_nonneg _)⟩

/-- The product of the signed diagonals does not depend on the representatives. -/
theorem product_invariant [NeZero m] (r : ZMod m → F) {t : ZMod m → ℝ} (ht : ∀ i, t i = 1 ∨ t i = -1) :
    ∏ i, diag (fun i => t i • r i) i = ∏ i, diag r i := by
  have e : ∀ i, diag (fun i => t i • r i) i = t (i - 1) * t (i + 1) * diag r i := fun i => by
    simp only [diag, real_inner_smul_left, real_inner_smul_right]; ring
  rw [prod_congr rfl fun i _ => e i, prod_mul_distrib, prod_mul_distrib, show ∏ i, t (i - 1) = ∏ i, t i from Equiv.prod_comp (Equiv.subRight (1 : ZMod m)) t,
    show ∏ i, t (i + 1) = ∏ i, t i from Equiv.prod_comp (Equiv.addRight (1 : ZMod m)) t, ← prod_mul_distrib, prod_eq_one fun i _ => by rcases ht i with k | k <;> rw [k] <;> norm_num, one_mul]

/-! ### Bounds (1), (2), (3) -/

/-- The consequences of bound (1). -/
lemma consequences (h : IsRing m r) (one : π ≤ ∑ i ∈ range m, half (W (fun i : ℕ => r i) i)) :
    haveI := h.ne
    π ≤ ∑ i, half (turn r i) ∧ m * best m ≤ ∑ i, turn r i ∧ ∑ i, |diag r i| ≤ m * (2 * cos (π / m) - 1) := by
  have := h.ne
  have hs := h.seq
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_zmod]; simpa only [W_turn] using one
  · rw [sum_zmod]; simpa only [W_turn] using (sum_ge (a := W fun i : ℕ => r i) h.three_le (fun i => ⟨om_nonneg _ _, om_le _ _⟩) one).1
  · rw [sum_zmod]
    simp only [half, cos_W hs] at one
    simpa only [D_diag] using (sum_le h.three_le (fun i => ⟨abs_nonneg _, hs.D_abs i⟩) one).1

lemma one_of_large (h : 3 * π / 2 ≤ ∑ i ∈ range m, W (fun i : ℕ => r i) i) :
    π ≤ ∑ i ∈ range m, half (W (fun i : ℕ => r i) i) := by
  have : ∑ i ∈ range m, 2 * W (fun i : ℕ => r i) i / 3 ≤ ∑ i ∈ range m, half (W (fun i : ℕ => r i) i) :=
    sum_le_sum fun i _ => chord (om_nonneg _ _) (om_le _ _)
  rw [← sum_div, ← mul_sum] at this
  linarith

lemma one_nonneg (h : IsRing m r) (hp : haveI := h.ne; 0 ≤ ∏ i, diag r i) : π ≤ ∑ i ∈ range m, half (W (fun i : ℕ => r i) i) := by
  have := h.ne
  have hs := h.seq
  rw [prod_zmod] at hp
  rcases hp.eq_or_lt with k | k
  · obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 k.symm
    exact one_of_large (three_orth hs h.odd (i := i) (by rw [D_diag]; exact hi))
  · simp only [half, cos_W hs]
    exact positive_bound hs h.odd (by simpa only [D_diag] using k)

/-- **Bounds (1), (2), (3) in every real inner product space, if the product of the signed diagonals is at least 0.** -/
theorem bounds_nonneg (h : IsRing m r) (hp : haveI := h.ne; 0 ≤ ∏ i, diag r i) :
    haveI := h.ne
    π ≤ ∑ i, half (turn r i) ∧ m * best m ≤ ∑ i, turn r i ∧ ∑ i, |diag r i| ≤ m * (2 * cos (π / m) - 1) :=
  consequences h (one_nonneg h hp)

/-- **The product of the signed diagonals is at most 0: the total turn is at least 270 degrees.** -/
theorem negative_product {r : ZMod m → E} (h : IsRing m r) (hp : haveI := h.ne; ∏ i, diag r i ≤ 0) :
    haveI := h.ne
    3 * π / 2 ≤ ∑ i, turn r i := by
  have := h.ne
  have hs := h.seq
  obtain ⟨n, rfl⟩ := h.odd
  rw [prod_zmod] at hp
  rw [sum_zmod]
  simpa only [W_turn] using negative_bound n hs (by simpa only [D_diag] using hp)

/-- Product negative and no turn 0: strictly more than 270 degrees.  (With turns 0 equality occurs: `nine_sharp` in `Examples.lean`.) -/
theorem negative_product_strict {r : ZMod m → E} (h : IsRing m r) (hp : haveI := h.ne; ∏ i, diag r i < 0) (h0 : ∀ i, 0 < turn r i) :
    haveI := h.ne
    3 * π / 2 < ∑ i, turn r i := by
  have := h.ne
  have hs := h.seq
  obtain ⟨n, rfl⟩ := h.odd
  rw [prod_zmod] at hp
  rw [sum_zmod]
  simpa only [W_turn] using negative_strict hs (by simpa only [D_diag] using hp) (fun i => by rw [W_turn]; exact (h0 _).ne')

lemma one_space {r : ZMod m → E} (h : IsRing m r) : π ≤ ∑ i ∈ range m, half (W (fun i : ℕ => r i) i) := by
  have := h.ne
  rcases le_total 0 (∏ i, diag r i) with k | k
  · exact one_nonneg h k
  · have := negative_product h k
    rw [sum_zmod] at this
    exact one_of_large (by simpa only [W_turn] using this)

/-- **Theorem, bounds (1), (2), (3)**, for every odd ring in three-space.  (1): `half α = arccos ((1 + cos α)/2)` and `cos αᵢ = |diag r i|`. -/
theorem bounds {r : ZMod m → E} (h : IsRing m r) :
    haveI := h.ne
    π ≤ ∑ i, half (turn r i) ∧ m * best m ≤ ∑ i, turn r i ∧ ∑ i, |diag r i| ≤ m * (2 * cos (π / m) - 1) :=
  consequences h (one_space h)

/-- (1) as written in the text. -/
theorem bound_one {r : ZMod m → E} (h : IsRing m r) : haveI := h.ne; π ≤ ∑ i, arccos ((1 + |diag r i|) / 2) := by
  have := h.ne
  simpa only [half, cos_turn h] using (bounds h).1

/-- **More than `180 √2` degrees.** -/
theorem total_gt {r : ZMod m → E} (h : IsRing m r) : haveI := h.ne; π * √2 < ∑ i, turn r i :=
  (best_gt h.three_le).trans_le (bounds h).2.1

/-- **Somewhere along the ring** the two neighbours have absolute scalar product at most `2 cos(π/m) - 1`. -/
theorem exists_small {r : ZMod m → E} (h : IsRing m r) : ∃ i, |diag r i| ≤ 2 * cos (π / m) - 1 := by
  have := h.ne
  by_contra k; push Not at k
  have a := sum_lt_sum_of_nonempty univ_nonempty fun i (_ : i ∈ (univ : Finset (ZMod m))) => k i
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at a
  exact absurd (bounds h).2.2 (not_le.2 a)

/-! ### The regular ring -/

lemma reg_diag {b : Fin 3 → F} (hb : Orthonormal ℝ b) (hm : Odd m) (m3 : 3 ≤ m) {t : ZMod m → ℝ} (ht : ∀ i, t i = 1 ∨ t i = -1)
    {r : ZMod m → F} (hr : ∀ i, r i = t i • reg b m i.val) :
    IsRing m r ∧ ∀ i, |diag r i| = 2 * cos (π / m) - 1 := by
  have nz : NeZero m := ⟨by omega⟩
  obtain ⟨hs, hD⟩ := reg_seq hb hm m3
  have at' : ∀ n : ℕ, r n = t n • reg b m n := fun n => by
    rw [hr, ZMod.val_natCast]
    congr 1
    have : ∀ k q : ℕ, reg b m (k + m * q) = reg b m k := fun k q => by
      induction q with
      | zero => simp
      | succ q ih => rw [mul_add, mul_one, ← add_assoc, hs.per, ih]
    conv_rhs => rw [← Nat.mod_add_div n m, this]
  have rep : ∀ i : ZMod m, i = (i.val : ZMod m) := fun i => (ZMod.natCast_zmod_val i).symm
  refine ⟨⟨hm, fun i => by rw [hr]; exact norm_sign (ht i) (hs.unit _), fun i => ?_⟩, fun i => ?_⟩
  · rw [rep i, show (i.val : ZMod m) + 1 = (i.val + 1 : ℕ) by push_cast; rfl, at', at', real_inner_smul_left, real_inner_smul_right, hs.orth]; ring
  · have e : diag r i = t (i - 1) * t (i + 1) * (2 * cos (π / m) - 1) := by
      rw [diag, show i + 1 = ((i - 1).val + 2 : ℕ) by push_cast; rw [ZMod.natCast_zmod_val]; ring]
      nth_rewrite 1 [rep (i - 1)]
      rw [at', at', real_inner_smul_left, real_inner_smul_right, ← hD (i - 1).val, D, ← rep]; ring
    obtain ⟨-, -, c2, -⟩ := pim m3
    rw [e, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 2 * cos (π / m) - 1 by linarith)]
    rcases ht (i - 1) with a | a <;> rcases ht (i + 1) with b | b <;> rw [a, b] <;> norm_num

/-- **The regular ring attains all three bounds.** -/
theorem regular_attains (hm : Odd m) (m3 : 3 ≤ m) {r : ZMod m → F} (hr : IsRegular r) :
    haveI : NeZero m := ⟨by omega⟩
    IsRing m r ∧ ∑ i, half (turn r i) = π ∧ ∑ i, turn r i = m * best m ∧ ∑ i, |diag r i| = m * (2 * cos (π / m) - 1) := by
  have nz : NeZero m := ⟨by omega⟩
  obtain ⟨b, hb, t, ht, e⟩ := hr
  obtain ⟨R, d⟩ := reg_diag hb hm m3 ht e
  have T : ∀ i, turn r i = best m := fun i => by rw [turn, d]; rfl
  have m0 : (m:ℝ) ≠ 0 := by exact_mod_cast nz.out
  refine ⟨R, ?_, ?_, ?_⟩
  · simp only [T, half_best m3, sum_const, card_univ, ZMod.card, nsmul_eq_mul]; field_simp
  · simp only [T, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  · simp only [d, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

/-- Regular rings exist for every odd length. -/
theorem exists_regular (hm : Odd m) (m3 : 3 ≤ m) : ∃ r : ZMod m → E, IsRegular r ∧ IsRing m r := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  refine ⟨fun i => (1:ℝ) • reg b m i.val, ⟨b, b.orthonormal, fun _ => 1, fun _ => .inl rfl, fun i => rfl⟩, ?_⟩
  exact (reg_diag b.orthonormal hm m3 (t := fun _ => 1) (fun _ => .inl rfl) fun i => rfl).1

/-! ### Equality -/

/-- **Equality in (1) without a turn 0: the ring is regular.**  Here in any inner product space, with the representatives given by a lift. -/
lemma regular_of_lift (h : IsRing m r) (h1 : ∀ i, |diag r i| < 1) {t : ℕ → ℝ} (ht : ∀ i, t i = 1 ∨ t i = -1) (tp : ∀ i, t (i + m) = t i)
    (hD : ∀ i, D (fun i : ℕ => t i • r i) i = |D (fun i : ℕ => r i) i|) (e : haveI := h.ne; ∑ i, half (turn r i) = π) : IsRegular r := by
  have nz := h.ne
  have hs := h.seq
  have hs' : Seq m (fun i : ℕ => t i • r i) := ⟨fun i => by rw [tp, hs.per i], fun i => norm_sign (ht i) (hs.unit i), fun i => by
    rw [real_inner_smul_left, real_inner_smul_right, hs.orth i]; ring⟩
  have e' : ∑ i ∈ range m, st (fun i : ℕ => t i • r i) i = π := by
    rw [sum_zmod] at e
    rw [← e]; refine sum_congr rfl fun i _ => ?_
    rw [st, hD, half, ← W_turn, cos_W hs]
  obtain ⟨-, rc⟩ := all_equal hs' h.odd h.three_le e' (fun i => by rw [hD, D_diag]; exact h1 _)
  obtain ⟨b, hb, k⟩ := regular_of_recursion hs' h.three_le rc
  refine ⟨b, hb, fun i => t i.val, fun i => ht _, fun i => ?_⟩
  rw [← k i.val]
  simp only [ZMod.natCast_zmod_val]
  rw [smul_smul]; rcases ht i.val with a | a <;> rw [a] <;> simp

/-- **Equality in (1).**  An odd ring in three-space with equality in (1) and no turn 0 is regular.  (The text claims this for (2) and (3) only.) -/
theorem equality_one {r : ZMod m → E} (h : IsRing m r) (h1 : ∀ i, 0 < turn r i) (e : haveI := h.ne; ∑ i, half (turn r i) = π) : IsRegular r := by
  have nz := h.ne
  have hs := h.seq
  have d1 : ∀ i, |diag r i| < 1 := fun i => arccos_pos.1 (h1 i)
  rcases lt_or_ge 0 (∏ i, diag r i) with k | k
  · obtain ⟨t, a, b, -, c⟩ := exists_lift hs h.odd (by rw [prod_zmod] at k; simpa only [D_diag] using k)
    exact regular_of_lift h d1 a b c e
  · -- every turn is 90 degrees
    have n := negative_product h k
    have c : ∀ i ∈ (univ : Finset (ZMod m)), 2 * turn r i / 3 ≤ half (turn r i) := fun i _ => chord (turn_mem r i).1 (turn_mem r i).2
    have q : ∑ i, 2 * turn r i / 3 = ∑ i, half (turn r i) := le_antisymm (sum_le_sum c) (by rw [e, ← sum_div, ← mul_sum]; linarith)
    have z := (sum_eq_sum_iff_of_le c).1 q
    have w : ∀ i, diag r i = 0 := fun i => by
      have a := (turn_mem r i).2
      rcases a.eq_or_lt with a | a
      · have := cos_turn h i
        rw [a, cos_pi_div_two] at this
        exact abs_eq_zero.1 this.symm
      · exact absurd (z i (mem_univ i)) (chord_lt (h1 i) a).ne
    refine regular_of_lift h d1 (t := fun _ => 1) (fun _ => .inl rfl) (fun _ => rfl) (fun i => ?_) e
    simp only [one_smul]; rw [D_diag, w, abs_zero]

/-- **Equality in (2) holds exactly for the regular ring.** -/
theorem equality_two {r : ZMod m → E} (h : IsRing m r) : haveI := h.ne; ∑ i, turn r i = m * best m ↔ IsRegular r := by
  have nz := h.ne
  refine ⟨fun e => ?_, fun k => (regular_attains h.odd h.three_le k).2.2.1⟩
  rw [sum_zmod] at e
  have o := one_space h
  have k := (sum_ge (a := W fun i : ℕ => r i) h.three_le (fun i => ⟨om_nonneg _ _, om_le _ _⟩) o).2 (by simpa only [W_turn] using e)
  have T : ∀ i, turn r i = best m := fun i => by
    have := k (i - 1).val (mem_range.2 (ZMod.val_lt _))
    change W (fun i : ℕ => r i) _ = _ at this
    rwa [W_turn, show (((i - 1).val + 1 : ℕ) : ZMod m) = i by push_cast; rw [ZMod.natCast_zmod_val]; ring] at this
  refine equality_one h (fun i => by rw [T]; exact (best_mem h.three_le).1) ?_
  have m0 : (m:ℝ) ≠ 0 := by exact_mod_cast nz.out
  simp only [T, half_best h.three_le, sum_const, card_univ, ZMod.card, nsmul_eq_mul]; field_simp

/-- **Equality in (3) holds exactly for the regular ring.** -/
theorem equality_three {r : ZMod m → E} (h : IsRing m r) :
    haveI := h.ne; ∑ i, |diag r i| = m * (2 * cos (π / m) - 1) ↔ IsRegular r := by
  have nz := h.ne
  refine ⟨fun e => ?_, fun k => (regular_attains h.odd h.three_le k).2.2.2⟩
  rw [sum_zmod] at e
  have o := one_space h
  simp only [half, cos_W h.seq] at o
  have k := (sum_le h.three_le (fun i => ⟨abs_nonneg _, h.seq.D_abs i⟩) o).2 (by simpa only [D_diag] using e)
  have T : ∀ i, turn r i = best m := fun i => by
    have := k (i - 1).val (mem_range.2 (ZMod.val_lt _))
    rw [D_diag, show (((i - 1).val + 1 : ℕ) : ZMod m) = i by push_cast; rw [ZMod.natCast_zmod_val]; ring] at this
    rw [turn, this]; rfl
  exact (equality_two h).1 (by simp only [T, sum_const, card_univ, ZMod.card, nsmul_eq_mul])

/-- **Regular rings of the same length are the same up to an orthogonal transformation and the choice of representatives.** -/
theorem regular_unique {r r' : ZMod m → E} (h : IsRegular r) (h' : IsRegular r') :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∃ t : ZMod m → ℝ, (∀ i, t i = 1 ∨ t i = -1) ∧ ∀ i, r' i = t i • U (r i) := by
  obtain ⟨b, hb, t, ht, e⟩ := h
  obtain ⟨b', hb', t', ht', e'⟩ := h'
  have card : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp
  let B := (basisOfOrthonormalOfCardEqFinrank hb card).toOrthonormalBasis (by simpa using hb)
  let B' := (basisOfOrthonormalOfCardEqFinrank hb' card).toOrthonormalBasis (by simpa using hb')
  let U := B.equiv B' (Equiv.refl _)
  have hU : ∀ k, U (b k) = b' k := fun k => by
    have a : B k = b k := by simp [B]
    have c : B' k = b' k := by simp [B']
    rw [← a, ← c]; simp [U]
  refine ⟨U, fun i => t' i * t i, fun i => ?_, fun i => ?_⟩ <;> beta_reduce
  · rcases ht i with a | a <;> rcases ht' i with c | c <;> rw [a, c] <;> norm_num
  · rw [e, e', map_smul, smul_smul, mul_assoc, show t i * t i = 1 by rcases ht i with a | a <;> rw [a] <;> norm_num, mul_one]
    simp only [reg, map_smul, map_add, hU]

/-! ### The infimum over all lengths -/

/-- **The infimum of the total turn over all odd rings is `180 √2` degrees**; it is not attained (`total_gt`). -/
theorem infimum : IsGLB {T : ℝ | ∃ (m : ℕ) (r : ZMod m → E) (h : IsRing m r), haveI := h.ne; T = ∑ i, turn r i} (π * √2) := by
  refine ⟨?_, fun B hB => ?_⟩
  · rintro T ⟨m, r, h, rfl⟩; exact (total_gt h).le
  · refine ge_of_tendsto (best_limit.comp (Filter.tendsto_atTop_mono (fun n : ℕ => (by omega : n ≤ 2 * n + 1)) Filter.tendsto_id)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have o : Odd (2 * n + 1) := ⟨n, rfl⟩
    obtain ⟨r, hr, R⟩ := exists_regular o (by omega)
    exact hB ⟨_, r, R, (regular_attains o (by omega) hr).2.2.1.symm⟩

end OddRings
