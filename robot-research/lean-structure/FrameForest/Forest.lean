import FrameForest.Statement

/-!
# The flip, its descent, and the forest (math-model 033)

Over `ℝ` or `ℂ`, in any inner product space, for any finite orthonormal family of at least three axes.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FrameForest

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ι V : Type*} {e : ι → H} {i j k : ι} {u w w' : H}

lemma Interior.ne_zero (h : Interior 𝕜 e u) (i : ι) : u ≠ 0 := by
  rintro rfl; exact h i (inner_zero_right _)

lemma Interior.ne_zero' (h : Interior 𝕜 e u) (i : ι) : ⟪u, e i⟫_𝕜 ≠ 0 := fun h0 =>
  h i (by rw [← inner_conj_symm, h0, map_zero])

/-- **The flip formula**: the other end of a side edge with label `i` is, as a ray,
`u - (|u|² / ⟨u, e i⟩) e i`; for a unit vector `(a, b, c)` and `i = 0` this is `(a - 1/ā, b, c)`. -/
theorem Flip.eq (h : Flip 𝕜 e i u w) :
    ∃ t : 𝕜, t ≠ 0 ∧ w = t • (u - ((‖u‖ : 𝕜) ^ 2 / ⟪u, e i⟫_𝕜) • e i) := by
  obtain ⟨hu, hw, uw, a, b, rfl⟩ := h
  have h1 := hu.ne_zero' i
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at uw
  have hb : b = -(a * ((‖u‖ : 𝕜) ^ 2 / ⟪u, e i⟫_𝕜)) := by field_simp; linear_combination uw
  refine ⟨a, ?_, ?_⟩
  · rintro rfl
    exact hw.ne_zero i (by rw [hb]; simp)
  · rw [hb, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]

theorem Flip.symm (h : Flip 𝕜 e i u w) : Flip 𝕜 e i w u := by
  obtain ⟨t, ht, e1⟩ := h.eq
  refine ⟨h.2.1, h.1, by rw [← inner_conj_symm, h.2.2.1, map_zero], t⁻¹, (‖u‖ : 𝕜) ^ 2 / ⟪u, e i⟫_𝕜, ?_⟩
  rw [e1, smul_smul, inv_mul_cancel₀ ht, one_smul, sub_add_cancel]

/-- Two side edges at `u` with the same label lead to the same ray. -/
theorem Flip.unique (h : Flip 𝕜 e i u w) (h' : Flip 𝕜 e i u w') : ∃ r : 𝕜, w' = r • w := by
  obtain ⟨t, ht, e1⟩ := h.eq
  obtain ⟨t', -, e2⟩ := h'.eq
  exact ⟨t' * t⁻¹, by rw [e1, e2, smul_smul, inv_mul_cancel_right₀ ht]⟩

/-- A pair does not have two labels (three axes or more). -/
theorem Flip.label (he : Orthonormal 𝕜 e) (hki : k ≠ i) (hkj : k ≠ j) (h : Flip 𝕜 e i u w)
    (h' : Flip 𝕜 e j u w) : i = j := by
  by_contra hij
  obtain ⟨t, ht, e1⟩ := h.eq
  obtain ⟨t', ht', e2⟩ := h'.eq
  have o : ∀ {a b : ι}, a ≠ b → ⟪e a, e b⟫_𝕜 = 0 := fun h => he.2 h
  have n : ∀ a, ⟪e a, e a⟫_𝕜 = 1 := fun a => by rw [inner_self_eq_norm_sq_to_K, he.1 a]; simp
  have c := e1.symm.trans e2
  have c1 := congrArg (fun v => ⟪e k, v⟫_𝕜) c
  have c2 := congrArg (fun v => ⟪e i, v⟫_𝕜) c
  simp only [inner_smul_right, inner_sub_right, o hki, o hkj, o hij, n, mul_zero, sub_zero, mul_one]
    at c1 c2
  have tt := mul_right_cancel₀ (h.1 k) c1
  subst tt
  have c3 := mul_left_cancel₀ ht c2
  have : (‖u‖ : 𝕜) ^ 2 / ⟪u, e i⟫_𝕜 = 0 := by linear_combination -c3
  rw [div_eq_zero_iff] at this
  rcases this with h0 | h0
  · exact h.1.ne_zero i (norm_eq_zero.1 (by simpa using h0))
  · exact h.1.ne_zero' i h0

/-! ### What a flip does to the shares of the coordinates -/

lemma part_pos (h : Interior 𝕜 e u) (i : ι) : 0 < part 𝕜 e u i :=
  div_pos (pow_pos (norm_pos_iff.2 (h i)) 2) (pow_pos (norm_pos_iff.2 (h.ne_zero i)) 2)

lemma flip_aux (h : Flip 𝕜 e i u w) {a b : 𝕜} (hab : w = a • u + b • e i) :
    ‖a‖ ^ 2 * ‖u‖ ^ 2 = ‖b‖ ^ 2 * part 𝕜 e u i := by
  have hn : (0:ℝ) < ‖u‖ := norm_pos_iff.2 (h.1.ne_zero i)
  have uw := h.2.2.1
  rw [hab, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at uw
  have e1 : ‖a * (‖u‖ : 𝕜) ^ 2‖ = ‖b * ⟪u, e i⟫_𝕜‖ := by
    rw [eq_neg_of_add_eq_zero_left uw, norm_neg]
  rw [norm_mul, norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos hn, norm_inner_symm] at e1
  have e2 := congrArg (· ^ 2) e1
  simp only [mul_pow] at e2
  unfold part
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  linear_combination e2

/-- **The shares after a flip** (any dimension): `p ↦ 1 - p` at the label, and the others are
multiplied by `p / (1 - p)`. -/
theorem Flip.parts (he : Orthonormal 𝕜 e) (h : Flip 𝕜 e i u w) :
    part 𝕜 e w i = 1 - part 𝕜 e u i ∧
    ∀ j, j ≠ i → part 𝕜 e w j = part 𝕜 e u j * (part 𝕜 e u i / (1 - part 𝕜 e u i)) := by
  obtain ⟨-, -, uw, a, b, hab⟩ := id h
  have h1 := flip_aux h hab
  have ha : a ≠ 0 := by
    rintro rfl
    rw [hab, zero_smul, zero_add, inner_smul_right] at uw
    rcases mul_eq_zero.1 uw with h0 | h0
    · exact h.2.1.ne_zero i (by rw [hab, h0]; simp)
    · exact h.1.ne_zero' i h0
  have hu : u = a⁻¹ • w + (-(a⁻¹ * b)) • e i := by
    rw [hab, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, smul_smul, neg_smul, add_neg_cancel_right]
  have h2 := flip_aux h.symm hu
  have pw := part_pos h.2.1
  have pu := part_pos h.1
  have hA : 0 < ‖a‖ ^ 2 := by positivity
  have hN : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 (h.1.ne_zero i)) 2
  have hM : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 (h.2.1.ne_zero i)) 2
  have h2' : ‖w‖ ^ 2 = ‖b‖ ^ 2 * part 𝕜 e w i := by
    rw [norm_neg, norm_mul, norm_inv, mul_pow, inv_pow] at h2
    field_simp at h2; linarith
  have hB : 0 < ‖b‖ ^ 2 := by
    rcases (sq_nonneg ‖b‖).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at h2'; linarith
    · exact h0
  have pyth : ‖b‖ ^ 2 = ‖w‖ ^ 2 + ‖a‖ ^ 2 * ‖u‖ ^ 2 := by
    have o : ⟪w, -(a • u)⟫_𝕜 = 0 := by
      rw [inner_neg_right, inner_smul_right, ← inner_conj_symm, h.2.2.1]; simp
    have e1 := norm_add_sq (𝕜 := 𝕜) w (-(a • u))
    rw [o, show w + -(a • u) = b • e i by rw [hab]; abel, norm_smul, he.1 i, norm_neg, norm_smul] at e1
    simp only [map_zero, mul_zero, add_zero, mul_one, mul_pow] at e1
    exact e1
  have key : part 𝕜 e w i = 1 - part 𝕜 e u i := by
    rw [h1, h2', ← mul_add] at pyth
    have := mul_left_cancel₀ hB.ne' ((mul_one _).trans pyth)
    linarith
  refine ⟨key, fun j hj => ?_⟩
  have hj' : ⟪e j, w⟫_𝕜 = a * ⟪e j, u⟫_𝕜 := by
    rw [hab, inner_add_right, inner_smul_right, inner_smul_right, he.2 hj, mul_zero, add_zero]
  have p1 : 0 < 1 - part 𝕜 e u i := key ▸ pw i
  have q : ‖⟪e j, u⟫_𝕜‖ ^ 2 = part 𝕜 e u j * ‖u‖ ^ 2 := (div_mul_cancel₀ _ hN.ne').symm
  rw [part, hj', norm_mul, mul_pow, q, h2', key]
  rw [div_eq_iff (by positivity)]
  field_simp
  linear_combination part 𝕜 e u j * h1

variable [Fintype ι]

/-- **The descent**: if a flip does not lower the product of the coordinates, the changed coordinate
had at least half of the square of the length. -/
theorem Flip.half (he : Orthonormal 𝕜 e) (h3 : 3 ≤ Fintype.card ι) (h : Flip 𝕜 e i u w)
    (hP : height 𝕜 e u ≤ height 𝕜 e w) : 1 / 2 ≤ part 𝕜 e u i := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := h.parts he
  have p0 := part_pos h.1 i
  set p := part 𝕜 e u i with hp
  set r := p / (1 - p) with hr
  have r0 : 0 < r := div_pos p0 (by linarith)
  have r1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  have e1 : height 𝕜 e w = (1 - p) * (r ^ (Fintype.card ι - 1) * ∏ j ∈ Finset.univ.erase i, part 𝕜 e u j) := by
    unfold height
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h1,
      Finset.prod_congr rfl fun j hj => h2 j (Finset.ne_of_mem_erase hj), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, mul_comm (∏ _ ∈ _, _)]
  have e2 : height 𝕜 e u = p * ∏ j ∈ Finset.univ.erase i, part 𝕜 e u j := by
    unfold height; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have pp : 0 < ∏ j ∈ Finset.univ.erase i, part 𝕜 e u j := Finset.prod_pos fun j _ => part_pos h.1 j
  rw [e1, e2, ← mul_assoc] at hP
  have h4 := le_of_mul_le_mul_right hP pp
  have h5 : r ^ (Fintype.card ι - 1) ≤ r ^ 2 := pow_le_pow_of_le_one r0.le r1.le (by omega)
  have h6 : (1 - p) * r = p := by rw [hr]; field_simp [show (1 - p) ≠ 0 by linarith]
  nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 - p by linarith)]

/-- Two different coordinates cannot both have half of the square of the length. -/
lemma not_two_halves (he : Orthonormal 𝕜 e) (h3 : 3 ≤ Fintype.card ι) (hu : Interior 𝕜 e u)
    (hij : i ≠ j) (h1 : 1 / 2 ≤ part 𝕜 e u i) (h2 : 1 / 2 ≤ part 𝕜 e u j) : False := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset ι) := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show Finset.univ ⊆ ({i, j} : Finset ι) from fun k _ => h k)
    have := Finset.card_le_two (a := i) (b := j)
    rw [Finset.card_univ] at *; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have b := he.sum_inner_products_le u (s := {k, i, j})
  have hN : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 (hu.ne_zero i)) 2
  have q : ∀ j, ‖⟪e j, u⟫_𝕜‖ ^ 2 = part 𝕜 e u j * ‖u‖ ^ 2 := fun j =>
    (div_mul_cancel₀ _ hN.ne').symm
  rw [Finset.sum_insert (by simp [hk.1, hk.2]), Finset.sum_pair hij, q, q, q] at b
  have := part_pos hu k
  nlinarith

/-- **The descent as a statement about finite sets**: no nonempty finite set of rays in which every
ray has two different side neighbours inside the set.  (Look at a ray with smallest product.) -/
theorem no_core (he : Orthonormal 𝕜 e) (h3 : 3 ≤ Fintype.card ι) (x : V → H)
    (hx : OnDifferentLines 𝕜 x) (R : Finset V) (hR : R.Nonempty)
    (h : ∀ v ∈ R, ∃ w ∈ R, ∃ w' ∈ R, w ≠ w' ∧ (sideGraph 𝕜 e x).Adj v w ∧ (sideGraph 𝕜 e x).Adj v w') :
    False := by
  obtain ⟨v, hv, hmin⟩ := R.exists_min_image (fun v => height 𝕜 e (x v)) hR
  obtain ⟨w, hw, w', hw', ne, a1, a2⟩ := h v hv
  have flipOf : ∀ {a b : V}, (sideGraph 𝕜 e x).Adj a b → ∃ i, Flip 𝕜 e i (x a) (x b) := by
    rintro a b ⟨-, h | ⟨i, h⟩⟩
    · exact h
    · exact ⟨i, h.symm⟩
  obtain ⟨i, hi⟩ := flipOf a1
  obtain ⟨j, hj⟩ := flipOf a2
  by_cases hij : i = j
  · subst hij
    obtain ⟨r, h⟩ := hi.unique hj
    exact hx _ _ ne r h
  · exact not_two_halves he h3 hi.1 hij (hi.half he h3 (hmin w hw)) (hj.half he h3 (hmin w' hw'))

/-- **The forest (math-model 033), general form.**  Rays on different lines in a real or complex inner
product space, at least three orthonormal axes: the side graph has no cycle. -/
theorem forest (he : Orthonormal 𝕜 e) (h3 : 3 ≤ Fintype.card ι) (x : V → H)
    (hx : OnDifferentLines 𝕜 x) : (sideGraph 𝕜 e x).IsAcyclic := by
  classical
  intro v0 c hc
  refine no_core he h3 x hx c.support.toFinset ⟨v0, by simp⟩ fun v hv => ?_
  rw [List.mem_toFinset] at hv
  have hr := hc.rotate hv
  have mem : ∀ z ∈ (c.rotate v hv).support, z ∈ c.support.toFinset := fun z hz => by
    rw [List.mem_toFinset]; exact (c.mem_support_rotate_iff v hv).1 hz
  set d := c.rotate v hv with hd
  have nn : ¬d.Nil := hr.not_nil
  exact ⟨_, mem _ (d.getVert_mem_support 1), _, mem _ (d.getVert_mem_support _),
    hr.snd_ne_penultimate, d.adj_snd nn, (d.adj_penultimate nn).symm⟩

end FrameForest
