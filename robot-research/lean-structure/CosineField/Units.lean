import CosineField.Main
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm

/-! # Arithmetic conditions in the coordinates (049b, section 4) -/

open scoped InnerProductSpace
open TriangleRules

namespace CosineField

variable {V : Type} {x : V → E}

/-! ### The group `Γ` -/

theorem abs_ratio_mem {e : Fin 3 → E} {v : V} (hv : Interior e (x v)) (i j : Fin 3) :
    |coord e (x v) i / coord e (x v) j| ∈ gamma x e :=
  Submonoid.subset_closure ⟨_, ⟨v, i, j, hv i, hv j, rfl⟩, rfl⟩

/-- `Γ` consists of positive numbers. -/
theorem gamma_pos {e : Fin 3 → E} {r : ℝ} (h : r ∈ gamma x e) : 0 < r := by
  refine Submonoid.closure_induction ?_ one_pos (fun _ _ _ _ => mul_pos) h
  rintro _ ⟨_, ⟨v, i, j, hi, hj, rfl⟩, rfl⟩
  exact abs_pos.2 (div_ne_zero hi hj)

/-- `Γ` is a group. -/
theorem gamma_inv {e : Fin 3 → E} {r : ℝ} (h : r ∈ gamma x e) : r⁻¹ ∈ gamma x e := by
  refine Submonoid.closure_induction (motive := fun r _ => r⁻¹ ∈ gamma x e) ?_ ?_ ?_ h
  · rintro _ ⟨_, ⟨v, i, j, hi, hj, rfl⟩, rfl⟩
    exact Submonoid.subset_closure ⟨_, ⟨v, j, i, hj, hi, rfl⟩, by rw [← abs_inv, inv_div]⟩
  · simp
  · intro a b _ _ ha hb
    rw [mul_inv]; exact Submonoid.mul_mem _ ha hb

/-- **In any frame, `p + q = 1` with positive `p`, `q` in `Γ`.** -/
theorem gamma_sum_one (hx : IsKS x) {e : Fin 3 → E} (he : IsAxes e) :
    ∃ p ∈ gamma x e, ∃ q ∈ gamma x e, 0 < p ∧ 0 < q ∧ p + q = 1 := by
  obtain ⟨v, w, h, hv, hw⟩ := interior_pair hx he
  rw [he.inner, Fin.sum_univ_three] at h
  have key : ∀ i j k : Fin 3, |coord e (x v) j * coord e (x w) j| +
      |coord e (x v) k * coord e (x w) k| = |coord e (x v) i * coord e (x w) i| →
      ∃ p ∈ gamma x e, ∃ q ∈ gamma x e, 0 < p ∧ 0 < q ∧ p + q = 1 := by
    intro i j k h
    have m := fun j => Submonoid.mul_mem _ (abs_ratio_mem hv j i) (abs_ratio_mem hw j i)
    refine ⟨_, m j, _, m k, gamma_pos (m j), gamma_pos (m k), ?_⟩
    rw [← abs_mul, ← abs_mul, div_mul_div_comm, div_mul_div_comm, abs_div, abs_div, ← add_div, h,
      div_self (abs_ne_zero.2 (mul_ne_zero (hv i) (hw i)))]
  set A := coord e (x v) 0 * coord e (x w) 0
  set B := coord e (x v) 1 * coord e (x w) 1
  set C := coord e (x v) 2 * coord e (x w) 2
  have h3 : |B| + |C| = |A| ∨ |A| + |C| = |B| ∨ |A| + |B| = |C| := by
    rcases abs_cases A with a | a <;> rcases abs_cases B with b | b <;>
      rcases abs_cases C with c | c <;>
      first
        | (left; linarith) | (right; left; linarith) | (right; right; linarith)
  rcases h3 with h | h | h
  exacts [key 0 1 2 h, key 1 0 2 h, key 2 0 1 h]

/-! ### Frames of a minimal list -/

theorem erase_two : ∀ i j k : Fin 3, j ≠ i → k ≠ i → j ≠ k →
    ((Finset.univ : Finset (Fin 3)).erase k).erase j = {i} := by decide

theorem two_others : ∀ m : Fin 3, ∃ p q : Fin 3, p ≠ m ∧ q ≠ m ∧ p ≠ q := by decide

/-- **(4) without absolute values.**  `a` a base of a minimal list, `i` a position: there are two
orthogonal interior rays with proportional coordinates in the other two positions `j`, `k`. -/
theorem MinimalList.parallel (hx : IsKS x) {T : Finset (Fin 3 → V)} (hT : MinimalList x T)
    {a : Fin 3 → V} (ha : a ∈ T) (i : Fin 3) : ∃ v w, Interior (x ∘ a) (x v) ∧
      Interior (x ∘ a) (x w) ∧ ∀ j k, j ≠ i → k ≠ i → j ≠ k →
        coord (x ∘ a) (x v) j / coord (x ∘ a) (x v) k = coord (x ∘ a) (x w) j / coord (x ∘ a) (x w) k ∧
        1 + (coord (x ∘ a) (x v) j / coord (x ∘ a) (x v) k) ^ 2 =
          -(coord (x ∘ a) (x v) i / coord (x ∘ a) (x v) k *
            (coord (x ∘ a) (x w) i / coord (x ∘ a) (x w) k)) := by
  have ax := hT.axes a ha
  obtain ⟨b, hb, hd, m, hm⟩ := hT.disjoint_base hx ha i
  have bx := hT.axes b hb
  obtain ⟨h0, h1⟩ := plane_ray hx ax hm (hd m)
  set c := fun v => coord (x ∘ a) (x v) with hc
  have inn : ∀ j k, j ≠ i → k ≠ i → j ≠ k → ∀ v w, ⟪x v, x w⟫_ℝ = c v i * c w i + c v j * c w j +
      c v k * c w k := by
    intro j k hj hk hjk v w
    rw [ax.inner, ← Finset.sum_erase_add _ _ (Finset.mem_univ k),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)]
    have : ((Finset.univ.erase k).erase j) = {i} := by
      exact erase_two i j k hj hk hjk
    rw [this, Finset.sum_singleton]
  -- the other two rays of `b`
  obtain ⟨p, q, hpm, hqm, hpq⟩ : ∃ p q : Fin 3, p ≠ m ∧ q ≠ m ∧ p ≠ q :=
    two_others m
  have int : ∀ p q, p ≠ m → q ≠ m → p ≠ q → Interior (x ∘ a) (x (b p)) := by
    intro p q hpm hqm hpq
    have off : ∀ p, p ≠ m → ∀ j k, j ≠ i → k ≠ i → j ≠ k → c (b p) j = 0 → c (b p) k = 0 → False := by
      intro p _ j k hj hk hjk e1 e2
      obtain ⟨r, hr⟩ := ax.eq_smul (l := i) (p := x (b p)) (fun n hn => by
        obtain ⟨l, -, -, hl⟩ := fin3_third j k hjk
        by_cases h2 : n = j
        · rw [h2]; exact e1
        by_cases h3 : n = k
        · rw [h3]; exact e2
        exact absurd ((hl n h2 h3).trans (hl i (Ne.symm hj) (Ne.symm hk)).symm) hn)
      exact hx.not_parallel (a i) (b p) (Ne.symm (hd p i)) r hr
    have perp : ∀ p, p ≠ m → ∀ j k, j ≠ i → k ≠ i → j ≠ k →
        c (b p) j * c (b m) j + c (b p) k * c (b m) k = 0 := by
      intro p hp j k hj hk hjk
      have := (inn j k hj hk hjk (b p) (b m)).symm.trans (bx.orth p m hp)
      rwa [show c (b m) i = 0 from h0, mul_zero, zero_add] at this
    have ne : ∀ p, p ≠ m → ∀ j, j ≠ i → c (b p) j ≠ 0 := by
      intro p hp j hj e
      obtain ⟨k, hjk, hik, -⟩ := fin3_third j i hj
      have := perp p hp j k hj (Ne.symm hik) hjk
      rw [e, zero_mul, zero_add] at this
      exact off p hp j k hj (Ne.symm hik) hjk e
        ((mul_eq_zero.1 this).resolve_right (h1 k (Ne.symm hik)))
    intro j
    by_cases hj : j = i
    swap
    · exact ne p hpm j hj
    rw [hj]
    intro e
    obtain ⟨j, k, hj, hk, hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k :=
      two_others i
    have o := (inn j k hj hk hjk (b p) (b q)).symm.trans (bx.orth p q hpq)
    rw [show c (b p) i = 0 from e, zero_mul, zero_add] at o
    have o1 := perp p hpm j k hj hk hjk
    have o2 := perp q hqm j k hj hk hjk
    have nk := h1 k hk
    have nj := h1 j hj
    have : c (b p) k * c (b q) k * (c (b m) j ^ 2 + c (b m) k ^ 2) = 0 := by
      linear_combination c (b m) j ^ 2 * o - c (b m) j * c (b q) j * o1 + c (b p) k * c (b m) k * o2
    have pos : 0 < c (b m) j ^ 2 + c (b m) k ^ 2 := by
      have : c (b m) j ≠ 0 := nj
      positivity
    exact mul_ne_zero (mul_ne_zero (ne p hpm k hk) (ne q hqm k hk)) pos.ne' this
  have i1 := int p q hpm hqm hpq
  have i2 := int q p hqm hpm (Ne.symm hpq)
  refine ⟨b p, b q, i1, i2, fun j k hj hk hjk => ?_⟩
  have o := (inn j k hj hk hjk (b p) (b q)).symm.trans (bx.orth p q hpq)
  have o1 := (inn j k hj hk hjk (b p) (b m)).symm.trans (bx.orth p m hpm)
  have o2 := (inn j k hj hk hjk (b q) (b m)).symm.trans (bx.orth q m hqm)
  rw [show c (b m) i = 0 from h0, mul_zero, zero_add] at o1 o2
  have nj : c (b m) j ≠ 0 := h1 j hj
  have n1 : c (b p) k ≠ 0 := i1 k
  have n2 : c (b q) k ≠ 0 := i2 k
  have e : c (b p) j / c (b p) k = c (b q) j / c (b q) k := by
    rw [div_eq_div_iff n1 n2]
    apply mul_right_cancel₀ nj
    linear_combination c (b q) k * o1 - c (b p) k * o2
  refine ⟨e, ?_⟩
  change 1 + (c (b p) j / c (b p) k) ^ 2 = -(c (b p) i / c (b p) k * (c (b q) i / c (b q) k))
  rw [sq]
  nth_rewrite 2 [e]
  field_simp
  linear_combination o

/-- **(4)**: in a frame of a minimal list, for every position `i` with other positions `j`, `k`
there is an interior ray `v` with `r = |v_j/v_k|` in `Γ` and `1 + r²` in `Γ` and in `F`. -/
theorem MinimalList.one_add_sq (hx : IsKS x) {T : Finset (Fin 3 → V)} (hT : MinimalList x T)
    {a : Fin 3 → V} (ha : a ∈ T) (i : Fin 3) : ∃ v, Interior (x ∘ a) (x v) ∧
      ∀ j k, j ≠ i → k ≠ i → j ≠ k → ∀ r, r = |coord (x ∘ a) (x v) j / coord (x ∘ a) (x v) k| →
        r ∈ gamma x (x ∘ a) ∧ 1 + r ^ 2 ∈ gamma x (x ∘ a) ∧ 1 + r ^ 2 ∈ cosField x := by
  obtain ⟨v, w, hv, hw, h⟩ := hT.parallel hx ha i
  refine ⟨v, hv, fun j k hj hk hjk r hr => ⟨hr ▸ abs_ratio_mem hv j k, ?_, ?_⟩⟩
  · have e := (h j k hj hk hjk).2
    have : 1 + r ^ 2 = |coord (x ∘ a) (x v) i / coord (x ∘ a) (x v) k| *
        |coord (x ∘ a) (x w) i / coord (x ∘ a) (x w) k| := by
      rw [← abs_mul, ← abs_neg, ← e, hr, sq_abs, abs_of_pos (by positivity)]
    rw [this]
    exact Submonoid.mul_mem _ (abs_ratio_mem hv i k) (abs_ratio_mem hw i k)
  · rw [hr, sq_abs]
    exact (cosField x).add_mem (cosField x).one_mem (ratio_sq_mem hx.ne_zero a v j k)

/-! ### Totally real coordinate fields -/

/-- In a totally real number field, `1 + s²` with `s ≠ 0` is no unit of the ring of integers. -/
theorem not_unit {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {s : K}
    (hs : s ≠ 0) (h1 : IsIntegral ℤ (1 + s ^ 2)) (h2 : IsIntegral ℤ (1 + s ^ 2)⁻¹) : False := by
  have real : ∀ f : K →ₐ[ℚ] ℂ, ∃ r : ℝ, r ≠ 0 ∧ f s = r := by
    intro f
    have hr : NumberField.ComplexEmbedding.IsReal (f : K →+* ℂ) :=
      NumberField.InfinitePlace.isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal _)
    refine ⟨hr.embedding s, by simpa using hs, ?_⟩
    exact (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hr s).symm
  choose g hg hfg using real
  have hN : ((Algebra.norm ℚ (1 + s ^ 2) : ℚ) : ℝ) = ∏ f : K →ₐ[ℚ] ℂ, (1 + g f ^ 2) := by
    have := Algebra.norm_eq_prod_embeddings ℚ ℂ (1 + s ^ 2)
    have e : ∀ f : K →ₐ[ℚ] ℂ, f (1 + s ^ 2) = ((1 + g f ^ 2 : ℝ) : ℂ) := by
      intro f; rw [map_add, map_one, map_pow, hfg]; push_cast; rfl
    simp only [e] at this
    rw [← Complex.ofReal_prod, eq_ratCast] at this
    exact_mod_cast this
  have big : 1 < ((Algebra.norm ℚ (1 + s ^ 2) : ℚ) : ℝ) := by
    rw [hN]
    have pos : ∀ f : K →ₐ[ℚ] ℂ, 1 < 1 + g f ^ 2 := fun f => by
      have := hg f; have : 0 < g f ^ 2 := by positivity
      linarith
    classical
    let f0 : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f0)]
    have r1 : 1 ≤ ∏ f ∈ Finset.univ.erase f0, (1 + g f ^ 2) :=
      Finset.prod_induction _ (fun r : ℝ => 1 ≤ r) (fun _ _ => one_le_mul_of_one_le_of_one_le)
        le_rfl fun f _ => (pos f).le
    nlinarith [pos f0]
  have big' : 1 < Algebra.norm ℚ (1 + s ^ 2) := by exact_mod_cast big
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ h1)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ h2)
  have hne : (1 + s ^ 2) ≠ 0 := by
    intro h; rw [h, Algebra.norm_zero] at big'; norm_num at big'
  have hmul : Algebra.norm ℚ (1 + s ^ 2) * Algebra.norm ℚ (1 + s ^ 2)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hne, map_one]
  rw [← hn, ← hm, eq_intCast, eq_intCast] at hmul
  rw [← hn, eq_intCast] at big'
  have h3 : n * m = 1 := by exact_mod_cast hmul
  have h4 : 1 < n := by exact_mod_cast big'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h | h <;> omega

/-- **Some coordinate ratio is no algebraic unit**, in every frame of a minimal list, if the
coordinate field of that frame is a totally real number field. -/
theorem MinimalList.ratio_not_unit (hx : IsKS x) {T : Finset (Fin 3 → V)} (hT : MinimalList x T)
    {a : Fin 3 → V} (ha : a ∈ T) [NumberField (coordField x (x ∘ a))]
    [NumberField.IsTotallyReal (coordField x (x ∘ a))] :
    ∃ q ∈ ratios x (x ∘ a), ¬(IsIntegral ℤ q ∧ IsIntegral ℤ q⁻¹) := by
  by_contra hall
  push Not at hall
  obtain ⟨v, w, hv, hw, h⟩ := hT.parallel hx ha 0
  have e := (h 1 2 (by decide) (by decide) (by decide)).2
  have r1 := hall _ ⟨v, 0, 2, hv 0, hv 2, rfl⟩
  have r2 := hall _ ⟨w, 0, 2, hw 0, hw 2, rfl⟩
  have m : coord (x ∘ a) (x v) 1 / coord (x ∘ a) (x v) 2 ∈ coordField x (x ∘ a) :=
    Subfield.subset_closure ⟨v, 1, 2, hv 1, hv 2, rfl⟩
  have int : ∀ z : coordField x (x ∘ a), IsIntegral ℤ (z : ℝ) → IsIntegral ℤ z := fun z hz =>
    (isIntegral_algHom_iff (algebraMap (coordField x (x ∘ a)) ℝ).toIntAlgHom
      (algebraMap (coordField x (x ∘ a)) ℝ).injective).1 hz
  refine not_unit (K := coordField x (x ∘ a)) (s := ⟨_, m⟩)
    (fun h0 => div_ne_zero (hv 1) (hv 2) (congrArg Subtype.val h0)) (int _ ?_) (int _ ?_)
  · change IsIntegral ℤ (1 + (coord (x ∘ a) (x v) 1 / coord (x ∘ a) (x v) 2) ^ 2)
    rw [e]; exact (r1.1.mul r2.1).neg
  · change IsIntegral ℤ (1 + (coord (x ∘ a) (x v) 1 / coord (x ∘ a) (x v) 2) ^ 2)⁻¹
    rw [e, inv_neg, mul_inv]; exact (r1.2.mul r2.2).neg

end CosineField
