import Fields.Colour
import Fields.Descent
import Fields.Hermite
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Rational forms: uncolourable means similar to `x² + y² + z²` -/

open scoped Matrix

namespace Fields

/-- The character `(-1) ^ ord_p`. -/
noncomputable def ordChar (p : ℕ) [Fact p.Prime] : ℚ →*₀ ℤ where
  toFun r := if r = 0 then 0 else if Even (padicValRat p r) then 1 else -1
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_eq_zero, hx, hy, or_self, ite_false, padicValRat.mul hx hy, Int.even_add]
    by_cases h1 : Even (padicValRat p x) <;> by_cases h2 : Even (padicValRat p y) <;> simp [h1, h2]

theorem ordChar_one {p : ℕ} [Fact p.Prime] {r : ℚ} (h : ordChar p r = 1) :
    r ≠ 0 ∧ Even (padicValRat p r) := by
  change (if r = 0 then (0 : ℤ) else if Even (padicValRat p r) then 1 else -1) = 1 at h
  split_ifs at h with h1 h2
  all_goals first | exact ⟨h1, h2⟩ | simp at h

variable {M : Matrix (Fin 3) (Fin 3) ℚ}

theorem common_den (M : Matrix (Fin 3) (Fin 3) ℚ) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ i j, ∃ z : ℤ, (N : ℚ) * M i j = z := by
  refine ⟨((∏ i, ∏ j, (M i j).den : ℕ) : ℤ), ?_, fun i j => ?_⟩
  · exact_mod_cast Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      (M i j).den_nz
  · obtain ⟨m, hm⟩ : (M i j).den ∣ ∏ i, ∏ j, (M i j).den :=
      (Finset.dvd_prod_of_mem (fun j => (M i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (M i j).den) (Finset.mem_univ i))
    refine ⟨m * (M i j).num, ?_⟩
    rw [hm]; nth_rw 2 [← Rat.num_div_den (M i j)]
    have := (M i j).den_nz
    push_cast; field_simp

/-- **Rational forms.**  A positive definite ternary form over `ℚ` for which the rays of `ℚ³` have
no 010-colouring is a multiple of `x² + y² + z²` in a suitable basis. -/
theorem rational_form (hM : M.IsSymm) (hpos : ∀ v, v ≠ 0 → 0 < bil M v v) (h : ¬Colourable M) :
    ∃ (c : ℚ) (e : Fin 3 → Fin 3 → ℚ), 0 < c ∧ ∀ i j, bil M (e i) (e j) = if i = j then c else 0 := by
  have ha : Anisotropic M := fun v h0 => by
    by_contra hv; exact (hpos v hv).ne' h0
  have hp : ∀ p, p.Prime → ∃ u v w, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ bil M u v = 0 ∧ bil M u w = 0 ∧
      bil M v w = 0 ∧ (M.det * bil M u u ≠ 0 ∧ Even (padicValRat p (M.det * bil M u u))) ∧
      (M.det * bil M v v ≠ 0 ∧ Even (padicValRat p (M.det * bil M v v))) := by
    intro p hp
    have := Fact.mk hp
    by_contra hn
    refine h ⟨_, character_colouring hM ha (ordChar p) ?_⟩
    rintro ⟨u, v, w, hu, hv, hw, h1, h2, h3, h4, h5, -⟩
    exact hn ⟨u, v, w, hu, hv, hw, h1, h2, h3, ordChar_one h4, ordChar_one h5⟩
  have hd : 0 < M.det := by
    obtain ⟨u, v, w, hu, hv, hw, h1, h2, h3, h4, -⟩ := hp 2 Nat.prime_two
    have e := base_det hM h1 h2 h3
    have h5 : 0 < M.det * (rows u v w).det ^ 2 := by
      rw [← e]; exact mul_pos (mul_pos (hpos u hu) (hpos v hv)) (hpos w hw)
    exact pos_of_mul_pos_left h5 (sq_nonneg _)
  let B : LinearMap.BilinForm ℚ (Fin 3 → ℚ) := Matrix.toBilin' (M.det • M)
  have hB : ∀ u v, B u v = M.det * bil M u v := by
    intro u v
    rw [← bil_smul_matrix]; exact Matrix.toBilin'_apply' _ _ _
  have hs : ∀ u v, B u v = B v u := by intro u v; rw [hB, hB, bil_comm hM]
  have hBpos : ∀ v, v ≠ 0 → 0 < B v v := by intro v hv; rw [hB]; exact mul_pos hd (hpos v hv)
  have hdt : ∀ a b c f g h, Fr B a b c f g h → ∃ r : ℚ, ((dt a b c f g h : ℤ) : ℚ) = r * r := by
    rintro a b c f g h ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩
    refine ⟨M.det ^ 2 * (rows u v w).det, ?_⟩
    have e := gram_det (M := M) u v w
    rw [Matrix.det_fin_three] at e
    simp [bil_comm hM v u, bil_comm hM w u, bil_comm hM w v] at e
    simp only [hB] at h1 h2 h3 h4 h5 h6
    unfold dt; push_cast; rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
    linear_combination M.det ^ 3 * e
  have hsq : ∀ a b c f g h, Fr B a b c f g h → IsSquare (dt a b c f g h) := by
    intro a b c f g h H
    exact Rat.isSquare_intCast_iff.1 (hdt a b c f g h H)
  have hfree : ∀ p, p.Prime → p ≠ 2 → Free B p := by
    intro p hp' _
    obtain ⟨u, v, w, -, -, -, h1, -, -, h4, h5⟩ := hp p hp'
    refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hB]
    · exact h4.1
    · exact h5.1
    · rw [h1, mul_zero]
    · exact h4.2
    · exact h5.2
  -- a first lattice
  obtain ⟨N, hN, hz⟩ := common_den (M.det • M)
  choose z hz using hz
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hBe : ∀ i j, B ((N : ℚ) • Pi.single i 1) ((N : ℚ) • Pi.single j 1) = ((N * z i j : ℤ) : ℚ) := by
    intro i j
    rw [map_smul, map_smul, LinearMap.smul_apply, Matrix.toBilin'_single]
    push_cast; rw [← hz]; simp
  have H0 : Fr B (N * z 0 0) (N * z 1 1) (N * z 2 2) (N * z 0 1) (N * z 1 2) (N * z 0 2) :=
    ⟨_, _, _, hBe 0 0, hBe 1 1, hBe 2 2, hBe 0 1, hBe 1 2, hBe 0 2⟩
  have hsymm : ∀ i j, z i j = z j i := by
    intro i j
    have : ((z i j : ℤ) : ℚ) = z j i := by
      rw [← hz, ← hz]; simp [hM.apply i j]
    exact_mod_cast this
  have hne : dt (N * z 0 0) (N * z 1 1) (N * z 2 2) (N * z 0 1) (N * z 1 2) (N * z 0 2) ≠ 0 := by
    have e : ((dt (N * z 0 0) (N * z 1 1) (N * z 2 2) (N * z 0 1) (N * z 1 2) (N * z 0 2) : ℤ) : ℚ)
        = (N : ℚ) ^ 6 * M.det ^ 4 := by
      have : (N : ℚ) ^ 6 * M.det ^ 4 = (N : ℚ) ^ 3 * ((N : ℚ) • M.det • M).det := by
        rw [Matrix.det_smul, Matrix.det_smul]; simp; ring
      rw [this, Matrix.det_fin_three]
      simp only [Matrix.smul_apply (N : ℚ), smul_eq_mul (a := (N : ℚ)), hz, hsymm 1 0, hsymm 2 0, hsymm 2 1]
      unfold dt; push_cast; ring
    intro h0; rw [h0] at e
    have : (N : ℚ) ^ 6 * M.det ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ hN') (pow_ne_zero _ hd.ne')
    exact this (by rw [← e]; simp)
  obtain ⟨r, hr⟩ := hsq _ _ _ _ _ _ H0
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hr ▸ mul_self_nonneg r :
    0 ≤ dt (N * z 0 0) (N * z 1 1) (N * z 2 2) (N * z 0 1) (N * z 1 2) (N * z 0 2))
  obtain ⟨a, b, c, f, g, h, H, hd1⟩ := unimodular hs (by simp) hsq hfree n _ _ _ _ _ _ H0 hn
    (by rintro rfl; exact hne (by rw [hn]; rfl))
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩ := orthonormal hs hBpos _ _ _ _ _ _ _ rfl H hd1
  refine ⟨M.det⁻¹, ![u, v, w], inv_pos.2 hd, ?_⟩
  have inv : ∀ u v (r : ℚ), B u v = r → bil M u v = M.det⁻¹ * r := by
    intro u v r h; rw [← h, hB]; field_simp
  intro i j
  fin_cases i <;> fin_cases j <;> simp
  · simpa using inv _ _ _ h1
  · simpa using inv _ _ _ h4
  · simpa using inv _ _ _ h6
  · simpa using inv _ _ _ ((hs v u).trans h4)
  · simpa using inv _ _ _ h2
  · simpa using inv _ _ _ h5
  · simpa using inv _ _ _ ((hs w u).trans h6)
  · simpa using inv _ _ _ ((hs w v).trans h5)
  · simpa using inv _ _ _ h3

end Fields
