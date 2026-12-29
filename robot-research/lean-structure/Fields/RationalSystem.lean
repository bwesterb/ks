import Fields.Rational
import Fields.System
import Fields.ModFour

/-! # Systems with rational invariants are systems of whole-number rays -/

namespace Fields

open TriangleRules
open scoped InnerProductSpace

variable {V : Type}

theorem inner_intRay (u v : Fin 3 → ℤ) : ⟪intRay u, intRay v⟫_ℝ = ((∑ i, u i * v i : ℤ) : ℝ) := by
  simp [intRay, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- Coordinates in any field whose image in `ℝ` contains the invariants. -/
theorem coordinates_of_range {K : Type*} [Field K] (ι : K →+* ℝ) {x : V → E} (hx : IsKS x)
    (h : ∀ a l, ∃ k, ι k = invariant x a l) : ∃ (a b c : K) (y : V → Fin 3 → K),
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ HasCoordinates ι (diag3 a b c) y x := by
  obtain ⟨a, b, c, y, ha, hb, hc, B, h1, h2⟩ := coordinates hx ι.fieldRange (fun a l => h a l)
  have hs : ∀ k : ι.fieldRange, ∃ k' : K, ι k' = k := fun k => k.2
  choose f hf using hs
  have hf0 : ∀ k, k ≠ 0 → f k ≠ 0 := fun k hk h0 => hk (Subtype.ext (by rw [← hf, h0]; simp))
  refine ⟨f a, f b, f c, fun v i => f (y v i), hf0 a ha, hf0 b hb, hf0 c hc, B, ?_, ?_⟩
  · intro i j; rw [h1]; fin_cases i <;> fin_cases j <;> simp [diag3, hf]
  · intro v; obtain ⟨r, hr, h⟩ := h2 v
    exact ⟨r, hr, by rw [h]; simp [hf]⟩

/-- **A system with rational invariants consists of whole-number rays after a rotation.** -/
theorem integer_coordinates {x : V → E} (hx : IsKS x)
    (h : ∀ a l, ∃ q : ℚ, (q : ℝ) = invariant x a l) : ∃ z : V → Fin 3 → ℤ, IntegerCoordinates x z := by
  let ι : ℚ →+* ℝ := Rat.castHom ℝ
  obtain ⟨a, b, c, y, -, -, -, H⟩ := coordinates_of_range ι hx (fun a l => h a l)
  set M := diag3 a b c
  obtain ⟨c, e, hc, he⟩ := rational_form H.symm (fun v hv => by
    have := H.pos v hv; exact (Rat.cast_pos (K := ℝ)).1 this) (not_colourable hx H)
  have hy := H.coord_ne_zero hx.ne_zero
  obtain ⟨B, hB, hBx⟩ := H
  choose r hr hBx using hBx
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hsc : √(c : ℝ) ≠ 0 := (Real.sqrt_pos.2 hc').ne'
  have hsq : √(c : ℝ) * √(c : ℝ) = c := Real.mul_self_sqrt hc'.le
  -- the orthonormal basis
  let f : Fin 3 → E := fun j => (√(c : ℝ))⁻¹ • ∑ i, ι (e j i) • B i
  have hf : ∀ i j, ⟪f i, f j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    simp only [f]
    rw [real_inner_smul_left, real_inner_smul_right, inner_basis hB, he]
    by_cases hij : i = j
    · simp only [hij, ite_true, ι, Rat.coe_castHom]
      rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ hc'.ne']
    · simp [hij]
  have hon : Orthonormal ℝ f := orthonormal_iff_ite.2 hf
  let bs : OrthonormalBasis (Fin 3) ℝ E :=
    (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis (by simpa using hon)
  have hbs : ∀ j, bs j = f j := fun j => by simp [bs]
  have hcoord : ∀ v j, bs.repr (x v) j = r v * (√(c : ℝ))⁻¹ * ι (bil M (e j) (y v)) := by
    intro v j
    rw [bs.repr_apply_apply, hbs, hBx v]
    simp only [f]
    rw [real_inner_smul_left, real_inner_smul_right, inner_basis hB]; ring
  -- clear denominators
  have hex : ∀ v, ∃ (t : ℚ) (z : Fin 3 → ℤ), t ≠ 0 ∧ (∀ j, t * bil M (e j) (y v) = z j) ∧
      ∃ i, Odd (z i) := by
    intro v
    have hne : ¬(bil M (e 0) (y v) = 0 ∧ bil M (e 1) (y v) = 0 ∧ bil M (e 2) (y v) = 0) := by
      rintro ⟨h0, h1, h2⟩
      apply hx.ne_zero v
      apply bs.repr.injective
      ext j; rw [hcoord]
      fin_cases j <;> simp [h0, h1, h2]
    obtain ⟨t, i, j, k, ht, h1, h2, h3, h4⟩ := primitive 2 _ _ _ hne
    refine ⟨t, ![i, j, k], ht, ?_, ?_⟩
    · intro l; fin_cases l <;> simp [h1, h2, h3]
    · by_contra hn
      push Not at hn
      have a := hn 0; have b := hn 1; have c := hn 2
      simp only [Int.not_odd_iff_even, even_iff_two_dvd] at a b c
      exact h4 ⟨a, b, c⟩
  choose t z ht hz hodd using hex
  refine ⟨z, bs.repr, fun v => ⟨hodd v, r v * (√(c : ℝ))⁻¹ * (t v : ℝ)⁻¹, ?_, ?_⟩⟩
  · have : (t v : ℝ) ≠ 0 := by exact_mod_cast ht v
    exact mul_ne_zero (mul_ne_zero (hr v) (inv_ne_zero hsc)) (inv_ne_zero this)
  · ext j
    have h1 : (t v : ℝ) ≠ 0 := by exact_mod_cast ht v
    have h2 : (t v : ℝ) * ι (bil M (e j) (y v)) = (z v j : ℝ) := by
      have := hz v j
      have h3 : ((t v * bil M (e j) (y v) : ℚ) : ℝ) = ((z v j : ℤ) : ℚ) := by rw [this]
      simpa [ι] using h3
    rw [hcoord]
    simp only [PiLp.smul_apply, smul_eq_mul, intRay]
    rw [← h2]; field_simp

theorem IntegerCoordinates.orth {x : V → E} {z : V → Fin 3 → ℤ} (h : IntegerCoordinates x z)
    (u v : V) : ⟪x u, x v⟫_ℝ = 0 ↔ ∑ i, z u i * z v i = 0 := by
  obtain ⟨R, h⟩ := h
  obtain ⟨-, r, hr, h1⟩ := h u
  obtain ⟨-, s, hs, h2⟩ := h v
  rw [← R.inner_map_map, h1, h2, real_inner_smul_left, real_inner_smul_right, inner_intRay]
  simp only [mul_eq_zero, hr, hs, false_or]
  exact_mod_cast Iff.rfl

/-- **Bases of all three types**, for a system of whole-number rays. -/
theorem three_kinds_of_bases {x : V → E} (hx : IsKS x) {z : V → Fin 3 → ℤ}
    (h : IntegerCoordinates x z) : ∀ t ∈ [(1, 1, 1), (1, 2, 2), (3, 2, 2)], ∃ u v w,
      ⟪x u, x v⟫_ℝ = 0 ∧ ⟪x u, x w⟫_ℝ = 0 ∧ ⟪x v, x w⟫_ℝ = 0 ∧
      oddCount (z u) = t.1 ∧ oddCount (z v) = t.2.1 ∧ oddCount (z w) = t.2.2 :=
  weights hx z (fun v => by obtain ⟨_, h⟩ := h; exact (h v).1) fun u v => (h.orth u v).1

end Fields
