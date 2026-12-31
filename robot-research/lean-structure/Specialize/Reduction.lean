import Specialize.PoleStatement
import DyadicAngles.Main

/-! # Reduction of real numbers at a binary place of a subfield -/

open scoped WithZero
open WithZero DyadicAngles

namespace Specialize

/-- A binary place of a subfield `K` of `ℝ` extends to a ring `R` of real numbers, closed under square roots, with a map to `𝔽₂`. -/
theorem exists_reduction {K : Subfield ℝ} {v : Valuation K ℤᵐ⁰} (hv : BinaryPlace v) :
    ∃ (R : Subring ℝ) (φ : R →+* ZMod 2), (∀ t : ℝ, t ^ 2 ∈ R → t ∈ R) ∧
      ∀ (s : ℝ) (t : K), s ^ 2 = t → (s ∈ R ↔ v t ≤ 1) ∧ (s ∈ R → (ext φ s = 1 ↔ v t = 1)) := by
  let A : Subring ℝ := v.integer.map K.subtype
  let I : Ideal A :=
    { carrier := {a | ∃ t : K, (t : ℝ) = a ∧ v t < 1}
      add_mem' := by
        rintro a b ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
        exact ⟨s + t, by push_cast; rw [hs, ht], v.map_add_lt h1 h2⟩
      zero_mem' := ⟨0, by simp, by rw [map_zero]; exact zero_lt_one⟩
      smul_mem' := by
        rintro ⟨_, s, hs, rfl⟩ b ⟨t, ht, h⟩
        have hs' : v s ≤ 1 := hs
        refine ⟨s * t, by push_cast; rw [ht]; rfl, ?_⟩
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hs') h }
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    rintro ⟨t, ht, h⟩
    have : t = 1 := Subtype.ext ht
    rw [this, map_one] at h; exact lt_irrefl _ h
  obtain ⟨O, hO, h1, h2⟩ := exists_over I hI ⟨2, by push_cast; rfl, hv.two⟩
  have int : ∀ t : K, v t ≤ 1 → (t : ℝ) ∈ O := fun t ht => h1 _ ⟨t, ht, rfl⟩
  have non : ∀ t : K, v t < 1 → (t : ℝ) ∈ O.nonunits := fun t ht => h2 ⟨t, t, ht.le, rfl⟩ ⟨t, rfl, ht⟩
  have int' : ∀ t : K, (t : ℝ) ∈ O → v t ≤ 1 := by
    intro t ht
    by_contra h
    push Not at h
    have t0 : v t ≠ 0 := (zero_lt_one.trans h).ne'
    have := non t⁻¹ (by rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_iff.2 t0)).2 h)
    rw [ValuationSubring.mem_nonunits_iff_or] at this
    rcases this with h | h
    · have : t = 0 := by simpa using h
      rw [this, map_zero] at t0; exact t0 rfl
    · apply h; push_cast; rwa [inv_inv]
  have non' : ∀ t : K, v t = 1 → (t : ℝ) ∉ O.nonunits := by
    intro t ht h
    rw [ValuationSubring.mem_nonunits_iff_or] at h
    rcases h with h | h
    · have : t = 0 := by exact_mod_cast h
      rw [this, map_zero] at ht; exact zero_ne_one ht
    · apply h
      have := int t⁻¹ (by rw [map_inv₀, ht, inv_one])
      exact_mod_cast this
  have fix : ∀ t : K, v t ≤ 1 → (t : ℝ) ∈ fixRing hO 1 := by
    intro t ht
    rw [mem_fix, reduces_iff]
    refine ⟨int t ht, ?_⟩
    have := non (t ^ 2 - t) (by
      rw [show t ^ 2 - t = t * (t - 1) by ring, map_mul]
      rcases lt_or_eq_of_le ht with h | h
      · refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) h
        exact (v.map_sub_le ht (by rw [map_one]))
      · rw [h, one_mul]; exact hv.residue t h)
    exact_mod_cast this
  obtain ⟨φ, hφ⟩ := map_two hO
  have root := fix_root hO (n := 1)
  refine ⟨fixRing hO 1, φ, root, fun s t hst => ?_⟩
  have m : s ∈ fixRing hO 1 ↔ v t ≤ 1 := by
    constructor
    · intro h
      have := ((mem_fix hO).1 ((fixRing hO 1).pow_mem h 2)).1
      rw [hst] at this; exact int' t this
    · intro h; refine root s ?_; rw [hst]; exact fix t h
  refine ⟨m, fun h => ?_⟩
  have ht := m.1 h
  have e : ext φ s = φ ⟨t, fix t ht⟩ := by
    have : ext φ (s * s) = ext φ s := by
      rw [ext_mul φ h h]; exact (by decide : ∀ a : ZMod 2, a * a = a) _
    rw [← this, ← ext_of φ (fix t ht), ← hst, pow_two]
  have bit : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  rw [e]
  constructor
  · intro h1
    by_contra hne
    have hz : resHom hO 1 ⟨t, fix t ht⟩ = 0 := residue_zero.2 (non t (lt_of_le_of_ne ht hne))
    have := hφ (1 - ⟨t, fix t ht⟩) (by rw [map_sub, map_one, h1, sub_self])
    rw [map_sub, map_one, hz, sub_zero] at this
    exact one_ne_zero this
  · intro h1
    by_contra hne
    exact non' t h1 (residue_zero.1 (hφ _ (bit _ hne)))

end Specialize
