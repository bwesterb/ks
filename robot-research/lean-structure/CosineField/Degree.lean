import CosineField.Statement
import Mathlib.FieldTheory.Relrank

/-! # Two square roots: the degree is 1, 2 or 4 -/

open IntermediateField

namespace CosineField

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem finrank_sqrt {s : L} (hs : ∃ a : K, s ^ 2 = algebraMap K L a) :
    Module.finrank K K⟮s⟯ = 1 ∨ Module.finrank K K⟮s⟯ = 2 := by
  obtain ⟨a, ha⟩ := hs
  have hp : (Polynomial.X ^ 2 - Polynomial.C a).Monic := Polynomial.monic_X_pow_sub_C a two_ne_zero
  have hr : Polynomial.aeval s (Polynomial.X ^ 2 - Polynomial.C a) = 0 := by simp [ha]
  have hi : IsIntegral K s := ⟨_, hp, by simpa [Polynomial.aeval_def] using hr⟩
  rw [adjoin.finrank hi]
  have h1 := Polynomial.natDegree_le_of_dvd (minpoly.dvd K s hr) hp.ne_zero
  rw [Polynomial.natDegree_X_pow_sub_C] at h1
  have := minpoly.natDegree_pos hi
  omega

theorem finrank_sqrt_eq {s : L} (hs : ∃ a : K, s ^ 2 = algebraMap K L a)
    (hn : ∀ a : K, s ≠ algebraMap K L a) : Module.finrank K K⟮s⟯ = 2 := by
  refine (finrank_sqrt hs).resolve_left fun h => ?_
  rw [finrank_adjoin_simple_eq_one_iff, mem_bot] at h
  obtain ⟨a, ha⟩ := h
  exact hn a ha.symm

theorem finrank_two_mul (s t : L) : Module.finrank K (adjoin K {s, t}) =
    Module.finrank K K⟮s⟯ * Module.finrank K⟮s⟯ K⟮s⟯⟮t⟯ := by
  rw [← adjoin_simple_adjoin_simple]
  exact (Module.finrank_mul_finrank K K⟮s⟯ K⟮s⟯⟮t⟯).symm

theorem finrank_two {s t : L} (hs : ∃ a : K, s ^ 2 = algebraMap K L a)
    (ht : ∃ a : K, t ^ 2 = algebraMap K L a) :
    Module.finrank K (adjoin K {s, t}) = 1 ∨ Module.finrank K (adjoin K {s, t}) = 2 ∨
      Module.finrank K (adjoin K {s, t}) = 4 := by
  rw [finrank_two_mul]
  obtain ⟨b, hb⟩ := ht
  have h2 : Module.finrank K⟮s⟯ K⟮s⟯⟮t⟯ = 1 ∨ Module.finrank K⟮s⟯ K⟮s⟯⟮t⟯ = 2 :=
    finrank_sqrt ⟨algebraMap K K⟮s⟯ b, by rw [hb]; rfl⟩
  rcases finrank_sqrt hs with h | h <;> rcases h2 with h' | h' <;> simp [h, h']

/-- Degree 4 if none of `s`, `t`, `s t` lies in the field (characteristic not 2). -/
theorem finrank_four {s t : L} (h2 : (2 : L) ≠ 0) (hs : ∃ a : K, s ^ 2 = algebraMap K L a)
    (ht : ∃ a : K, t ^ 2 = algebraMap K L a) (ns : ∀ a : K, s ≠ algebraMap K L a)
    (nt : ∀ a : K, t ≠ algebraMap K L a) (nst : ∀ a : K, s * t ≠ algebraMap K L a) :
    Module.finrank K (adjoin K {s, t}) = 4 := by
  obtain ⟨b, hb⟩ := ht
  obtain ⟨a, ha⟩ := hs
  rw [finrank_two_mul, finrank_sqrt_eq ⟨a, ha⟩ ns,
    finrank_sqrt_eq (K := K⟮s⟯) ⟨algebraMap K K⟮s⟯ b, by rw [hb]; rfl⟩]
  rintro ⟨y, hy⟩ (rfl : t = y)
  -- `y = p + q s`
  have hi : IsIntegral K s := ⟨Polynomial.X ^ 2 - Polynomial.C a,
    Polynomial.monic_X_pow_sub_C a two_ne_zero, by simp [ha]⟩
  have hd : Module.finrank K K⟮s⟯ = 2 := finrank_sqrt_eq ⟨a, ha⟩ ns
  obtain ⟨f, hf, hfy⟩ := (adjoin.powerBasis hi).exists_eq_aeval ⟨t, hy⟩
  have hdim : (adjoin.powerBasis hi).dim = 2 := by rw [← PowerBasis.finrank, hd]
  rw [hdim] at hf
  obtain ⟨q, p, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hf)
  have e : t = algebraMap K L q * s + algebraMap K L p := by
    have := congrArg (algebraMap K⟮s⟯ L) hfy
    simpa [adjoin.powerBasis_gen] using this
  have e2 : 2 * algebraMap K L p * algebraMap K L q * s =
      algebraMap K L b - algebraMap K L q ^ 2 * algebraMap K L a - algebraMap K L p ^ 2 := by
    rw [← hb, ← ha, e]; ring
  by_cases hq : q = 0
  · exact nt p (by rw [e, hq]; simp)
  by_cases hp : p = 0
  · exact nst (q * a) (by rw [e, hp, map_mul, ← ha, map_zero]; ring)
  have hp' : algebraMap K L p ≠ 0 := by simpa using hp
  have hq' : algebraMap K L q ≠ 0 := by simpa using hq
  refine ns ((b - q ^ 2 * a - p ^ 2) / (2 * p * q)) ?_
  simp only [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero h2 hp') hq'), ← e2]; ring

end

/-! ### The same for subfields of the real numbers -/

theorem le_adjoinTwo (F : Subfield ℝ) (s t : ℝ) : F ≤ adjoinTwo F s t :=
  fun _ h => Subfield.subset_closure (Or.inl h)

theorem relfinrank_adjoinTwo (F : Subfield ℝ) (s t : ℝ) :
    F.relfinrank (adjoinTwo F s t) = Module.finrank F (adjoin F {s, t}) := by
  rw [Subfield.relfinrank_eq_finrank_of_le (le_adjoinTwo F s t)]
  have : Subfield.extendScalars (le_adjoinTwo F s t) = adjoin F {s, t} := by
    apply le_antisymm
    · intro r hr
      have h : adjoinTwo F s t ≤ (adjoin F {s, t}).toSubfield := by
        refine Subfield.closure_le.2 ?_
        rintro r (hr | hr)
        · exact (adjoin F {s, t}).algebraMap_mem ⟨r, hr⟩
        · exact subset_adjoin F _ hr
      exact h hr
    · exact adjoin_le_iff.2 fun r hr => Subfield.subset_closure (Or.inr hr)
  rw [this]

theorem degree_adjoinTwo {F : Subfield ℝ} {s t : ℝ} (hs : s ^ 2 ∈ F) (ht : t ^ 2 ∈ F) :
    F.relfinrank (adjoinTwo F s t) = 1 ∨ F.relfinrank (adjoinTwo F s t) = 2 ∨
      F.relfinrank (adjoinTwo F s t) = 4 := by
  rw [relfinrank_adjoinTwo]
  exact finrank_two ⟨⟨_, hs⟩, rfl⟩ ⟨⟨_, ht⟩, rfl⟩

theorem degree_four {F : Subfield ℝ} {s t : ℝ} (hs : s ^ 2 ∈ F) (ht : t ^ 2 ∈ F)
    (ns : s ∉ F) (nt : t ∉ F) (nst : s * t ∉ F) : F.relfinrank (adjoinTwo F s t) = 4 := by
  rw [relfinrank_adjoinTwo]
  exact finrank_four two_ne_zero ⟨⟨_, hs⟩, rfl⟩ ⟨⟨_, ht⟩, rfl⟩ (fun a h => ns (h ▸ a.2))
    (fun a h => nt (h ▸ a.2)) (fun a h => nst (h ▸ a.2))

theorem degree_two {F : Subfield ℝ} {s t : ℝ} (hs : s ^ 2 ∈ F) (ns : s ∉ F) (ht : t ∈ F) :
    F.relfinrank (adjoinTwo F s t) = 2 := by
  have h : ∀ a : F, s ≠ algebraMap F ℝ a := fun a h => ns (h ▸ a.2)
  rw [relfinrank_adjoinTwo, finrank_two_mul, finrank_sqrt_eq ⟨⟨_, hs⟩, rfl⟩ h]
  have : Module.finrank F⟮s⟯ F⟮s⟯⟮t⟯ = 1 :=
    finrank_adjoin_simple_eq_one_iff.2 (mem_bot.2 ⟨algebraMap F F⟮s⟯ ⟨t, ht⟩, rfl⟩)
  rw [this]

theorem degree_one {F : Subfield ℝ} {s t : ℝ} (hs : s ∈ F) (ht : t ∈ F) :
    F.relfinrank (adjoinTwo F s t) = 1 := by
  rw [Subfield.relfinrank_eq_one_iff]
  refine Subfield.closure_le.2 ?_
  rintro r (hr | rfl | hr)
  · exact hr
  · exact hs
  · rw [Set.mem_singleton_iff.1 hr]; exact ht

end CosineField
