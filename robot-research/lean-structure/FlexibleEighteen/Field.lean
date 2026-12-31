import FlexibleEighteen.Place
import Mathlib.FieldTheory.KummerPolynomial

/-! # Section 3: the field of squared cosines is `ℚ(t, v)`, `v² = f(t)`; degree two at the centre -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares IntermediateField Polynomial
open SevenAndThree (RealRays)
open RigidFifteen (cosField cosSq_inner)

namespace FlexibleEighteen

theorem mem_tab (K : IntermediateField ℚ ℝ) {x y z : ℝ} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (i : Fin 18) (k : Fin 3) : tab x y z i k ∈ K := by
  have e : tab x y z i k = ((tab (⟨x, hx⟩ : K) ⟨y, hy⟩ ⟨z, hz⟩ i k : K) : ℝ) := (map_tab (algebraMap K ℝ) ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ i k).symm
  rw [e]; exact SetLike.coe_mem _

theorem mem_F (K : IntermediateField ℚ ℝ) {t : ℝ} (hx : xOf t ∈ K) (hy : yOf t ∈ K) (hz : zOf t ∈ K) (i j : Fin 18) : F t i j ∈ K := by
  have T := mem_tab K hx hy hz
  exact add_mem (add_mem (mul_mem (mul_mem hx (T i 0)) (T j 0)) (mul_mem (mul_mem hy (T i 1)) (T j 1))) (mul_mem (T i 2) (T j 2))

/-- **`c(0, 11) = y z² / (1 + y z²)`.** -/
theorem cos_zero_eleven {t : ℝ} (ht : 0 < t) : cosSq (rays t 0) (rays t 11) = yOf t * zOf t ^ 2 / (1 + yOf t * zOf t ^ 2) := by
  have hy : 0 < yOf t := by unfold yOf; positivity
  have : 0 < 1 + yOf t * zOf t ^ 2 := by positivity
  rw [cosSq_inner, inner_rays ht, inner_rays ht, inner_rays ht]
  simp [F, form, tab]
  field_simp
  ring

theorem two_mem (K : IntermediateField ℚ ℝ) : (2 : ℝ) ∈ K := by simp

/-- `v = (2(x² - x + 1)z + x)/x²` in terms of `t`. -/
theorem v_eq (t : ℝ) : √(f t) = 2 * (1 - t + t ^ 2) * zOf t + t := by
  have q := q_pos t
  unfold zOf; field_simp; ring

/-- **The field of squared cosines is `ℚ(t, v)` with `v = √f(t)`** (section 3). -/
theorem field_rays {t : ℝ} (h : Good t) : cosField (rays t) = ℚ⟮t, √(f t)⟯ := by
  have ht := h.1
  have q := q_pos t
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
  · rintro _ ⟨i, j, rfl⟩
    have mt : t ∈ ℚ⟮t, √(f t)⟯ := subset_adjoin _ _ (by simp)
    have mv : √(f t) ∈ ℚ⟮t, √(f t)⟯ := subset_adjoin _ _ (by simp)
    have hx : xOf t ∈ ℚ⟮t, √(f t)⟯ := div_mem (one_mem _) mt
    have hy : yOf t ∈ ℚ⟮t, √(f t)⟯ := div_mem (one_mem _) (add_mem (one_mem _) mt)
    have hz : zOf t ∈ ℚ⟮t, √(f t)⟯ := div_mem (sub_mem mv mt) (mul_mem (two_mem _) (add_mem (sub_mem (one_mem _) mt) (pow_mem mt 2)))
    rw [SetLike.mem_coe, cosSq_inner, inner_rays ht, inner_rays ht, inner_rays ht]
    exact div_mem (pow_mem (mem_F _ hx hy hz i j) 2) (mul_mem (mem_F _ hx hy hz i i) (mem_F _ hx hy hz j j))
  · have c1 : 1 / (1 + t) ∈ cosField (rays t) := cos_nine_one ht ▸ subset_adjoin _ _ ⟨9, 1, rfl⟩
    have mt : t ∈ cosField (rays t) := by
      have key : ∀ K : IntermediateField ℚ ℝ, 1 / (1 + t) ∈ K → t ∈ K := fun K c => by
        have e : t = (1 / (1 + t))⁻¹ - 1 := by rw [one_div, inv_inv]; ring
        rw [e]; exact sub_mem (inv_mem c) (one_mem _)
      exact key _ c1
    have hx : xOf t ∈ cosField (rays t) := div_mem (one_mem _) mt
    have hy : yOf t ∈ cosField (rays t) := div_mem (one_mem _) (add_mem (one_mem _) mt)
    have c2 : yOf t * zOf t ^ 2 / (1 + yOf t * zOf t ^ 2) ∈ cosField (rays t) := cos_zero_eleven ht ▸ subset_adjoin _ _ ⟨0, 11, rfl⟩
    have y0 : 0 < yOf t := by unfold yOf; positivity
    have x0 : 0 < xOf t := by unfold xOf; positivity
    have p : 0 < 1 + yOf t * zOf t ^ 2 := by positivity
    have hz2 : zOf t ^ 2 ∈ cosField (rays t) := by
      have e : zOf t ^ 2 = yOf t * zOf t ^ 2 / (1 + yOf t * zOf t ^ 2) / ((1 - yOf t * zOf t ^ 2 / (1 + yOf t * zOf t ^ 2)) * yOf t) := by
        have : 1 - yOf t * zOf t ^ 2 / (1 + yOf t * zOf t ^ 2) = 1 / (1 + yOf t * zOf t ^ 2) := by field_simp; ring
        rw [this]; field_simp
      rw [e]; exact div_mem c2 (mul_mem (sub_mem (one_mem _) c2) hy)
    have hz : zOf t ∈ cosField (rays t) := by
      have e : zOf t = -((xOf t - 1) ^ 2 + yOf t * (xOf t ^ 2 - xOf t + 1) * zOf t ^ 2) / (xOf t * yOf t) := by
        field_simp; linear_combination rel2 ht h.2.1.le
      rw [e]
      exact div_mem (neg_mem (add_mem (pow_mem (sub_mem hx (one_mem _)) 2) (mul_mem (mul_mem hy (add_mem (sub_mem (pow_mem hx 2) hx) (one_mem _))) hz2))) (mul_mem hx hy)
    rintro x (rfl | hx')
    · exact mt
    · rw [Set.mem_singleton_iff.1 hx', v_eq]
      exact add_mem (mul_mem (mul_mem (two_mem _) (add_mem (sub_mem (one_mem _) mt) (pow_mem mt 2))) hz) mt

/-- **A square root that is not in `ℚ(t)` doubles the degree.** -/
theorem finrank_sqrt {t v a : ℝ} (ha : a ∈ ℚ⟮t⟯) (hv : v ^ 2 = a) (ns : ∀ b ∈ ℚ⟮t⟯, b ^ 2 ≠ a) : Module.finrank ℚ ℚ⟮t, v⟯ = 2 * Module.finrank ℚ ℚ⟮t⟯ := by
  have irr : Irreducible (X ^ 2 - C (⟨a, ha⟩ : ℚ⟮t⟯)) := X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b e => ns b b.2 (by simpa using congrArg Subtype.val e))
  have root : aeval v (X ^ 2 - C (⟨a, ha⟩ : ℚ⟮t⟯)) = 0 := by simp [hv]
  have mon : (X ^ 2 - C (⟨a, ha⟩ : ℚ⟮t⟯)).Monic := monic_X_pow_sub_C _ (by norm_num)
  have mp := minpoly.eq_of_irreducible_of_monic irr root mon
  have int : IsIntegral ℚ⟮t⟯ v := ⟨_, mon, root⟩
  have d2 : Module.finrank ℚ⟮t⟯ ℚ⟮t⟯⟮v⟯ = 2 := by rw [adjoin.finrank int, ← mp, natDegree_X_pow_sub_C]
  have tower := Module.finrank_mul_finrank ℚ ℚ⟮t⟯ ℚ⟮t⟯⟮v⟯
  rw [d2] at tower
  rw [← adjoin_simple_adjoin_simple]
  change Module.finrank ℚ ℚ⟮t⟯⟮v⟯ = _
  omega

/-- A square root in `ℚ(t)` changes nothing. -/
theorem adjoin_mem {t v : ℝ} (hv : v ∈ ℚ⟮t⟯) : ℚ⟮t, v⟯ = ℚ⟮t⟯ := by
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (by simp))
  rintro x (rfl | hx)
  · exact mem_adjoin_simple_self ℚ x
  · rw [Set.mem_singleton_iff.1 hx]; exact hv

theorem rat_mem (K : IntermediateField ℚ ℝ) (q : ℚ) : (q : ℝ) ∈ K := by simp

/-- **At the centre `x = 4/5` the field is `ℚ(√211)`, of degree two.** -/
theorem degree_two : Module.finrank ℚ (cosField (rays (5 / 4))) = 2 := by
  have bot : ℚ⟮(5 / 4 : ℝ)⟯ = ⊥ := adjoin_simple_eq_bot_iff.2 (mem_bot.2 ⟨5 / 4, by norm_num⟩)
  rw [field_rays good_at, finrank_sqrt (a := f (5 / 4)) ?_ (Real.sq_sqrt (by rw [f_at]; norm_num)) ?_]
  · rw [bot, IntermediateField.finrank_bot]
  · rw [f_at]; have := rat_mem ℚ⟮(5 / 4 : ℝ)⟯ (211 / 256); push_cast at this; exact this
  · intro b hb e
    rw [bot, mem_bot] at hb
    obtain ⟨q, rfl⟩ := hb
    rw [f_at] at e
    have irr : Irrational (√(211 : ℝ)) := by
      have := Nat.Prime.irrational_sqrt (p := 211) (by norm_num); simpa using this
    refine irr ⟨|16 * q|, ?_⟩
    have e2 : (211 : ℝ) = (16 * (q : ℝ)) ^ 2 := by
      have : ((q : ℝ)) ^ 2 = 211 / 256 := e
      linarith [this]
    rw [e2, Real.sqrt_sq_eq_abs]; push_cast; rfl

end FlexibleEighteen
