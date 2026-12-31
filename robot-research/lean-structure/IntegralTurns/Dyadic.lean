import IntegralTurns.Space
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic

/-! # Section 4: places over 2, and valuations of smaller and larger fields -/

open scoped InnerProductSpace
open Complex TriangleRules BowTies FrameRings DyadicAngles

namespace IntegralTurns

/-- **Every valuation ring of a field extends to every larger field.** -/
theorem exists_extension {K L : Type*} [Field K] [Field L] (f : K →+* L) (P : ValuationSubring K) :
    ∃ O : ValuationSubring L, (∀ t, f t ∈ O ↔ t ∈ P) ∧ ∀ t, t ∈ P.nonunits → f t ∈ O.nonunits := by
  let e := P.toSubring.equivMapOfInjective f f.injective
  let I : Ideal (P.toSubring.map f) := (IsLocalRing.maximalIdeal P).comap (e.symm : _ →+* P)
  have hI : I ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal P).ne_top
  obtain ⟨O, h, k⟩ := I.image_subset_nonunits_valuationSubring hI
  have h1 : ∀ t, t ∈ P → f t ∈ O := fun t ht => h ⟨t, ht, rfl⟩
  have h2 : ∀ t, t ∈ P.nonunits → f t ∈ O.nonunits := by
    intro t ht
    have htP : t ∈ P := P.nonunits_subset ht
    refine k ⟨e ⟨t, htP⟩, ?_, rfl⟩
    change e.symm (e ⟨t, htP⟩) ∈ IsLocalRing.maximalIdeal P
    rw [e.symm_apply_apply]
    exact ValuationSubring.coe_mem_nonunits_iff.1 ht
  refine ⟨O, fun t => ⟨fun ht => ?_, h1 t⟩, h2⟩
  by_contra hn
  have h0 : t ≠ 0 := by rintro rfl; exact hn P.zero_mem
  have h3 := h2 t⁻¹ (by
    rw [ValuationSubring.mem_nonunits_iff, map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun k => hn ((P.valuation_le_one_iff t).1 k)))
  rw [ValuationSubring.mem_nonunits_iff, map_inv₀, map_inv₀] at h3
  have h4 := (O.valuation_le_one_iff _).2 ht
  have h5 : O.valuation (f t) ≠ 0 := by rw [Ne, map_eq_zero, map_eq_zero]; exact h0
  exact absurd h3 (not_lt.2 ((one_le_inv₀ (zero_lt_iff.2 h5)).2 h4))

section Roots
variable {K : Type*} [Field K] {O : ValuationSubring K}

theorem expand {a : K} (ha : a ∈ O) (n : ℕ) : ∃ c ∈ O, (1 + a) ^ n = 1 + n * a + a ^ 2 * c := by
  induction n with
  | zero => exact ⟨0, O.zero_mem, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨n + c + a * c, O.add_mem _ _ (O.add_mem _ _ (natCast_mem O n) hc) (O.mul_mem _ _ ha hc), ?_⟩
    rw [pow_succ, e]; push_cast; ring

/-- **The only root of unity in `1 + 4 O` is 1**, if 2 is in the maximal ideal of `O` and `2 ≠ 0`. -/
theorem root_one (h2 : (2 : K) ∈ O.nonunits) (h0 : (2 : K) ≠ 0) : ∀ n : ℕ, 0 < n → ∀ b ∈ O, (1 + 4 * b) ^ n = 1 → 4 * b = 0 := by
  have v2 : O.valuation (2 : K) < 1 := (ValuationSubring.mem_nonunits_iff O).1 h2
  have m2 : (2 : K) ∈ O := (O.valuation_le_one_iff _).1 v2.le
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn b hb h
  have h4b : 4 * b ∈ O := by
    rw [show 4 * b = 2 * (2 * b) by ring]; exact O.mul_mem _ _ m2 (O.mul_mem _ _ m2 hb)
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- the square root of 1 is 1 or -1, and -1 is not in `1 + 4 O`
    have hs : ((1 + 4 * b) ^ m - 1) * ((1 + 4 * b) ^ m + 1) = 0 := by
      have : (1 + 4 * b) ^ n = (1 + 4 * b) ^ m * (1 + 4 * b) ^ m := by rw [hm, pow_add]
      linear_combination h - this
    rcases mul_eq_zero.1 hs with e | e
    · exact ih m (by omega) (by omega) b hb (by linear_combination e)
    · exfalso
      obtain ⟨c, hc, e'⟩ := expand h4b m
      rw [e'] at e
      have h1 : (2 : K) * (1 + 2 * (m * b + 4 * b ^ 2 * c)) = 0 := by linear_combination e
      have h3 : 1 + 2 * (m * b + 4 * b ^ 2 * c) = 0 := (mul_eq_zero.1 h1).resolve_left h0
      have h5 : m * b + 4 * b ^ 2 * c ∈ O := by
        refine O.add_mem _ _ (O.mul_mem _ _ (natCast_mem O m) hb) ?_
        rw [show 4 * b ^ 2 * c = 4 * b * (b * c) by ring]; exact O.mul_mem _ _ h4b (O.mul_mem _ _ hb hc)
      have h6 : O.valuation (2 * (m * b + 4 * b ^ 2 * c)) < 1 := by
        rw [map_mul]; exact mul_lt_one_of_lt_of_le v2 ((O.valuation_le_one_iff _).2 h5)
      rw [show 2 * (m * b + 4 * b ^ 2 * c) = -1 by linear_combination h3, Valuation.map_neg, map_one] at h6
      exact lt_irrefl _ h6
  · obtain ⟨c, hc, e⟩ := expand h4b n
    have h1 : 4 * b * (1 + 2 * (m + 2 * b * c)) = 0 := by
      have : (n : K) = 2 * m + 1 := by rw [hm]; push_cast; ring
      rw [h, this] at e; linear_combination -e
    refine (mul_eq_zero.1 h1).resolve_right fun h3 => ?_
    have h5 : m + 2 * b * c ∈ O := O.add_mem _ _ (natCast_mem O m) (O.mul_mem _ _ (O.mul_mem _ _ m2 hb) hc)
    have h6 : O.valuation (2 * (m + 2 * b * c)) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le v2 ((O.valuation_le_one_iff _).2 h5)
    rw [show 2 * (m + 2 * b * c) = -1 by linear_combination h3, Valuation.map_neg, map_one] at h6
    exact lt_irrefl _ h6
end Roots

variable {O : ValuationSubring ℝ}

/-- **Section 4**: at a place over 2, if `cos θ` is integral and `θ` is a rational multiple of `π`, then `θ` is a multiple of `π/2`. -/
theorem quarter_of_rational (hO : OverTwo O) {θ : ℝ} (hc : Real.cos θ ∈ O) (hr : RationalAngle θ) : Real.sin θ * Real.cos θ = 0 := by
  obtain ⟨O', h1, h2⟩ := exists_extension Complex.ofRealHom O
  have two : (2 : ℂ) ∈ O'.nonunits := by simpa using h2 2 hO
  have hs := (cos_sin_mem θ).1.1 hc
  have mc : ((Real.cos θ : ℝ) : ℂ) ∈ O' := (h1 _).2 hc
  have ms : ((Real.sin θ : ℝ) : ℂ) ∈ O' := (h1 _).2 hs
  have mi : I ∈ O' := by
    rcases O'.mem_or_inv_mem I with h | h
    · exact h
    · rw [inv_I] at h; simpa using O'.neg_mem _ h
  set c : ℂ := ((Real.cos θ : ℝ) : ℂ) with hcdef
  set s : ℂ := ((Real.sin θ : ℝ) : ℂ) with hsdef
  have cs : c ^ 2 + s ^ 2 = 1 := by
    rw [hcdef, hsdef]; exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hz : Complex.exp (θ * I) = c + s * I := by rw [Complex.exp_mul_I, hcdef, hsdef, ofReal_cos, ofReal_sin]
  set z := c + s * I with hzdef
  have mz : z ∈ O' := O'.add_mem _ _ mc (O'.mul_mem _ _ ms mi)
  have a1 : z ^ 2 - 1 = 2 * (I * s * z) := by rw [hzdef]; linear_combination cs - s ^ 2 * I_sq
  have a2 : z ^ 2 + 1 = 2 * (c * z) := by rw [hzdef]; linear_combination -cs + s ^ 2 * I_sq
  have a3 : z ^ 4 = 1 + 4 * (I * s * z * (c * z)) := by
    have : (z ^ 2 - 1) * (z ^ 2 + 1) = 4 * (I * s * z * (c * z)) := by rw [a1, a2]; ring
    linear_combination this
  obtain ⟨r, hr⟩ := hr
  have hroot : (z ^ 4) ^ (2 * r.den) = 1 := by
    rw [← hz, ← pow_mul, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨4 * r.num, ?_⟩
    have e : (r : ℂ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    rw [hr]; push_cast
    linear_combination (8 * (Real.pi : ℂ) * I) * e
  rw [a3] at hroot
  have h0 := root_one two two_ne_zero _ (Nat.mul_pos two_pos r.den_pos) _
    (O'.mul_mem _ _ (O'.mul_mem _ _ (O'.mul_mem _ _ mi ms) mz) (O'.mul_mem _ _ mc mz)) hroot
  have z0 : z ≠ 0 := by rw [← hz]; exact Complex.exp_ne_zero _
  have : s * c = 0 := by
    have h : (4 * I * z ^ 2) * (s * c) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (pow_ne_zero 2 z0))
  rw [hcdef, hsdef] at this
  exact_mod_cast this

variable {V : Type} {x : V → E}

/-- **Section 4: at every place over 2 an integral turn between two different frames is no rational multiple of `π`.** -/
theorem irrational (hx : IsRays x) (hO : OverTwo O) {v a b : V} {F G : Frame (orthGraph x)} (hne : F ≠ G) (h : Integral x O v F G) (ha : a ∈ F)
    (hav : a ≠ v) (hb : b ∈ G) (hbv : b ≠ v) : ¬RationalAngle (InnerProductGeometry.angle (x a) (x b)) := by
  intro hr
  have hc := h.2.2 a ha hav b hb hbv
  rw [sqCos_eq, sq_mem] at hc
  apply hne
  by_cases hab : a = b
  · subst hab; exact frame_unique hx hav.symm h.1 ha h.2.1 hb
  rcases mul_eq_zero.1 (quarter_of_rational hO hc hr) with e | e
  · exfalso
    rcases InnerProductGeometry.sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi.1 e with e | e
    · obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.1 e
      exact hx.not_parallel a b hab r hr
    · obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.1 e
      exact hx.not_parallel a b hab r hr
  · have o : ⟪x a, x b⟫_ℝ = 0 := InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.2 (by
      have h0 := InnerProductGeometry.angle_nonneg (x a) (x b)
      have h1 := InnerProductGeometry.angle_le_pi (x a) (x b)
      exact Real.injOn_cos ⟨h0, h1⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ (by rw [e, Real.cos_pi_div_two]))
    obtain ⟨B, b1, b2, b3⟩ := frame_of_triangle (F.adj h.1 ha hav.symm) (G.adj h.2.1 hb hbv.symm) ⟨hab, o⟩
    exact (frame_unique hx hav.symm h.1 ha b1 b2).trans (frame_unique hx hbv.symm b1 b3 h.2.1 hb)

end IntegralTurns
