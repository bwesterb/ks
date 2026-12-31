import Specialize.Select

/-! # Heights and binary labels in a base; the scaled table over `F` -/

open scoped InnerProductSpace WithZero
open TriangleRules CosineField RealEmbeddings WithZero DyadicAngles

namespace Specialize

variable {V : Type}

/-! ### Small facts on `ℤᵐ⁰` -/

section Val
variable {F : Type*} [Field F] {v : Valuation F ℤᵐ⁰}

theorem lt_exp {a : ℤᵐ⁰} {n : ℤ} : a < exp n ↔ a ≤ exp (n - 1) := by
  by_cases z : a = 0
  · rw [z]; simp
  · rw [← exp_log z, exp_lt_exp, exp_le_exp]; omega

theorem sq_le {t : F} {n : ℤ} (h : v (t ^ 2) ≤ exp (2 * n + 1)) : v t ≤ exp n := by
  by_cases z : v t = 0
  · rw [z]; exact zero_le
  · rw [map_pow, ← exp_log z, ← exp_nsmul, exp_le_exp] at h
    rw [← exp_log z, exp_le_exp]
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h; omega

theorem le_sq {t : F} {n : ℤ} (h : v t ≤ exp n) : v (t ^ 2) ≤ exp (2 * n) := by
  rw [map_pow, two_mul, exp_add, pow_two]; exact mul_le_mul' h h

theorem mul_le {s t : F} {m n : ℤ} (h : v s ≤ exp m) (k : v t ≤ exp n) : v (s * t) ≤ exp (m + n) := by
  rw [map_mul, exp_add]; exact mul_le_mul' h k

theorem div_le {s t : F} {m n : ℤ} (h : v s ≤ exp m) (k : v t = exp n) : v (s / t) ≤ exp (m - n) := by
  rw [map_div₀, k, exp_sub, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem div_eq {s t : F} {m n : ℤ} (h : v s = exp m) (k : v t = exp n) : v (s / t) = exp (m - n) := by
  rw [map_div₀, h, k, exp_sub]

end Val

/-! ### The table over `F` -/

/-- Representatives over a field: a symmetric table `g`, the base `b` as a frame, and `c = g² / (g g)`. -/
structure Gram {F : Type*} [Field F] (c g : V → V → F) (b : Fin 3 → V) : Prop where
  symm : ∀ p q, g p q = g q p
  ne : ∀ p, g p p ≠ 0
  rep : ∀ p q, g p q = ∑ i, g p (b i) * g q (b i) / g (b i) (b i)
  cos : ∀ p q, c p q = g p q ^ 2 / (g p p * g q q)

/-- Heights and labels: `h p` is the largest order of a pole of a squared coordinate of `p`, and `r p` marks where it is attained. -/
structure Labels {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (c : V → V → F) (b : Fin 3 → V) (h : V → ℤ)
    (r : V → Fin 3 → ZMod 2) : Prop where
  nonneg : ∀ p, 0 ≤ h p
  ne : ∀ p, r p ≠ 0
  le : ∀ p q, v (c p q) ≤ exp (h p + h q)
  eq : ∀ p q, v (c p q) = exp (h p + h q) ↔ r p ⬝ᵥ r q = 1
  cole : ∀ p i, v (c p (b i)) ≤ exp (h p)
  coeq : ∀ p i, v (c p (b i)) = exp (h p) ↔ r p i = 1

variable {x : V → E}

theorem axes_sum {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) (p q : V) :
    ⟪x p, x q⟫_ℝ = ∑ i, ⟪x p, x (b i)⟫_ℝ * ⟪x q, x (b i)⟫_ℝ / (‖x (b i)‖ * ‖x (b i)‖) := by
  rw [hb.inner]
  exact Finset.sum_congr rfl fun i _ => by simp only [coord, Function.comp]; rw [div_mul_div_comm]

theorem exists_gram (hx : IsKS x) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) : ∃ g, Gram (cosF x) g b := by
  obtain ⟨l, hl, hF⟩ := scaled hx
  have n : ∀ p, ‖x p‖ ≠ 0 := fun p => norm_ne_zero_iff.2 (hx.ne_zero p)
  refine ⟨fun p q => ⟨_, hF p q⟩, fun p q => Subtype.ext ?_, fun p h => ?_, fun p q => Subtype.ext ?_, fun p q => Subtype.ext ?_⟩
  · change l p * l q * _ = l q * l p * _; rw [real_inner_comm]; ring
  · have : l p * l p * ⟪x p, x p⟫_ℝ = 0 := congrArg Subtype.val h
    rw [real_inner_self_eq_norm_mul_norm] at this
    simp [hl, n] at this
  · rw [AddSubmonoidClass.coe_finsetSum]
    change l p * l q * ⟪x p, x q⟫_ℝ = ∑ i, l p * l (b i) * ⟪x p, x (b i)⟫_ℝ * (l q * l (b i) * ⟪x q, x (b i)⟫_ℝ) /
      (l (b i) * l (b i) * ⟪x (b i), x (b i)⟫_ℝ)
    rw [axes_sum hb p q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := n (b i); have := hl (b i)
    rw [real_inner_self_eq_norm_mul_norm]; field_simp
  · change cosSq (x p) (x q) = (l p * l q * ⟪x p, x q⟫_ℝ) ^ 2 / (l p * l p * ⟪x p, x p⟫_ℝ * (l q * l q * ⟪x q, x q⟫_ℝ))
    have := n p; have := n q; have := hl p; have := hl q
    rw [real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm, cosSq]; field_simp

theorem ext_sum {R : Subring ℝ} (φ : R →+* ZMod 2) {s : Fin 3 → ℝ} (hs : ∀ i, s i ∈ R) : ext φ (∑ i, s i) = ∑ i, ext φ (s i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ext_add φ (R.add_mem (hs 0) (hs 1)) (hs 2), ext_add φ (hs 0) (hs 1)]

/-- **Section 1**: heights and labels exist in every base. -/
theorem exists_labels {v : Valuation (cosField x) ℤᵐ⁰} (hv : BinaryPlace v) {R : Subring ℝ} {φ : R →+* ZMod 2} (h0 : ∀ a, x a ≠ 0)
    (hR : Red x v R φ) {b : Fin 3 → V} (hb : IsAxes (x ∘ b)) : ∃ h r, Labels v (cosF x) b h r := by
  have n : ∀ p, ‖x p‖ ≠ 0 := fun p => norm_ne_zero_iff.2 (h0 p)
  let G : V → V → ℝ := fun p q => ⟪x p, x q⟫_ℝ / (‖x p‖ * ‖x q‖)
  have Gsq : ∀ p q, G p q ^ 2 = (cosF x p q : ℝ) := fun p q => by
    change (⟪x p, x q⟫_ℝ / (‖x p‖ * ‖x q‖)) ^ 2 = cosSq (x p) (x q); rw [cosSq, div_pow, mul_pow]
  have Grep : ∀ p q, G p q = ∑ i, G p (b i) * G q (b i) := fun p q => by
    simp only [G]
    rw [axes_sum hb p q, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := n p; have := n q; have := n (b i); field_simp
  have csum : ∀ p, ∑ i, cosF x p (b i) = 1 := fun p => Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    have := Grep p p
    have e : G p p = 1 := by simp only [G]; rw [real_inner_self_eq_norm_mul_norm]; exact div_self (mul_ne_zero (n p) (n p))
    rw [e] at this
    rw [OneMemClass.coe_one, this]; exact Finset.sum_congr rfl fun i _ => by rw [← Gsq, pow_two])
  -- a positive uniformizer
  obtain ⟨π, hπ0, hπ⟩ : ∃ π : cosField x, 0 < (π : ℝ) ∧ v π = exp (-1 : ℤ) := by
    obtain ⟨t, ht⟩ := hv.uniformizer
    have t0 : (t : ℝ) ≠ 0 := fun h => by
      have : t = 0 := by exact_mod_cast h
      rw [this, map_zero] at ht; exact exp_ne_zero ht.symm
    rcases lt_or_gt_of_ne t0 with h | h
    · exact ⟨-t, by push_cast; linarith, by rw [Valuation.map_neg, ht]⟩
    · exact ⟨t, h, ht⟩
  have max : ∀ p, ∃ n : ℤ, (∀ i, v (cosF x p (b i)) ≤ exp n) ∧ ∃ i, v (cosF x p (b i)) = exp n := by
    intro p
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => v (cosF x p (b i))
    have nz : v (cosF x p (b i)) ≠ 0 := fun h => by
      have : ∀ j, cosF x p (b j) = 0 := fun j => by
        have := hi j; rw [h] at this; exact (map_eq_zero v).1 (le_antisymm this zero_le)
      have s := csum p
      simp [this] at s
    exact ⟨log (v (cosF x p (b i))), fun j => by rw [exp_log nz]; exact hi j, i, (exp_log nz).symm⟩
  choose h hle hatt using max
  let P : V → ℝ := fun p => √((π : ℝ) ^ h p)
  have Psq : ∀ p, P p ^ 2 = ((π ^ h p : cosField x) : ℝ) := fun p => by
    simp only [P]; rw [Real.sq_sqrt (zpow_pos hπ0 _).le]; push_cast; rfl
  have vP : ∀ n : ℤ, v (π ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, hπ, ← exp_zsmul]; simp
  have key : ∀ p i, (G p (b i) * P p) ^ 2 = ((cosF x p (b i) * π ^ h p : cosField x) : ℝ) := fun p i => by
    rw [mul_pow, Gsq, Psq]; push_cast; rfl
  have val : ∀ p i, v (cosF x p (b i) * π ^ h p) = v (cosF x p (b i)) * exp (-h p) := fun p i => by rw [map_mul, vP]
  have cancel : ∀ (a : ℤᵐ⁰) (n : ℤ), (a * exp (-n) ≤ 1 ↔ a ≤ exp n) ∧ (a * exp (-n) = 1 ↔ a = exp n) := fun a n => by
    rw [exp_neg, mul_inv_le_iff₀ exp_pos, one_mul, mul_inv_eq_one₀ exp_ne_zero]; exact ⟨Iff.rfl, Iff.rfl⟩
  have mem : ∀ p i, G p (b i) * P p ∈ R := fun p i => (hR.mem _ _ (key p i)).2 (by
    rw [val, (cancel _ _).1]; exact hle p i)
  let r : V → Fin 3 → ZMod 2 := fun p i => ext φ (G p (b i) * P p)
  have coeq : ∀ p i, v (cosF x p (b i)) = exp (h p) ↔ r p i = 1 := fun p i => by
    rw [hR.bit _ _ (key p i) (mem p i), val, (cancel _ _).2]
  have dot : ∀ p q, r p ⬝ᵥ r q = ext φ (G p q * (P p * P q)) ∧ G p q * (P p * P q) ∈ R := fun p q => by
    have e : G p q * (P p * P q) = ∑ i, (G p (b i) * P p) * (G q (b i) * P q) := by
      rw [Grep p q, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have m : ∀ i, (G p (b i) * P p) * (G q (b i) * P q) ∈ R := fun i => R.mul_mem (mem p i) (mem q i)
    rw [e]
    refine ⟨?_, R.sum_mem fun i _ => m i⟩
    rw [ext_sum φ m]
    exact Finset.sum_congr rfl fun i _ => (ext_mul φ (mem p i) (mem q i)).symm
  have sq : ∀ p q, (G p q * (P p * P q)) ^ 2 = ((cosF x p q * π ^ (h p + h q) : cosField x) : ℝ) := fun p q => by
    have p0 : (π : cosField x) ≠ 0 := fun h => by rw [h] at hπ0; simp at hπ0
    rw [mul_pow, mul_pow, Gsq, Psq, Psq, zpow_add₀ p0]; push_cast; ring
  refine ⟨h, r, ⟨fun p => ?_, fun p hr => ?_, fun p q => ?_, fun p q => ?_, hle, coeq⟩⟩
  · by_contra hn
    push Not at hn
    have : v (∑ i, cosF x p (b i)) < 1 := by
      rw [Fin.sum_univ_three]
      have lt : ∀ i, v (cosF x p (b i)) < 1 := fun i => lt_of_le_of_lt (hle p i) (by rwa [exp_lt_one_iff])
      exact v.map_add_lt (v.map_add_lt (lt 0) (lt 1)) (lt 2)
    rw [csum, map_one] at this; exact lt_irrefl _ this
  · obtain ⟨i, hi⟩ := hatt p
    rw [coeq, hr] at hi; exact zero_ne_one hi
  · have := (hR.mem _ _ (sq p q)).1 (dot p q).2
    rwa [map_mul, vP, (cancel _ _).1] at this
  · rw [(dot p q).1, hR.bit _ _ (sq p q) (dot p q).2, map_mul, vP, (cancel _ _).2]

end Specialize
