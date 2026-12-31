import FiveClasses.Independence
import FiveLabels.Statement
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Angles with a rational multiple of `√s` as tangent (081c, section 4; 081d, section 1: ranks add across labels) -/

open scoped InnerProductSpace
open TriangleRules CosineField FiveClasses

namespace FiveLabels

/-- `θ` has a rational multiple of `√s` as tangent (or `cos θ = 0`), and `g` is the square class of its squared cosine, or of
`s` times its squared sine: `e^{iθ}` is a real multiple of `p + q √-s`, and `g` is the class of `p² + s q²`. -/
def Ang (s : ℚ) (θ : ℝ) (g : G) : Prop := ∃ (p q : ℚ) (ρ : ℝ), p ^ 2 + s * q ^ 2 ≠ 0 ∧ Real.cos θ = ρ * p ∧ Real.sin θ = ρ * (q * √(s : ℝ)) ∧
  g = cls (p ^ 2 + s * q ^ 2)

variable {s : ℚ} (hs : 0 < s)

theorem Ang.zero : Ang s 0 1 := ⟨1, 0, 1, by norm_num, by simp, by simp, by simp [cls_one]⟩

theorem Ang.neg {θ : ℝ} {g : G} (h : Ang s θ g) : Ang s (-θ) g := by
  obtain ⟨p, q, ρ, h0, h1, h2, h3⟩ := h
  exact ⟨p, -q, ρ, by simpa using h0, by rw [Real.cos_neg, h1], by rw [Real.sin_neg, h2]; push_cast; ring, by rw [h3]; ring_nf⟩

include hs in
/-- **The homomorphism of 081c, section 4**: the class of a sum is the product of the classes. -/
theorem Ang.add {θ φ : ℝ} {g h : G} (a : Ang s θ g) (b : Ang s φ h) : Ang s (θ + φ) (g * h) := by
  obtain ⟨p, q, ρ, h0, h1, h2, h3⟩ := a
  obtain ⟨p', q', ρ', h0', h1', h2', h3'⟩ := b
  have r := Real.mul_self_sqrt (show (0 : ℝ) ≤ s by exact_mod_cast hs.le)
  have e : (p * p' - s * (q * q')) ^ 2 + s * (p * q' + q * p') ^ 2 = (p ^ 2 + s * q ^ 2) * (p' ^ 2 + s * q' ^ 2) := by ring
  refine ⟨p * p' - s * (q * q'), p * q' + q * p', ρ * ρ', by rw [e]; exact mul_ne_zero h0 h0', ?_, ?_, ?_⟩
  · rw [Real.cos_add, h1, h1', h2, h2']; push_cast; linear_combination (-(ρ * ρ' * q * q')) * r
  · rw [Real.sin_add, h1, h1', h2, h2']; push_cast; ring
  · rw [e, cls_mul h0 h0', h3, h3']

include hs in
/-- The class is well defined. -/
theorem Ang.unique {θ : ℝ} {g h : G} (a : Ang s θ g) (b : Ang s θ h) : g = h := by
  have c := a.add hs b.neg
  rw [add_neg_cancel] at c
  obtain ⟨p, q, ρ, h0, h1, h2, h3⟩ := c
  rw [Real.cos_zero] at h1; rw [Real.sin_zero] at h2
  have r0 : ρ ≠ 0 := by rintro rfl; simp at h1
  have s0 : √(s : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hs)).ne'
  have q0 : q = 0 := by
    have := mul_eq_zero.1 h2.symm
    have := (mul_eq_zero.1 (this.resolve_left r0)).resolve_right s0
    exact_mod_cast this
  apply eq_of_mul
  rw [h3, q0]; simpa using cls_sq p

include hs in
theorem Ang.nsmul {θ : ℝ} {g : G} (a : Ang s θ g) (n : ℕ) : Ang s (n * θ) (g ^ n) := by
  induction n with
  | zero => simpa using Ang.zero
  | succ n ih => have := ih.add hs a; rw [pow_succ]; convert this using 1; push_cast; ring

include hs in
theorem Ang.zsmul {θ : ℝ} {g : G} (a : Ang s θ g) (n : ℤ) : Ang s (n * θ) (g ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using a.nsmul hs k
  · have := (a.nsmul hs k).neg
    have e : g ^ (-(k : ℤ)) = g ^ k := by
      rw [zpow_neg, zpow_natCast]
      exact (eq_inv_of_mul_eq_one_left (self_mul _)).symm
    rw [e]; convert this using 1; push_cast; ring

/-- `π/2` has class `s` times a square; for `s = 1` it is trivial. -/
theorem Ang.half_pi (hs : 0 < s) : Ang s (Real.pi / 2) (cls s) :=
  ⟨0, 1, (√(s : ℝ))⁻¹, by simpa using hs.ne', by simp, by
    have : √(s : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hs)).ne'
    rw [Real.sin_pi_div_two]; push_cast; field_simp, by congr 1; ring⟩

/-- The turns of class `s`. -/
theorem ang_of {θ : ℝ} {t c : ℚ} (h0 : 0 < s) (t0 : 0 < t) (ht : Real.tan θ ^ 2 = t) (hc : Real.cos θ ^ 2 = c) (hst : cls s = cls t) :
    Ang s θ (cls c) := by
  have c0 : Real.cos θ ≠ 0 := by
    intro e
    rw [Real.tan_eq_sin_div_cos, e, div_zero] at ht
    have : (t : ℝ) = 0 := by rw [← ht]; ring
    exact t0.ne' (by exact_mod_cast this)
  have c1 : c ≠ 0 := by rintro rfl; exact c0 (by simpa using hc)
  obtain ⟨r, hr⟩ := (cls_eq h0.ne' t0.ne').1 hst
  obtain ⟨r, rfl⟩ : ∃ k, r = s * k := ⟨r / s, by field_simp⟩
  have tr : t = s * r ^ 2 := by apply mul_left_cancel₀ h0.ne'; rw [hr]; ring
  have rr := Real.sq_sqrt (show (0 : ℝ) ≤ s by exact_mod_cast h0.le)
  have h2 : Real.tan θ ^ 2 = (r * √(s : ℝ)) ^ 2 := by rw [ht, tr]; push_cast; rw [mul_pow, rr]; ring
  have key : ∀ r : ℚ, t = s * r ^ 2 → Real.tan θ = r * √(s : ℝ) → Ang s θ (cls c) := by
    intro r tr h
    have p : (1 : ℚ) ^ 2 + s * r ^ 2 ≠ 0 := by rw [← tr]; positivity
    refine ⟨1, r, Real.cos θ, p, by simp, by rw [← h, Real.tan_eq_sin_div_cos]; field_simp, ?_⟩
    rw [cls_eq c1 p]
    refine ⟨1, ?_⟩
    have := tan_sq_of c0
    rw [ht, hc] at this
    have k : t = c⁻¹ - 1 := by exact_mod_cast this
    rw [← tr, k]; field_simp; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact key r tr h
  · exact key (-r) (by rw [tr]; ring) (by rw [h]; push_cast; ring)

theorem quarter {θ : ℝ} (h : Real.cos θ ^ 2 = 1 / 2) : ∃ k : ℤ, θ = Real.pi / 4 + k * (Real.pi / 2) := by
  have : Real.cos (2 * θ) = 0 := by rw [Real.cos_two_mul, h]; norm_num
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 this
  exact ⟨k, by linarith⟩

/-- Rational angles with rational tangent have class 1 or 2; those of class 2 are 45 degrees up to right angles. -/
theorem Ang.rational {θ : ℝ} {g : G} (a : Ang 1 θ g) (h : RationalAngle θ) :
    g = 1 ∨ (g = cls 2 ∧ ∃ k : ℤ, θ = Real.pi / 4 + k * (Real.pi / 2)) := by
  obtain ⟨p, q, ρ, h0, h1, h2, h3⟩ := a
  rw [one_mul] at h0 h3
  have s1 : √((1 : ℚ) : ℝ) = 1 := by simp
  rw [s1, mul_one] at h2
  have n : ρ ^ 2 * ((p ^ 2 + q ^ 2 : ℚ) : ℝ) = 1 := by
    have := Real.cos_sq_add_sin_sq θ
    rw [h1, h2] at this; push_cast; linear_combination this
  have nr : ((p ^ 2 + q ^ 2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h0
  have hc : Real.cos θ ^ 2 = ((p ^ 2 / (p ^ 2 + q ^ 2) : ℚ) : ℝ) := by
    rw [Rat.cast_div, eq_div_iff nr, h1]; push_cast at n ⊢; linear_combination (p : ℝ) ^ 2 * n
  have k : ∀ c : ℚ, c ≠ 0 → p ^ 2 / (p ^ 2 + q ^ 2) = c → g = cls c := by
    intro c c0 e
    rw [h3, cls_eq h0 c0]
    exact ⟨p, by rw [← e]; field_simp⟩
  rcases rational_angle h hc with e | e | e | e | e
  · left
    have p0 : p = 0 := by
      have := (div_eq_zero_iff.1 e).resolve_right h0
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [h3, p0]; simpa using cls_sq q
  · left; rw [k _ (by norm_num) e]; exact (cls_eq_one (by norm_num)).2 ⟨1 / 2, by norm_num⟩
  · right; refine ⟨?_, quarter (by rw [hc, e]; norm_num)⟩
    rw [k _ (by norm_num) e]; exact (cls_eq (by norm_num) (by norm_num)).2 ⟨1, by norm_num⟩
  · exfalso
    have e' : (3 : ℤ) = ((3 : ℤ) : ℚ) := rfl
    have q0 : q ≠ 0 := by rintro rfl; rw [div_eq_iff h0] at e; exact h0 (by linear_combination 4 * e)
    have : p ^ 2 = 3 * q ^ 2 := by rw [div_eq_iff h0] at e; linear_combination 4 * e
    obtain ⟨m, hm⟩ := int_sq (n := 3) (r := p / q) (by rw [div_pow, this]; field_simp; norm_num)
    have := Int.emod_two_eq_zero_or_one m
    have h4 : m ≤ 1 := by nlinarith
    have h5 : -1 ≤ m := by nlinarith
    interval_cases m <;> omega
  · left; rw [k _ (by norm_num) e, cls_one]

/-- With a rational tangent multiple the angle is rational, or `tan²` is positive in the class of `s`. -/
theorem Ang.tan {θ : ℝ} {g : G} (hs : 0 < s) (a : Ang s θ g) (h : ¬RationalAngle θ) : ∃ t : ℚ, 0 < t ∧ Real.tan θ ^ 2 = t ∧ cls t = cls s := by
  obtain ⟨p, q, ρ, h0, h1, h2, -⟩ := a
  have p0 : p ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, mul_zero, Real.cos_eq_zero_iff] at h1
    obtain ⟨k, hk⟩ := h1
    exact h ⟨(2 * k + 1) / 2, by rw [hk]; push_cast; ring⟩
  have q0 : q ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, zero_mul, mul_zero, Real.sin_eq_zero_iff] at h2
    obtain ⟨k, hk⟩ := h2
    exact h ⟨k, by rw [← hk]; push_cast; ring⟩
  have r0 : ρ ≠ 0 := by
    rintro rfl
    have := Real.cos_sq_add_sin_sq θ
    rw [h1, h2] at this; simp at this
  have rr := Real.sq_sqrt (show (0 : ℝ) ≤ s by exact_mod_cast hs.le)
  refine ⟨s * (q / p) ^ 2, by positivity, ?_, cls_mul_sq (div_ne_zero q0 p0)⟩
  have p1 : (p : ℝ) ≠ 0 := by exact_mod_cast p0
  rw [Real.tan_eq_sin_div_cos, h1, h2]; push_cast
  rw [mul_div_mul_left _ _ r0, div_pow, mul_pow, rr]; ring

theorem rational_iff (θ : ℝ) : RationalAngle θ ↔ (Submodule.span ℚ {Real.pi}).mkQ θ = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, h⟩ => ⟨r, by rw [Rat.smul_def, h]⟩, fun ⟨r, h⟩ => ⟨r, by rw [← h, Rat.smul_def]⟩⟩

theorem int_smul {N : ℤ} (hN : N ≠ 0) {y : ℝ ⧸ Submodule.span ℚ {Real.pi}} (h : N • y = 0) : y = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℚ] at h
  exact (smul_eq_zero.1 h).resolve_left (by exact_mod_cast hN)

/-- **081d, section 1**: a sum of angles, one for each of several labels, is rational only if every one is. -/
theorem indep_parts {ι : Type*} [Fintype ι] (s : ι → ℚ) (s0 : ∀ i, 0 < s i) (hd : ∀ i j, i ≠ j → cls (s i) ≠ cls (s j))
    (Θ : ι → ℝ) (h : ∀ i, ∃ g, Ang (s i) (Θ i) g) (hr : RationalAngle (∑ i, Θ i)) : ∀ i, RationalAngle (Θ i) := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  choose g hg using h
  choose t t0 h1 h2 using fun j : {j // ¬RationalAngle (Θ j)} => (hg j).tan (s0 j) j.2
  have li := angles_independent (fun j : {j // ¬RationalAngle (Θ j)} => Θ j) t t0 h1
    (fun a b ab => by rw [h2, h2]; exact hd _ _ fun e => ab (Subtype.ext e)) fun j => j.2
  rw [Fintype.linearIndependent_iff] at li
  refine one_ne_zero (li (fun _ => 1) ?_ ⟨i, hi⟩)
  rw [rational_iff, map_sum] at hr
  simp only [one_smul]
  rw [← hr, ← Finset.sum_filter_of_ne (p := fun j => ¬RationalAngle (Θ j)) fun j _ h k => h ((rational_iff _).1 k)]
  exact (Finset.sum_subtype _ (fun j => by simp) fun j => (Submodule.span ℚ {Real.pi}).mkQ (Θ j)).symm

/-! ### Two angles that are dependent modulo `π` -/

/-- **081c, section 4**: two angles with rational tangents that are linearly dependent modulo `π`, with different nontrivial
classes `g`, `h`: one of `g`, `h`, `g h` is the class of 2, and an integer combination is `π/4` up to a multiple of `π/2`. -/
theorem dependent {θ φ : ℝ} {g h : G} (a : Ang 1 θ g) (b : Ang 1 φ h) (g1 : g ≠ 1) (h1 : h ≠ 1) (gh : g ≠ h)
    (hd : ¬LinearIndependent ℚ ![(Submodule.span ℚ {Real.pi}).mkQ θ, (Submodule.span ℚ {Real.pi}).mkQ φ]) :
    ∃ m n : ℤ, (g ^ m * h ^ n = cls 2 ∧ (cls 2 = g ∨ cls 2 = h ∨ cls 2 = g * h)) ∧
      ∃ k : ℤ, m * θ + n * φ = Real.pi / 4 + k * (Real.pi / 2) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, LinearIndependent.pair_iff] at hd
  push Not at hd
  obtain ⟨m, n, e, h0⟩ := hd
  have mn : ¬(m = 0 ∧ n = 0) := fun k => h0 k.1 k.2
  obtain ⟨d, m', n', d0, cop, rfl, rfl⟩ : ∃ d m' n' : ℤ, d ≠ 0 ∧ ¬(m' % 2 = 0 ∧ n' % 2 = 0) ∧ m = d * m' ∧ n = d * n' := by
    have g0 : (0 : ℤ) < Int.gcd m n := by
      have := Int.gcd_pos_iff.2 (show m ≠ 0 ∨ n ≠ 0 by tauto); exact_mod_cast this
    obtain ⟨m', hm⟩ := Int.gcd_dvd_left m n
    obtain ⟨n', hn⟩ := Int.gcd_dvd_right m n
    refine ⟨Int.gcd m n, m', n', g0.ne', fun ⟨e1, e2⟩ => ?_, hm, hn⟩
    obtain ⟨p, rfl⟩ := Int.dvd_of_emod_eq_zero e1
    obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero e2
    have : ((Int.gcd m n : ℤ) * 2) ∣ Int.gcd m n :=
      Int.dvd_coe_gcd ⟨p, by rw [mul_assoc]; exact hm⟩ ⟨q, by rw [mul_assoc]; exact hn⟩
    obtain ⟨c, hc⟩ := this
    have : (Int.gcd m n : ℤ) * (2 * c - 1) = 0 := by linear_combination -hc
    rcases mul_eq_zero.1 this with k | k <;> omega
  have hr : RationalAngle (m' * θ + n' * φ) := by
    rw [rational_iff, map_add, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul]
    rw [mul_smul, mul_smul, ← smul_add] at e
    exact int_smul d0 e
  have c := ((a.zsmul one_pos m').add one_pos (b.zsmul one_pos n')).rational hr
  have pw : ∀ (g : G) (m : ℤ), (m % 2 = 0 → g ^ m = 1) ∧ (m % 2 ≠ 0 → g ^ m = g) := by
    intro g m
    constructor
    · intro k; obtain ⟨j, rfl⟩ := Int.dvd_of_emod_eq_zero k
      rw [zpow_mul, zpow_ofNat, sq, self_mul, one_zpow]
    · intro k; obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      rw [zpow_add, zpow_mul, zpow_ofNat, sq, self_mul, one_zpow, one_mul, zpow_one]
  refine ⟨m', n', ?_⟩
  by_cases k1 : m' % 2 = 0 <;> by_cases k2 : n' % 2 = 0
  · exact (cop ⟨k1, k2⟩).elim
  · rw [(pw g m').1 k1, (pw h n').2 k2, one_mul] at c ⊢
    obtain ⟨this, q⟩ := c.resolve_left h1; exact ⟨⟨this, Or.inr (Or.inl this.symm)⟩, q⟩
  · rw [(pw g m').2 k1, (pw h n').1 k2, mul_one] at c ⊢
    obtain ⟨this, q⟩ := c.resolve_left g1; exact ⟨⟨this, Or.inl this.symm⟩, q⟩
  · rw [(pw g m').2 k1, (pw h n').2 k2] at c ⊢
    obtain ⟨this, q⟩ := c.resolve_left fun k => gh (eq_of_mul k); exact ⟨⟨this, Or.inr (Or.inr this.symm)⟩, q⟩

/-! ### Ranks add -/

/-- The span modulo `ℚπ` of a set of angles. -/
noncomputable def aspan (S : Set ℝ) : Submodule ℚ (ℝ ⧸ Submodule.span ℚ {Real.pi}) :=
  Submodule.span ℚ ((Submodule.span ℚ {Real.pi}).mkQ '' S)

include hs in
theorem mem_aspan {S : Set ℝ} (hS : ∀ θ ∈ S, ∃ g, Ang s θ g) {y : ℝ ⧸ Submodule.span ℚ {Real.pi}} (hy : y ∈ aspan S) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ Θ g, Ang s Θ g ∧ N • y = (Submodule.span ℚ {Real.pi}).mkQ Θ := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨θ, hθ, rfl⟩ := h
    obtain ⟨g, hg⟩ := hS θ hθ
    exact ⟨1, one_ne_zero, θ, g, hg, one_smul _ _⟩
  | zero => exact ⟨1, one_ne_zero, 0, 1, Ang.zero, by simp⟩
  | add y z _ _ h1 h2 =>
    obtain ⟨N, N0, Θ, g, hg, e⟩ := h1
    obtain ⟨M, M0, Φ, h, hh, e'⟩ := h2
    refine ⟨N * M, mul_ne_zero N0 M0, M * Θ + N * Φ, _, (hg.zsmul hs M).add hs (hh.zsmul hs N), ?_⟩
    rw [map_add, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul, ← e, ← e', smul_add, smul_smul, smul_smul, mul_comm N M]
  | smul r y _ h =>
    obtain ⟨N, N0, Θ, g, hg, e⟩ := h
    refine ⟨r.den * N, mul_ne_zero (by exact_mod_cast r.den_ne_zero) N0, r.num * Θ, _, hg.zsmul hs r.num, ?_⟩
    rw [← zsmul_eq_mul, map_zsmul, ← e, mul_comm, mul_smul, smul_comm r.num N y]
    congr 1
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    congr 1
    push_cast; rw [mul_comm]; exact Rat.mul_den_eq_num r

/-- **The spans of the angles with different labels are independent.** -/
theorem iSupIndep_aspan {ι : Type*} (s : ι → ℚ) (s0 : ∀ i, 0 < s i) (hd : ∀ i j, i ≠ j → cls (s i) ≠ cls (s j))
    (S : ι → Set ℝ) (hS : ∀ i, ∀ θ ∈ S i, ∃ g, Ang (s i) θ g) : iSupIndep fun i => aspan (S i) := by
  classical
  apply iSupIndep_of_dfinsupp_lsum_injective
  refine (injective_iff_map_eq_zero _).2 ?_
  intro m hm
  have hm : ∑ i : m.support, ((m i : aspan (S i)) : ℝ ⧸ Submodule.span ℚ {Real.pi}) = 0 := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply] at hm
    rw [Finset.sum_coe_sort m.support fun i => ((m i : aspan (S i)) : ℝ ⧸ Submodule.span ℚ {Real.pi})]
    exact hm
  choose N N0 Θ g hg e using fun i : m.support => mem_aspan (s0 i) (hS i) (m i).2
  set K := fun i : m.support => ∏ j ∈ Finset.univ.erase i, N j with hK
  have K1 : ∀ i, K i * N i = ∏ j, N j := fun i => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hr := indep_parts (fun i : m.support => s i) (fun i => s0 i) (fun i j ij => hd _ _ fun k => ij (Subtype.ext k))
    (fun i => K i * Θ i) (fun i => ⟨_, (hg i).zsmul (s0 i) (K i)⟩) (by
      rw [rational_iff, map_sum]
      have : ∀ i : m.support, (Submodule.span ℚ {Real.pi}).mkQ (K i * Θ i) = (∏ j, N j) • ((m i : aspan (S i)) : ℝ ⧸ Submodule.span ℚ {Real.pi}) := by
        intro i; rw [← zsmul_eq_mul, map_zsmul, ← e, smul_smul, K1]
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.smul_sum, hm, smul_zero])
  ext i
  by_contra hi
  have hi' : i ∈ m.support := by
    rw [DFinsupp.mem_support_iff]; intro k; exact hi (by rw [k]; rfl)
  have := (rational_iff _).1 (hr ⟨i, hi'⟩)
  rw [← zsmul_eq_mul, map_zsmul, ← e, smul_smul, K1] at this
  exact hi (int_smul (Finset.prod_ne_zero_iff.2 fun j _ => N0 j) this)

theorem rank_iSup {ι : Type} (M : ι → Submodule ℚ (ℝ ⧸ Submodule.span ℚ {Real.pi})) (h : iSupIndep M) :
    Module.rank ℚ (⨆ i, M i : Submodule ℚ (ℝ ⧸ Submodule.span ℚ {Real.pi})) = Cardinal.sum fun i => Module.rank ℚ (M i) := by
  classical
  have e := LinearEquiv.ofInjective _ h.dfinsupp_lsum_injective
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, ← e.rank_eq]
  exact rank_directSum ℚ fun i => M i

end FiveLabels
