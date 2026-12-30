import TwoChoices.Statement
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The odd closed walk

`oddWalk`: rays `v 0, …, v (k-1)`, `k` odd, each orthogonal to the next, cyclically, repetitions allowed:
the numbers `1 - X_i - X_(i+1)` add up to at least `k tan²(π/2k)`.  Real or complex, any dimension.
`oddWalk_turn`: the angles `arcsin √(1 - X_i - X_(i+1))` add up to at least 90 degrees.
-/

open scoped InnerProductSpace
open Real

namespace TwoChoices

/-! ### Sums over a period -/

theorem sum_shift {M : Type*} [AddCommMonoid M] {k : ℕ} (g : ℕ → M) (h : g k = g 0) :
    ∑ i ∈ Finset.range k, g (i + 1) = ∑ i ∈ Finset.range k, g i := by
  rcases k with _ | k
  · simp
  · rw [Finset.sum_range_succ, h, Finset.sum_range_succ' g]

theorem sum_cos {k : ℕ} (hk : k ≠ 0) (m : ℤ) (hm : ¬(k : ℤ) ∣ m) :
    ∑ j ∈ Finset.range k, cos (2 * π * j * m / k) = 0 := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  set z : ℂ := Complex.exp (2 * π * Complex.I * (m / k)) with hz
  have h1 : z ≠ 1 := by
    intro h
    rw [hz, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    rw [mul_comm (n : ℂ)] at hn
    have h3 := mul_left_cancel₀ h2 hn
    rw [div_eq_iff hk'] at h3
    exact hm ⟨n, by rw [mul_comm]; exact_mod_cast h3⟩
  have h2 : z ^ k = 1 := by
    rw [hz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨m, by field_simp⟩
  have h3 : ∑ j ∈ Finset.range k, z ^ j = 0 := by
    have := mul_neg_geom_sum z k
    rw [h2, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1.symm)
  have h4 : ∀ j ∈ Finset.range k, cos (2 * π * j * m / k) = (z ^ j).re := by
    intro j _
    rw [hz, ← Complex.exp_nat_mul]
    have : (j : ℂ) * (2 * π * Complex.I * (m / k)) = ((2 * π * j * m / k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl h4, ← Complex.re_sum, h3, Complex.zero_re]

theorem cos_odd {k j : ℕ} (hk : Odd k) (hj : j < k) : 0 ≤ cos (2 * π * j / k) + cos (π / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.pos
  have aux : ∀ i : ℕ, 2 * i + 1 ≤ k → 0 ≤ cos (2 * π * i / k) + cos (π / k) := by
    intro i hi
    have hi' : (2 * i + 1 : ℝ) ≤ k := by exact_mod_cast hi
    have h1 : cos (π - π / k) ≤ cos (2 * π * i / k) := by
      apply cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · have : 0 ≤ π / k := by positivity
        linarith
      · rw [div_le_iff₀ hk0, sub_mul, div_mul_cancel₀ _ hk0.ne']
        nlinarith [pi_pos]
    rw [cos_pi_sub] at h1; linarith
  obtain ⟨n, hn⟩ := hk
  by_cases h : 2 * j + 1 ≤ k
  · exact aux j h
  · have h2 := aux (k - j) (by omega)
    rw [Nat.cast_sub hj.le] at h2
    have : 2 * π * ((k : ℝ) - j) / k = 2 * π - 2 * π * j / k := by field_simp
    rwa [this, cos_two_pi_sub] at h2

/-! ### The cyclic quadratic form -/

section Real
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Parseval's identity for a list of `k` vectors, without complex numbers. -/
theorem parseval {k : ℕ} (hk : k ≠ 0) (y z : ℕ → H) :
    ∑ j ∈ Finset.range k,
      (⟪∑ i ∈ Finset.range k, cos (2 * π * j * i / k) • y i, ∑ i ∈ Finset.range k, cos (2 * π * j * i / k) • z i⟫_ℝ
      + ⟪∑ i ∈ Finset.range k, sin (2 * π * j * i / k) • y i, ∑ i ∈ Finset.range k, sin (2 * π * j * i / k) • z i⟫_ℝ)
      = k * ∑ i ∈ Finset.range k, ⟪y i, z i⟫_ℝ := by
  have h1 : ∀ j ∈ Finset.range k,
      (⟪∑ i ∈ Finset.range k, cos (2 * π * j * i / k) • y i, ∑ i ∈ Finset.range k, cos (2 * π * j * i / k) • z i⟫_ℝ
      + ⟪∑ i ∈ Finset.range k, sin (2 * π * j * i / k) • y i, ∑ i ∈ Finset.range k, sin (2 * π * j * i / k) • z i⟫_ℝ)
      = ∑ i ∈ Finset.range k, ∑ l ∈ Finset.range k, cos (2 * π * j * ((i - l : ℤ) : ℝ) / k) * ⟪y l, z i⟫_ℝ := by
    intro j _
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have : 2 * π * j * ((i - l : ℤ) : ℝ) / k = 2 * π * j * i / k - 2 * π * j * l / k := by push_cast; ring
    rw [this, cos_sub]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l hl hli
    rw [← Finset.sum_mul, sum_cos hk, zero_mul]
    rintro ⟨n, hn⟩
    have h1 := Finset.mem_range.1 hi
    have h2 := Finset.mem_range.1 hl
    have h3 : n < 1 := by by_contra h; nlinarith
    have h4 : -1 < n := by by_contra h; nlinarith
    have : n = 0 := by omega
    subst this; apply hli; omega
  · intro h; exact absurd hi h

/-- **The least eigenvalue of an odd ring**: all but the constant mode have eigenvalue at least
`-cos(π/k)`. -/
theorem ring_form {k : ℕ} (hk : Odd k) (y : ℕ → H) (hy : y k = y 0) :
    (1 + cos (π / k)) * ‖∑ i ∈ Finset.range k, y i‖ ^ 2 ≤
      k * (∑ i ∈ Finset.range k, ⟪y i, y (i + 1)⟫_ℝ + cos (π / k) * ∑ i ∈ Finset.range k, ‖y i‖ ^ 2) := by
  have hk0 : k ≠ 0 := hk.pos.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  set C : ℕ → H := fun j => ∑ i ∈ Finset.range k, cos (2 * π * j * i / k) • y i with hC
  set S : ℕ → H := fun j => ∑ i ∈ Finset.range k, sin (2 * π * j * i / k) • y i with hS
  have p1 := parseval hk0 y y
  have p2 := parseval hk0 y (fun i => y (i + 1))
  have end_c : ∀ j : ℕ, cos (2 * π * j * (k : ℕ) / k) = 1 := by
    intro j; rw [mul_div_cancel_right₀ _ hk', mul_comm]; exact cos_nat_mul_two_pi j
  have end_s : ∀ j : ℕ, sin (2 * π * j * (k : ℕ) / k) = 0 := by
    intro j; rw [mul_div_cancel_right₀ _ hk']
    have : 2 * π * j = ((2 * j : ℕ) : ℝ) * π := by push_cast; ring
    rw [this]; exact sin_nat_mul_pi _
  have shC : ∀ j : ℕ, ∑ i ∈ Finset.range k, cos (2 * π * j * ((i + 1 : ℕ) : ℝ) / k) • y (i + 1) = C j := by
    intro j
    exact sum_shift (fun i => cos (2 * π * j * i / k) • y i) (by simp only [end_c, hy]; simp)
  have shS : ∀ j : ℕ, ∑ i ∈ Finset.range k, sin (2 * π * j * ((i + 1 : ℕ) : ℝ) / k) • y (i + 1) = S j := by
    intro j
    exact sum_shift (fun i => sin (2 * π * j * i / k) • y i) (by simp only [end_s, hy]; simp)
  have eC : ∀ j : ℕ, ∑ i ∈ Finset.range k, cos (2 * π * j * i / k) • y (i + 1)
      = cos (2 * π * j / k) • C j + sin (2 * π * j / k) • S j := by
    intro j
    rw [← shC, ← shS, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    have : 2 * π * j * i / k = 2 * π * j * ((i + 1 : ℕ) : ℝ) / k - 2 * π * j / k := by push_cast; ring
    rw [this, cos_sub]; ring
  have eS : ∀ j : ℕ, ∑ i ∈ Finset.range k, sin (2 * π * j * i / k) • y (i + 1)
      = cos (2 * π * j / k) • S j - sin (2 * π * j / k) • C j := by
    intro j
    rw [← shC, ← shS, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    have : 2 * π * j * i / k = 2 * π * j * ((i + 1 : ℕ) : ℝ) / k - 2 * π * j / k := by push_cast; ring
    rw [this, sin_sub]; ring
  have p2' : ∑ j ∈ Finset.range k, cos (2 * π * j / k) * (‖C j‖ ^ 2 + ‖S j‖ ^ 2)
      = k * ∑ i ∈ Finset.range k, ⟪y i, y (i + 1)⟫_ℝ := by
    rw [← p2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eC, eS]
    change _ = ⟪C j, _⟫_ℝ + ⟪S j, _⟫_ℝ
    rw [inner_add_right, inner_sub_right]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (C j) (S j)]
    ring
  have p1' : ∑ j ∈ Finset.range k, (‖C j‖ ^ 2 + ‖S j‖ ^ 2) = k * ∑ i ∈ Finset.range k, ‖y i‖ ^ 2 := by
    simp only [real_inner_self_eq_norm_sq] at p1
    exact p1
  have h0 : (1 + cos (π / k)) * ‖∑ i ∈ Finset.range k, y i‖ ^ 2
      = (cos (2 * π * (0 : ℕ) / k) + cos (π / k)) * (‖C 0‖ ^ 2 + ‖S 0‖ ^ 2) := by
    simp [hC, hS]
  rw [h0, mul_add (k : ℝ), ← p2', mul_left_comm, ← p1', Finset.mul_sum, ← Finset.sum_add_distrib]
  have h1 : ∀ j ∈ Finset.range k, 0 ≤ (cos (2 * π * j / k) + cos (π / k)) * (‖C j‖ ^ 2 + ‖S j‖ ^ 2) :=
    fun j hj => mul_nonneg (cos_odd hk (Finset.mem_range.1 hj)) (by positivity)
  refine (Finset.single_le_sum h1 (Finset.mem_range.2 hk.pos)).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ => by ring

end Real

/-! ### Projections of `p` onto the rays -/

section General
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The orthogonal projection of `p` onto the line of `v`. -/
noncomputable def proj (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (p v : H) : H := (inner 𝕜 v p / ((‖v‖ : 𝕜) ^ 2)) • v

theorem sq_nonneg' (p v : H) : 0 ≤ sq 𝕜 p v := by unfold sq; positivity

theorem sq_zero_right (p : H) : sq 𝕜 p (0 : H) = 0 := by simp [sq]

theorem sq_self {p : H} (hp : p ≠ 0) : sq 𝕜 p p = 1 := by
  have : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  unfold sq
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  field_simp

theorem inner_proj (p v : H) : ⟪p, proj 𝕜 p v⟫ = ((‖p‖ ^ 2 * sq 𝕜 p v : ℝ) : 𝕜) := by
  by_cases hp : p = 0
  · subst hp; simp
  have h1 : (‖p‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hp
  unfold proj sq
  rw [inner_smul_right]
  by_cases hv : v = 0
  · subst hv; simp
  have h2 : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hv
  have h3 : ⟪v, p⟫ * ⟪p, v⟫ = ((‖⟪p, v⟫‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← inner_conj_symm v p, RCLike.conj_mul]; push_cast; rfl
  rw [div_mul_eq_mul_div, h3]
  have h4 : ‖p‖ ^ 2 * (‖⟪p, v⟫‖ ^ 2 / (‖p‖ ^ 2 * ‖v‖ ^ 2)) = ‖⟪p, v⟫‖ ^ 2 / ‖v‖ ^ 2 := by field_simp
  rw [h4]; push_cast; rfl

theorem norm_proj_sq (p v : H) : ‖proj 𝕜 p v‖ ^ 2 = ‖p‖ ^ 2 * sq 𝕜 p v := by
  by_cases hp : p = 0
  · subst hp; simp [proj]
  have h1 : (‖p‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hp
  unfold proj sq
  by_cases hv : v = 0
  · subst hv; simp
  have h2 : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hv
  rw [norm_smul, norm_div, norm_pow, RCLike.norm_ofReal, abs_norm, norm_inner_symm]
  field_simp

theorem proj_orth {p u v : H} (h : ⟪u, v⟫ = 0) : ⟪proj 𝕜 p u, proj 𝕜 p v⟫ = 0 := by
  unfold proj; rw [inner_smul_left, inner_smul_right, h]; simp

/-- **The odd walk estimate** (math-model 003), real or complex, any dimension, repetitions allowed. -/
theorem oddWalk {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) {p : H} (hp : p ≠ 0) (v : ℕ → H) (hv : v k = v 0)
    (ho : ∀ i < k, ⟪v i, v (i + 1)⟫ = 0) :
    oddLoss k ≤ ∑ i ∈ Finset.range k, (1 - sq 𝕜 p (v i) - sq 𝕜 p (v (i + 1))) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  have hre : ∀ a b : H, inner ℝ a b = RCLike.re (inner 𝕜 a b) := fun a b => rfl
  have hp0 : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have h := ring_form (H := H) hk (fun i => proj 𝕜 p (v i)) (by simp only [hv])
  have h0 : ∑ i ∈ Finset.range k, inner ℝ (proj 𝕜 p (v i)) (proj 𝕜 p (v (i + 1))) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hre, proj_orth (ho i (Finset.mem_range.1 hi))]; simp
  set Y : ℝ := ∑ i ∈ Finset.range k, sq 𝕜 p (v i) with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => sq_nonneg' _ _
  have h1 : ∑ i ∈ Finset.range k, ‖proj 𝕜 p (v i)‖ ^ 2 = ‖p‖ ^ 2 * Y := by
    rw [hY, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => norm_proj_sq _ _
  have h2 : ‖p‖ ^ 2 * Y ≤ ‖p‖ * ‖∑ i ∈ Finset.range k, proj 𝕜 p (v i)‖ := by
    have : inner ℝ p (∑ i ∈ Finset.range k, proj 𝕜 p (v i)) = ‖p‖ ^ 2 * Y := by
      rw [inner_sum, hY, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hre, inner_proj, RCLike.ofReal_re]
    rw [← this]; exact real_inner_le_norm _ _
  have h3 : ‖p‖ ^ 2 * Y ^ 2 ≤ ‖∑ i ∈ Finset.range k, proj 𝕜 p (v i)‖ ^ 2 := by
    have : ‖p‖ * Y ≤ ‖∑ i ∈ Finset.range k, proj 𝕜 p (v i)‖ := by
      have hn := norm_pos_iff.2 hp
      nlinarith
    have := pow_le_pow_left₀ (by positivity) this 2
    nlinarith
  rw [h0, h1, zero_add] at h
  set c := cos (π / k) with hc
  have hc0 : 0 < c := by
    apply cos_pos_of_mem_Ioo
    constructor
    · have : 0 < π / k := by positivity
      linarith [pi_pos]
    · rw [div_lt_div_iff₀ hk0 two_pos]; nlinarith [pi_pos]
  have h4 : (1 + c) * Y ^ 2 ≤ k * (c * Y) := by
    have : ‖p‖ ^ 2 * ((1 + c) * Y ^ 2) ≤ ‖p‖ ^ 2 * (k * (c * Y)) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + c)]
    exact le_of_mul_le_mul_left this hp0
  have h5 : (1 + c) * Y ≤ k * c := by
    rcases hY0.eq_or_lt with h' | h'
    · rw [← h']; nlinarith
    · nlinarith
  have h6 : ∑ i ∈ Finset.range k, (1 - sq 𝕜 p (v i) - sq 𝕜 p (v (i + 1))) = k - 2 * Y := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_shift (fun i => sq 𝕜 p (v i)) (by simp only [hv])]
    simp; ring
  have h7 : tan (π / (2 * k)) ^ 2 = (1 - c) / (1 + c) := by
    have e : π / k = 2 * (π / (2 * k)) := by field_simp
    have hcs : 0 < cos (π / (2 * k)) := by
      apply cos_pos_of_mem_Ioo
      constructor
      · have : 0 < π / (2 * k) := by positivity
        linarith [pi_pos]
      · rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]
    rw [hc, e, cos_two_mul, tan_eq_sin_div_cos, div_pow, sin_sq]
    field_simp; ring
  rw [h6, oddLoss, h7, mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-! ### Half-turns (math-model 009) -/

theorem norm_halfTurn {p : H} (hp : ‖p‖ = 1) (v : H) : ‖(proj 𝕜 p v + proj 𝕜 p v) - p‖ = 1 := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  have hre : ∀ a b : H, inner ℝ a b = RCLike.re (inner 𝕜 a b) := fun a b => rfl
  have h1 := inner_proj (𝕜 := 𝕜) p v
  have h2 := norm_proj_sq (𝕜 := 𝕜) p v
  have h3 : inner ℝ (proj 𝕜 p v) p = sq 𝕜 p v := by
    rw [real_inner_comm, hre, h1, RCLike.ofReal_re, hp]; ring
  have : ‖(proj 𝕜 p v + proj 𝕜 p v) - p‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, norm_add_sq_real, h2, inner_add_left, h3, real_inner_self_eq_norm_sq, h2, hp]; ring
  nlinarith [norm_nonneg ((proj 𝕜 p v + proj 𝕜 p v) - p)]

theorem halfTurn_add {p : H} (hp : ‖p‖ = 1) {u v : H} (h : ⟪u, v⟫ = 0) :
    ‖((proj 𝕜 p u + proj 𝕜 p u) - p) + ((proj 𝕜 p v + proj 𝕜 p v) - p)‖ ^ 2 = 4 * (1 - sq 𝕜 p u - sq 𝕜 p v) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  have hre : ∀ a b : H, inner ℝ a b = RCLike.re (inner 𝕜 a b) := fun a b => rfl
  have h3 : ∀ v, inner ℝ (proj 𝕜 p v) p = sq 𝕜 p v := by
    intro v; rw [real_inner_comm, hre, inner_proj, RCLike.ofReal_re, hp]; ring
  have h4 : inner ℝ (proj 𝕜 p u) (proj 𝕜 p v) = 0 := by rw [hre, proj_orth h]; simp
  have e : ((proj 𝕜 p u + proj 𝕜 p u) - p) + ((proj 𝕜 p v + proj 𝕜 p v) - p)
      = (proj 𝕜 p u + proj 𝕜 p v - p) + (proj 𝕜 p u + proj 𝕜 p v - p) := by abel
  have h5 : ‖proj 𝕜 p u + proj 𝕜 p v - p‖ ^ 2 = 1 - sq 𝕜 p u - sq 𝕜 p v := by
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, h3, h3, h4, norm_proj_sq, norm_proj_sq, hp]
    ring
  rw [e, norm_add_sq_real, real_inner_self_eq_norm_sq, h5]; ring

/-- Two orthogonal rays: the squared cosines to `p` add up to at most 1. -/
theorem edge_nonneg {p u v : H} (hp : p ≠ 0) (h : ⟪u, v⟫ = 0) : 0 ≤ 1 - sq 𝕜 p u - sq 𝕜 p v := by
  have hn : (‖p‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hp
  have hs : ∀ w, sq 𝕜 (((‖p‖ : ℝ)⁻¹ : 𝕜) • p) w = sq 𝕜 p w := by
    intro w; unfold sq
    rw [inner_smul_left, norm_mul, norm_smul]
    simp only [map_inv₀, RCLike.conj_ofReal, norm_inv, RCLike.norm_ofReal, abs_norm]
    field_simp
  have h1 : ‖((‖p‖ : ℝ)⁻¹ : 𝕜) • p‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]; field_simp
  have := halfTurn_add (𝕜 := 𝕜) h1 h
  rw [hs, hs] at this
  nlinarith [sq_nonneg ‖((proj 𝕜 (((‖p‖ : ℝ)⁻¹ : 𝕜) • p) u + proj 𝕜 (((‖p‖ : ℝ)⁻¹ : 𝕜) • p) u) - ((‖p‖ : ℝ)⁻¹ : 𝕜) • p) +
    ((proj 𝕜 (((‖p‖ : ℝ)⁻¹ : 𝕜) • p) v + proj 𝕜 (((‖p‖ : ℝ)⁻¹ : 𝕜) • p) v) - ((‖p‖ : ℝ)⁻¹ : 𝕜) • p)‖]

theorem arccos_eq_turn {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : arccos (1 - 2 * e) = 2 * turn e := by
  have a1 : 0 ≤ turn e := arcsin_nonneg.2 (sqrt_nonneg _)
  have a2 : turn e ≤ π / 2 := arcsin_le_pi_div_two _
  have : cos (2 * turn e) = 1 - 2 * e := by
    rw [cos_two_mul, cos_sq', turn, sin_arcsin (by linarith [sqrt_nonneg e]) (sqrt_le_one.2 h1), sq_sqrt h0]
    ring
  rw [← this, arccos_cos (by linarith) (by linarith)]

/-- **Half-turn cost** (math-model 009): on a closed walk of odd length the angles
`arcsin √(1 - X_i - X_(i+1))` add up to at least 90 degrees. -/
theorem oddWalk_turn {k : ℕ} (hk : Odd k) {p : H} (hp : ‖p‖ = 1) (v : ℕ → H) (hv : v k = v 0)
    (ho : ∀ i < k, ⟪v i, v (i + 1)⟫ = 0) :
    π / 2 ≤ ∑ i ∈ Finset.range k, turn (1 - sq 𝕜 p (v i) - sq 𝕜 p (v (i + 1))) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  set h : ℕ → H := fun i => (proj 𝕜 p (v i) + proj 𝕜 p (v i)) - p with hh
  have hn : ∀ i, ‖h i‖ = 1 := fun i => norm_halfTurn hp _
  have hp' : p ≠ 0 := by rintro rfl; simp at hp
  have step : ∀ i < k, InnerProductGeometry.angle (h i) (-h (i + 1))
      = 2 * turn (1 - sq 𝕜 p (v i) - sq 𝕜 p (v (i + 1))) := by
    intro i hi
    have e0 := edge_nonneg hp' (ho i hi)
    have e1 := halfTurn_add hp (ho i hi)
    change ‖h i + h (i + 1)‖ ^ 2 = _ at e1
    rw [norm_add_sq_real, hn, hn] at e1
    rw [← arccos_eq_turn e0 (by linarith [sq_nonneg' (𝕜 := 𝕜) p (v i), sq_nonneg' (𝕜 := 𝕜) p (v (i + 1))]),
      InnerProductGeometry.angle, inner_neg_right, norm_neg, hn, hn]
    congr 1; linarith
  have main : ∀ n ≤ k, InnerProductGeometry.angle (h 0) ((-1 : ℝ) ^ n • h n)
      ≤ ∑ i ∈ Finset.range n, 2 * turn (1 - sq 𝕜 p (v i) - sq 𝕜 p (v (i + 1))) := by
    intro n
    induction n with
    | zero =>
      intro _
      have : h 0 ≠ 0 := by intro h0; have := hn 0; rw [h0] at this; simp at this
      simp [InnerProductGeometry.angle_self this]
    | succ n ih =>
      intro hle
      rw [Finset.sum_range_succ]
      refine (InnerProductGeometry.angle_le_angle_add_angle _ ((-1 : ℝ) ^ n • h n) _).trans
        (add_le_add (ih (by omega)) (le_of_eq ?_))
      rw [← step n (by omega)]
      rcases neg_one_pow_eq_or ℝ n with e | e
      · rw [pow_succ, e]; simp
      · rw [pow_succ, e]; simp [← InnerProductGeometry.angle_neg_neg (h n)]
  have := main k le_rfl
  rw [hk.neg_one_pow] at this
  have hk0 : h k = h 0 := by simp only [hh, hv]
  have h00 : h 0 ≠ 0 := by intro h0; have := hn 0; rw [h0] at this; simp at this
  rw [hk0, neg_one_smul, InnerProductGeometry.angle_self_neg_of_nonzero h00, ← Finset.mul_sum] at this
  linarith

end General

/-! ### The function `F` -/

theorem convexOn_tan_sq : ConvexOn ℝ (Set.Ico 0 1) fun t : ℝ => tan (π / 2 * t) ^ 2 := by
  have h1 : ConvexOn ℝ (Set.Ico 0 (π / 2)) tan := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _)
    · intro t ht
      exact (continuousAt_tan.2 (cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩).ne').continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (differentiableAt_tan.2 (cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩).ne').differentiableWithinAt
    · intro s hs t ht hst
      rw [interior_Ico] at hs ht
      rw [deriv_tan, deriv_tan]
      have a := cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht.1, pi_pos], ht.2⟩
      have b := cos_le_cos_of_nonneg_of_le_pi hs.1.le (by linarith [ht.2, pi_pos]) hst
      gcongr
  have h2 : ConvexOn ℝ (Set.Ico 0 (π / 2)) (fun t => tan t ^ 2) :=
    h1.pow (fun t ht => tan_nonneg_of_nonneg_of_le_pi_div_two ht.1 ht.2.le) 2
  refine ⟨convex_Ico _ _, ?_⟩
  intro s hs t ht a b ha hb hab
  have m : ∀ s ∈ Set.Ico (0 : ℝ) 1, π / 2 * s ∈ Set.Ico 0 (π / 2) := fun s hs =>
    ⟨mul_nonneg (by positivity) hs.1, by nlinarith [pi_pos, hs.2]⟩
  have := h2.2 (m s hs) (m t ht) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  convert this using 3; ring

/-- `F` on real numbers. -/
noncomputable def loss (y : ℝ) : ℝ := y * tan (π / 2 * (1 / y)) ^ 2

theorem oddLoss_eq (k : ℕ) : oddLoss k = loss k := by
  unfold oddLoss loss; congr 3; ring

theorem inv_mem {y : ℝ} (hy : 1 < y) : 1 / y ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hy⟩

/-- `F` decreases. -/
theorem loss_anti {y z : ℝ} (hy : 1 < y) (hyz : y ≤ z) : loss z ≤ loss y := by
  have hz : 0 < z := by linarith
  have h := convexOn_tan_sq.2 (inv_mem hy) (show (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 by simp)
    (show 0 ≤ y / z by positivity) (show 0 ≤ 1 - y / z by rw [sub_nonneg, div_le_one hz]; exact hyz) (by ring)
  have e : y / z * (1 / y) = 1 / z := by field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, tan_zero, e] at h
  unfold loss
  have := mul_le_mul_of_nonneg_left h hz.le
  refine this.trans (le_of_eq ?_)
  field_simp; ring

/-- `F` is convex. -/
theorem loss_convex : ConvexOn ℝ (Set.Ioi 1) loss := by
  refine ⟨convex_Ioi _, ?_⟩
  intro y hy z hz a b ha hb hab
  have hy : 1 < y := hy
  have hz : 1 < z := hz
  have hw' : 0 < a * (y - 1) + b * (z - 1) := by
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · have := mul_pos h (sub_pos.2 hy); have := mul_nonneg hb (sub_nonneg.2 hz.le); linarith
  have hw : 1 < a * y + b * z := by nlinarith
  have hw0 : 0 < a * y + b * z := by linarith
  have h := convexOn_tan_sq.2 (inv_mem hy) (inv_mem hz)
    (show 0 ≤ a * y / (a * y + b * z) by positivity) (show 0 ≤ b * z / (a * y + b * z) by positivity)
    (by field_simp)
  have e : a * y / (a * y + b * z) * (1 / y) + b * z / (a * y + b * z) * (1 / z) = 1 / (a * y + b * z) := by
    field_simp; linarith
  simp only [smul_eq_mul, e] at h ⊢
  unfold loss
  have := mul_le_mul_of_nonneg_left h hw0.le
  refine this.trans (le_of_eq ?_)
  field_simp

/-- Two odd lengths with sum at most `4T`: the closest ones are the worst. -/
theorem frameBound_le {T r s : ℕ} (hr : Odd r) (hs : Odd s) (hr3 : 3 ≤ r) (hs3 : 3 ≤ s)
    (h : r + s ≤ 4 * T) : 4 * frameBound T ≤ oddLoss r + oddLoss s := by
  wlog hrs : r ≤ s generalizing r s
  · rw [add_comm]; exact this hs hr hs3 hr3 (by omega) (by omega)
  obtain ⟨i, rfl⟩ := hr
  obtain ⟨j, rfl⟩ := hs
  unfold frameBound
  simp only [oddLoss_eq]
  have hT : 2 ≤ T := by omega
  have c1 : ((2 * T - 1 : ℕ) : ℝ) = 2 * T - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  rw [c1]; push_cast
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hij : (i : ℝ) + j + 1 ≤ 2 * T := by exact_mod_cast (by omega : i + j + 1 ≤ 2 * T)
  have hi2 : (i : ℝ) + 1 ≤ T := by exact_mod_cast (by omega : i + 1 ≤ T)
  by_cases hj : j ≤ T
  · have hj' : (j : ℝ) ≤ T := by exact_mod_cast hj
    have a := loss_anti (y := 2 * i + 1) (z := 2 * T - 1) (by linarith) (by linarith)
    have b := loss_anti (y := 2 * j + 1) (z := 2 * T + 1) (by linarith) (by linarith)
    linarith
  · -- `y = 4T - s` is at least `r`; `2T - 1` and `2T + 1` lie between `y` and `s`
    have hj' : (T : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : T + 1 ≤ j)
    set s : ℝ := 2 * j + 1 with hs
    set y : ℝ := 4 * T - s with hy
    have hy1 : 1 < y := by rw [hy, hs]; linarith
    have a := loss_anti (y := 2 * i + 1) (z := y) (by linarith) (by rw [hy, hs]; linarith)
    have hd : 0 < s - y := by rw [hy, hs]; linarith
    have key : ∀ w, y ≤ w → w ≤ s → loss w ≤ (s - w) / (s - y) * loss y + (w - y) / (s - y) * loss s := by
      intro w h1 h2
      have := loss_convex.2 (show y ∈ Set.Ioi (1 : ℝ) from hy1) (show s ∈ Set.Ioi (1 : ℝ) by
        rw [Set.mem_Ioi, hs]; linarith) 
        (show 0 ≤ (s - w) / (s - y) from div_nonneg (by linarith) hd.le)
        (show 0 ≤ (w - y) / (s - y) from div_nonneg (by linarith) hd.le) (by field_simp; ring)
      simp only [smul_eq_mul] at this
      have e : (s - w) / (s - y) * y + (w - y) / (s - y) * s = w := by field_simp; ring
      rwa [e] at this
    have k1 := key (2 * T - 1) (by rw [hy, hs]; linarith) (by rw [hs]; linarith)
    have k2 := key (2 * T + 1) (by rw [hy, hs]; linarith) (by rw [hs]; linarith)
    have e1 : (s - (2 * T - 1)) / (s - y) + (s - (2 * T + 1)) / (s - y) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hd.ne', hy]; ring
    have e2 : ((2 * T - 1) - y) / (s - y) + ((2 * T + 1) - y) / (s - y) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hd.ne', hy]; ring
    have : loss (2 * T - 1) + loss (2 * T + 1) ≤ loss y + loss s := by
      calc _ ≤ _ := add_le_add k1 k2
        _ = ((s - (2 * T - 1)) / (s - y) + (s - (2 * T + 1)) / (s - y)) * loss y
          + (((2 * T - 1) - y) / (s - y) + ((2 * T + 1) - y) / (s - y)) * loss s := by ring
        _ = _ := by rw [e1, e2]; ring
    linarith

theorem oddLoss_pos {k : ℕ} (hk : 3 ≤ k) : 0 < oddLoss k := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < tan (π / (2 * k)) := by
    apply tan_pos_of_pos_of_lt_pi_div_two (by positivity)
    rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]
  unfold oddLoss; positivity

theorem oddLoss_three : oddLoss 3 = 1 := by
  unfold oddLoss
  have : π / (2 * (3 : ℕ)) = π / 6 := by push_cast; ring
  rw [this, tan_pi_div_six, div_pow, sq_sqrt (by norm_num)]; norm_num

theorem frameBound_pos {T : ℕ} (hT : 2 ≤ T) : 0 < frameBound T := by
  have a := oddLoss_pos (k := 2 * T - 1) (by omega)
  have b := oddLoss_pos (k := 2 * T + 1) (by omega)
  unfold frameBound; linarith

theorem frameBound_le_half {T : ℕ} (hT : 2 ≤ T) : frameBound T ≤ 1 / 2 := by
  have h3 := oddLoss_three
  have a : oddLoss (2 * T - 1) ≤ oddLoss 3 := by
    rw [oddLoss_eq, oddLoss_eq]; exact loss_anti (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * T - 1))
  have b : oddLoss (2 * T + 1) ≤ oddLoss 3 := by
    rw [oddLoss_eq, oddLoss_eq]; exact loss_anti (by norm_num) (by exact_mod_cast (by omega : 3 ≤ 2 * T + 1))
  unfold frameBound; linarith

end TwoChoices
