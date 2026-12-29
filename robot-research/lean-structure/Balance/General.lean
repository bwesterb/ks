import Balance.Main
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# General forms

`F` is any real inner product space; where a base is needed, of finite dimension `n + 3`, so every
dimension from 3 on.

* `halfBalanced_iff`: a set of rays, no two orthogonal, has a negative triple **exactly if** weights
  `≥ 0` exist with `∑ w (v⬝y)² ≤ |y|²` for all `y` and equality in two orthogonal directions.
  (Balanced: equality in all directions.)
* `hang_dim`: a base hangs on every negative triple, in every dimension `≥ 3`.
* `ks_of_negative_triples`: Theorem H for all dimensions `≥ 3`, "balanced" replaced by "has a
  negative triple".  `acute_colouring_exists`: what a lower bound for KS systems gives.
* `flexible_dim`: flexible by counting in dimension `d`.
* `rigid_edges`: in a rigid position every set `A` of rays meets at least `2|A|` right angles.
-/

open scoped InnerProductSpace

namespace Balance

open TriangleRules

/-! ### Half balanced = has a negative triple -/

section Half

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Three rays of `c` with a negative product of inner products. -/
def HasNegTriple {V : Type} (x : V → F) (c : Set V) : Prop :=
  ∃ p ∈ c, ∃ q ∈ c, ∃ r ∈ c, ⟪x p, x q⟫_ℝ * ⟪x p, x r⟫_ℝ * ⟪x q, x r⟫_ℝ < 0

/-- `c` is half balanced: weights `≥ 0` on its rays with `∑ w (v⬝y)² ≤ y⬝y` for all `y`, and
equality for two nonzero orthogonal vectors (hence on the plane they span). -/
def HalfBalanced {V : Type} [Fintype V] (x : V → F) (c : Set V) : Prop :=
  ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v, v ∉ c → w v = 0) ∧
    (∀ y, ∑ v, w v * ⟪x v, y⟫_ℝ ^ 2 ≤ ⟪y, y⟫_ℝ) ∧
    ∃ y₁ y₂, y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ ⟪y₁, y₂⟫_ℝ = 0 ∧
      ∑ v, w v * ⟪x v, y₁⟫_ℝ ^ 2 = ⟪y₁, y₁⟫_ℝ ∧ ∑ v, w v * ⟪x v, y₂⟫_ℝ ^ 2 = ⟪y₂, y₂⟫_ℝ

/-- Equality at `y` in `∑ w (v⬝y)² ≤ y⬝y` makes `y` an eigenvector. -/
theorem eq_bilin {ι : Type*} [Fintype ι] {v : ι → F} {w : ι → ℝ}
    (hle : ∀ y, ∑ i, w i * ⟪v i, y⟫_ℝ ^ 2 ≤ ⟪y, y⟫_ℝ) {y : F}
    (hy : ∑ i, w i * ⟪v i, y⟫_ℝ ^ 2 = ⟪y, y⟫_ℝ) (z : F) :
    ∑ i, w i * ⟪v i, y⟫_ℝ * ⟪v i, z⟫_ℝ = ⟪y, z⟫_ℝ := by
  set S := ∑ i, w i * ⟪v i, y⟫_ℝ * ⟪v i, z⟫_ℝ with hS
  set N := ⟪z, z⟫_ℝ - ∑ i, w i * ⟪v i, z⟫_ℝ ^ 2 with hN
  have key : ∀ t : ℝ, 0 ≤ 2 * t * (⟪y, z⟫_ℝ - S) + t ^ 2 * N := by
    intro t
    have h := hle (y + t • z)
    have e : ∑ i, w i * ⟪v i, y + t • z⟫_ℝ ^ 2 =
        ⟪y, y⟫_ℝ + 2 * t * S + t ^ 2 * ∑ i, w i * ⟪v i, z⟫_ℝ ^ 2 := by
      rw [← hy, hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_add_right, real_inner_smul_right]; ring
    rw [e] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y z] at h
    rw [hN]; linarith [real_inner_comm y z]
  have hN0 : 0 ≤ N := sub_nonneg.2 (hle z)
  set D := ⟪y, z⟫_ℝ - S with hD
  have h1 := key (-D / (N + 1))
  have hp : 0 < N + 1 := by linarith
  have e : 2 * (-D / (N + 1)) * D + (-D / (N + 1)) ^ 2 * N = -(D ^ 2 * (N + 2)) / (N + 1) ^ 2 := by
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity), zero_mul] at h1
  have : D ^ 2 = 0 := by nlinarith [sq_nonneg D, mul_nonneg (sq_nonneg D) hN0]
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  linarith

/-- Half balanced, no two orthogonal: there is a negative triple. -/
theorem HalfBalanced.negTriple {V : Type} [Fintype V] {x : V → F} {c : Set V}
    (hb : HalfBalanced x c) (hx : ∀ v ∈ c, x v ≠ 0)
    (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) : HasNegTriple x c := by
  obtain ⟨w, hw, hz, hle, y₁, y₂, h1, h2, h12, e1, e2⟩ := hb
  have hm : ∀ i, w i ≠ 0 → i ∈ c := fun i hi => by_contra fun e => hi (hz i e)
  have H : ∀ u : F, ∃ y : F, y ≠ 0 ∧ ⟪u, y⟫_ℝ = 0 ∧
      ∀ z, ∑ i, w i * ⟪x i, y⟫_ℝ * ⟪x i, z⟫_ℝ = ⟪y, z⟫_ℝ := by
    intro u
    have b1 := eq_bilin hle e1
    have b2 := eq_bilin hle e2
    by_cases hu : ⟪u, y₁⟫_ℝ = 0
    · exact ⟨y₁, h1, hu, b1⟩
    · refine ⟨⟪u, y₁⟫_ℝ • y₂ - ⟪u, y₂⟫_ℝ • y₁, fun e => ?_, ?_, fun z => ?_⟩
      · have := congrArg (fun t => ⟪t, y₂⟫_ℝ) e
        simp only [inner_sub_left, real_inner_smul_left, h12, inner_zero_left, mul_zero,
          sub_zero] at this
        exact (mul_ne_zero hu fun e => h2 (inner_self_eq_zero.1 e)) this
      · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
      · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← b1 z, ← b2 z,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  obtain ⟨i, j, k, hi, hj, hk, h⟩ := negative_triple_core x w hw (fun i hi => hx i (hm i hi))
    (fun i j hi hj hij => hc i (hm i hi) j (hm j hj) hij) hle H
  exact ⟨i, hm i hi, j, hm j hj, k, hm k hk, h⟩

/-- A negative triple is half balanced. -/
theorem HasNegTriple.half {V : Type} [Fintype V] {x : V → F} {c : Set V}
    (h : HasNegTriple x c) : HalfBalanced x c := by
  classical
  obtain ⟨p, hp, q, hq, r, hr, hneg⟩ := h
  generalize hP : x p = P at hneg
  generalize hQ : x q = Q at hneg
  generalize hR : x r = R at hneg
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪P, Q⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ⟪P, R⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ⟪Q, R⟫_ℝ := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hd] at hneg
  have ha0 : a ≠ 0 := by rintro rfl; simp at hneg
  have hb0 : b ≠ 0 := by rintro rfl; simp at hneg
  have hd0 : d ≠ 0 := by rintro rfl; simp at hneg
  -- `t₁ t₂ = -a`, `t₁ t₃ = -b`, `t₂ t₃ = -d`
  have hs : 0 < -(a * b * d) / d ^ 2 := div_pos (by linarith) (by positivity)
  obtain ⟨t₁, ht1⟩ : ∃ t, t = √(-(a * b * d) / d ^ 2) := ⟨_, rfl⟩
  have h1 : t₁ ≠ 0 := by rw [ht1]; exact (Real.sqrt_pos.2 hs).ne'
  have h1s : t₁ * t₁ * d = -(a * b) := by
    rw [ht1, Real.mul_self_sqrt hs.le]; field_simp
  obtain ⟨t₂, ht2⟩ : ∃ t, t = -a / t₁ := ⟨_, rfl⟩
  obtain ⟨t₃, ht3⟩ : ∃ t, t = -b / t₁ := ⟨_, rfl⟩
  have k12 : t₁ * t₂ = -a := by rw [ht2]; field_simp
  have k13 : t₁ * t₃ = -b := by rw [ht3]; field_simp
  have k23 : t₂ * t₃ = -d := by
    have : t₁ * t₁ * (t₂ * t₃) = t₁ * t₁ * -d := by
      linear_combination t₁ * t₃ * k12 - a * k13 + h1s
    exact mul_left_cancel₀ (mul_ne_zero h1 h1) this
  have h2 : t₂ ≠ 0 := by rintro e; rw [e, mul_zero] at k12; exact ha0 (by linarith)
  -- `Nᵢ = |vᵢ|² + tᵢ²`, the weights are `1 / Nᵢ`
  obtain ⟨N₁, hN1⟩ : ∃ t, t = ⟪P, P⟫_ℝ + t₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨N₂, hN2⟩ : ∃ t, t = ⟪Q, Q⟫_ℝ + t₂ ^ 2 := ⟨_, rfl⟩
  obtain ⟨N₃, hN3⟩ : ∃ t, t = ⟪R, R⟫_ℝ + t₃ ^ 2 := ⟨_, rfl⟩
  have h3 : t₃ ≠ 0 := by rintro e; rw [e, mul_zero] at k13; exact hb0 (by linarith)
  have p1 : 0 < N₁ := by
    rw [hN1]; exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (by positivity)
  have p2 : 0 < N₂ := by
    rw [hN2]; exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (by positivity)
  have p3 : 0 < N₃ := by
    rw [hN3]; exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (by positivity)
  let w : V → ℝ := Pi.single p N₁⁻¹ + Pi.single q N₂⁻¹ + Pi.single r N₃⁻¹
  have hsum : ∀ y, ∑ v, w v * ⟪x v, y⟫_ℝ ^ 2 =
      N₁⁻¹ * ⟪P, y⟫_ℝ ^ 2 + N₂⁻¹ * ⟪Q, y⟫_ℝ ^ 2 + N₃⁻¹ * ⟪R, y⟫_ℝ ^ 2 := by
    intro y
    simp only [w, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hP, hQ, hR]
  -- the inner products of `e₁ P + e₂ Q + e₃ R`
  have ip : ∀ e₁ e₂ e₃ : ℝ, ⟪P, e₁ • P + e₂ • Q + e₃ • R⟫_ℝ = e₁ * ⟪P, P⟫_ℝ + e₂ * a + e₃ * b := by
    intro e₁ e₂ e₃; simp only [inner_add_right, real_inner_smul_right, ha, hb]
  have iq : ∀ e₁ e₂ e₃ : ℝ, ⟪Q, e₁ • P + e₂ • Q + e₃ • R⟫_ℝ = e₁ * a + e₂ * ⟪Q, Q⟫_ℝ + e₃ * d := by
    intro e₁ e₂ e₃
    simp only [inner_add_right, real_inner_smul_right, ha, hd, real_inner_comm P Q]
  have ir : ∀ e₁ e₂ e₃ : ℝ, ⟪R, e₁ • P + e₂ • Q + e₃ • R⟫_ℝ = e₁ * b + e₂ * d + e₃ * ⟪R, R⟫_ℝ := by
    intro e₁ e₂ e₃
    simp only [inner_add_right, real_inner_smul_right, hb, hd, real_inner_comm P R,
      real_inner_comm Q R]
  have il : ∀ (e₁ e₂ e₃ : ℝ) (y : F), ⟪e₁ • P + e₂ • Q + e₃ • R, y⟫_ℝ =
      e₁ * ⟪P, y⟫_ℝ + e₂ * ⟪Q, y⟫_ℝ + e₃ * ⟪R, y⟫_ℝ := by
    intro e₁ e₂ e₃ y; simp only [inner_add_left, real_inner_smul_left]
  -- equality on the plane `e₁ t₁ + e₂ t₂ + e₃ t₃ = 0`
  have plane : ∀ e₁ e₂ e₃ : ℝ, e₁ * t₁ + e₂ * t₂ + e₃ * t₃ = 0 →
      ⟪P, e₁ • P + e₂ • Q + e₃ • R⟫_ℝ = e₁ * N₁ ∧ ⟪Q, e₁ • P + e₂ • Q + e₃ • R⟫_ℝ = e₂ * N₂ ∧
      ⟪R, e₁ • P + e₂ • Q + e₃ • R⟫_ℝ = e₃ * N₃ := by
    intro e₁ e₂ e₃ he
    rw [ip, iq, ir, hN1, hN2, hN3]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-t₁) * he + e₂ * k12 + e₃ * k13
    · linear_combination (-t₂) * he + e₁ * k12 + e₃ * k23
    · linear_combination (-t₃) * he + e₁ * k13 + e₂ * k23
  have planeEq : ∀ e₁ e₂ e₃ : ℝ, e₁ * t₁ + e₂ * t₂ + e₃ * t₃ = 0 →
      ∑ v, w v * ⟪x v, e₁ • P + e₂ • Q + e₃ • R⟫_ℝ ^ 2 =
        ⟪e₁ • P + e₂ • Q + e₃ • R, e₁ • P + e₂ • Q + e₃ • R⟫_ℝ := by
    intro e₁ e₂ e₃ he
    obtain ⟨g1, g2, g3⟩ := plane e₁ e₂ e₃ he
    rw [hsum, il, g1, g2, g3]; field_simp
  refine ⟨w, fun v => ?_, fun v hv => ?_, fun y => ?_, ?_⟩
  · simp only [w, Pi.add_apply, Pi.single_apply]
    have := inv_pos.2 p1; have := inv_pos.2 p2; have := inv_pos.2 p3
    split_ifs <;> positivity
  · have n1 : v ≠ p := by rintro rfl; exact hv hp
    have n2 : v ≠ q := by rintro rfl; exact hv hq
    have n3 : v ≠ r := by rintro rfl; exact hv hr
    simp [w, n1, n2, n3]
  · rw [hsum]
    obtain ⟨s₁, hs1⟩ : ∃ s, s = N₁⁻¹ * ⟪P, y⟫_ℝ := ⟨_, rfl⟩
    obtain ⟨s₂, hs2⟩ : ∃ s, s = N₂⁻¹ * ⟪Q, y⟫_ℝ := ⟨_, rfl⟩
    obtain ⟨s₃, hs3⟩ : ∃ s, s = N₃⁻¹ * ⟪R, y⟫_ℝ := ⟨_, rfl⟩
    have g1 : ⟪P, y⟫_ℝ = N₁ * s₁ := by rw [hs1]; field_simp
    have g2 : ⟪Q, y⟫_ℝ = N₂ * s₂ := by rw [hs2]; field_simp
    have g3 : ⟪R, y⟫_ℝ = N₃ * s₃ := by rw [hs3]; field_simp
    have h0 : 0 ≤ ⟪y - (s₁ • P + s₂ • Q + s₃ • R), y - (s₁ • P + s₂ • Q + s₃ • R)⟫_ℝ :=
      real_inner_self_nonneg
    have hzz : ⟪s₁ • P + s₂ • Q + s₃ • R, s₁ • P + s₂ • Q + s₃ • R⟫_ℝ =
        s₁ ^ 2 * N₁ + s₂ ^ 2 * N₂ + s₃ ^ 2 * N₃ - (s₁ * t₁ + s₂ * t₂ + s₃ * t₃) ^ 2 := by
      rw [il, ip, iq, ir, hN1, hN2, hN3]
      linear_combination (2 * s₁ * s₂) * k12 + 2 * s₁ * s₃ * k13 + 2 * s₂ * s₃ * k23
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hzz,
      real_inner_comm (s₁ • P + s₂ • Q + s₃ • R) y, il, g1, g2, g3] at h0
    have e : N₁⁻¹ * ⟪P, y⟫_ℝ ^ 2 + N₂⁻¹ * ⟪Q, y⟫_ℝ ^ 2 + N₃⁻¹ * ⟪R, y⟫_ℝ ^ 2 =
        s₁ ^ 2 * N₁ + s₂ ^ 2 * N₂ + s₃ ^ 2 * N₃ := by
      rw [g1, g2, g3]; field_simp
    rw [e]
    nlinarith [sq_nonneg (s₁ * t₁ + s₂ * t₂ + s₃ * t₃)]
  · -- two orthogonal vectors of the plane
    obtain ⟨y, hy⟩ : ∃ y, y = t₂ • P + (-t₁) • Q + (0 : ℝ) • R := ⟨_, rfl⟩
    have c1 : t₂ * t₁ + -t₁ * t₂ + 0 * t₃ = 0 := by ring
    have hy0 : y ≠ 0 := by
      intro e
      have := (plane _ _ _ c1).1
      rw [← hy, e, inner_zero_right] at this
      exact mul_ne_zero h2 p1.ne' this.symm
    obtain ⟨m, hm⟩ : ∃ m, m = ⟪y, t₃ • P + (0 : ℝ) • Q + (-t₁) • R⟫_ℝ / ⟪y, y⟫_ℝ := ⟨_, rfl⟩
    have hyy : ⟪y, y⟫_ℝ ≠ 0 := fun e => hy0 (inner_self_eq_zero.1 e)
    have hz : (t₃ - m * t₂) • P + (m * t₁) • Q + (-t₁) • R =
        (t₃ • P + (0 : ℝ) • Q + (-t₁) • R) - m • y := by rw [hy]; module
    have c2 : (t₃ - m * t₂) * t₁ + m * t₁ * t₂ + -t₁ * t₃ = 0 := by ring
    refine ⟨y, (t₃ - m * t₂) • P + (m * t₁) • Q + (-t₁) • R, hy0, fun e => ?_, ?_, ?_,
      planeEq _ _ _ c2⟩
    · have := (plane _ _ _ c2).2.2
      rw [e, inner_zero_right] at this
      exact mul_ne_zero (neg_ne_zero.2 h1) p3.ne' this.symm
    · rw [hz, inner_sub_right, real_inner_smul_right, hm]; field_simp; ring
    · rw [hy]; exact planeEq _ _ _ c1

/-- **Half balanced = has a negative triple**, for rays no two of which are orthogonal. -/
theorem halfBalanced_iff {V : Type} [Fintype V] {x : V → F} {c : Set V} (hx : ∀ v ∈ c, x v ≠ 0)
    (hc : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) :
    HalfBalanced x c ↔ HasNegTriple x c :=
  ⟨fun h => h.negTriple hx hc, fun h => h.half⟩

end Half

/-- Balanced implies half balanced (in `ℝ³`). -/
theorem Balanced.half {V : Type} [Fintype V] {x : V → E} {c : Set V} (h : Balanced x c) :
    HalfBalanced x c := by
  obtain ⟨w, h1, h2, h3⟩ := h
  have e : ∀ y, ∑ v, w v * ⟪x v, y⟫_ℝ ^ 2 = ⟪y, y⟫_ℝ := fun y => by
    rw [← gram_of_sum h3 y y]; exact Finset.sum_congr rfl fun v _ => by ring
  refine ⟨w, h1, h2, fun y => (e y).le, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    ?_, ?_, ?_, e _, e _⟩
  · intro e; simpa using congrArg (fun z : E => z 0) e
  · intro e; simpa using congrArg (fun z : E => z 1) e
  · simp [inner3]

/-! ### Bases and KS systems in dimension `n + 3` -/

section Dim

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `d` nonzero, pairwise orthogonal vectors (a base if `d` is the dimension of `F`). -/
structure IsBaseD {d : ℕ} (b : Fin d → F) : Prop where
  ne_zero : ∀ k, b k ≠ 0
  orth : ∀ k l, k ≠ l → ⟪b k, b l⟫_ℝ = 0

/-- A colouring in dimension `d`: no two orthogonal 1s, a 1 in every `d` pairwise orthogonal
rays. -/
structure ColouringD (d : ℕ) {V : Type} (x : V → F) (c : Set V) : Prop where
  indep : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0
  meets : ∀ a : Fin d → V, (∀ k l, k ≠ l → ⟪x (a k), x (a l)⟫_ℝ = 0) → ∃ k, a k ∈ c

/-- A KS system in dimension `d`: nonzero, no two on a line, no colouring. -/
structure IsKSD (d : ℕ) {V : Type} (x : V → F) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  uncolourable : ∀ c, ¬ColouringD d x c

/-- `y` is `x` with the bases `B i`, as a set of rays (compare `ExtendsBy`). -/
structure ExtendsByD {d : ℕ} {V W ι : Type} (x : V → F) (B : ι → Fin d → F) (y : W → F) :
    Prop where
  old : ∃ j : V ↪ W, ∀ v, y (j v) = x v
  bases : ∀ i k, ∃ w, ∃ r : ℝ, r ≠ 0 ∧ y w = r • B i k
  only : ∀ w, (∃ v, y w = x v) ∨ ∃ i k, y w = B i k

/-- For `ℝ³` this is `IsKS`. -/
theorem isKSD_three {V : Type} (x : V → E) : IsKSD 3 x ↔ IsKS x := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun c hc => ?_⟩
    by_contra hno
    refine h3 c ⟨hc, fun a ha => ?_⟩
    by_contra hn
    push Not at hn
    have hne : ∀ k l, k ≠ l → a k ≠ a l := fun k l hkl e => by
      have := ha k l hkl
      rw [e] at this
      exact h1 _ (inner_self_eq_zero.1 this)
    exact hno ⟨a 0, a 1, a 2, hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide),
      ha _ _ (by decide), ha _ _ (by decide), ha _ _ (by decide), hn 0, hn 1, hn 2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun c hc => ?_⟩
    obtain ⟨u, v, w, -, -, -, o1, o2, o3, n1, n2, n3⟩ := h3 c hc.indep
    obtain ⟨k, hk⟩ := hc.meets ![u, v, w] (by
      intro k l hkl
      have o1' := (real_inner_comm (x u) (x v)).trans o1
      have o2' := (real_inner_comm (x u) (x w)).trans o2
      have o3' := (real_inner_comm (x v) (x w)).trans o3
      fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | assumption)
    fin_cases k
    exacts [n1 hk, n2 hk, n3 hk]

/-- **A base on a negative triple, dimension `n + 3`**: every vector of the base is orthogonal to
`p`, to `q` or to `r`. -/
theorem hang_dim {n : ℕ} [FiniteDimensional ℝ F] (hd : Module.finrank ℝ F = n + 3) (p q r : F)
    (h : ⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ * ⟪q, r⟫_ℝ < 0) :
    ∃ b : Fin (n + 3) → F, IsBaseD b ∧
      ∀ k, ⟪b k, p⟫_ℝ = 0 ∨ ⟪b k, q⟫_ℝ = 0 ∨ ⟪b k, r⟫_ℝ = 0 := by
  -- an orthonormal base whose first three vectors span a space that contains `p`, `q`, `r`
  let f : Fin (n + 3) → F := fun k => if k.1 = 0 then p else if k.1 = 1 then q else r
  let O := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by rw [hd, Fintype.card_fin]) f
  have hO : ∀ i j : Fin (n + 3), i < j → ⟪O j, f i⟫_ℝ = 0 := fun i j hij =>
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ f hij
  have hOO : ∀ i j, ⟪O i, O j⟫_ℝ = if i = j then 1 else 0 :=
    fun i j => orthonormal_iff_ite.1 O.orthonormal i j
  let c3 : Fin 3 → Fin (n + 3) := fun k => ⟨k.1, by omega⟩
  have hc3 : ∀ k l, c3 k = c3 l ↔ k = l := fun k l => by simp [c3, Fin.ext_iff]
  let co : F → E := fun v => WithLp.toLp 2 fun k => ⟪O (c3 k), v⟫_ℝ
  have hin : ∀ i : Fin 3, ∀ k : Fin (n + 3), 3 ≤ k.1 → ⟪O k, f (c3 i)⟫_ℝ = 0 := fun i k hk =>
    hO _ _ (by simp only [Fin.lt_def, c3]; omega)
  have hp : f (c3 0) = p := rfl
  have hq : f (c3 1) = q := rfl
  have hr : f (c3 2) = r := rfl
  have hco : ∀ (i : Fin 3) (v : F), ⟪f (c3 i), v⟫_ℝ = ⟪co (f (c3 i)), co v⟫_ℝ := by
    intro i v
    rw [← O.sum_inner_mul_inner (f (c3 i)) v, inner3]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image c3))]
    · rw [Finset.sum_image fun a _ b _ e => (hc3 a b).1 e, Fin.sum_univ_three]
      simp only [co, real_inner_comm (f (c3 i))]
    · intro k _ hk
      have : 3 ≤ k.1 := by
        by_contra hlt
        exact hk (Finset.mem_image.2 ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩)
      rw [real_inner_comm, hin i k this, zero_mul]
  have h' : ⟪co p, co q⟫_ℝ * ⟪co p, co r⟫_ℝ * ⟪co q, co r⟫_ℝ < 0 := by
    have e1 := hco 0 q
    have e2 := hco 0 r
    have e3 := hco 1 r
    rw [hp] at e1 e2
    rw [hq] at e3
    rwa [← e1, ← e2, ← e3]
  obtain ⟨b, hb, h0, h1, h2⟩ := base_core _ _ _ h'
  let up : E → F := fun u => ∑ j, u j • O (c3 j)
  have hup : ∀ (u : E) (v : F), ⟪up u, v⟫_ℝ = ⟪u, co v⟫_ℝ := by
    intro u v
    simp only [up, sum_inner, real_inner_smul_left]
    rw [inner3, Fin.sum_univ_three]
  have hcu : ∀ u, co (up u) = u := by
    intro u
    ext k
    simp only [co, up, inner_sum, real_inner_smul_right, hOO, hc3]
    simp
  have huO : ∀ (u : E) (k : Fin (n + 3)), 3 ≤ k.1 → ⟪up u, O k⟫_ℝ = 0 := by
    intro u k hk
    simp only [up, sum_inner, real_inner_smul_left, hOO]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro e
    have := congrArg Fin.val e
    simp only [c3] at this
    omega
  let g : Fin (n + 3) → F := fun k => if hk : k.1 < 3 then up (b ⟨k.1, hk⟩) else O k
  have hg1 : ∀ k (hk : k.1 < 3), g k = up (b ⟨k.1, hk⟩) := fun k hk => dite_eq_left hk
  have hg2 : ∀ k, ¬k.1 < 3 → g k = O k := fun k hk => dite_eq_right hk
  refine ⟨g, ⟨fun k => ?_, fun k l hkl => ?_⟩, fun k => ?_⟩
  · by_cases hk : k.1 < 3
    · rw [hg1 k hk]
      intro e
      have := hup (b ⟨k.1, hk⟩) (up (b ⟨k.1, hk⟩))
      rw [hcu, e, inner_zero_left] at this
      exact hb.ne_zero _ (inner_self_eq_zero.1 this.symm)
    · rw [hg2 k hk]; exact O.orthonormal.ne_zero k
  · by_cases hk : k.1 < 3 <;> by_cases hl : l.1 < 3
    · rw [hg1 k hk, hg1 l hl, hup, hcu]
      exact hb.orth _ _ fun e => hkl (Fin.ext (by simpa using congrArg Fin.val e))
    · rw [hg1 k hk, hg2 l hl]; exact huO _ _ (by omega)
    · rw [hg2 k hk, hg1 l hl, real_inner_comm]; exact huO _ _ (by omega)
    · rw [hg2 k hk, hg2 l hl, hOO, ite_eq_right hkl]
  · by_cases hk : k.1 < 3
    · rw [hg1 k hk, hup, hup, hup]
      obtain ⟨k, hkn⟩ := k
      have : k = 0 ∨ k = 1 ∨ k = 2 := by simp only at hk; omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · rw [hg2 k hk]
      exact Or.inl (hin 0 k (by omega))

/-- A family of bases in dimension `d` such that on every colouring one of them has each of its rays
orthogonal to some 1: together with `x` a KS system. -/
theorem ks_of_family_dim {d : ℕ} {V ι : Type} [Fintype V] [Fintype ι] {x : V → F}
    (hx0 : ∀ v, x v ≠ 0) (hxp : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (B : ι → Fin d → F) (hB : ∀ i, IsBaseD (B i))
    (hh : ∀ c, ColouringD d x c → ∃ i, ∀ k, ∃ p ∈ c, ⟪B i k, x p⟫_ℝ = 0) :
    ∃ (W : Type) (_ : Fintype W) (y : W → F), ExtendsByD x B y ∧ IsKSD d y ∧
      Fintype.card W ≤ Fintype.card V + d * Fintype.card ι := by
  classical
  let u : ι × Fin d → F := fun k => B k.1 k.2
  obtain ⟨T, hT1, hT2, hT3⟩ := representatives x hx0 hxp u fun k => (hB k.1).ne_zero k.2
  let y : T → F := fun a => Sum.elim x u a.1
  have hy0 : ∀ a, y a ≠ 0 := by
    rintro ⟨v | k, _⟩
    exacts [hx0 v, (hB k.1).ne_zero k.2]
  let j : V ↪ T := ⟨fun v => ⟨Sum.inl v, hT1 v⟩, fun v w e => by simpa using e⟩
  have hbases : ∀ i k, ∃ w, ∃ r : ℝ, r ≠ 0 ∧ y w = r • B i k := by
    intro i k
    obtain ⟨b, hb, r, hr, e⟩ := hT3 (Sum.inr (i, k))
    exact ⟨⟨b, hb⟩, r, hr, e⟩
  refine ⟨T, inferInstance, y, ⟨⟨j, fun v => rfl⟩, hbases, ?_⟩, ⟨hy0, ?_, ?_⟩, ?_⟩
  · rintro ⟨v | k, _⟩
    exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨k.1, k.2, rfl⟩]
  · intro a b hab r
    exact hT2 a.1 a.2 b.1 b.2 (fun e => hab (Subtype.ext e)) r
  · intro D hD
    obtain ⟨i, hi⟩ := hh {v | j v ∈ D}
      ⟨fun v hv w hw hvw => hD.indep _ hv _ hw fun e => hvw (j.injective e),
        fun a ha => hD.meets (fun k => j (a k)) ha⟩
    choose a s hs ha using hbases i
    obtain ⟨k, hk⟩ := hD.meets a fun k l hkl => by
      rw [ha, ha, real_inner_smul_left, real_inner_smul_right, (hB i).orth k l hkl]; simp
    obtain ⟨p, hp, hpo⟩ := hi k
    have e : ⟪y (a k), y (j p)⟫_ℝ = 0 := by
      rw [ha, real_inner_smul_left]; exact mul_eq_zero_of_right _ hpo
    refine hD.indep _ hk _ hp (fun h => ?_) e
    rw [← h] at e
    exact hy0 _ (inner_self_eq_zero.1 e)
  · have := Finset.card_le_univ T
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm] at this
    rw [Fintype.card_coe]; exact this

/-- **Theorem H, general.**  Dimension `n + 3`.  If every colouring of a finite set of rays has a
negative triple (equivalently, is half balanced), one base per colouring makes a KS system. -/
theorem ks_of_negative_triples {n : ℕ} [FiniteDimensional ℝ F] (hd : Module.finrank ℝ F = n + 3)
    {V : Type} [Fintype V] {x : V → F} (hx0 : ∀ v, x v ≠ 0)
    (hxp : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (hneg : ∀ c, ColouringD (n + 3) x c → HasNegTriple x c) :
    ∃ B : {c // ColouringD (n + 3) x c} → Fin (n + 3) → F, (∀ c, IsBaseD (B c)) ∧
      (∀ c k, ∃ p ∈ c.1, ⟪B c k, x p⟫_ℝ = 0) ∧
      ∃ (W : Type) (_ : Fintype W) (y : W → F), ExtendsByD x B y ∧ IsKSD (n + 3) y ∧
        Fintype.card W ≤ Fintype.card V + (n + 3) * Nat.card {c // ColouringD (n + 3) x c} := by
  classical
  have key : ∀ c : {c // ColouringD (n + 3) x c}, ∃ b : Fin (n + 3) → F, IsBaseD b ∧
      ∀ k, ∃ p ∈ c.1, ⟪b k, x p⟫_ℝ = 0 := by
    intro c
    obtain ⟨p, hp, q, hq, r, hr, h⟩ := hneg c.1 c.2
    obtain ⟨b, hb, hk⟩ := hang_dim hd _ _ _ h
    refine ⟨b, hb, fun k => ?_⟩
    rcases hk k with e | e | e
    exacts [⟨p, hp, e⟩, ⟨q, hq, e⟩, ⟨r, hr, e⟩]
  choose B h1 h2 using key
  have : Fintype {c // ColouringD (n + 3) x c} := Fintype.ofFinite _
  refine ⟨B, h1, h2, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact ks_of_family_dim hx0 hxp B h1 fun c hc => ⟨⟨c, hc⟩, h2 ⟨c, hc⟩⟩

end Dim

/-- **What a bound gives.**  If no KS system in `ℝ³` has `m` rays or fewer, then every set of `n`
rays with `N` colourings, `n + 3N ≤ m`, has a colouring without a negative triple (so not
balanced, not even half balanced). -/
theorem acute_colouring_exists {m : ℕ} (hm : ∀ k ≤ m, ¬HasKS k) {V : Type} [Fintype V] {x : V → E}
    (hx : IsRays x) (h : Fintype.card V + 3 * Nat.card {c // Colouring x c} ≤ m) :
    ∃ c, Colouring x c ∧ ¬HasNegTriple x c := by
  classical
  by_contra hno
  push Not at hno
  have key : ∀ c : {c // Colouring x c}, ∃ b, IsBase b ∧ HangsOn x c.1 b := by
    intro c
    obtain ⟨p, hp, q, hq, r, hr, h⟩ := hno c.1 c.2
    obtain ⟨b, h1, h2⟩ := base_core _ _ _ h
    exact ⟨b, h1, p, hp, q, hq, r, hr, h2⟩
  choose B h1 h2 using key
  have : Fintype {c // Colouring x c} := Fintype.ofFinite _
  obtain ⟨W, i, y, -, hy, hW⟩ := ks_of_family hx B h1 fun c hc => ⟨⟨c, hc⟩, h2 ⟨c, hc⟩⟩
  rw [Nat.card_eq_fintype_card] at h
  exact hm _ (hW.trans h) ⟨W, i, y, rfl, hy⟩

/-! ### Flexible by counting -/

section Flex

/-- The velocities of a rotation in dimension `d`: a skew-symmetric matrix. -/
def IsRotationD {d : ℕ} {V : Type} (x v : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ A : Matrix (Fin d) (Fin d) ℝ, A.transpose = -A ∧ ∀ i, (v i).ofLp = A.mulVec (x i).ofLp

/-- **Flexible by counting, dimension `d`**: `n` vectors, `m` listed right angles,
`m < (d-1)n - d(d-1)/2`: a first-order motion that is no rotation. -/
theorem flexible_dim {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → EuclideanSpace ℝ (Fin d))
    (h : G.edgeFinset.card + Fintype.card V + d.choose 2 < d * Fintype.card V) :
    ∃ v : V → EuclideanSpace ℝ (Fin d), (∀ i, ⟪v i, x i⟫_ℝ = 0) ∧
      (∀ i j, G.Adj i j → ⟪v i, x j⟫_ℝ + ⟪x i, v j⟫_ℝ = 0) ∧ ¬IsRotationD x v := by
  let L : (V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] (V → ℝ) × (G.edgeSet → ℝ) :=
    LinearMap.prod
      (LinearMap.pi fun v => (innerₛₗ ℝ (x v)) ∘ₗ LinearMap.proj v)
      (LinearMap.pi fun e => (innerₛₗ ℝ (x e.1.out.2)) ∘ₗ LinearMap.proj e.1.out.1 +
        (innerₛₗ ℝ (x e.1.out.1)) ∘ₗ LinearMap.proj e.1.out.2)
  -- skew matrices, given by their entries above the diagonal
  let S : ({k : Fin d × Fin d // k.1 < k.2} → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun a => Matrix.of fun i j => if h : i < j then a ⟨(i, j), h⟩ else
        if h : j < i then -a ⟨(j, i), h⟩ else 0
      map_add' := fun a b => by
        ext i j; rw [Matrix.add_apply]; simp only [Matrix.of_apply, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun r a => by
        ext i j; rw [Matrix.smul_apply]
        simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let R : ({k : Fin d × Fin d // k.1 < k.2} → ℝ) →ₗ[ℝ] (V → EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun a v => WithLp.toLp 2 ((S a).mulVec (x v).ofLp)
      map_add' := fun a b => by
        funext v; rw [map_add, Matrix.add_mulVec]; rfl
      map_smul' := fun r a => by
        funext v; rw [map_smul, Matrix.smul_mulVec]; rfl }
  have hcard : Fintype.card {k : Fin d × Fin d // k.1 < k.2} = d.choose 2 := by
    rw [Fintype.card_subtype]
    have e : (Finset.univ.filter fun k : Fin d × Fin d => k.1 < k.2).card =
        Fintype.card (Σ j : Fin d, Fin j.1) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr ⟨fun k => ⟨k.1.2, ⟨k.1.1.1, k.2⟩⟩,
        fun s => ⟨(⟨s.2.1, s.2.2.trans s.1.2⟩, s.1), s.2.2⟩, fun k => rfl, fun s => rfl⟩
    rw [e, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => i) d, Finset.sum_range_id, Nat.choose_two_right]
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := Submodule.finrank_le (LinearMap.range L)
  have h3 : Module.finrank ℝ (V → EuclideanSpace ℝ (Fin d)) = d * Fintype.card V := by
    rw [Module.finrank_pi_fintype]; simp [mul_comm]
  have h4 : Module.finrank ℝ ((V → ℝ) × (G.edgeSet → ℝ)) =
      Fintype.card V + G.edgeFinset.card := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, SimpleGraph.edgeFinset_card]
  have hR : Module.finrank ℝ (LinearMap.range R) ≤ d.choose 2 := by
    have := LinearMap.finrank_range_le R
    rwa [Module.finrank_fintype_fun_eq_card, hcard] at this
  obtain ⟨v, hv, hvR⟩ : ∃ v ∈ LinearMap.ker L, v ∉ LinearMap.range R := by
    by_contra hno
    push Not at hno
    have := Submodule.finrank_mono (show LinearMap.ker L ≤ LinearMap.range R from hno)
    omega
  have hv' := LinearMap.mem_ker.1 hv
  have hv1 : ∀ i, ⟪x i, v i⟫_ℝ = 0 := fun i => congrFun (congrArg Prod.fst hv') i
  have hv2 : ∀ e : G.edgeSet, ⟪x e.1.out.2, v e.1.out.1⟫_ℝ + ⟪x e.1.out.1, v e.1.out.2⟫_ℝ = 0 :=
    fun e => congrFun (congrArg Prod.snd hv') e
  refine ⟨v, fun i => by rw [real_inner_comm]; exact hv1 i, fun i j hij => ?_, ?_⟩
  · have e := hv2 ⟨s(i, j), hij⟩
    have ho : s((s(i, j)).out.1, (s(i, j)).out.2) = s(i, j) := Quot.out_eq (s(i, j))
    rcases Sym2.eq_iff.1 ho with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp only [e1, e2] at e
      rw [real_inner_comm]; exact e
    · simp only [e1, e2] at e
      rw [real_inner_comm, add_comm]; exact e
  · rintro ⟨A, hA, hAv⟩
    refine hvR ⟨fun k => A k.1.1 k.1.2, ?_⟩
    have hSA : S (fun k => A k.1.1 k.1.2) = A := by
      ext i j
      have hs : A j i = -A i j := congrFun (congrFun hA i) j
      simp only [S, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      split_ifs with a b
      · rfl
      · rw [hs, neg_neg]
      · obtain rfl : i = j := le_antisymm (not_lt.1 b) (not_lt.1 a)
        linarith
    funext i
    simp only [R, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hSA, ← hAv]

/-- **Rigid positions, every part.**  If every first-order motion of `x` is a rotation, every set `A`
of rays that leaves out two rays on different lines meets at least `2|A|` of the right angles. -/
theorem rigid_edges {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → E) (hrig : ∀ d, IsMotion G x d → IsRotation x d)
    (A : Finset V) (hA : ∃ a b, a ∉ A ∧ b ∉ A ∧ crossProduct (x a).ofLp (x b).ofLp ≠ 0) :
    2 * A.card ≤ {e ∈ G.edgeFinset | ∃ v ∈ A, v ∈ e}.card := by
  by_contra hlt
  push Not at hlt
  let D := {e // e ∈ G.edgeFinset.filter fun e => ∃ v ∈ A, v ∈ e}
  -- motions that move only `A`
  let ex : (A → E) →ₗ[ℝ] (V → E) :=
    LinearMap.pi fun v => if h : v ∈ A then LinearMap.proj ⟨v, h⟩ else 0
  have ex1 : ∀ d v (h : v ∈ A), ex d v = d ⟨v, h⟩ := fun d v h => by simp [ex, h]
  have ex2 : ∀ d v, v ∉ A → ex d v = 0 := fun d v h => by simp [ex, h]
  let L : (A → E) →ₗ[ℝ] (A → ℝ) × (D → ℝ) :=
    LinearMap.prod
      (LinearMap.pi fun v => (innerₛₗ ℝ (x v)) ∘ₗ LinearMap.proj v)
      (LinearMap.pi fun e => ((innerₛₗ ℝ (x e.1.out.2)) ∘ₗ LinearMap.proj e.1.out.1 +
        (innerₛₗ ℝ (x e.1.out.1)) ∘ₗ LinearMap.proj e.1.out.2) ∘ₗ ex)
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := Submodule.finrank_le (LinearMap.range L)
  have h3 : Module.finrank ℝ (A → E) = A.card * 3 := by
    rw [Module.finrank_pi_fintype]; simp
  have h4 : Module.finrank ℝ ((A → ℝ) × (D → ℝ)) = A.card +
      (G.edgeFinset.filter fun e => ∃ v ∈ A, v ∈ e).card := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe]
  have hk : LinearMap.ker L ≠ ⊥ := by
    intro e
    rw [e, finrank_bot] at h1
    omega
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hd' := LinearMap.mem_ker.1 hd
  have hd1 : ∀ v : A, ⟪x v, d v⟫_ℝ = 0 := fun v => congrFun (congrArg Prod.fst hd') v
  have hd2 : ∀ e : D, ⟪x e.1.out.2, ex d e.1.out.1⟫_ℝ + ⟪x e.1.out.1, ex d e.1.out.2⟫_ℝ = 0 :=
    fun e => congrFun (congrArg Prod.snd hd') e
  obtain ⟨ω, hω⟩ := hrig (ex d) ⟨fun v => by
      by_cases hv : v ∈ A
      · rw [ex1 d v hv, real_inner_comm]; exact hd1 ⟨v, hv⟩
      · rw [ex2 d v hv, inner_zero_left], fun v w hvw => by
      by_cases hin : v ∈ A ∨ w ∈ A
      · have e := hd2 ⟨s(v, w), by
          rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨hvw, ?_⟩
          rcases hin with h | h
          exacts [⟨v, h, by simp⟩, ⟨w, h, by simp⟩]⟩
        have ho : s((s(v, w)).out.1, (s(v, w)).out.2) = s(v, w) := Quot.out_eq (s(v, w))
        rcases Sym2.eq_iff.1 ho with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · simp only [e1, e2] at e
          rw [real_inner_comm]; exact e
        · simp only [e1, e2] at e
          rw [real_inner_comm, add_comm]; exact e
      · push Not at hin
        rw [ex2 d v hin.1, ex2 d w hin.2, inner_zero_left, inner_zero_right, add_zero]⟩
  -- the rotation fixes two rays, so it is zero
  obtain ⟨a, b, ha, hb, hab⟩ := hA
  have fa : crossProduct ω (x a).ofLp = 0 := by rw [← hω a, ex2 d a ha]; rfl
  have fb : crossProduct ω (x b).ofLp = 0 := by rw [← hω b, ex2 d b hb]; rfl
  have hω0 : ω = 0 := by
    have key : ∀ i, (ω i) • crossProduct (x a).ofLp (x b).ofLp = 0 := by
      intro i
      have a0 := congrFun fa 0
      have a1 := congrFun fa 1
      have a2 := congrFun fa 2
      have b0 := congrFun fb 0
      have b1 := congrFun fb 1
      have b2 := congrFun fb 2
      simp [cross_apply] at a0 a1 a2 b0 b1 b2
      funext k
      fin_cases i <;> fin_cases k <;> simp [cross_apply] <;> grind
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact hab ((smul_eq_zero.1 (key i)).resolve_left hi)
  refine hd0 (funext fun v => ?_)
  have := hω v.1
  rw [ex1 d v.1 v.2, hω0] at this
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  simpa using this

end Flex

/-! ### Controls -/

/-- Half balanced is weaker than balanced: `(1,0,0)`, `(-1,2,0)`, `(-1,-2,0)`, three rays in a plane,
no two orthogonal or parallel. -/
theorem half_not_balanced : ∃ x : Fin 3 → E, IsRays x ∧
    (∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) ∧ HalfBalanced x Set.univ ∧ ¬Balanced x Set.univ := by
  have i01 : ⟪(!₂[1, 0, 0] : E), !₂[-1, 2, 0]⟫_ℝ = -1 := by rw [inner3]; simp
  have i02 : ⟪(!₂[1, 0, 0] : E), !₂[-1, -2, 0]⟫_ℝ = -1 := by rw [inner3]; simp
  have i12 : ⟪(!₂[-1, 2, 0] : E), !₂[-1, -2, 0]⟫_ℝ = -3 := by rw [inner3]; simp; norm_num
  refine ⟨![!₂[1, 0, 0], !₂[-1, 2, 0], !₂[-1, -2, 0]], ⟨fun v e => ?_, fun v w hvw r e => ?_⟩,
    fun v w hvw => ?_, HasNegTriple.half ⟨0, trivial, 1, trivial, 2, trivial, ?_⟩, ?_⟩
  · have := congrArg (fun z : E => z 0) e
    fin_cases v <;> simp at this
  · have e0 := congrArg (fun z : E => z 0) e
    have e1 := congrArg (fun z : E => z 1) e
    fin_cases v <;> fin_cases w <;> first | exact absurd rfl hvw | skip
    all_goals simp at e0 e1
    all_goals linarith
  · fin_cases v <;> fin_cases w <;> first | exact absurd rfl hvw | skip
    all_goals simp [inner3]
    all_goals norm_num
  · change ⟪(!₂[1, 0, 0] : E), !₂[-1, 2, 0]⟫_ℝ * ⟪(!₂[1, 0, 0] : E), !₂[-1, -2, 0]⟫_ℝ *
      ⟪(!₂[-1, 2, 0] : E), !₂[-1, -2, 0]⟫_ℝ < 0
    rw [i01, i02, i12]; norm_num
  · rintro ⟨w, -, -, h⟩
    have := congrFun (congrFun h 2) 2
    rw [Matrix.sum_apply, Fin.sum_univ_three] at this
    simp at this

/-- `rigid_edges` is sharp: a base is rigid (`flexible_sharp`), and one ray meets two of its three
right angles. -/
theorem rigid_edges_sharp : ({e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset | ∃ v ∈ ({0} : Finset (Fin 3)),
    v ∈ e}).card = 2 * ({0} : Finset (Fin 3)).card := by decide

end Balance
