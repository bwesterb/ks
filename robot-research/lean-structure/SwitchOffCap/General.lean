import SwitchOffCap.Main
import SwitchOffCap.Integer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rings of other lengths: all normals can lie in one open cap of 45 degrees

The pentagon rule has no counterpart for the lengths 6, …, 11, 13 (`ring6` … `ring13`) and `4 j + 3`, `j ≥ 1` (`regular_ring`).
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open Exchange Cutting
open BowTies (cross cross_orth_left cross_orth_right inner_coord)

set_option maxRecDepth 100000

namespace SwitchOffCap

/-- Some ring of `k` right angles has all its `k` normals in one open cap of 45 degrees. -/
def AllInCap (k : ℕ) : Prop := ∃ y n : ZMod k → E, Ring k y n ∧ ∃ p, InCap n p Set.univ

/-- Then all `k` normals are coherent. -/
theorem AllInCap.coherent {k : ℕ} (h : AllInCap k) : ∃ y n : ZMod k → E, Ring k y n ∧ Coherent n Set.univ := by
  obtain ⟨y, n, R, p, hp⟩ := h; exact ⟨y, n, R, hp.coherent⟩

/-- Five is impossible. -/
theorem not_five : ¬AllInCap 5 := by
  rintro ⟨y, n, R, p, hp⟩
  have := (pentagon_rule R (I := Finset.univ) (by rw [Finset.coe_univ]; exact hp.coherent)).1
  rw [Finset.card_univ, ZMod.card] at this
  omega

theorem all_in_cap {k : ℕ} [NeZero k] {Y : List Z3} (h : raysB k Y = true)
    (h2 : ∀ i : ZMod k, dot (at' Y i.val) (at' Y (i + 1).val) = 0 ∧ dot (nZ Y i) (nZ Y i) ≠ 0) (h3 : ∀ i : ZMod k, capB (0, 0, 1) (nZ Y i) = true) :
    AllInCap k := ⟨ringY Y, ringN Y, ring_of h h2, vec (0, 0, 1), fun i _ => near_vec.2 (h3 i)⟩

theorem ring6 : AllInCap 6 := all_in_cap (Y := [(4, 3, -3), (3, -4, 0), (4, 3, 2), (2, -2, -1), (1, 1, 0), (3, -3, 1)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ring7 : AllInCap 7 := all_in_cap (Y := [(2, 0, 1), (-1, 4, 2), (-2, -1, 1), (4, -5, 3), (4, 5, 3), (-2, 1, 1), (-1, -4, 2)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ring8 : AllInCap 8 := all_in_cap (Y := [(4, -2, 3), (3, 3, -2), (2, -4, -3), (2, 1, 0), (2, -4, 3), (3, 3, 2), (4, -2, -3), (1, 2, 0)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ring9 : AllInCap 9 := all_in_cap (Y := [(5, -6, -4), (2, 3, -2), (2, -2, -1), (3, 5, -4), (3, -1, 1), (1, 6, 3), (3, 0, -1), (1, -5, 3), (2, 1, 1)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ring10 : AllInCap 10 := all_in_cap (Y := [(1, -1, 1), (3, 4, 1), (2, -1, -2), (1, 2, 0), (4, -2, 1), (3, 4, -4), (4, -4, -1), (4, 3, 4), (3, -4, 0), (4, 3, -1)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ring11 : AllInCap 11 := all_in_cap (Y := [(1, 2, 0), (2, -1, 0), (2, 4, 3), (3, -3, 2), (4, 2, -3), (1, -2, 0), (4, 2, 1), (1, -3, 2), (2, 0, -1), (1, 3, 2), (4, -2, 1)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ring13 : AllInCap 13 := all_in_cap (Y := [(2, 1, 1), (1, -3, 1), (3, 1, 0), (1, -3, 2), (2, 0, -1), (1, 3, 2), (4, -2, 1), (3, 4, -4), (4, -3, 0), (3, 4, 1), (1, -1, 1), (4, 3, -1), (2, -3, -1)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The regular rings of length `4 j + 3` -/

/-- `(cos (i θ), sin (i θ), h)`. -/
noncomputable def reg (θ h : ℝ) (i : ℕ) : E := !₂[Real.cos (i * θ), Real.sin (i * θ), h]

theorem reg_inner (θ h : ℝ) (i j : ℕ) : ⟪reg θ h i, reg θ h j⟫_ℝ = Real.cos (i * θ - j * θ) + h ^ 2 := by
  rw [inner_coord, Real.cos_sub]; simp [reg]; ring

/-- **For every `j ≥ 1` a regular ring of `4 j + 3` right angles has all its normals in one open cap of 45 degrees.** -/
theorem regular_ring {j : ℕ} (hj : 1 ≤ j) : AllInCap (4 * j + 3) := by
  set k := 4 * j + 3 with hk
  have : NeZero k := ⟨by omega⟩
  have k0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have k7 : (7 : ℝ) ≤ k := by exact_mod_cast (show 7 ≤ k by omega)
  set θ : ℝ := (j + 1) * (2 * Real.pi) / k with hθ
  set δ : ℝ := Real.pi / (2 * k) with hδ
  have e4 : 4 * ((j : ℝ) + 1) = k + 1 := by rw [hk]; push_cast; ring
  have eθ : θ = Real.pi / 2 + δ := by
    rw [hθ, hδ]; field_simp; linear_combination e4
  have δ0 : 0 < δ := by positivity
  have δ1 : δ < 1 / 3 := by
    rw [hδ, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_lt_d2]
  have s0 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi δ0 (by linarith [Real.pi_gt_three])
  have s1 : Real.sin δ < 1 / 3 := (Real.sin_lt δ0).trans δ1
  have cθ : Real.cos θ = -Real.sin δ := by rw [eθ, add_comm, Real.cos_add_pi_div_two]
  set h := √(Real.sin δ)
  have hh : h ^ 2 = Real.sin δ := Real.sq_sqrt s0.le
  have h0 : 0 < h := Real.sqrt_pos.2 s0
  have per : Function.Periodic (reg θ h) k := by
    intro i
    have e : ((i + k : ℕ) : ℝ) * θ = i * θ + (j + 1 : ℕ) * (2 * Real.pi) := by rw [hθ]; push_cast; field_simp
    simp only [reg, e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have next : ∀ i : ZMod k, reg θ h (i + 1).val = reg θ h (i.val + 1) := by
    intro i
    have : (i + 1).val = (i.val + 1) % k := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rw [this, per.map_mod_nat]
  have orth : ∀ i : ℕ, ⟪reg θ h i, reg θ h (i + 1)⟫_ℝ = 0 := by
    intro i
    rw [reg_inner, show ((i : ℕ) : ℝ) * θ - (i + 1 : ℕ) * θ = -θ by push_cast; ring, Real.cos_neg, cθ, hh]; ring
  have self : ∀ i : ℕ, ⟪reg θ h i, reg θ h i⟫_ℝ = 1 + h ^ 2 := fun i => by rw [reg_inner, sub_self, Real.cos_zero]
  have nn : ∀ i : ℕ, ⟪cross (reg θ h i) (reg θ h (i + 1)), cross (reg θ h i) (reg θ h (i + 1))⟫_ℝ = (1 + h ^ 2) ^ 2 := by
    intro i; rw [inner_cross, self, self, orth]; ring
  have third : ∀ i : ℕ, ⟪(!₂[0, 0, 1] : E), cross (reg θ h i) (reg θ h (i + 1))⟫_ℝ = Real.sin θ := by
    intro i
    have e : ((i + 1 : ℕ) : ℝ) * θ = i * θ + θ := by push_cast; ring
    rw [inner_coord]
    simp only [cross, reg, e, Real.sin_add, Real.cos_add]
    simp
    linear_combination Real.sin θ * Real.sin_sq_add_cos_sq (i * θ)
  refine ⟨fun i => reg θ h i.val, fun i => cross (reg θ h i.val) (reg θ h (i.val + 1)), ⟨fun i e => ?_, fun a b ne r e => ne ?_, fun i => ?_, fun i e => ?_,
    fun i => cross_orth_left _ _, fun i => ?_⟩, !₂[0, 0, 1], fun i _ => ?_⟩
  · have := self i.val
    rw [e, inner_zero_left] at this
    nlinarith [sq_nonneg h]
  · -- different vertices: different rays
    have e2 : h = r * h := by simpa [reg] using congrArg (fun w : E => w 2) e
    have r1 : r = 1 := by
      have : (r - 1) * h = 0 := by linarith
      rcases mul_eq_zero.1 this with k | k
      exacts [by linarith, absurd k h0.ne']
    rw [r1, one_smul] at e
    have c := reg_inner θ h b.val a.val
    rw [e, self] at c
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 (show Real.cos ((b.val : ℝ) * θ - a.val * θ) = 1 by linarith)
    have hm2 : (m : ℝ) * k = (b.val - a.val) * (j + 1) := by
      have p0 := Real.pi_pos
      rw [hθ] at hm
      field_simp at hm
      linarith
    have hm3 : m * (k : ℤ) = ((b.val : ℤ) - a.val) * (j + 1) := by exact_mod_cast hm2
    have hm4 : ((b.val : ℤ) - a.val) = k * (4 * m - ((b.val : ℤ) - a.val)) := by
      have e5 : 4 * ((j : ℤ) + 1) = k + 1 := by rw [hk]; push_cast; ring
      linear_combination -4 * hm3 - ((b.val : ℤ) - a.val) * e5
    have la := ZMod.val_lt a
    have lb := ZMod.val_lt b
    have z : ((b.val : ℤ) - a.val) = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, hm4⟩ (by rw [abs_lt]; constructor <;> omega)
    exact ZMod.val_injective k (by omega)
  · rw [next]; exact orth _
  · have := nn i.val
    rw [e, inner_zero_left] at this
    nlinarith [sq_nonneg h, sq_nonneg (h ^ 2)]
  · rw [next]; exact cross_orth_right _ _
  · unfold Near
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, nn, third]
    have o1 : ⟪(!₂[0, 0, 1] : E), !₂[0, 0, 1]⟫_ℝ = 1 := by rw [inner_coord]; simp
    have sq := Real.sin_sq_add_cos_sq θ
    rw [cθ, ← hh] at sq
    rw [o1]
    have : h ^ 2 < 1 / 3 := by rw [hh]; exact s1
    nlinarith [sq_nonneg h]

end SwitchOffCap
