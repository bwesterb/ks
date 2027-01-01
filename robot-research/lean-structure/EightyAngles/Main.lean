import EightyAngles.Local
import EightyAngles.Count

/-!
# Eighty right angles among thirty rays: main theorems (math-model 077c)

READ THIS.  `eighty_theorem`: the theorem of the note, without hypotheses.  `identity_two_theorem`: identity (2) for any number of rays.  `degrees_theorem`: section 1 after the bound (1).
-/

open Matrix
open Classical

namespace EightyAngles

/-- **Identity (2)** of 077c for any number of rays. -/
theorem identity_two_theorem : IdentityTwo := identity_two

/-- **Section 1 after the bound (1)**: with `δ < 1`, at most 80 right angles; at 80 the degrees are 5 and 6, ten
rays have degree 6, and inequality (3) holds. -/
theorem degrees_theorem : DegreesTheorem := degrees

/-- Two rays less than 45 degrees from one direction are not at a right angle. -/
theorem not_perp {p a b : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (pa : 1 < 2 * (p ⬝ᵥ a) ^ 2) (pb : 1 < 2 * (p ⬝ᵥ b) ^ 2) : a ⬝ᵥ b ≠ 0 := fun ab => by
  have h : 0 ≤ (p - (p ⬝ᵥ a) • a - (p ⬝ᵥ b) • b) ⬝ᵥ (p - (p ⬝ᵥ a) • a - (p ⬝ᵥ b) • b) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hp, ha, hb, ab, dotProduct_comm b a, dotProduct_comm a p, dotProduct_comm b p] at h
  nlinarith

theorem half_iff (t : ℝ) : 1 / √2 < |t| ↔ 1 < 2 * t ^ 2 := by
  have s : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p : 0 < √2 := by positivity
  rw [div_lt_iff₀ p, ← abs_of_pos p, ← abs_mul, ← one_lt_sq_iff_one_lt_abs, mul_pow, s, mul_comm]

/-- **The theorem of 077c.** -/
theorem eighty_theorem : EightyTheorem := fun {V} _ x hu hd hn h80 => by
  by_contra no
  have h9 : ∀ q : E3, (Finset.univ.filter fun v => StarBases.Near q (up (x v))).card ≤ 9 := fun q => by
    by_contra lt
    have q0 : q ≠ 0 := fun h => by
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter fun v => StarBases.Near q (up (x v))).card)
      have := (Finset.mem_filter.1 hv).2; rw [h] at this; simp [StarBases.Near] at this
    have n0 : 0 < ‖q‖ := norm_pos_iff.2 q0
    let p : Fin 3 → ℝ := WithLp.ofLp (‖q‖⁻¹ • q)
    have pq : up p = ‖q‖⁻¹ • q := rfl
    have p1 : p ⬝ᵥ p = 1 := by
      rw [← inner_up, pq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    have near : ∀ v ∈ Finset.univ.filter fun v => StarBases.Near q (up (x v)), 1 < 2 * (p ⬝ᵥ x v) ^ 2 := fun v hv => by
      have h := (Finset.mem_filter.1 hv).2
      unfold StarBases.Near at h
      rw [norm_up (hu v)] at h
      rw [← inner_up, pq, real_inner_smul_left, mul_pow, inv_pow, ← mul_assoc, mul_comm 2, mul_assoc, ← div_eq_inv_mul, lt_div_iff₀ (by positivity)]; linarith
    exact no ⟨p, p1, _, by omega, fun v hv => (half_iff _).2 (near v hv), fun v hv w hw => not_perp p1 (hu v) (hu w) (near v hv) (near w hw)⟩
  have d1 := (delta_le hu hn h9).trans_lt bound_lt
  obtain ⟨le, eq⟩ := degrees x hu hd hn (d1.trans (by norm_num))
  obtain ⟨h56, c10, h3⟩ := eq (le_antisymm le h80)
  have h4 := sign hu hn (d1.trans (by norm_num)) h3 h56
  let C : Finset V := Finset.univ.filter fun v => deg x v = 6
  have hC : ∀ v, v ∈ C ↔ deg x v = 6 := fun v => by simp [C]
  exact count_false (G := perp x) hn (fun y z w w' n a b c d => common_unique hd n a b c d) (nb x) (fun v y => mem_nb) C c10 (fun v hv => (hC v).1 hv) (fun v hv => (h56 v).resolve_right fun k => hv ((hC v).2 k)) (phi x)
    (fun y => frob (Vat x y) (Vat x y)) (fun y => frob_self_nonneg _) (frob_self_nonneg _) d1 h3 (fun y z hz => phi_sq hu hz) (fun y => phi_sum hu y) (fun y z hz z' hz' a => phi_pair hu hz hz' a) (five hu hd hn h56 C hC h4)

end EightyAngles
