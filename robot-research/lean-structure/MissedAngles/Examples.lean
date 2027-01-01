import MissedAngles.Systems
import RepeatedSupports.Examples

/-! # The bounds of 088 are sharp -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles ForcedProjections RepeatedSupports TwoBaseMatrix

namespace MissedAngles.Examples

/-- Contacts at two bases make a selection that cannot be extended. -/
theorem stuck {p q s t : E} {f g : Fin 3 → E} (B : TwoBases p q s t f g) {S : Set E} (hp : p ∈ S) (hq : q ∈ S) (hs : s ∈ S) (ht : t ∈ S) :
    ∃ e e' : Fin 3 → E, Orthonormal ℝ e ∧ Orthonormal ℝ e' ∧ ∀ i j, Avail S (e i) → Avail S (e' j) → ⟪e i, e' j⟫_ℝ = 0 := by
  have z : ∀ {a u : E}, ⟪a, u⟫_ℝ = 0 → ⟪a, nz u⟫_ℝ = 0 := fun h => perp_nz h
  refine ⟨fun i => nz (f i), fun i => nz (g i), ⟨fun i => norm_nz (B.f_ne i), fun i j n => inner_nz_zero (B.f_orth i j n)⟩,
    ⟨fun i => norm_nz (B.g_ne i), fun i j n => inner_nz_zero (B.g_orth i j n)⟩, fun i j ai aj => ?_⟩
  have i0 : i = 0 := by
    fin_cases i
    exacts [rfl, absurd (z B.pu) (ai p hp), absurd (z B.qv) (ai q hq)]
  have j0 : j = 0 := by
    fin_cases j
    exacts [rfl, absurd (z B.sw) (aj s hs), absurd (z B.tz) (aj t ht)]
  rw [i0, j0]; exact inner_nz_zero B.xy

/-- **1/2 is sharp**: three rays with all overlaps 1/2 that block a base. -/
theorem half_sharp : ∃ (S : Set E) (e : Fin 3 → E), Units S ∧ Orthonormal ℝ e ∧ (∀ i, ¬Avail S (e i)) ∧ ∀ a ∈ S, ∀ b ∈ S, 1 / 2 ≤ |⟪a, b⟫_ℝ| := by
  have s2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s0 : √(2 : ℝ) ≠ 0 := by positivity
  have k : √(2 : ℝ)⁻¹ * √(2 : ℝ)⁻¹ = 1 / 2 := by rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num
  let a : E := !₂[0, √(2 : ℝ)⁻¹, √(2 : ℝ)⁻¹]
  let b : E := !₂[√(2 : ℝ)⁻¹, 0, √(2 : ℝ)⁻¹]
  let c : E := !₂[√(2 : ℝ)⁻¹, √(2 : ℝ)⁻¹, 0]
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [in3, k]; norm_num
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [in3, k]; norm_num
  have cc : ⟪c, c⟫_ℝ = 1 := by rw [in3, k]; norm_num
  have ab : ⟪a, b⟫_ℝ = 1 / 2 := by rw [in3, k]; norm_num
  have ac : ⟪a, c⟫_ℝ = 1 / 2 := by rw [in3, k]; norm_num
  have bc : ⟪b, c⟫_ℝ = 1 / 2 := by rw [in3, k]; norm_num
  have ba : ⟪b, a⟫_ℝ = 1 / 2 := by rw [real_inner_comm, ab]
  have ca : ⟪c, a⟫_ℝ = 1 / 2 := by rw [real_inner_comm, ac]
  have cb : ⟪c, b⟫_ℝ = 1 / 2 := by rw [real_inner_comm, bc]
  let e : Fin 3 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]
  have he : Orthonormal ℝ e := by
    constructor
    · intro i; fin_cases i <;> exact norm_one_of (by change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = 1; rw [in3]; norm_num)
    · intro i j ij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl ij
        | (change ⟪(!₂[_, _, _] : E), !₂[_, _, _]⟫_ℝ = 0; rw [in3]; norm_num)
  refine ⟨{a, b, c}, e, ?_, he, ?_, ?_⟩
  · rintro s (rfl | rfl | rfl); exacts [norm_one_of aa, norm_one_of bb, norm_one_of cc]
  · intro i h
    fin_cases i
    · exact h a (by simp) (by change ⟪a, !₂[1, 0, 0]⟫_ℝ = 0; rw [in3]; norm_num)
    · exact h b (by simp) (by change ⟪b, !₂[0, 1, 0]⟫_ℝ = 0; rw [in3]; norm_num)
    · exact h c (by simp) (by change ⟪c, !₂[0, 0, 1]⟫_ℝ = 0; rw [in3]; norm_num)
  · rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) <;> simp only [aa, bb, cc, ab, ac, bc, ba, ca, cb] <;> norm_num

/-- Three unit vectors with all inner products `m`. -/
theorem equiangular {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) : ∃ p q t : E, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ‖t‖ = 1 ∧ ⟪p, q⟫_ℝ = m ∧ ⟪p, t⟫_ℝ = m ∧ ⟪q, t⟫_ℝ = m := by
  have h1 : √(1 + 2 * m) ^ 2 = 1 + 2 * m := Real.sq_sqrt (by linarith)
  have h2 : √(1 - m) ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
  generalize √(1 + 2 * m) = s at *; generalize √(1 - m) = d at *
  refine ⟨!₂[(s + 2 * d) / 3, (s - d) / 3, (s - d) / 3], !₂[(s - d) / 3, (s + 2 * d) / 3, (s - d) / 3], !₂[(s - d) / 3, (s - d) / 3, (s + 2 * d) / 3],
    norm_one_of ?_, norm_one_of ?_, norm_one_of ?_, ?_, ?_, ?_⟩ <;> rw [in3]
  · linear_combination h1 / 3 + 2 * h2 / 3
  · linear_combination h1 / 3 + 2 * h2 / 3
  · linear_combination h1 / 3 + 2 * h2 / 3
  · linear_combination h1 / 3 - h2 / 3
  · linear_combination h1 / 3 - h2 / 3
  · linear_combination h1 / 3 - h2 / 3

/-- **`μ` is sharp**: three rays with all overlaps `μ` and two bases without a compatible choice. -/
theorem mu_sharp {m : ℝ} (hm : IsMu m) : ∃ (S : Set E) (e f : Fin 3 → E), Units S ∧ Orthonormal ℝ e ∧ Orthonormal ℝ f ∧
    (∀ i j, Avail S (e i) → Avail S (f j) → ⟪e i, f j⟫_ℝ = 0) ∧ ∀ a ∈ S, ∀ b ∈ S, m ≤ |⟪a, b⟫_ℝ| := by
  obtain ⟨b1, b2⟩ := hm.bounds
  have m0 := hm.1
  obtain ⟨p, q, t, np, nq, nt, pq, pt, qt⟩ := equiangular m0.le (by linarith)
  have dif : ∀ {a b : E}, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫_ℝ = m → Different a b := by
    intro a b na nb h
    by_contra d
    obtain ⟨c, c1, rfl⟩ := not_different na nb d
    rw [real_inner_smul_right, inner_self_one na, mul_one] at h
    rw [h, abs_of_pos m0] at c1; linarith
  have v2 : vol p q t ^ 2 = 1 - 3 * m ^ 2 + 2 * m ^ 3 := by
    rw [vol_eq, gram_cr, inner_self_one np, inner_self_one nq, inner_self_one nt, pq, pt, qt]; ring
  have Bl : Blocks p q p t := by
    by_contra h
    obtain ⟨-, -, k⟩ := (test_free (by rw [pq]; exact m0.ne') (by rw [pt]; exact m0.ne') (dif np nq pq) (dif np nt pt)).1 h
    rw [v2, pq, pt, qt, inner_self_one np] at k
    have : (9 * (m * m * m) - m ^ 2 * 1) ^ 2 - 27 * (1 - 3 * m ^ 2 + 2 * m ^ 3) * (m * m * m) = m ^ 3 * (27 * m ^ 3 + 63 * m ^ 2 + m - 27) := by ring
    rw [hm.2, mul_zero] at this
    linarith
  obtain ⟨f, g, B⟩ := Bl
  obtain ⟨e, e', he, he', no⟩ := stuck B (S := {p, q, t}) (by simp) (by simp) (by simp) (by simp)
  have self : ∀ {a : E}, ‖a‖ = 1 → m ≤ |⟪a, a⟫_ℝ| := fun h => by rw [inner_self_one h, abs_one]; linarith
  have other : ∀ {a b : E}, ⟪a, b⟫_ℝ = m → m ≤ |⟪a, b⟫_ℝ| ∧ m ≤ |⟪b, a⟫_ℝ| := fun {a b} h => by
    have h' : ⟪b, a⟫_ℝ = m := by rw [real_inner_comm]; exact h
    rw [h, h', abs_of_pos m0]; exact ⟨le_rfl, le_rfl⟩
  refine ⟨{p, q, t}, e, e', ?_, he, he', no, ?_⟩
  · rintro s (rfl | rfl | rfl) <;> assumption
  · rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl)
    exacts [self np, (other pq).1, (other pt).1, (other pq).2, self nq, (other qt).1, (other pt).2, (other qt).2, self nt]

/-- **1/3 is sharp** for two witnesses. -/
theorem third_sharp : ∃ (p q : E) (e f : Fin 3 → E), ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ Orthonormal ℝ e ∧ Orthonormal ℝ f ∧
    (∀ i j, Avail {p, q} (e i) → Avail {p, q} (f j) → ⟪e i, f j⟫_ℝ = 0) ∧ |⟪p, q⟫_ℝ| = 1 / 3 := by
  obtain ⟨p, q, -, np, nq, -, pq, -⟩ := equiangular (m := 1 / 3) (by norm_num) (by norm_num)
  have d : Different p q := by
    by_contra d
    obtain ⟨c, c1, rfl⟩ := not_different np nq d
    rw [real_inner_smul_right, inner_self_one np, mul_one] at pq
    rw [pq] at c1; norm_num at c1
  obtain ⟨f, g, B⟩ := (both_repeat np nq d).2 (by rw [pq]; norm_num)
  obtain ⟨e, e', he, he', no⟩ := stuck B (S := {p, q}) (by simp) (by simp) (by simp) (by simp)
  exact ⟨p, q, e, e', np, nq, he, he', no, by rw [pq]; norm_num⟩

/-- `bound3` lies above `μ`, and `√2/2` above both. -/
theorem order {m : ℝ} (hm : IsMu m) : m < bound3 ∧ bound3 < √2 / 2 := by
  have : (1.414 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  constructor <;> linarith [bound3_bounds.1, bound3_bounds.2, hm.bounds.2]

end MissedAngles.Examples
