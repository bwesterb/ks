import SignField.Space

/-! # If one label is zero: one square root (math-model 049l, section 3) -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {K L : Subfield ℝ}

/-- If the square of `c0 + c1 α + c2 β + c3 αβ` is in `L` and `α`, `β`, `αβ` are not, then only one of the coefficients is not 0; here: what is needed. -/
theorem one_term {α β c0 c1 c2 c3 : ℝ} (h0 : c0 ∈ L) (h1 : c1 ∈ L) (h2 : c2 ∈ L) (h3 : c3 ∈ L) (ha : α ^ 2 ∈ L) (hb : β ^ 2 ∈ L) (na : α ∉ L) (nb : β ∉ L) (nab : α * β ∉ L)
    (h : (c0 + c1 * α + c2 * β + c3 * (α * β)) ^ 2 ∈ L) : (c1 = 0 ∨ c2 = 0) ∧ (c0 = 0 ∨ c3 = 0) := by
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  -- independence of 1, α, β, αβ
  have ind : ∀ p q r s : ℝ, p ∈ L → q ∈ L → r ∈ L → s ∈ L → p + q * α + r * β + s * (α * β) = 0 → q = 0 ∧ r = 0 ∧ s = 0 := by
    intro p q r s hp hq hr hs e
    have e' : (r + s * α) * β = -(p + q * α) := by linear_combination e
    have z : r + s * α = 0 → s = 0 ∧ r = 0 := fun k => by
      have s0 : s = 0 := by
        by_contra s0
        exact na (by rw [show α = -r / s by rw [eq_div_iff s0]; linear_combination k]; exact L.div_mem (L.neg_mem hr) hs)
      exact ⟨s0, by rw [s0, zero_mul, add_zero] at k; exact k⟩
    by_cases k : r + s * α = 0
    · obtain ⟨s0, r0⟩ := z k
      refine ⟨?_, r0, s0⟩
      by_contra q0
      rw [k, zero_mul] at e'
      exact na (by rw [show α = -p / q by rw [eq_div_iff q0]; linear_combination e']; exact L.div_mem (L.neg_mem hp) hq)
    · exfalso
      -- `β² (r + s α)² = (p + q α)²`: compare the coefficients of α
      have sq : 2 * (r * s * β ^ 2 - p * q) * α = p ^ 2 + q ^ 2 * α ^ 2 - (r ^ 2 + s ^ 2 * α ^ 2) * β ^ 2 := by linear_combination (β * (r + s * α) - (p + q * α)) * e'
      have c : r * s * β ^ 2 - p * q = 0 := by
        by_contra c
        have c2 : 2 * (r * s * β ^ 2 - p * q) ≠ 0 := mul_ne_zero two_ne_zero c
        refine na ?_
        rw [show α = (p ^ 2 + q ^ 2 * α ^ 2 - (r ^ 2 + s ^ 2 * α ^ 2) * β ^ 2) / (2 * (r * s * β ^ 2 - p * q)) by rw [eq_div_iff c2]; linear_combination sq]
        exact L.div_mem (L.sub_mem (L.add_mem (L.pow_mem hp 2) (L.mul_mem (L.pow_mem hq 2) ha)) (L.mul_mem (L.add_mem (L.pow_mem hr 2) (L.mul_mem (L.pow_mem hs 2) ha)) hb))
          (L.mul_mem two (L.sub_mem (L.mul_mem (L.mul_mem hr hs) hb) (L.mul_mem hp hq)))
      -- `β (r + s α)(r - s α) = -(p + q α)(r - s α)`, whose coefficient of α is known
      by_cases n : r - s * α = 0
      · have := z (by
          have s0 : s = 0 := by
            by_contra s0
            exact na (by rw [show α = r / s by rw [eq_div_iff s0]; linear_combination -n]; exact L.div_mem hr hs)
          rw [s0] at n ⊢; linear_combination n)
        exact k (by rw [this.1, this.2]; ring)
      have nn : r ^ 2 - s ^ 2 * α ^ 2 ≠ 0 := by
        rw [show r ^ 2 - s ^ 2 * α ^ 2 = (r + s * α) * (r - s * α) by ring]; exact mul_ne_zero k n
      have nL : r ^ 2 - s ^ 2 * α ^ 2 ∈ L := L.sub_mem (L.pow_mem hr 2) (L.mul_mem (L.pow_mem hs 2) ha)
      have eb : β = (q * s * α ^ 2 - p * r) / (r ^ 2 - s ^ 2 * α ^ 2) + (p * s - q * r) / (r ^ 2 - s ^ 2 * α ^ 2) * α := by
        field_simp
        linear_combination (r - s * α) * e'
      set A := (q * s * α ^ 2 - p * r) / (r ^ 2 - s ^ 2 * α ^ 2) with hA
      set B := (p * s - q * r) / (r ^ 2 - s ^ 2 * α ^ 2) with hB
      have AL : A ∈ L := L.div_mem (L.sub_mem (L.mul_mem (L.mul_mem hq hs) ha) (L.mul_mem hp hr)) nL
      have BL : B ∈ L := L.div_mem (L.sub_mem (L.mul_mem hp hs) (L.mul_mem hq hr)) nL
      by_cases A0 : A = 0
      · refine nab ?_
        rw [eb, A0, show α * (0 + B * α) = B * α ^ 2 by ring]; exact L.mul_mem BL ha
      by_cases B0 : B = 0
      · refine nb ?_
        rw [eb, B0, zero_mul, add_zero]; exact AL
      have AB : 2 * (A * B) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero A0 B0)
      refine na ?_
      rw [show α = (β ^ 2 - A ^ 2 - B ^ 2 * α ^ 2) / (2 * (A * B)) by rw [eq_div_iff AB]; linear_combination -(β + A + B * α) * eb]
      exact L.div_mem (L.sub_mem (L.sub_mem hb (L.pow_mem AL 2)) (L.mul_mem (L.pow_mem BL 2) ha)) (L.mul_mem two (L.mul_mem AL BL))
  have k := ind (c0 ^ 2 + c1 ^ 2 * α ^ 2 + c2 ^ 2 * β ^ 2 + c3 ^ 2 * (α ^ 2 * β ^ 2) - (c0 + c1 * α + c2 * β + c3 * (α * β)) ^ 2) (2 * (c0 * c1 + c2 * c3 * β ^ 2))
    (2 * (c0 * c2 + c1 * c3 * α ^ 2)) (2 * (c0 * c3 + c1 * c2))
    (L.sub_mem (L.add_mem (L.add_mem (L.add_mem (L.pow_mem h0 2) (L.mul_mem (L.pow_mem h1 2) ha)) (L.mul_mem (L.pow_mem h2 2) hb)) (L.mul_mem (L.pow_mem h3 2) (L.mul_mem ha hb))) h)
    (L.mul_mem two (L.add_mem (L.mul_mem h0 h1) (L.mul_mem (L.mul_mem h2 h3) hb))) (L.mul_mem two (L.add_mem (L.mul_mem h0 h2) (L.mul_mem (L.mul_mem h1 h3) ha)))
    (L.mul_mem two (L.add_mem (L.mul_mem h0 h3) (L.mul_mem h1 h2))) (by ring)
  obtain ⟨k1, k2, k3⟩ := k
  have k1' : c0 * c1 + c2 * c3 * β ^ 2 = 0 := by linarith
  have k3' : c0 * c3 + c1 * c2 = 0 := by linarith
  have main : c1 * c2 = 0 := by
    by_contra ne
    have n1 : c1 ≠ 0 := left_ne_zero_of_mul ne
    have n2 : c2 ≠ 0 := right_ne_zero_of_mul ne
    have n3 : c3 ≠ 0 := fun e => ne (by rw [e] at k3'; linear_combination k3')
    have q : c0 ^ 2 = (c2 * β) ^ 2 := by
      refine mul_left_cancel₀ (mul_ne_zero n1 n3) ?_
      linear_combination c0 * c3 * k1' - c2 * c3 * β ^ 2 * k3'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 q with e | e
    · exact nb (by rw [show β = c0 / c2 by rw [e]; field_simp]; exact L.div_mem h0 h2)
    · exact nb (by rw [show β = -c0 / c2 by rw [e]; field_simp]; exact L.div_mem (L.neg_mem h0) h2)
  exact ⟨mul_eq_zero.1 main, mul_eq_zero.1 (by linear_combination k3' - main)⟩

section Pair
variable {β : Module.Basis (Fin 3) ℝ E}

/-- The three indices, in some order. -/
theorem sum_three {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (f : Fin 3 → E) : ∑ m, f m = f i + f j + f k := by
  have : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; omega
  rw [this, Finset.sum_insert (by simp [ij, ik]), Finset.sum_insert (by simp [jk]), Finset.sum_singleton]; exact (add_assoc _ _ _).symm

/-- A ray `X` with exactly one coordinate outside `L`: that coordinate is at a right angle to the rest. -/
theorem one_coordinate (hG : GramIn L β) (ob : ∀ m n, ⟪β m, β n⟫_ℝ ≠ 0) {u : Fin 3 → E} (hu : ∀ m, KVec L β (u m)) (du : ∀ m n, ⟪u m, β n⟫_ℝ = if m = n then 1 else 0)
    (ex : ∀ p, p = ∑ m, ⟪p, β m⟫_ℝ • u m) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {X : E} (k1 : ⟪X, β k⟫_ℝ = 1) (hj : ⟪X, β j⟫_ℝ ∈ L) (hi : ⟪X, β i⟫_ℝ ^ 2 ∈ L)
    (ni : ⟪X, β i⟫_ℝ ∉ L) (hX : ⟪X, X⟫_ℝ ∈ L) :
    ∃ P : E, KVec L β P ∧ X = P + ⟪X, β i⟫_ℝ • u i ∧ ⟪P, u i⟫_ℝ = 0 ∧ ⟪P, β i⟫_ℝ = 0 ∧ ⟪P, β k⟫_ℝ = 1 := by
  set a := ⟪X, β i⟫_ℝ with ha
  set p := ⟪X, β j⟫_ℝ with hp
  let P : E := p • u j + u k
  have kP : KVec L β P := ((hu j).smul hj).add (hu k)
  have eX : X = P + a • u i := by
    have := ex X
    rw [sum_three ij ik jk, k1, ← ha, ← hp, one_smul] at this
    rw [this]; simp only [P]; abel
  refine ⟨P, kP, eX, ?_, ?_, ?_⟩
  · by_contra n0
    have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
    have e : ⟪X, X⟫_ℝ = ⟪P, P⟫_ℝ + 2 * a * ⟪P, u i⟫_ℝ + a ^ 2 * ⟪u i, u i⟫_ℝ := by
      rw [eX]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm P (u i)]; ring
    have m := kP.inner hG (hu i)
    refine ni ?_
    rw [show a = (⟪X, X⟫_ℝ - ⟪P, P⟫_ℝ - a ^ 2 * ⟪u i, u i⟫_ℝ) / (2 * ⟪P, u i⟫_ℝ) by rw [eq_div_iff (mul_ne_zero two_ne_zero n0), e]; ring]
    exact L.div_mem (L.sub_mem (L.sub_mem hX (kP.inner hG kP)) (L.mul_mem hi ((hu i).inner hG (hu i)))) (L.mul_mem two m)
  · simp only [P, inner_add_left, real_inner_smul_left, du, ite_eq_right ij.symm, ite_eq_right ik.symm]; ring
  · simp only [P, inner_add_left, real_inner_smul_left, du, ite_eq_right jk, ite_true]; ring

/-- `P` at a right angle to two dual vectors is along the third basis vector. -/
theorem along {u : Fin 3 → E} (ex : ∀ p, p = ∑ m, ⟪p, β m⟫_ℝ • u m) (du : ∀ m n, ⟪u m, β n⟫_ℝ = if m = n then 1 else 0) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {P : E}
    (h1 : ⟪P, u i⟫_ℝ = 0) (h2 : ⟪P, u j⟫_ℝ = 0) : P = ⟪P, u k⟫_ℝ • β k := by
  -- compare the inner products with all `u m`
  have dots : ∀ m, ⟪P - ⟪P, u k⟫_ℝ • β k, u m⟫_ℝ = 0 := fun m => by
    have : m = i ∨ m = j ∨ m = k := by omega
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm (u m) (β k), du]
    rcases this with rfl | rfl | rfl
    · rw [h1, ite_eq_right ik]; ring
    · rw [h2, ite_eq_right jk]; ring
    · rw [ite_eq_left rfl]; ring
  refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  nth_rw 2 [ex (P - ⟪P, u k⟫_ℝ • β k)]
  rw [inner_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [real_inner_smul_right, dots, mul_zero]

/-- **The same coordinate.** -/
theorem same_coordinate (hG : GramIn L β) (ob : ∀ m n, ⟪β m, β n⟫_ℝ ≠ 0) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {X Y : E} (xk : ⟪X, β k⟫_ℝ = 1)
    (xj : ⟪X, β j⟫_ℝ ∈ L) (xi : ⟪X, β i⟫_ℝ ^ 2 ∈ L) (nx : ⟪X, β i⟫_ℝ ∉ L) (hX : ⟪X, X⟫_ℝ ∈ L) (yk : ⟪Y, β k⟫_ℝ = 1) (yj : ⟪Y, β j⟫_ℝ ∈ L) (yi : ⟪Y, β i⟫_ℝ ^ 2 ∈ L)
    (ny : ⟪Y, β i⟫_ℝ ∉ L) (hY : ⟪Y, Y⟫_ℝ ∈ L) (hXY : ⟪X, Y⟫_ℝ ^ 2 ∈ L) : ⟪X, β i⟫_ℝ * ⟪Y, β i⟫_ℝ ∈ L := by
  obtain ⟨u, hu, du, ex⟩ := exists_dual hG
  obtain ⟨P, kP, eX, Pu, Pi, Pk⟩ := one_coordinate hG ob hu du ex ij ik jk xk xj xi nx hX
  obtain ⟨Q, kQ, eY, Qu, Qi, Qk⟩ := one_coordinate hG ob hu du ex ij ik jk yk yj yi ny hY
  by_contra nab
  set a := ⟪X, β i⟫_ℝ
  set b := ⟪Y, β i⟫_ℝ
  have e : ⟪X, Y⟫_ℝ = ⟪P, Q⟫_ℝ + 0 * a + 0 * b + ⟪u i, u i⟫_ℝ * (a * b) := by
    rw [eX, eY]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm Q (u i), Qu, Pu]; ring
  rw [e] at hXY
  have u0 : u i ≠ 0 := fun c => by have := du i i; rw [c, inner_zero_left, ite_eq_left rfl] at this; exact one_ne_zero this.symm
  have P0 : P ≠ 0 := fun c => by rw [c, inner_zero_left] at Pk; exact one_ne_zero Pk.symm
  rcases (one_term (kP.inner hG kQ) L.zero_mem L.zero_mem ((hu i).inner hG (hu i)) xi yi nx ny nab hXY).2 with z | z
  · -- `P` and `Q` are parallel, both at a right angle to `u i` and `β i`
    have np : ∀ r : ℝ, β i ≠ r • u i := by
      intro r er
      have r0 : r ≠ 0 := fun c => by rw [c, zero_smul] at er; exact ob i i (by rw [er, inner_zero_left])
      have := du i j
      rw [ite_eq_right ij] at this
      exact ob i j (by rw [er, real_inner_smul_left, this, mul_zero])
    obtain ⟨r, er⟩ := parallel (p := u i) (q := β i) (u := Q) (w := P) u0 np P0 Qu Qi Pu Pi
    rw [er, real_inner_smul_right] at z
    rcases mul_eq_zero.1 z with r0 | c
    · rw [er, r0, zero_smul, inner_zero_left] at Qk; exact one_ne_zero Qk.symm
    · exact P0 (inner_self_eq_zero.1 c)
  · exact u0 (inner_self_eq_zero.1 z)

/-- **Different coordinates.** -/
theorem other_coordinate (hG : GramIn L β) (ob : ∀ m n, ⟪β m, β n⟫_ℝ ≠ 0) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {X Y : E} (xk : ⟪X, β k⟫_ℝ = 1)
    (xj : ⟪X, β j⟫_ℝ ∈ L) (xi : ⟪X, β i⟫_ℝ ^ 2 ∈ L) (nx : ⟪X, β i⟫_ℝ ∉ L) (hX : ⟪X, X⟫_ℝ ∈ L) (yk : ⟪Y, β k⟫_ℝ = 1) (yi : ⟪Y, β i⟫_ℝ ∈ L) (yj : ⟪Y, β j⟫_ℝ ^ 2 ∈ L)
    (ny : ⟪Y, β j⟫_ℝ ∉ L) (hY : ⟪Y, Y⟫_ℝ ∈ L) (hXY : ⟪X, Y⟫_ℝ ^ 2 ∈ L) : ⟪X, β i⟫_ℝ * ⟪Y, β j⟫_ℝ ∈ L := by
  obtain ⟨u, hu, du, ex⟩ := exists_dual hG
  obtain ⟨P, kP, eX, Pu, Pi, Pk⟩ := one_coordinate hG ob hu du ex ij ik jk xk xj xi nx hX
  obtain ⟨Q, kQ, eY, Qu, Qj, Qk⟩ := one_coordinate hG ob hu du ex ij.symm jk ik yk yi yj ny hY
  by_contra nab
  set a := ⟪X, β i⟫_ℝ
  set b := ⟪Y, β j⟫_ℝ
  have e : ⟪X, Y⟫_ℝ = ⟪P, Q⟫_ℝ + ⟪Q, u i⟫_ℝ * a + ⟪P, u j⟫_ℝ * b + ⟪u i, u j⟫_ℝ * (a * b) := by
    rw [eX, eY]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm Q (u i)]; ring
  rw [e] at hXY
  rcases (one_term (kP.inner hG kQ) (kQ.inner hG (hu i)) (kP.inner hG (hu j)) ((hu i).inner hG (hu j)) xi yj nx ny nab hXY).1 with z | z
  · have := along ex du ij ik jk z Qu
    rw [this, real_inner_smul_left] at Qj
    rcases mul_eq_zero.1 Qj with c | c
    · rw [this, c, zero_smul, inner_zero_left] at Qk; exact one_ne_zero Qk.symm
    · exact ob k j c
  · have := along ex du ij ik jk Pu z
    rw [this, real_inner_smul_left] at Pi
    rcases mul_eq_zero.1 Pi with c | c
    · rw [this, c, zero_smul, inner_zero_left] at Pk; exact one_ne_zero Pk.symm
    · exact ob k i c

end Pair
end SignField
