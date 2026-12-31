import RigidFifteen.Numbers
import RigidFifteen.Colour

/-! # The fifteen rays: existence, exact right angles, and only one placement (section 2) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

variable {t : ℝ}

/-- **Fifteen different real rays.** -/
theorem rays15 (h : IsRoot t) : RealRays (fifteen t) := realRays_vec h (by decide +kernel) (by decide +kernel)

theorem form15 : ∀ i j : Fin 15, graph15.Adj i j ↔ i ≠ j ∧ form (table i) (table j) = 0 := by decide +kernel

/-- **With exactly the stated right angles.** -/
theorem orth15 (h : IsRoot t) : orthGraph (fifteen t) = graph15 := by
  ext i j; exact (orth_vec h).trans (form15 i j).symm

/-- The representatives of the text, for `a, b > 0`, in the order of the labels. -/
noncomputable def pos (a b : ℝ) : Fin 15 → E :=
  ![!₂[1, -a, 0], !₂[1, 0, 0], !₂[a * (1 + b ^ 2), b ^ 2, -b], !₂[-(a * b), 0, -1], !₂[a, 0, -b], !₂[a, 1, 0], !₂[0, -b, 1], !₂[b ^ 2, -(a * (1 + b ^ 2)), 0], !₂[-(a * b), -b, 1], !₂[0, 1, 0],
    !₂[1, -a, -(a * b)], !₂[b, -(a * b), a], !₂[-b ^ 2, -a, -(a * b)], !₂[0, 0, 1], !₂[0, 1, b]]

/-- **Every placement is this one.**  Fifteen different real rays with (at least) the 27 right angles of the text are the fifteen rays, up to an orthogonal transformation and lengths. -/
theorem placement (x : Fin 15 → E) (hx : RealRays x) (h : ∀ i j, graph15.Adj i j → ⟪x i, x j⟫_ℝ = 0) : ∃ (t : ℝ) (U : E ≃ₗᵢ[ℝ] E), IsRoot t ∧ ∀ i, ∃ r : ℝ, x i = r • U (fifteen t i) := by
  have P : ∀ i j, graph15.Adj i j → ⟪x i, x j⟫_ℝ = 0 := h
  have F : IsFrame (nz (x 1)) (nz (x 9)) (nz (x 13)) := IsBase.frame ⟨hx.1 _, hx.1 _, hx.1 _, P _ _ (by decide), P _ _ (by decide), P _ _ (by decide)⟩
  have par : ∀ (i j : Fin 15) (t : ℝ), i ≠ j → x i = t • nz (x j) → False := fun i j t hij e => hx.2 j i hij.symm (t * ‖x j‖⁻¹) (by rw [e, nz, smul_smul])
  have R := fun i => F.repr (x i)
  have c5 := inner_nz_right (P 5 13 (by decide))
  have a14 := inner_nz_right (P 14 1 (by decide))
  set α := ⟪x 5, nz (x 1)⟫_ℝ with hα
  set β := ⟪x 5, nz (x 9)⟫_ℝ with hβ
  set γ := ⟪x 14, nz (x 9)⟫_ℝ with hγ
  set δ := ⟪x 14, nz (x 13)⟫_ℝ with hδ
  have α0 : α ≠ 0 := fun k => par 5 9 β (by decide) ((R 5).trans (by rw [c5, ← hα, k]; simp [hβ]))
  have β0 : β ≠ 0 := fun k => par 5 1 α (by decide) ((R 5).trans (by rw [c5, ← hβ, k]; simp [hα]))
  have γ0 : γ ≠ 0 := fun k => par 14 13 δ (by decide) ((R 14).trans (by rw [a14, ← hγ, k]; simp [hδ]))
  have δ0 : δ ≠ 0 := fun k => par 14 9 γ (by decide) ((R 14).trans (by rw [a14, ← hδ, k]; simp [hγ]))
  -- signs on the first and third axes
  have sgn : ∀ u : ℝ, u ≠ 0 → ∃ s a : ℝ, s * s = 1 ∧ 0 < a ∧ u = s * a := fun u hu => by
    rcases lt_or_gt_of_ne hu with k | k
    · exact ⟨-1, -u, by ring, by linarith, by ring⟩
    · exact ⟨1, u, by ring, k, by ring⟩
  obtain ⟨m, a, hm, a0, ea⟩ := sgn (α / β) (div_ne_zero α0 β0)
  obtain ⟨n, b, hn, b0, eb⟩ := sgn (δ / γ) (div_ne_zero δ0 γ0)
  have nn : ∀ t : ℝ, t * t = 1 → ‖t‖ = 1 := fun t ht => by rcases mul_self_eq_one_iff.1 ht with rfl | rfl <;> simp
  have F' : IsFrame (m • nz (x 1)) (nz (x 9)) (n • nz (x 13)) := by
    obtain ⟨n1, n2, n3, i1, i2, i3⟩ := F
    exact ⟨by rw [norm_smul, n1, nn m hm, mul_one], n2, by rw [norm_smul, n3, nn n hn, mul_one], by rw [real_inner_smul_left, i1, mul_zero], by rw [real_inner_smul_right, real_inner_smul_left, i2, mul_zero, mul_zero],
      by rw [real_inner_smul_right, i3, mul_zero]⟩
  obtain ⟨U, hU⟩ := ofFrame' F'
  have ax : ∀ j, x j = ‖x j‖ • nz (x j) := fun j => by rw [nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hx.1 j)), one_smul]
  let K : Fin 15 → Prop := fun i => ∃ r : ℝ, x i = r • U (pos a b i)
  have k1 : K 1 := by
    refine ⟨‖x 1‖ * m, ?_⟩
    rw [hU]; conv_lhs => rw [ax 1]
    simp [pos, smul_smul, mul_assoc, hm]
  have k9 : K 9 := by
    refine ⟨‖x 9‖, ?_⟩
    rw [hU]; conv_lhs => rw [ax 9]
    simp [pos]
  have k13 : K 13 := by
    refine ⟨‖x 13‖ * n, ?_⟩
    rw [hU]; conv_lhs => rw [ax 13]
    simp [pos, smul_smul, mul_assoc, hn]
  have k5 : K 5 := by
    have e : α = β * a * m := by field_simp at ea; linear_combination ea
    refine ⟨β, ?_⟩
    rw [hU]; conv_lhs => rw [R 5, c5, ← hα, ← hβ, e]
    simp only [pos, Matrix.cons_val, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; module
  have k14 : K 14 := by
    have e : δ = γ * b * n := by field_simp at eb; linear_combination eb
    refine ⟨γ, ?_⟩
    rw [hU]; conv_lhs => rw [R 14, a14, ← hγ, ← hδ, e]
    simp only [pos, Matrix.cons_val, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; module
  -- each further label is the common normal of two earlier ones
  have step : ∀ i j k, K j → K k → graph15.Adj i j → graph15.Adj i k → j ≠ k → pos a b i ≠ 0 → ⟪pos a b i, pos a b j⟫_ℝ = 0 → ⟪pos a b i, pos a b k⟫_ℝ = 0 → K i := by
    rintro i j k ⟨r, hr⟩ ⟨s, hs⟩ hij hik hjk p0 p1 p2
    have hc := cr_ne (hx.1 j) (hx.2 j k hjk)
    obtain ⟨c, hc1⟩ := parallel_cr hc (P i j hij) (P i k hik)
    obtain ⟨d, hd1⟩ := parallel_cr (v := U (pos a b i)) hc (by rw [hr, real_inner_smul_right, U.inner_map_map, p1, mul_zero]) (by rw [hs, real_inner_smul_right, U.inner_map_map, p2, mul_zero])
    have d0 : d ≠ 0 := by rintro rfl; exact p0 (U.injective (by rw [hd1, zero_smul, map_zero]))
    exact ⟨c * d⁻¹, by rw [hd1, smul_smul, inv_mul_cancel_right₀ d0, hc1]⟩
  have ne : ∀ (v : E) (i : Fin 3), v i ≠ 0 → v ≠ 0 := fun v i h e => h (by rw [e]; rfl)
  have a' := a0.ne'
  have b' := b0.ne'
  have k0 : K 0 := step 0 5 13 k5 k13 (by decide) (by decide) (by decide) (ne _ 0 (by simp [pos])) (by rw [inner_eq]; simp [pos]) (by rw [inner_eq]; simp [pos])
  have k6 : K 6 := step 6 1 14 k1 k14 (by decide) (by decide) (by decide) (ne _ 2 (by simp [pos])) (by rw [inner_eq]; simp [pos]) (by rw [inner_eq]; simp [pos])
  have k11 : K 11 := step 11 5 14 k5 k14 (by decide) (by decide) (by decide) (ne _ 0 (by simp [pos, b'])) (by rw [inner_eq]; simp [pos]; ring) (by rw [inner_eq]; simp [pos])
  have k2 : K 2 := step 2 14 11 k14 k11 (by decide) (by decide) (by decide) (ne _ 2 (by simp [pos, b'])) (by rw [inner_eq]; simp [pos]; ring) (by rw [inner_eq]; simp [pos]; ring)
  have k10 : K 10 := step 10 5 6 k5 k6 (by decide) (by decide) (by decide) (ne _ 0 (by simp [pos])) (by rw [inner_eq]; simp [pos]) (by rw [inner_eq]; simp [pos])
  have k4 : K 4 := step 4 9 11 k9 k11 (by decide) (by decide) (by decide) (ne _ 0 (by simp [pos, a'])) (by rw [inner_eq]; simp [pos]) (by rw [inner_eq]; simp [pos]; ring)
  have k3 : K 3 := step 3 9 10 k9 k10 (by decide) (by decide) (by decide) (ne _ 2 (by simp [pos])) (by rw [inner_eq]; simp [pos]) (by rw [inner_eq]; simp [pos])
  have k8 : K 8 := step 8 0 14 k0 k14 (by decide) (by decide) (by decide) (ne _ 2 (by simp [pos])) (by rw [inner_eq]; simp [pos]; ring) (by rw [inner_eq]; simp [pos])
  have k12 : K 12 := step 12 4 6 k4 k6 (by decide) (by decide) (by decide) (ne _ 1 (by simp [pos, a'])) (by rw [inner_eq]; simp [pos]; ring) (by rw [inner_eq]; simp [pos])
  have k7 : K 7 := step 7 2 13 k2 k13 (by decide) (by decide) (by decide) (ne _ 0 (by simp [pos, b'])) (by rw [inner_eq]; simp [pos]; ring) (by rw [inner_eq]; simp [pos])
  -- the two remaining edges
  have last : ∀ i j, K i → K j → graph15.Adj i j → ⟪pos a b i, pos a b j⟫_ℝ = 0 := by
    rintro i j ⟨r, hr⟩ ⟨s, hs⟩ hij
    have := P i j hij
    rw [hr, hs, real_inner_smul_right, real_inner_smul_left, U.inner_map_map] at this
    have r0 : r ≠ 0 := by rintro rfl; exact hx.1 i (by rw [hr, zero_smul])
    have s0 : s ≠ 0 := by rintro rfl; exact hx.1 j (by rw [hs, zero_smul])
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left s0)).resolve_left r0
  have e1 := last 3 8 k3 k8 (by decide)
  have e2 := last 7 12 k7 k12 (by decide)
  rw [inner_eq] at e1 e2
  simp [pos] at e1 e2
  have ab : a * b = 1 := by
    have : (a * b - 1) * (a * b + 1) = 0 := by linear_combination e1
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    linarith
  have root : IsRoot (b ^ 2) := by
    refine ⟨by positivity, ?_⟩
    have q : b ^ 4 = a ^ 2 * (1 + b ^ 2) := by linear_combination -e2
    linear_combination b ^ 2 * q + (1 + b ^ 2) * (a * b + 1) * ab
  have sq : √(b ^ 2) = b := Real.sqrt_sq b0.le
  have b3 : b ^ 6 = b ^ 2 + 1 := by linear_combination root.2
  have fin : ∀ i, K i → (∃ r : ℝ, pos a b i = r • fifteen (b ^ 2) i) → ∃ r : ℝ, x i = r • U (fifteen (b ^ 2) i) := by
    rintro i ⟨r, hr⟩ ⟨s, hs⟩; exact ⟨r * s, by rw [hr, hs, map_smul, smul_smul]⟩
  have ea : a = b⁻¹ := eq_inv_of_mul_eq_one_left ab
  have co : ∀ (i : Fin 15) (r : ℝ), (∀ k : Fin 3, pos a b i k = r * fifteen (b ^ 2) i k) → ∃ r : ℝ, pos a b i = r • fifteen (b ^ 2) i := fun i r h => ⟨r, by ext k; exact h k⟩
  refine ⟨b ^ 2, U, root, fun i => ?_⟩
  have all : ∀ i : Fin 15, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by decide
  rcases all i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine fin 0 k0 (co 0 (b ^ 2)⁻¹ fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, ea] <;> field_simp
  · refine fin 1 k1 (co 1 1 fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev]
  · refine fin 2 k2 (co 2 b fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, ea] <;> field_simp
    linear_combination -b3
  · refine fin 3 k3 (co 3 (-1) fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, ab]
  · refine fin 4 k4 (co 4 a fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq]
    linear_combination -b * ab
  · refine fin 5 k5 (co 5 a fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, ab]
  · refine fin 6 k6 (co 6 1 fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq]
  · refine fin 7 k7 (co 7 (b ^ 2) fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, ea]
    field_simp
    linear_combination -b3
  · refine fin 8 k8 (co 8 (-1) fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, ab]
  · refine fin 9 k9 (co 9 b⁻¹ fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, b']
  · refine fin 10 k10 (co 10 (b ^ 2)⁻¹ fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, ea] <;> field_simp
  · refine fin 11 k11 (co 11 b⁻¹ fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, ea] <;> field_simp
  · refine fin 12 k12 (co 12 (-(b ^ 2)⁻¹) fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, ea] <;> field_simp
  · refine fin 13 k13 (co 13 1 fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev]
  · refine fin 14 k14 (co 14 b⁻¹ fun k => ?_)
    fin_cases k <;> simp [pos, fifteen, vec, table, ev, sq, b'] <;> field_simp

end RigidFifteen
