import EightyAngles.Signs

/-!
# Section 3 of 077c: the same sign costs locally

READ THIS.  `phi x y z = ⟨V_y, P_z⟩`.  For neighbours of `y`: `phi_sq` (at most `‖V_y‖²/2` for the square), `phi_sum` (all neighbours together `‖V_y‖²`), `phi_pair` (two perpendicular neighbours cancel).
`five`: inequality (5).
-/

open Matrix
open Classical

namespace EightyAngles

variable {V : Type} [Fintype V] {x : V → Fin 3 → ℝ}

/-- `⟨V_y, P_z⟩`. -/
noncomputable def phi (x : V → Fin 3 → ℝ) (y z : V) : ℝ := frob (Vat x y) (P (x z))

theorem Vat_P (hu : UnitRays x) (y : V) : frob (Vat x y) (P (x y)) = 0 := Vat_left hu y (x y)

theorem phi_sq (hu : UnitRays x) {y z : V} (h : z ∈ nb x y) : phi x y z ^ 2 ≤ 1 / 2 * frob (Vat x y) (Vat x y) := by
  have yz := (mem_nb.1 h).2
  have c := frob_cs (Vat x y) (P (x z) - (1 / 2 : ℝ) • (1 - P (x y)))
  have n : frob (P (x z) - (1 / 2 : ℝ) • (1 - P (x y))) (P (x z) - (1 / 2 : ℝ) • (1 - P (x y))) = 1 / 2 := by
    simp only [frob_sub_left, frob_sub_right, frob_smul_left, frob_smul_right, frob_P_P, frob_P_one, frob_one_one, frob_comm 1 (P _), hu y, hu z, yz, dotProduct_comm (x z) (x y)]; norm_num
  rw [n, frob_sub_right, frob_smul_right, frob_sub_right, Vat_one hu, Vat_P hu] at c
  unfold phi; linarith

theorem phi_sum (hu : UnitRays x) (y : V) : ∑ z ∈ nb x y, phi x y z = frob (Vat x y) (Vat x y) := by
  unfold phi
  rw [← frob_sum_right, show ∑ z ∈ nb x y, P (x z) = Sat x y from rfl]
  conv_rhs => rw [show Vat x y = Sat x y - ((deg x y : ℝ) / 2) • (1 - P (x y)) from rfl]
  have : ∀ W, W = Vat x y → frob W (Sat x y) = frob W (Sat x y - ((deg x y : ℝ) / 2) • (1 - P (x y))) := fun W hW => by
    rw [frob_sub_right, frob_smul_right, frob_sub_right, hW, Vat_one hu, Vat_P hu]; ring
  exact this _ rfl

theorem phi_pair (hu : UnitRays x) {y z w : V} (hz : z ∈ nb x y) (hw : w ∈ nb x y) (zw : (perp x).Adj z w) : phi x y z + phi x y w = 0 := by
  have yz := (mem_nb.1 hz).2; have yw := (mem_nb.1 hw).2; have zw := zw.2
  have n : frob (P (x z) + P (x w) + P (x y) - 1) (P (x z) + P (x w) + P (x y) - 1) = 0 := by
    simp only [frob_add_left, frob_sub_left, frob_add_right, frob_sub_right, frob_P_P, frob_P_one, frob_one_one, frob_comm 1 (P _), hu y, hu z, hu w, yz, yw, zw, dotProduct_comm (x z) (x y), dotProduct_comm (x w) (x y),
      dotProduct_comm (x w) (x z)]; norm_num
  have c := frob_cs (Vat x y) (P (x z) + P (x w) + P (x y) - 1)
  rw [n, mul_zero, frob_sub_right, frob_add_right, frob_add_right, Vat_one hu, Vat_P hu] at c
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm c (sq_nonneg (frob (Vat x y) (P (x z)) + frob (Vat x y) (P (x w)) + 0 - 0)))
  unfold phi; linarith

/-- `Σ_{z ~ y} (v·z)² = ⟨V_y, P_v⟩ + d_y/2` for a neighbour `v` of `y`. -/
theorem around (hu : UnitRays x) {v y : V} (h : y ∈ nb x v) : ∑ z ∈ nb x y, (x v ⬝ᵥ x z) ^ 2 = phi x y v + (deg x y : ℝ) / 2 := by
  have vy := (mem_nb.1 h).2
  unfold phi Vat Sat
  rw [frob_sub_left, frob_sum_left, frob_smul_left, frob_sub_left, frob_comm 1, frob_P_one, hu v, frob_P_P, dotProduct_comm (x y), vy, Finset.sum_congr rfl fun z _ => frob_P_P (x z) (x v)]
  simp only [dotProduct_comm (x v)]; ring

/-- The common perpendicular is unique, so the sets `nb y \ {v}` for the neighbours `y` of `v` are disjoint. -/
theorem square_ge (hu : UnitRays x) (hd : Distinct x) (v : V) : 1 + ∑ y ∈ nb x v, (∑ z ∈ nb x y, (x v ⬝ᵥ x z) ^ 2 - 1) ≤ ∑ z, (x v ⬝ᵥ x z) ^ 2 := by
  have e : ∀ y ∈ nb x v, ∑ z ∈ nb x y, (x v ⬝ᵥ x z) ^ 2 - 1 = ∑ z ∈ (nb x y).erase v, (x v ⬝ᵥ x z) ^ 2 := fun y hy => by
    have vy : v ∈ nb x y := mem_nb.2 (mem_nb.1 hy).symm
    rw [← Finset.add_sum_erase _ _ vy, hu v]; ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_biUnion, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), hu v, one_pow]
  · gcongr
    refine fun z hz => ?_
    obtain ⟨y, -, k⟩ := Finset.mem_biUnion.1 hz
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 k).1, Finset.mem_univ _⟩
  · intro y hy y' hy' n
    refine Finset.disjoint_left.2 fun z hz hz' => n ?_
    exact common_unique hd (Finset.mem_erase.1 hz).1.symm (mem_nb.1 hy).symm (mem_nb.1 (Finset.mem_erase.1 hz).2) (mem_nb.1 hy').symm (mem_nb.1 (Finset.mem_erase.1 hz').2)

/-- **Inequality (5)**, with `C` the rays of degree six. -/
theorem five (hu : UnitRays x) (hd : Distinct x) (hn : Fintype.card V = 30) (h56 : ∀ v, deg x v = 5 ∨ deg x v = 6) (C : Finset V) (hC : ∀ v, v ∈ C ↔ deg x v = 6) (h4 : ∑ v ∈ C, frob (Dm x) (P (x v)) ≤ -(47 / 20) * delta x) :
    (∑ v ∈ C, ((nb x v ∩ C).card : ℝ)) / 2 + 47 / 20 * delta x ≤ -∑ y, ∑ z ∈ nb x y ∩ C, phi x y z := by
  have one : ∀ v ∈ C, ((nb x v ∩ C).card : ℝ) / 2 + ∑ y ∈ nb x v, phi x y v ≤ frob (Dm x) (P (x v)) := fun v hv => by
    have s := square_ge hu hd v
    rw [frob_Dm_P, hu v]
    simp only [dotProduct_comm _ (x v)]
    have d : ∑ y ∈ nb x v, (∑ z ∈ nb x y, (x v ⬝ᵥ x z) ^ 2 - 1) = ∑ y ∈ nb x v, phi x y v + (9 + ((nb x v ∩ C).card : ℝ) / 2) := by
      have e : ∀ y ∈ nb x v, ∑ z ∈ nb x y, (x v ⬝ᵥ x z) ^ 2 - 1 = phi x y v + (3 / 2 + if y ∈ C then 1 / 2 else 0) := fun y hy => by
        rw [around hu hy]
        rcases h56 y with k | k
        · rw [k, if_neg fun q => by rw [hC] at q; omega]; push_cast; ring
        · rw [k, if_pos ((hC y).2 k)]; push_cast; ring
      have c6 : (nb x v).card = 6 := (hC v).1 hv
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, Finset.sum_const, c6]
      simp only [nsmul_eq_mul]; push_cast; ring
    rw [d] at s; linarith
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at sum
  have sw : ∑ v ∈ C, ∑ y ∈ nb x v, phi x y v = ∑ y, ∑ z ∈ nb x y ∩ C, phi x y z := by
    refine Finset.sum_comm' fun v y => ?_
    rw [Finset.mem_inter, mem_nb, mem_nb]
    exact ⟨fun h => ⟨⟨h.2.symm, h.1⟩, Finset.mem_univ _⟩, fun h => ⟨h.1.2, h.1.1.symm⟩⟩
  rw [sw] at sum; linarith

end EightyAngles
