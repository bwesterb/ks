import Pentagon.Tuple
import Linear.Sound

/-! From rays to tuples and back. -/

open scoped InnerProductSpace

namespace Pentagon

open TriangleRules Interval

theorem IsRing.tup {r : Fin 5 → E} (h : IsRing r) : Tup (diag r) := by
  refine ⟨fun _ => csq_nonneg _ _, fun _ => csq_le_one _ _, fun i => ?_⟩
  have := path (r (i + 1)) (r (i + 2)) (r (i + 3)) (r (i + 4)) (h.ne_zero _) (h.ne_zero _) (h.ne_zero _)
    (h.ne_zero _) (by have := h.orth (i + 1); rwa [add_assoc] at this)
    (by have := h.orth (i + 2); rwa [add_assoc] at this) (by have := h.orth (i + 3); rwa [add_assoc] at this)
  unfold diag
  rw [csq_comm (r (i + 4)) (r (i + 1)), this, add_assoc, add_assoc, add_assoc, add_assoc]
  rfl

/-- `cos² = 1` only for coinciding lines. -/
theorem parallel_of_csq {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) (h : csq v w = 1) : ∃ t : ℝ, w = t • v := by
  have nv := norm_pos_iff.2 hv
  have nw := norm_pos_iff.2 hw
  have : |⟪v, w⟫_ℝ / (‖v‖ * ‖w‖)| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, ← h, csq, div_pow, mul_pow]
  obtain ⟨-, t, -, ht⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff v w).1 this
  exact ⟨t, ht⟩

theorem csq_smul {v : E} {t : ℝ} (hv : v ≠ 0) (ht : t ≠ 0) : csq v (t • v) = 1 := by
  have nv := norm_pos_iff.2 hv
  rw [csq, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, sq_abs]
  field_simp

theorem Distinct.lt_one {r : Fin 5 → E} (h : IsRing r) (hd : Distinct r) (i : Fin 5) : diag r i < 1 := by
  refine (csq_le_one _ _).lt_of_ne fun e => ?_
  obtain ⟨t, ht⟩ := parallel_of_csq (h.ne_zero _) (h.ne_zero _) e
  refine hd (i + 4) (i + 1) ?_ t ht
  intro c; have := add_left_cancel c; revert this; decide

theorem IsRing.distinct {r : Fin 5 → E} (h : IsRing r) (h1 : ∀ i, diag r i < 1) : Distinct r := by
  intro i j hij t ht
  have t0 : t ≠ 0 := by rintro rfl; exact h.ne_zero j (by rw [ht, zero_smul])
  have c1 : csq (r i) (r j) = 1 := by rw [ht]; exact csq_smul (h.ne_zero i) t0
  have c0 : ∀ k, csq (r k) (r (k + 1)) = 0 := fun k => csq_orth (h.orth k)
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by abel⟩
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 :=
    (by decide : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact hij (add_zero i).symm
  · rw [c0] at c1; exact zero_ne_one c1
  · have := h1 (i + 1)
    unfold diag at this
    rw [add_assoc, add_assoc, show (1 + 4 : Fin 5) = 0 from rfl, show (1 + 1 : Fin 5) = 2 from rfl, add_zero] at this
    linarith
  · have := h1 (i + 4)
    unfold diag at this
    rw [add_assoc, add_assoc, show (4 + 4 : Fin 5) = 3 from rfl, show (4 + 1 : Fin 5) = 0 from rfl, add_zero,
      csq_comm] at this
    linarith
  · have := c0 (i + 4)
    rw [add_assoc, show (4 + 1 : Fin 5) = 0 from rfl, add_zero, csq_comm] at this
    linarith

theorem csq_coord (v w : E) : csq v w = (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 /
    ((v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2)) := by
  rw [csq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq, inner_eq, inner_eq]

/-- The five rays of 005, with `α² = z 2`, `β² = z 3`. -/
noncomputable def rays (α β : ℝ) : Fin 5 → E :=
  ![!₂[β, α, -1], !₂[0, 1, α], !₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 0, β] ]

theorem rays_ring (α β : ℝ) : IsRing (rays α β) := by
  constructor
  · intro i h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    have h2 := congrArg (fun v : E => v 2) h
    fin_cases i <;> simp [rays] at h0 h1 h2
  · intro i
    rw [inner_eq]
    fin_cases i <;> simp [rays]

theorem rays_diag {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    diag (rays √((1 + q) / p) √((1 + p + q) / (p * q))) = pt p q := by
  have ha : √((1 + q) / p) * √((1 + q) / p) = (1 + q) / p := Real.mul_self_sqrt (by positivity)
  have hb : √((1 + p + q) / (p * q)) * √((1 + p + q) / (p * q)) = (1 + p + q) / (p * q) :=
    Real.mul_self_sqrt (by positivity)
  generalize √((1 + q) / p) = α at *
  generalize √((1 + p + q) / (p * q)) = β at *
  have d : ∀ i, diag (rays α β) i = ![(α * α) * (β * β) / ((1 + α * α) * (1 + β * β)),
      β * β / (1 + α * α + β * β), 1 / (1 + α * α), 1 / (1 + β * β), α * α / (1 + α * α + β * β)] i := by
    intro i
    unfold diag
    rw [csq_coord]
    fin_cases i <;> simp [rays] <;> ring_nf
  funext i
  rw [d, ha, hb]
  fin_cases i <;> simp [pt, surf] <;> field_simp <;> ring

theorem exists_ring {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : ∃ r, IsRing r ∧ Distinct r ∧ diag r = pt p q :=
  ⟨_, rays_ring _ _, (rays_ring _ _).distinct fun i => by rw [rays_diag hp hq]; exact pt_lt hp hq i,
    rays_diag hp hq⟩

theorem genuine_iff {x : Fin 5 → ℝ} : x ∈ genuine ↔ Tup x ∧ 0 < defect x := by
  constructor
  · rintro ⟨r, h, hd, rfl⟩
    exact ⟨h.tup, h.tup.defect_pos (hd.lt_one h)⟩
  · rintro ⟨h, hD⟩
    rw [h.eq_pt hD]
    exact exists_ring (div_pos (h.wt_pos hD 0) hD) (div_pos (h.wt_pos hD 1) hD)

end Pentagon
