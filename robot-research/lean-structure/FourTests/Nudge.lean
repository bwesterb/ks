import FourTests.Cert

/-! Small rotations from the identity; critical frames within 45 degrees are best; both used for sections 4 and 6. -/

open Matrix Filter Topology

namespace FourTests

/-- `eᵢ × x`: the derivative of a score at the identity, in rotation-vector coordinates. -/
def cr (i : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ := (![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]] : Fin 3 → Fin 3 → ℝ) i

/-- **A small rotation** in direction `v` passes every test that is passed at the identity, or is reached there and has a positive derivative. -/
theorem nudge {ι : Type} [Finite ι] {T : ι → Test} (v : Fin 3 → ℝ)
    (h : ∀ j, (T j).t < (T j).x (T j).label ∨ (T j).t ≤ (T j).x (T j).label ∧ 0 < cr (T j).label (T j).x ⬝ᵥ v) : ∃ R ∈ SO3, Passes T R := by
  have key : ∀ j, ∃ K : ℝ, ∀ r : ℝ, (T j).score (rot ![r * v 0, r * v 1, r * v 2, 1]) - (T j).t * len ![r * v 0, r * v 1, r * v 2, 1] =
      ((T j).x (T j).label - (T j).t) + r * (2 * (cr (T j).label (T j).x ⬝ᵥ v) + r * K) := by
    intro j
    obtain ⟨x, i, t⟩ := T j
    refine ⟨x ⬝ᵥ (rot ![v 0, v 1, v 2, 0]).col i - t * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2), fun r => ?_⟩
    fin_cases i <;> simp [Test.score, rot, len, cr, dotProduct, Fin.sum_univ_three] <;> ring
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, 0 < (T j).score (rot ![r * v 0, r * v 1, r * v 2, 1]) - (T j).t * len ![r * v 0, r * v 1, r * v 2, 1] := by
    rw [eventually_all]; intro j
    obtain ⟨K, hK⟩ := key j
    simp only [hK]
    rcases h j with h1 | ⟨h1, h2⟩
    · have : ContinuousAt (fun r : ℝ => ((T j).x (T j).label - (T j).t) + r * (2 * (cr (T j).label (T j).x ⬝ᵥ v) + r * K)) 0 := by fun_prop
      exact (this.eventually (lt_mem_nhds (by simpa using h1))).filter_mono nhdsWithin_le_nhds
    · have : ContinuousAt (fun r : ℝ => 2 * (cr (T j).label (T j).x ⬝ᵥ v) + r * K) 0 := by fun_prop
      have e := (this.eventually (lt_mem_nhds (a := 0) (by simpa using h2))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
      filter_upwards [e, self_mem_nhdsWithin] with r h3 h4
      have := mul_pos (show 0 < r from h4) h3; linarith
  obtain ⟨r, hr⟩ := ev.exists
  have hq : (![r * v 0, r * v 1, r * v 2, 1] : Fin 4 → ℝ) ≠ 0 := fun e => by simpa using congrFun e 3
  refine ⟨_, rot_div hq, fun j => ?_⟩
  rw [score_smul, lt_inv_mul_iff₀ (len_pos hq)]
  have := hr j; linarith

variable {ι : Type} [Fintype ι]

theorem form_moment (T : ι → Test) (p : ι → ℝ) : ∑ j, p j • cr (T j).label (T j).x =
    ![form T p 2 1 - form T p 1 2, form T p 0 2 - form T p 2 0, form T p 1 0 - form T p 0 1] := by
  funext k
  have e : ∀ j, ∀ i : Fin 3, (T j).label = i → cr (T j).label (T j).x = cr i (T j).x := fun j i h => by rw [h]
  rw [Finset.sum_apply]
  fin_cases k <;> simp only [form, Pi.smul_apply, smul_eq_mul] <;> simp <;> rw [← Finset.sum_sub_distrib] <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    (generalize T j = X; obtain ⟨x, i, t⟩ := X; fin_cases i <;> simp [cr])

/-- **A critical frame within 45 degrees is best** (elementary; not in the text in this form): if the identity has all used scores at least `c` and the derivatives balance with weights `p`, no frame has a larger weighted sum. -/
theorem critical {T : ι → Test} {p : ι → ℝ} (hx : ∀ j, (T j).x ⬝ᵥ (T j).x = 1) (hp : ∀ j, 0 ≤ p j) (hc : ∀ j, p j ≠ 0 → c ≤ (T j).x (T j).label)
    (h0 : ∑ j, p j • cr (T j).label (T j).x = 0) : ∀ R ∈ SO3, ∑ j, p j * (T j).score R ≤ ∑ j, p j * (T j).x (T j).label := by
  intro R hR
  obtain ⟨q, hq, rfl⟩ := exists_quat hR
  have one : ∀ j, (T j).score 1 = (T j).x (T j).label := fun j => by
    generalize T j = X; obtain ⟨x, i, t⟩ := X
    fin_cases i <;> simp [Test.score, dotProduct, Fin.sum_univ_three, Matrix.one_apply]
  simp only [← one]
  rw [← ip_form, ← ip_form, ip_rot, hq]
  rw [form_moment] at h0
  have a0 := congrFun h0 0; have a1 := congrFun h0 1; have a2 := congrFun h0 2
  simp at a0 a1 a2
  have diag : ∀ i, form T p i i ^ 2 ≥ (form T p 0 i ^ 2 + form T p 1 i ^ 2 + form T p 2 i ^ 2) / 2 ∧ 0 ≤ form T p i i := fun i => by
    have h1 := mul_le_mul_of_nonneg_left (column_le T p hp hx i) c_pos.le
    have h2 : mass (form T p) 1 i = form T p i i := by simp [mass, Matrix.one_apply]
    have h3 : c * (∑ j, if (T j).label = i then p j else 0) ≤ form T p i i := by
      rw [← h2, mass_form, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · by_cases e : p j = 0
        · simp [e]
        · rw [mul_comm, one]; exact mul_le_mul_of_nonneg_left (hc j e) (hp j)
      · simp
    have h4 : 0 ≤ mass (form T p) (form T p) i := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have h5 := h1.trans h3
    have h6 : 0 ≤ c * √(mass (form T p) (form T p) i) := mul_nonneg c_pos.le (Real.sqrt_nonneg _)
    refine ⟨?_, h6.trans h5⟩
    have h7 := pow_le_pow_left₀ h6 h5 2
    rw [mul_pow, c_sq, Real.sq_sqrt h4] at h7
    simp only [mass, Fin.sum_univ_three] at h7
    linarith
  obtain ⟨d0, e0⟩ := diag 0; obtain ⟨d1, e1⟩ := diag 1; obtain ⟨d2, e2⟩ := diag 2
  have b1 : form T p 2 1 = form T p 1 2 := by linarith
  have b2 : form T p 0 2 = form T p 2 0 := by linarith
  have b3 : form T p 1 0 = form T p 0 1 := by linarith
  rw [ip_one, b1, b2, b3]; unfold qf
  rw [b3] at d0
  rw [b1] at d1
  rw [b2] at d2
  rw [b1, b2, b3]
  generalize form T p 0 0 = a at *; generalize form T p 1 1 = b at *; generalize form T p 2 2 = d at *
  generalize form T p 0 1 = x at *; generalize form T p 2 0 = y at *; generalize form T p 1 2 = z at *
  have ab : ∀ {u v : ℝ}, 0 ≤ u → v ^ 2 ≤ u ^ 2 → |v| ≤ u := fun hu h => abs_le_of_sq_le_sq h hu
  have x1 : |x| ≤ a := ab e0 (by nlinarith [sq_nonneg y])
  have y1 : |y| ≤ a := ab e0 (by nlinarith [sq_nonneg x])
  have x2 : |x| ≤ b := ab e1 (by nlinarith [sq_nonneg z])
  have z2 : |z| ≤ b := ab e1 (by nlinarith [sq_nonneg x])
  have y3 : |y| ≤ d := ab e2 (by nlinarith [sq_nonneg z])
  have z3 : |z| ≤ d := ab e2 (by nlinarith [sq_nonneg y])
  have two : ∀ {u v w : ℝ} (r s : ℝ), |u| ≤ v → |u| ≤ w → 2 * u * (r * s) ≤ v * r ^ 2 + w * s ^ 2 := fun {u v w} r s h1 h2 => by
    have k1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r); have k2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
    have k3 : 2 * u * (r * s) ≤ |u| * r ^ 2 + |u| * s ^ 2 := by
      rcases abs_cases u with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
      · nlinarith [mul_nonneg h (sq_nonneg (r - s))]
      · nlinarith [mul_nonneg (neg_nonneg.2 h.le) (sq_nonneg (r + s))]
    linarith
  have t1 := two (q 0) (q 1) x2 x1
  have t2 := two (q 0) (q 2) y3 y1
  have t3 := two (q 1) (q 2) z3 z2
  nlinarith

end FourTests
