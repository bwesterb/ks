import OddCycleMean.Main
import OddHoles.Examples

/-!
# Controls

`basis_meets`: the hypothesis of (1) is met by an orthonormal basis, with equality.  `sharp`: `F₀` is also the supremum over odd holes (section 5 of the text).
`even_fails`: "odd" is needed.  `ck`: `ks_sixteen` applies to the 31 rays of Conway and Kochen.  `rejects`: the checker refuses a wrong certificate.
-/

open MeasureTheory TriangleRules Classical
open Polygon StarBases PatternRule OddHoles
open scoped InnerProductSpace

namespace OddCycleMean.Examples

/-- Two rays, walked to and fro: a closed walk of length 2 through right angles, but the mean is larger than `F₀`. -/
theorem even_fails : basisMean < 1 / 3 - 2 / (3 * Real.pi) ∧ ∀ a b c : E, Frame a b c → ∫ p, low2 b c p ∂dir = 1 / 3 - 2 / (3 * Real.pi) := by
  refine ⟨?_, fun a b c h => mean_two h⟩
  have hπ := Real.pi_pos
  have h1 := Real.pi_lt_d2
  have : 1 / 8 > basisMean := by linarith [basisMean_lt.1]
  have : 2 / (3 * Real.pi) < 0.2125 := by rw [div_lt_iff₀ (by positivity)]; linarith [Real.pi_gt_d2]
  linarith [basisMean_lt.1]

/-- The coordinates of the five rays of section 5. -/
def co5 (t : ℝ) : Fin 5 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, t], ![-t, -t, 1], ![0, 1, t]]
noncomputable def five (t : ℝ) (i : Fin 5) : E := WithLp.toLp 2 (co5 t i)
/-- The basis vector next to each. -/
def near5 : Fin 5 → Fin 3 := ![0, 1, 0, 2, 1]
noncomputable def bas (i : Fin 3) : E := EuclideanSpace.single i 1

lemma inner5 (t : ℝ) (i j : Fin 5) : ⟪five t i, five t j⟫_ℝ = co5 t i 0 * co5 t j 0 + co5 t i 1 * co5 t j 1 + co5 t i 2 * co5 t j 2 := by
  simp only [five, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

lemma orth5 {t : ℝ} (ht : 0 < t) (i j : Fin 5) : ⟪five t i, five t j⟫_ℝ = 0 ↔ j = i + 1 ∨ i = j + 1 := by
  have t2 : 0 < t * t := by positivity
  rw [inner5]
  fin_cases i <;> fin_cases j <;> simp [co5, ht.ne'] <;> nlinarith

lemma rays5 {t : ℝ} (ht : 0 < t) : BowTies.IsRays (five t) := by
  have n0 : ∀ i, five t i ≠ 0 := fun i h => by
    have := (orth5 ht i i).1 (by rw [h]; simp)
    clear h; revert this; revert i; decide
  refine ⟨n0, fun v w hvw r h => ?_⟩
  -- a ray orthogonal to one of two parallel ones is orthogonal to the other
  have r0 : r ≠ 0 := by rintro rfl; exact n0 w (by rw [h, zero_smul])
  have k : ∀ z, ⟪five t w, five t z⟫_ℝ = 0 ↔ ⟪five t v, five t z⟫_ℝ = 0 := fun z => by rw [h, real_inner_smul_left]; simp [r0]
  simp only [orth5 ht] at k
  revert k hvw; clear h; revert v w; decide

lemma hole5 {t : ℝ} (ht : 0 < t) : IsOddHole (orthGraph (five t)) Finset.univ := by
  refine ⟨5, le_refl _, by decide, ⟨⟨fun i => i, fun _ _ h => h⟩, ?_⟩, fun v => ⟨fun _ => ⟨v, rfl⟩, fun _ => Finset.mem_univ v⟩⟩
  intro i j
  show i ≠ j ∧ ⟪five t i, five t j⟫_ℝ = 0 ↔ _
  rw [orth5 ht, SimpleGraph.cycleGraph_adj]
  revert i j; decide

lemma close {p e d : E} {t : ℝ} (hp : p ≠ 0) (t0 : 0 ≤ t) (t1 : t ≤ 1) (he : ‖e‖ = 1) (o : ⟪e, d⟫_ℝ = 0) (hd : ‖d‖ ^ 2 ≤ 2 * t ^ 2) :
    ⟪p, e⟫_ℝ ^ 2 / ‖p‖ ^ 2 - 5 * t ≤ ⟪p, e + d⟫_ℝ ^ 2 / (‖p‖ ^ 2 * ‖e + d‖ ^ 2) := by
  have n := norm_pos_iff.2 hp
  have n2 : ‖e + d‖ ^ 2 = 1 + ‖d‖ ^ 2 := by rw [norm_add_sq_real, o, he]; ring
  obtain ⟨P, hP⟩ : ∃ P, P = ⟪p, e⟫_ℝ / ‖p‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ⟪p, d⟫_ℝ / ‖p‖ := ⟨_, rfl⟩
  have e1 : ⟪p, e⟫_ℝ ^ 2 / ‖p‖ ^ 2 = P ^ 2 := by rw [hP, div_pow]
  have e2 : ⟪p, e + d⟫_ℝ ^ 2 / (‖p‖ ^ 2 * ‖e + d‖ ^ 2) = (P + Q) ^ 2 / (1 + ‖d‖ ^ 2) := by
    rw [n2, hP, hQ, inner_add_right]; field_simp
  have hd' : ‖d‖ ≤ 3 / 2 * t := by nlinarith [norm_nonneg d]
  have P1 : |P| ≤ 1 := by
    rw [hP, abs_div, abs_of_pos n, div_le_one n]; simpa [he] using abs_real_inner_le_norm p e
  have Q1 : |Q| ≤ 3 / 2 * t := by
    rw [hQ, abs_div, abs_of_pos n, div_le_iff₀ n]
    exact (abs_real_inner_le_norm p d).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd' n.le)
  have PQ : -(3 / 2 * t) ≤ P * Q := by
    have : |P * Q| ≤ 1 * (3 / 2 * t) := by rw [abs_mul]; exact mul_le_mul P1 Q1 (abs_nonneg _) zero_le_one
    linarith [(abs_le.1 this).1]
  have P2 : P ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg P]
  rw [e1, e2, le_div_iff₀ (by positivity)]
  have h0 := norm_nonneg d
  have : P ^ 2 * ‖d‖ ^ 2 ≤ 1 * (2 * t ^ 2) := mul_le_mul P2 hd (by positivity) zero_le_one
  nlinarith [sq_nonneg Q, mul_nonneg t0 (sq_nonneg ‖d‖)]

lemma frame_bas : Frame (bas 0) (bas 1) (bas 2) := by
  constructor <;> simp [bas, EuclideanSpace.inner_single_left]

/-- **Section 5**: `F₀` cannot be lowered for induced pentagons. -/
theorem sharp {ε : ℝ} (hε : 0 < ε) : ∃ x : Fin 5 → E, BowTies.IsRays x ∧ IsOddHole (orthGraph x) Finset.univ ∧
    basisMean - ε < ∫ p, leastOn x Finset.univ p ∂dir := by
  obtain ⟨t, t0, t1, tε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 5 * t < ε :=
    ⟨min 1 (ε / 6), lt_min one_pos (by positivity), min_le_left _ _, by have := min_le_right 1 (ε / 6); linarith⟩
  refine ⟨five t, rays5 t0, hole5 t0, ?_⟩
  have le : ∀ᵐ p ∂dir, low3 (bas 0) (bas 1) (bas 2) p - 5 * t ≤ leastOn (five t) Finset.univ p := by
    filter_upwards [dir_ne] with p hp
    obtain ⟨v, -, hv⟩ := exists_least (x := five t) (C := Finset.univ) Finset.univ_nonempty p
    rw [hv]
    have c := close (p := p) (e := bas (near5 v)) (d := five t v - bas (near5 v)) (t := t) hp t0.le t1 (by simp [bas])
      (by
        simp only [five, bas, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
        fin_cases v <;> simp [co5, near5])
      (by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, five, bas, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        fin_cases v <;> simp [co5, near5] <;> nlinarith [sq_nonneg t])
    rw [add_sub_cancel] at c
    refine le_trans (sub_le_sub_right ?_ _) c
    have s : 0 ≤ ‖p‖ ^ 2 := by positivity
    refine div_le_div_of_nonneg_right ?_ s
    generalize near5 v = i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have I := (int_low3 (bas 0) (bas 1) (bas 2)).sub (integrable_const (μ := dir) (5 * t))
  have := integral_mono_ae I (integrable_leastOn (rays5 t0) _) le
  simp only [Pi.sub_apply] at this
  rw [integral_sub (int_low3 _ _ _) (integrable_const _), basis_mean frame_bas] at this
  simp at this
  linarith

/-- The sum in `ks_sixteen`. -/
noncomputable def holeSum {V : Type} [Fintype V] (x : V → E) : ℕ := ∑ C ∈ oddHoles x, C.sup (mult ((orthGraph x).cliqueFinset 3))

theorem holeSum_ge {V : Type} [Fintype V] {x : V → E} (h : IsKS x ∧ Small x) : 16 ≤ holeSum x := ks_sixteen h.1 h.2

/-- **An instance**: the 31 rays of Conway and Kochen are a small Kochen-Specker system, so `ks_sixteen` applies to them without any hypothesis. -/
theorem ck : ∃ x : Fin 31 → E, IsKS x ∧ Small x ∧ 16 ≤ holeSum x :=
  ⟨_, OddHoles.Examples.ck_small.1, OddHoles.Examples.ck_small.2, holeSum_ge OddHoles.Examples.ck_small⟩

/-- The checker is not trivial: the first choice of the certificate (good on its own small box) is refused on a box around the basis. -/
theorem rejects : ∀ l ∈ [-300000000000000000, -200000000000000000, -100000000000000000, 0, 100000000000000000, 200000000000000000],
    chk cells (.gd l) (match t0 with | .ch _ M _ => M | _ => ⟨0, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩) 0 64 0 64 1024 1024 (-64) 64 0 64 = false := by decide +kernel

end OddCycleMean.Examples
