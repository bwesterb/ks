import LensEstimate.Jensen
import LensEstimate.Rotation
import LensEstimate.Statement

/-!
# Section 1: four caps per base, and the lens lemma for any radius

`KF r a`: within the angle `ρ`, `r = sin ρ`, of one of the four body diagonals of the frame `a`: `∑ |p · aᵢ| > √3 cos ρ |p|`.
`lens_trace`: two frames whose matrix has the trace `1 + 2c`, `c ≥ 0`, `det = 1`: with `z = sin(T/2)`, `C = cos(T/2)`
`(4 r² C/π) Φ(√(2/3) cot ρ · z/C) ≤ Pr[KF r a ∩ KF r b]`.
`lens_of_numbers`: from this and an inequality for one real variable, `max 0 (G - g(R)) ≤ L Pr[...]` for any two frames, `G ≤ 35/16`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open TriangleRules

namespace LensEstimate
open PatternRule (dir)
open Turns (Orth)

lemma gg_eq (R : Mat) : gg R = gJ R := by unfold gg gJ TurnsHarmonic.JJ; ring

/-- The transition matrix. -/
noncomputable def trs (a b : Fin 3 → E) : Mat := fun i j => ⟪a i, b j⟫_ℝ

/-- The signs of the four body diagonals. -/
def sg : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]]

/-- The four body diagonals. -/
noncomputable def dg (a : Fin 3 → E) (k : Fin 4) : E := (√3)⁻¹ • ∑ i, sg k i • a i

lemma sg_sq (k : Fin 4) (i : Fin 3) : sg k i = 1 ∨ sg k i = -1 := by
  fin_cases k <;> fin_cases i <;> simp [sg]

lemma s3 : (√3)⁻¹ * (√3)⁻¹ = (1 / 3 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

variable {a b : Fin 3 → E}

lemma on_inner (h : Orthonormal ℝ a) (i j : Fin 3) : ⟪a i, a j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 h i j

lemma parseval (h : Orthonormal ℝ a) (u w : E) : ⟪u, w⟫_ℝ = ∑ i, ⟪u, a i⟫_ℝ * ⟪w, a i⟫_ℝ := by
  rw [Fin.sum_univ_three]
  exact StarBases.norm_sq_frame (h.1 0) (h.1 1) (h.1 2) (h.2 (by decide)) (h.2 (by decide)) (h.2 (by decide)) u w

lemma parseval_sq (h : Orthonormal ℝ a) (p : E) : ‖p‖ ^ 2 = ⟪p, a 0⟫_ℝ ^ 2 + ⟪p, a 1⟫_ℝ ^ 2 + ⟪p, a 2⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, parseval h p p, Fin.sum_univ_three]; ring

lemma trs_orth (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) : Orth (trs a b) := by
  rw [Orth, Matrix.mem_orthogonalGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← on_inner ha i j, parseval hb (a i) (a j)]
  rfl

lemma dg_inner (p : E) (k : Fin 4) : ⟪p, dg a k⟫_ℝ = (√3)⁻¹ * (sg k 0 * ⟪p, a 0⟫_ℝ + sg k 1 * ⟪p, a 1⟫_ℝ + sg k 2 * ⟪p, a 2⟫_ℝ) := by
  unfold dg
  rw [real_inner_smul_right, Fin.sum_univ_three, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]

lemma dg_sq (p : E) (k : Fin 4) : ⟪p, dg a k⟫_ℝ ^ 2 = (sg k 0 * ⟪p, a 0⟫_ℝ + sg k 1 * ⟪p, a 1⟫_ℝ + sg k 2 * ⟪p, a 2⟫_ℝ) ^ 2 / 3 := by
  rw [dg_inner, mul_pow, pow_two (√3)⁻¹, s3]; ring

lemma dg_cross (k : Fin 4) : ⟪dg a k, dg b k⟫_ℝ = (sg k 0 * (trs a b 0 0 * sg k 0 + trs a b 0 1 * sg k 1 + trs a b 0 2 * sg k 2) +
    sg k 1 * (trs a b 1 0 * sg k 0 + trs a b 1 1 * sg k 1 + trs a b 1 2 * sg k 2) +
    sg k 2 * (trs a b 2 0 * sg k 0 + trs a b 2 1 * sg k 1 + trs a b 2 2 * sg k 2)) / 3 := by
  have e : ∀ v : E, ⟪dg a k, v⟫_ℝ = (√3)⁻¹ * (sg k 0 * ⟪a 0, v⟫_ℝ + sg k 1 * ⟪a 1, v⟫_ℝ + sg k 2 * ⟪a 2, v⟫_ℝ) := fun v => by
    rw [real_inner_comm, dg_inner, real_inner_comm v (a 0), real_inner_comm v (a 1), real_inner_comm v (a 2)]
  rw [dg_inner, e, e, e]
  unfold trs
  linear_combination (sg k 0 * (⟪a 0, b 0⟫_ℝ * sg k 0 + ⟪a 0, b 1⟫_ℝ * sg k 1 + ⟪a 0, b 2⟫_ℝ * sg k 2) +
    sg k 1 * (⟪a 1, b 0⟫_ℝ * sg k 0 + ⟪a 1, b 1⟫_ℝ * sg k 1 + ⟪a 1, b 2⟫_ℝ * sg k 2) +
    sg k 2 * (⟪a 2, b 0⟫_ℝ * sg k 0 + ⟪a 2, b 1⟫_ℝ * sg k 1 + ⟪a 2, b 2⟫_ℝ * sg k 2)) * s3

lemma sgs (k : Fin 4) (i : Fin 3) : sg k i ^ 2 = 1 := by rcases sg_sq k i with h | h <;> rw [h] <;> norm_num

lemma dg_norm (h : Orthonormal ℝ a) (k : Fin 4) : ‖dg a k‖ = 1 := by
  have : ‖dg a k‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, dg_cross]
    unfold trs
    simp only [on_inner h]
    have h0 := sgs k 0; have h1 := sgs k 1; have h2 := sgs k 2
    norm_num
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [this]; norm_num)

/-- The cap round a body diagonal is a part of `KF`. -/
lemma cap_sub (r : ℝ) (k : Fin 4) : capR r (dg a k) ⊆ KF r a := by
  intro p hp
  have hp : (1 - r ^ 2) * ‖p‖ ^ 2 < ⟪p, dg a k⟫_ℝ ^ 2 := hp
  rw [dg_sq] at hp
  show 3 * (1 - r ^ 2) * ‖p‖ ^ 2 < (∑ i, |⟪p, a i⟫_ℝ|) ^ 2
  have : (sg k 0 * ⟪p, a 0⟫_ℝ + sg k 1 * ⟪p, a 1⟫_ℝ + sg k 2 * ⟪p, a 2⟫_ℝ) ^ 2 ≤ (∑ i, |⟪p, a i⟫_ℝ|) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg ⟪p, a i⟫_ℝ), Fin.sum_univ_three]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    have e : ∀ i, |sg k i| = 1 := fun i => by rcases sg_sq k i with h | h <;> rw [h] <;> norm_num
    rw [abs_mul, abs_mul, abs_mul, e, e, e]; ring
  linarith

/-- `KF` is the union of the four caps. -/
theorem KF_eq (r : ℝ) (a : Fin 3 → E) : KF r a = ⋃ k, capR r (dg a k) := by
  refine Subset.antisymm (fun p hp => ?_) (iUnion_subset fun k => cap_sub r k)
  have hp : 3 * (1 - r ^ 2) * ‖p‖ ^ 2 < (∑ i, |⟪p, a i⟫_ℝ|) ^ 2 := hp
  rw [Fin.sum_univ_three] at hp
  have ex : ∃ k, (|⟪p, a 0⟫_ℝ| + |⟪p, a 1⟫_ℝ| + |⟪p, a 2⟫_ℝ|) ^ 2 = (sg k 0 * ⟪p, a 0⟫_ℝ + sg k 1 * ⟪p, a 1⟫_ℝ + sg k 2 * ⟪p, a 2⟫_ℝ) ^ 2 := by
    rcases abs_cases ⟪p, a 0⟫_ℝ with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rcases abs_cases ⟪p, a 1⟫_ℝ with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases abs_cases ⟪p, a 2⟫_ℝ with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h0, h1, h2]
    · exact ⟨0, by simp [sg]⟩
    · exact ⟨1, by simp [sg]⟩
    · exact ⟨2, by simp [sg]⟩
    · exact ⟨3, by simp [sg]⟩
    · exact ⟨3, by simp [sg]; ring⟩
    · exact ⟨2, by simp [sg]; ring⟩
    · exact ⟨1, by simp [sg]; ring⟩
    · exact ⟨0, by simp [sg]; ring⟩
  obtain ⟨k, hk⟩ := ex
  refine mem_iUnion.2 ⟨k, ?_⟩
  show (1 - r ^ 2) * ‖p‖ ^ 2 < ⟪p, dg a k⟫_ℝ ^ 2
  rw [dg_sq, ← hk]; linarith

lemma measurable_KF (r : ℝ) (a : Fin 3 → E) : MeasurableSet (KF r a) := by
  rw [KF_eq]; exact MeasurableSet.iUnion fun k => measurable_capR _ _

/-- "The caps are disjoint even projectively", for `sin² ρ ≤ 1/3`. -/
lemma caps_disjoint (h : Orthonormal ℝ a) {r : ℝ} (hr : r ^ 2 ≤ 1 / 3) {k l : Fin 4} (hkl : k ≠ l) :
    Disjoint (capR r (dg a k)) (capR r (dg a l)) := by
  rw [Set.disjoint_left]
  intro p hk hl
  have hk : (1 - r ^ 2) * ‖p‖ ^ 2 < ⟪p, dg a k⟫_ℝ ^ 2 := hk
  have hl : (1 - r ^ 2) * ‖p‖ ^ 2 < ⟪p, dg a l⟫_ℝ ^ 2 := hl
  have n : 2 / 3 * ‖p‖ ^ 2 ≤ (1 - r ^ 2) * ‖p‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [dg_sq] at hk hl
  rw [parseval_sq h] at hk hl n
  have hk := n.trans_lt hk
  have hl := n.trans_lt hl
  generalize ⟪p, a 0⟫_ℝ = x at *
  generalize ⟪p, a 1⟫_ℝ = y at *
  generalize ⟪p, a 2⟫_ℝ = z at *
  -- two signs differ: `(s + t)²`, `(s - t)² > s² + 2 t²`
  have core : ∀ x y z : ℝ, 2 / 3 * (x ^ 2 + y ^ 2 + z ^ 2) < (x + y + z) ^ 2 / 3 → 2 / 3 * (x ^ 2 + y ^ 2 + z ^ 2) < (x + y - z) ^ 2 / 3 → False := by
    intro x y z h1 h2
    nlinarith [sq_nonneg (x - y), sq_nonneg z, sq_nonneg (x + y)]
  fin_cases k <;> fin_cases l <;> simp [sg] at hkl hk hl
  · exact core x y z (by linarith) (by linarith)
  · exact core x z y (by linarith) (by linarith)
  · exact core y z x (by linarith) (by linarith)
  · exact core x y z (by linarith) (by linarith)
  · exact core y (-z) x (by linarith) (by linarith)
  · exact core x (-z) y (by linarith) (by linarith)
  · exact core x z y (by linarith) (by linarith)
  · exact core y (-z) x (by linarith) (by linarith)
  · exact core x (-y) z (by linarith) (by linarith)
  · exact core y z x (by linarith) (by linarith)
  · exact core x (-z) y (by linarith) (by linarith)
  · exact core x (-y) z (by linarith) (by linarith)

/-- **The lenses of two frames**, any radius with `sin² ρ ≤ 1/3`: `t = 1 + 2c` the trace of the matrix, a rotation, `c ≥ 0`. -/
theorem lens_trace (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hd : (trs a b).det = 1) {c : ℝ}
    (hc : trs a b 0 0 + trs a b 1 1 + trs a b 2 2 = 1 + 2 * c) (c0 : 0 ≤ c) {r : ℝ} (r0 : 0 < r) (hr : r ^ 2 ≤ 1 / 3) :
    4 * r ^ 2 * √((1 + c) / 2) / Real.pi * Phi (√(2 / 3) * (√(1 - r ^ 2) / r) * (√((1 - c) / 2) / √((1 + c) / 2))) ≤
      dir.real (KF r a ∩ KF r b) := by
  have hπ := Real.pi_pos
  have r1 : r ≤ 1 := by nlinarith
  have hO := trs_orth ha hb
  have q := quad_ge hO hd (by linarith)
  rw [hc] at q
  have c1 : c ≤ 1 := by
    have h0 := entry_le hO 0 0; have h1 := entry_le hO 1 1; have h2 := entry_le hO 2 2
    linarith
  let i : Fin 4 → ℝ := fun k => ⟪dg a k, dg b k⟫_ℝ
  have ic : ∀ k, c ≤ i k := by
    intro k
    have := q (sg k 0) (sg k 1) (sg k 2)
    rw [sgs, sgs, sgs] at this
    show c ≤ ⟪dg a k, dg b k⟫_ℝ
    rw [dg_cross]; linarith
  have i1 : ∀ k, i k ≤ 1 := fun k => by
    have := real_inner_le_norm (dg a k) (dg b k); rwa [dg_norm ha, dg_norm hb, one_mul] at this
  have isum : ∑ k, i k = 4 * (1 + 2 * c) / 3 := by
    simp only [i, dg_cross]
    rw [← hc]
    simp [Fin.sum_univ_four, sg]; ring
  -- the union of the four lenses
  have un : ∑ k, dir.real (capR r (dg a k) ∩ capR r (dg b k)) ≤ dir.real (KF r a ∩ KF r b) := by
    rw [← measureReal_iUnion_fintype (fun k l hkl => (caps_disjoint ha hr hkl).mono inter_subset_left inter_subset_left)
      fun k => (measurable_capR _ _).inter (measurable_capR _ _)]
    exact measureReal_mono (iUnion_subset fun k => inter_subset_inter (cap_sub r k) (cap_sub r k))
  refine le_trans ?_ un
  have Cp : 0 < √((1 + c) / 2) := Real.sqrt_pos.2 (by linarith)
  set C := √((1 + c) / 2) with hC
  set K := √(1 - r ^ 2) / r with hK
  have K0 : 0 ≤ K := by positivity
  let S : Fin 4 → ℝ := fun k => √((1 - i k) / 2)
  have S0 : ∀ k, 0 ≤ S k := fun k => Real.sqrt_nonneg _
  have S2 : ∀ k, S k ^ 2 = (1 - i k) / 2 := fun k => Real.sq_sqrt (by have := i1 k; linarith)
  -- each lens
  have each : ∀ k, r ^ 2 * C / Real.pi * Phi (K * (S k / C)) ≤ dir.real (capR r (dg a k) ∩ capR r (dg b k)) := by
    intro k
    refine le_trans ?_ (overlap_ge (dg_norm ha k) (dg_norm hb k) (c0.trans (ic k)) r0 r1)
    have CC : C ≤ √((1 + i k) / 2) := Real.sqrt_le_sqrt (by have := ic k; linarith)
    have m : K * (S k / √((1 + i k) / 2)) ≤ K * (S k / C) := by have := S0 k; gcongr
    calc r ^ 2 * C / Real.pi * Phi (K * (S k / C)) ≤ r ^ 2 * √((1 + i k) / 2) / Real.pi * Phi (K * (S k / √((1 + i k) / 2))) :=
          mul_le_mul (by gcongr) (Phi_anti m) (Phi_nonneg _) (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => each k)
  rw [← Finset.mul_sum]
  -- the mean of the four arguments
  have z2 := Real.sq_sqrt (by linarith : 0 ≤ (1 - c) / 2)
  have z0 := Real.sqrt_nonneg ((1 - c) / 2)
  set z := √((1 - c) / 2) with hz
  have t2 : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have t0 := Real.sqrt_nonneg (2 / 3 : ℝ)
  have mean : ∑ k, S k ≤ 4 * (√(2 / 3) * z) := by
    have h1 : (∑ k, S k) ^ 2 ≤ 4 * ∑ k, S k ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := S)
      simpa using this
    have h2 : ∑ k, S k ^ 2 = 4 * (√(2 / 3) * z) ^ 2 := by
      simp only [S2]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, isum, mul_pow, t2, z2]; simp; ring
    rw [h2] at h1
    exact le_of_sq_le_sq (by linarith) (by positivity)
  have J := jensen Finset.univ (fun _ : Fin 4 => (1:ℝ)) (fun k => K * (S k / C)) (fun _ _ => zero_le_one)
    (fun k _ => by have := S0 k; positivity) (u := √(2 / 3) * K * (z / C)) (by positivity) (by
      simp only [one_mul]
      rw [← Finset.mul_sum, ← Finset.sum_div]
      have : K * ((∑ k, S k) / C) ≤ K * (4 * (√(2 / 3) * z) / C) := by gcongr
      refine this.trans (le_of_eq ?_)
      simp; ring)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at J
  have := mul_le_mul_of_nonneg_left J (by positivity : 0 ≤ r ^ 2 * C / Real.pi)
  refine le_trans (le_of_eq ?_) this
  push_cast; ring

/-! ### Any two frames -/

/-- The inequality in one variable `z = sin(T/2)`, for the factor `L`, the radius `r = sin ρ` and the level `G`. -/
def LensNumbers (L r G : ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ z → z < 1 / 2 → G ≤ 70 * z ^ 2 * (1 - z ^ 2) * (1 - 2 * z ^ 2) ^ 2 +
    L * (4 * r ^ 2 * √(1 - z ^ 2) / Real.pi * Phi (√(2 / 3) * (√(1 - r ^ 2) / r) * (z / √(1 - z ^ 2))))

/-- Signs and a permutation of the vectors of the second frame. -/
lemma normal_frame (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (hg : gg (trs a b) < 35 / 16) : ∃ b' : Fin 3 → E, Orthonormal ℝ b' ∧
    (∀ r, KF r b' = KF r b) ∧ gg (trs a b') = gg (trs a b) ∧ 2 < trs a b' 0 0 + trs a b' 1 1 + trs a b' 2 2 := by
  obtain ⟨π, hπ⟩ := diagonalise (trs_orth ha hb) hg
  let e : Fin 3 → ℝ := fun i => if 0 ≤ trs a b i (π i) then 1 else -1
  have he : ∀ i, |e i| = 1 := fun i => by simp only [e]; split_ifs <;> norm_num
  have hd : ∀ i, 7 / 10 < e i * trs a b i (π i) := by
    intro i
    have h1 := hπ i
    have : e i * trs a b i (π i) = |trs a b i (π i)| := by
      simp only [e]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (not_le.1 h)]; ring
    rw [this]
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg (trs a b i (π i))]
  have tr : ∀ i j, trs a (fun i => e i • b (π i)) i j = e j * trs a b i (π j) := fun i j => real_inner_smul_right _ _ _
  refine ⟨fun i => e i • b (π i), ⟨fun i => ?_, fun i j hij => ?_⟩, fun r => ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, he, hb.1, one_mul]
  · show ⟪e i • b (π i), e j • b (π j)⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, hb.2 (π.injective.ne hij)]; simp
  · ext p
    show 3 * (1 - r ^ 2) * ‖p‖ ^ 2 < (∑ i, |⟪p, e i • b (π i)⟫_ℝ|) ^ 2 ↔ 3 * (1 - r ^ 2) * ‖p‖ ^ 2 < (∑ i, |⟪p, b i⟫_ℝ|) ^ 2
    rw [← Equiv.sum_comp π fun i => |⟪p, b i⟫_ℝ|]
    simp only [real_inner_smul_right, abs_mul, he, one_mul]
  · have : TurnsHarmonic.quart (trs a fun i => e i • b (π i)) = TurnsHarmonic.quart (trs a b) := by
      unfold TurnsHarmonic.quart
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp π fun j => trs a b i j ^ 4]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tr, mul_pow, show e j ^ 4 = 1 by rw [← (by decide : Even 4).pow_abs, he, one_pow], one_mul]
    unfold gg; rw [this]
  · have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
    simp only [tr]; linarith

/-- **The lens lemma from the inequality in one variable**: any factor `L ≥ 0`, any radius with `sin² ρ ≤ 1/3`, any level `G ≤ 35/16`. -/
theorem lens_of_numbers {L r G : ℝ} (L0 : 0 ≤ L) (r0 : 0 < r) (hr : r ^ 2 ≤ 1 / 3) (hG : G ≤ 35 / 16) (hN : LensNumbers L r G)
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) : max 0 (G - gg (trs a b)) ≤ L * dir.real (KF r a ∩ KF r b) := by
  have m0 : 0 ≤ L * dir.real (KF r a ∩ KF r b) := mul_nonneg L0 measureReal_nonneg
  refine max_le m0 ?_
  rcases le_or_gt G (gg (trs a b)) with h | h
  · linarith
  obtain ⟨b', hb', hK, hg, ht⟩ := normal_frame ha hb (h.trans_le hG)
  rw [← hK, ← hg]
  have hO := trs_orth ha hb'
  have hd := det_of_trace hO (by linarith)
  obtain ⟨c, hc⟩ : ∃ c, c = (trs a b' 0 0 + trs a b' 1 1 + trs a b' 2 2 - 1) / 2 := ⟨_, rfl⟩
  have hc' : trs a b' 0 0 + trs a b' 1 1 + trs a b' 2 2 = 1 + 2 * c := by linarith
  have c2 : 1 / 2 < c := by linarith
  have c1 : c ≤ 1 := by
    have h0 := entry_le hO 0 0; have h1 := entry_le hO 1 1; have h2 := entry_le hO 2 2
    linarith
  have l := lens_trace ha hb' hd hc' (by linarith) r0 hr
  have g := gg_ge hO hd hc' (by linarith)
  have z2 := Real.sq_sqrt (by linarith : 0 ≤ (1 - c) / 2)
  have z0 := Real.sqrt_nonneg ((1 - c) / 2)
  have n := hN √((1 - c) / 2) z0 (by nlinarith)
  rw [z2, show 1 - (1 - c) / 2 = (1 + c) / 2 by ring] at n
  have := mul_le_mul_of_nonneg_left l L0
  have e : 70 * ((1 - c) / 2) * ((1 + c) / 2) * (1 - 2 * ((1 - c) / 2)) ^ 2 = 35 / 2 * (c ^ 2 * (1 - c ^ 2)) := by ring
  rw [e] at n
  linarith

end LensEstimate
