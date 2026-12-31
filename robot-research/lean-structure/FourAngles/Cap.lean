import FourAngles.Adjoin
import FourAngles.Family
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! # The single-basis test and the cap of 45 degrees (057zzq, section 5) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace FourAngles

/-- For numbers in `[0,1]`: `a² + b² + c² + 2abc ≤ 1` says that the three acute angles add up to at least 180 degrees. -/
theorem angle_form {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (a1 : a ≤ 1) (b1 : b ≤ 1) (c1 : c ≤ 1) :
    a ^ 2 + b ^ 2 + c ^ 2 + 2 * (a * b * c) ≤ 1 ↔ Real.pi ≤ Real.arccos a + Real.arccos b + Real.arccos c := by
  have ha := Real.arccos_nonneg a; have hb := Real.arccos_nonneg b; have hc := Real.arccos_nonneg c
  have ha' := Real.arccos_le_pi_div_two.2 a0; have hb' := Real.arccos_le_pi_div_two.2 b0; have hc' := Real.arccos_le_pi c
  have e1 : Real.pi ≤ Real.arccos a + Real.arccos b + Real.arccos c ↔ Real.pi - Real.arccos c ≤ Real.arccos a + Real.arccos b := by
    constructor <;> intro h <;> linarith
  rw [e1, ← Real.strictAntiOn_cos.le_iff_ge (a := Real.arccos a + Real.arccos b) (b := Real.pi - Real.arccos c) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩, Real.cos_pi_sub, Real.cos_add, Real.cos_arccos (by linarith) a1, Real.cos_arccos (by linarith) b1,
    Real.cos_arccos (by linarith) c1, Real.sin_arccos, Real.sin_arccos, ← Real.sqrt_mul (by nlinarith)]
  have e2 : a * b - √((1 - a ^ 2) * (1 - b ^ 2)) ≤ -c ↔ a * b + c ≤ √((1 - a ^ 2) * (1 - b ^ 2)) := by
    constructor <;> intro h <;> linarith
  have e3 : 0 ≤ (1 - a ^ 2) * (1 - b ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
  rw [e2, Real.le_sqrt (by positivity)]
  · constructor <;> intro h <;> nlinarith
  · exact e3

/-- **The exact single-basis test.**  `A, B, C` the absolute inner products of three unit rays: a base with its three rays at right angles to
`P`, `Q`, `R` exists exactly if `A² + B² + C² + 2ABC ≤ 1`, exactly if the three acute angles add up to at least 180 degrees.
(The text assumes that no two of the rays are orthogonal; not needed.) -/
theorem single_base_test (P Q R : E) (nP : ‖P‖ = 1) (nQ : ‖Q‖ = 1) (nR : ‖R‖ = 1) :
    (Fits P Q R ↔ |⟪P, Q⟫_ℝ| ^ 2 + |⟪P, R⟫_ℝ| ^ 2 + |⟪Q, R⟫_ℝ| ^ 2 + 2 * (|⟪P, Q⟫_ℝ| * |⟪P, R⟫_ℝ| * |⟪Q, R⟫_ℝ|) ≤ 1) ∧
    (Fits P Q R ↔ Real.pi ≤ Real.arccos |⟪P, Q⟫_ℝ| + Real.arccos |⟪P, R⟫_ℝ| + Real.arccos |⟪Q, R⟫_ℝ|) := by
  have h1 : ∀ {a b : E}, ‖a‖ = 1 → ‖b‖ = 1 → |⟪a, b⟫_ℝ| ≤ 1 := fun {a b} ha hb => by
    have := abs_real_inner_le_norm a b; rwa [ha, hb, one_mul] at this
  have T := General.base_fits_abs P Q R nP nQ nR
  rw [abs_mul, abs_mul, ← sq_abs ⟪P, Q⟫_ℝ, ← sq_abs ⟪P, R⟫_ℝ, ← sq_abs ⟪Q, R⟫_ℝ] at T
  exact ⟨T, T.trans (angle_form (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (h1 nP nQ) (h1 nP nR) (h1 nQ nR))⟩

/-! ### Three points on the border of the smallest cap -/

/-- `κ` is the squared distance from the origin to the triangle, the foot inside it.  If `κ ≤ 1/2` then a base fits. -/
theorem triangle {A B C a b c κ : ℝ} (A0 : 0 < A) (B0 : 0 < B) (C0 : 0 < C) (A1 : A < 1) (B1 : B < 1) (C1 : C < 1)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (h : a + b + c = 1) (h1 : a + b * A + c * B = κ) (h2 : a * A + b + c * C = κ)
    (h3 : a * B + b * C + c = κ) (k0 : 0 < κ) (k1 : κ ≤ 1 / 2) (hD : A ^ 2 + B ^ 2 + C ^ 2 - 2 * (A * B * C) ≤ 1) :
    A ^ 2 + B ^ 2 + C ^ 2 + 2 * (A * B * C) ≤ 1 := by
  set D := 1 - (A ^ 2 + B ^ 2 + C ^ 2 - 2 * (A * B * C)) with hD'
  have D0 : 0 ≤ D := by linarith
  have e3 : c * D = κ * ((1 - A) * (1 + A - B - C)) := by
    rw [hD']; linear_combination (A * C - B) * h1 + (A * B - C) * h2 + (1 - A ^ 2) * h3
  have e2 : b * D = κ * ((1 - B) * (1 + B - A - C)) := by
    rw [hD']; linear_combination (B * C - A) * h1 + (1 - B ^ 2) * h2 + (A * B - C) * h3
  have e1 : a * D = κ * ((1 - C) * (1 + C - A - B)) := by
    rw [hD']; linear_combination (1 - C ^ 2) * h1 + (B * C - A) * h2 + (A * C - B) * h3
  have p3 : 0 ≤ 1 + A - B - C := by
    have := mul_nonneg c0 D0; rw [e3] at this
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right this k0) (sub_pos.2 A1)
  have p2 : 0 ≤ 1 + B - A - C := by
    have := mul_nonneg b0 D0; rw [e2] at this
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right this k0) (sub_pos.2 B1)
  have p1 : 0 ≤ 1 + C - A - B := by
    have := mul_nonneg a0 D0; rw [e1] at this
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right this k0) (sub_pos.2 C1)
  have sum : D = κ * ((1 - A) * (1 + A - B - C) + (1 - B) * (1 + B - A - C) + (1 - C) * (1 + C - A - B)) := by
    linear_combination e1 + e2 + e3 - D * h
  have cof : 0 ≤ (1 - A) * (1 + A - B - C) + (1 - B) * (1 + B - A - C) + (1 - C) * (1 + C - A - B) := by
    have := mul_nonneg (sub_nonneg.2 A1.le) p3; have := mul_nonneg (sub_nonneg.2 B1.le) p2; have := mul_nonneg (sub_nonneg.2 C1.le) p1
    linarith
  have key : 4 * (A * B * C) ≤ (A + B + C - 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right k1 cof
    rw [← sum, hD'] at this
    linarith
  rcases le_or_gt (A + B + C) 1 with hs | hs
  · have h1 : A * B * C ≤ A * B := mul_le_of_le_one_right (mul_pos A0 B0).le C1.le
    have h2 : (A + B + C) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hs
    have := mul_pos A0 C0; have := mul_pos B0 C0
    linarith
  · exfalso
    -- `A = (P + p)/2` and so on, with `P + p + q + r = 2`
    have n1 := mul_nonneg p3 p2; have n2 := mul_nonneg p3 p1; have n3 := mul_nonneg p2 p1
    have n4 := mul_nonneg n1 p1
    have P0 : 0 < A + B + C - 1 := by linarith
    have z : (A + B + C - 1) * ((1 + A - B - C) * (1 + B - A - C) + (1 + A - B - C) * (1 + C - A - B) + (1 + B - A - C) * (1 + C - A - B))
        + (1 + A - B - C) * (1 + B - A - C) * (1 + C - A - B) ≤ 0 := by linarith
    have z1 : (1 + A - B - C) * (1 + B - A - C) + (1 + A - B - C) * (1 + C - A - B) + (1 + B - A - C) * (1 + C - A - B) ≤ 0 := by
      by_contra hn
      have := mul_pos P0 (not_le.1 hn); linarith
    have z3 : (1 + A - B - C) * (1 + B - A - C) = 0 := by linarith
    have z4 : (1 + A - B - C) * (1 + C - A - B) = 0 := by linarith
    have z5 : (1 + B - A - C) * (1 + C - A - B) = 0 := by linarith
    rcases mul_eq_zero.1 z3 with g | g <;> rcases mul_eq_zero.1 z4 with g' | g' <;> rcases mul_eq_zero.1 z5 with g'' | g'' <;> linarith

/-- **From triples to the whole set.**  Finitely many unit vectors with positive inner products, no three different ones admitting a base,
lie in one open cap of radius 45 degrees. -/
theorem cap_of_triples {ι : Type*} [Finite ι] [Nonempty ι] {p : ι → E} (n : ∀ i, ‖p i‖ = 1) (pos : ∀ i j, 0 < ⟪p i, p j⟫_ℝ)
    (h3 : ∀ i j k, p i ≠ p j → p i ≠ p k → p j ≠ p k →
      1 < ⟪p i, p j⟫_ℝ ^ 2 + ⟪p i, p k⟫_ℝ ^ 2 + ⟪p j, p k⟫_ℝ ^ 2 + 2 * (⟪p i, p j⟫_ℝ * ⟪p i, p k⟫_ℝ * ⟪p j, p k⟫_ℝ)) :
    ∃ h : E, ‖h‖ = 1 ∧ ∀ i, √2 / 2 < ⟪p i, h⟫_ℝ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let H := convexHull ℝ (Set.range p)
  have ne : H.Nonempty := ⟨p i₀, subset_convexHull _ _ ⟨i₀, rfl⟩⟩
  have cv : Convex ℝ H := convex_convexHull _ _
  have co : IsCompact H := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range p)
  obtain ⟨c, hc, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ne co.isComplete cv 0
  rw [norm_eq_iInf_iff_real_inner_le_zero cv hc] at hmin
  have le : ∀ i, ⟪c, c⟫_ℝ ≤ ⟪p i, c⟫_ℝ := fun i => by
    have := hmin (p i) (subset_convexHull _ _ ⟨i, rfl⟩)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_comm (p i) c] at this; linarith
  have c0 : 0 < ⟪p i₀, c⟫_ℝ := by
    have : H ⊆ {w | 0 < ⟪p i₀, w⟫_ℝ} := convexHull_min (by rintro _ ⟨i, rfl⟩; exact pos _ _)
      (convex_halfSpace_gt (𝕜 := ℝ) (f := fun w => ⟪p i₀, w⟫_ℝ) ⟨inner_add_right _, fun a w => real_inner_smul_right _ _ _⟩ 0)
    exact this hc
  have cn : c ≠ 0 := by rintro rfl; simp at c0
  have k0 : 0 < ⟪c, c⟫_ℝ := real_inner_self_pos.2 cn
  by_cases k1 : ⟪c, c⟫_ℝ ≤ 1 / 2
  swap
  · refine ⟨nz c, norm_nz cn, fun i => ?_⟩
    have nc := norm_pos_iff.2 cn
    rw [real_inner_self_eq_norm_sq] at le k1
    have : ‖c‖ ≤ ⟪p i, nz c⟫_ℝ := by
      rw [nz, real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ nc, ← sq]; exact le i
    refine lt_of_lt_of_le ?_ this
    refine lt_of_pow_lt_pow_left₀ 2 nc.le ?_
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
  exfalso
  obtain ⟨κ, hκ, z, w, hz, ai, w0, w1, hw⟩ := eq_pos_convex_span_of_mem_convexHull hc
  -- all points of the combination lie on the border
  have bd : ∀ i, ⟪z i, c⟫_ℝ = ⟪c, c⟫_ℝ := by
    have l : ∀ i, 0 ≤ w i * (⟪z i, c⟫_ℝ - ⟪c, c⟫_ℝ) := fun i => by
      obtain ⟨j, hj⟩ := hz ⟨i, rfl⟩
      rw [← hj]; exact mul_nonneg (w0 i).le (sub_nonneg.2 (le j))
    have s : ∑ i, w i * (⟪z i, c⟫_ℝ - ⟪c, c⟫_ℝ) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w1, one_mul]
      have := congrArg (fun v => ⟪v, c⟫_ℝ) hw
      simp only [sum_inner, real_inner_smul_left] at this
      rw [this, sub_self]
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => l i).1 s i (Finset.mem_univ i)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (w0 i).ne')
  -- so they are linearly independent
  have li : LinearIndependent ℝ z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have g0 : ∑ i, g i = 0 := by
      have := congrArg (fun v => ⟪v, c⟫_ℝ) hg
      simp only [sum_inner, real_inner_smul_left, bd, inner_zero_left, ← Finset.sum_mul] at this
      exact (mul_eq_zero.1 this).resolve_right k0.ne'
    have := (affineIndependent_iff.1 ai) Finset.univ g g0 (by simpa using hg)
    exact fun i => this i (Finset.mem_univ i)
  have card : Fintype.card κ ≤ 3 := by simpa using li.fintype_card_le_finrank
  have nzz : ∀ i, ‖z i‖ = 1 := fun i => by obtain ⟨j, hj⟩ := hz ⟨i, rfl⟩; rw [← hj]; exact n j
  have posz : ∀ i j, 0 < ⟪z i, z j⟫_ℝ := fun i j => by
    obtain ⟨a, ha⟩ := hz ⟨i, rfl⟩; obtain ⟨b, hb⟩ := hz ⟨j, rfl⟩; rw [← ha, ← hb]; exact pos a b
  have ltz : ∀ i j, i ≠ j → ⟪z i, z j⟫_ℝ < 1 := fun i j hij =>
    (inner_lt_one_iff_real_of_norm_eq_one (nzz i) (nzz j)).2 fun e => hij (li.injective e)
  have eq : ∀ i, ∑ j, w j * ⟪z j, z i⟫_ℝ = ⟪c, c⟫_ℝ := fun i => by
    have := congrArg (fun v => ⟪v, z i⟫_ℝ) hw
    simp only [sum_inner, real_inner_smul_left] at this
    rw [this, real_inner_comm, bd]
  clear hw bd li ai
  generalize hk : ⟪c, c⟫_ℝ = k at *
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card κ = N := ⟨_, rfl⟩
  let e := (Fintype.equivFinOfCardEq hN).symm
  rw [← e.sum_comp] at w1
  have eq' : ∀ i, ∑ j, w (e j) * ⟪z (e j), z (e i)⟫_ℝ = k := fun i => by rw [e.sum_comp (fun j => w j * ⟪z j, z (e i)⟫_ℝ)]; exact eq _
  have ne' : ∀ i j, i ≠ j → e i ≠ e j := fun i j => e.injective.ne
  clear_value e
  have self : ∀ i, ⟪z i, z i⟫_ℝ = 1 := fun i => inner_self_one (nzz i)
  rw [hN] at card
  interval_cases N
  · simp at w1
  · have := eq' 0
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, self] at this w1
    linarith
  · have h0 := eq' 0; have h1 := eq' 1
    rw [Fin.sum_univ_two] at h0 h1 w1
    rw [self] at h0 h1
    rw [real_inner_comm] at h1
    have := posz (e 1) (e 0)
    nlinarith
  · have h0 := eq' 0; have h1 := eq' 1; have h2 := eq' 2
    rw [Fin.sum_univ_three] at h0 h1 h2 w1
    rw [self] at h0 h1 h2
    have g := gram (z (e 0)) (z (e 1)) (z (e 2)) (nzz _) (nzz _) (nzz _)
    rw [real_inner_comm (z (e 0)) (z (e 1)), real_inner_comm (z (e 0)) (z (e 2))] at h0
    rw [real_inner_comm (z (e 1)) (z (e 2))] at h1
    have T := triangle (posz (e 0) (e 1)) (posz (e 0) (e 2)) (posz (e 1) (e 2)) (ltz _ _ (ne' 0 1 (by decide)))
      (ltz _ _ (ne' 0 2 (by decide))) (ltz _ _ (ne' 1 2 (by decide))) (w0 (e 0)).le (w0 (e 1)).le (w0 (e 2)).le w1 (by linarith) (by linarith)
      (by linarith) k0 k1 g
    have nez : ∀ i j, i ≠ j → z i ≠ z j := fun i j hij h => by
      have := ltz i j hij; rw [h, self] at this; exact lt_irrefl _ this
    obtain ⟨a, ha⟩ := hz ⟨e 0, rfl⟩; obtain ⟨b, hb⟩ := hz ⟨e 1, rfl⟩; obtain ⟨d, hd⟩ := hz ⟨e 2, rfl⟩
    have := h3 a b d (by rw [ha, hb]; exact nez _ _ (ne' 0 1 (by decide))) (by rw [ha, hd]; exact nez _ _ (ne' 0 2 (by decide)))
      (by rw [hb, hd]; exact nez _ _ (ne' 1 2 (by decide)))
    rw [ha, hb, hd] at this
    linarith

/-! ### Smallest systems -/

variable {V : Type} [Fintype V] {x : V → E} {S : Set V}

theorem fits_nz {P Q R : E} (h : Fits (nz P) (nz Q) (nz R)) (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) : Fits P Q R := by
  obtain ⟨a, b, c, B, h1, h2, h3⟩ := h
  have k : ∀ {a P : E}, P ≠ 0 → ⟪a, nz P⟫_ℝ = 0 → ⟪a, P⟫_ℝ = 0 := fun hP h => by
    rw [nz, real_inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hP))
  exact ⟨a, b, c, B, k hP h1, k hQ h2, k hR h3⟩

/-- **Every triple of forced ones** `P, Q, R` of `S`: the product of the three inner products is positive and the three acute angles add up to
less than 180 degrees.  At least four rays must lie outside `S`. -/
theorem forced_triple (hx : IsSmallestKS x) (hS : Nat.card S + 4 ≤ Fintype.card V) {P Q R : V} (hP : ForcedOneIn x S P)
    (hQ : ForcedOneIn x S Q) (hR : ForcedOneIn x S R) :
    0 < ⟪x P, x Q⟫_ℝ * ⟪x P, x R⟫_ℝ * ⟪x Q, x R⟫_ℝ ∧
    1 < ⟪nz (x P), nz (x Q)⟫_ℝ ^ 2 + ⟪nz (x P), nz (x R)⟫_ℝ ^ 2 + ⟪nz (x Q), nz (x R)⟫_ℝ ^ 2
      + 2 * |⟪nz (x P), nz (x Q)⟫_ℝ * ⟪nz (x P), nz (x R)⟫_ℝ * ⟪nz (x Q), nz (x R)⟫_ℝ| ∧
    Real.arccos |⟪nz (x P), nz (x Q)⟫_ℝ| + Real.arccos |⟪nz (x P), nz (x R)⟫_ℝ| + Real.arccos |⟪nz (x Q), nz (x R)⟫_ℝ| < Real.pi := by
  have n := hx.ks.ne_zero
  have F : ¬Fits (nz (x P)) (nz (x Q)) (nz (x R)) := fun h => no_fit hx hS hP hQ hR (fits_nz h (n _) (n _) (n _))
  have h1 := F
  rw [General.base_fits_abs _ _ _ (norm_nz (n _)) (norm_nz (n _)) (norm_nz (n _)), not_le] at h1
  have h2 := F
  rw [(single_base_test _ _ _ (norm_nz (n _)) (norm_nz (n _)) (norm_nz (n _))).2, not_le] at h2
  refine ⟨?_, h1, h2⟩
  have h3 : ¬_ := fun h => F (baseFitsAlways _ _ _ (norm_nz (n _)) (norm_nz (n _)) (norm_nz (n _)) h)
  rw [not_le, inner_nz, inner_nz, inner_nz] at h3
  have a := norm_pos_iff.2 (n P); have b := norm_pos_iff.2 (n Q); have c := norm_pos_iff.2 (n R)
  refine pos_of_mul_pos_right (a := (‖x P‖⁻¹ * ‖x Q‖⁻¹ * ‖x R‖⁻¹) ^ 2) ?_ (by positivity)
  refine h3.trans_eq (by ring)

/-- **The cap of 45 degrees.**  In a smallest system let `S` be a set of rays with at least four rays outside it.  All forced ones of `S`
lie in one open cap of radius 45 degrees. -/
theorem forced_cap (hx : IsSmallestKS x) (hS : Nat.card S + 4 ≤ Fintype.card V) :
    ∃ h : E, ‖h‖ = 1 ∧ ∀ v, ForcedOneIn x S v → Real.cos (Real.pi / 4) * ‖x v‖ < |⟪x v, h⟫_ℝ| := by
  classical
  by_cases he : ∃ v₀, ForcedOneIn x S v₀
  swap
  · push Not at he
    obtain ⟨b, hb, -⟩ := exists_perp (0 : E)
    exact ⟨nz b, norm_nz hb, fun v hv => absurd hv (he v)⟩
  obtain ⟨v₀, h₀⟩ := he
  have n := hx.ks.ne_zero
  have T := fun {P Q R : V} (hP : ForcedOneIn x S P) (hQ : ForcedOneIn x S Q) (hR : ForcedOneIn x S R) => forced_triple hx hS hP hQ hR
  have sg : ∀ v, ∃ e : ℝ, |e| = 1 ∧ e * ⟪x v₀, x v⟫_ℝ = |⟪x v₀, x v⟫_ℝ| := fun v => by
    rcases abs_cases ⟪x v₀, x v⟫_ℝ with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, by simp, by rw [h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [h]; ring⟩
  choose e e1 e2 using sg
  let ι := {v // ForcedOneIn x S v}
  let p : ι → E := fun v => e v.1 • nz (x v.1)
  have pi : ∀ i j : ι, ⟪p i, p j⟫_ℝ = e i.1 * e j.1 * ⟪nz (x i.1), nz (x j.1)⟫_ℝ := fun i j => by
    simp only [p, real_inner_smul_left, real_inner_smul_right]; ring
  have pos : ∀ i j : ι, 0 < ⟪p i, p j⟫_ℝ := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩
    have t := (T h₀ hv hw).1
    have a := norm_pos_iff.2 (n v); have b := norm_pos_iff.2 (n w)
    rw [pi, inner_nz]
    have nv : ⟪x v₀, x v⟫_ℝ ≠ 0 := by intro h; rw [h] at t; simp at t
    have nw : ⟪x v₀, x w⟫_ℝ ≠ 0 := by intro h; rw [h] at t; simp at t
    have h1 := abs_pos.2 nv; have h2 := abs_pos.2 nw
    have h3 := mul_pos (mul_pos h1 h2) t
    rw [← e2, ← e2] at h3
    have h4 : 0 < e v * e w * ⟪x v, x w⟫_ℝ := by
      refine pos_of_mul_pos_left (b := (⟪x v₀, x v⟫_ℝ * ⟪x v₀, x w⟫_ℝ) ^ 2) (h3.trans_eq (by ring)) (by positivity)
    have := mul_pos (mul_pos (inv_pos.2 a) (inv_pos.2 b)) h4
    exact this.trans_eq (by ring)
  have : Nonempty ι := ⟨⟨v₀, h₀⟩⟩
  obtain ⟨h, hh, H⟩ := cap_of_triples (p := p) (fun i => by
    simp only [p]; rw [norm_smul, Real.norm_eq_abs, e1, norm_nz (n _), one_mul]) pos (fun i j k _ _ _ => by
      have t := (T i.2 j.2 k.2).2.1
      have ab : ∀ i j : ι, |⟪nz (x i.1), nz (x j.1)⟫_ℝ| = ⟪p i, p j⟫_ℝ := fun i j => by
        rw [← abs_of_pos (pos i j), pi, abs_mul, abs_mul, e1, e1, one_mul, one_mul]
      rw [abs_mul, abs_mul, ← sq_abs, ← sq_abs ⟪nz (x i.1), nz (x k.1)⟫_ℝ, ← sq_abs ⟪nz (x j.1), nz (x k.1)⟫_ℝ, ab, ab, ab] at t
      exact t)
  refine ⟨h, hh, fun v hv => ?_⟩
  have := H ⟨v, hv⟩
  have a := norm_pos_iff.2 (n v)
  simp only [p, nz, real_inner_smul_left] at this
  rw [Real.cos_pi_div_four]
  have h5 : e v * (‖x v‖⁻¹ * ⟪x v, h⟫_ℝ) ≤ ‖x v‖⁻¹ * |⟪x v, h⟫_ℝ| := by
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, e1, one_mul, abs_mul, abs_of_pos (inv_pos.2 a)]
  have h6 := this.trans_le h5
  rwa [inv_mul_eq_div, lt_div_iff₀ a] at h6

end FourAngles
