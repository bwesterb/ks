import Dodecahedral.Pentagon

/-!
# Exactly two labelled placements (057zzal, section 4)

READ THIS.  `unique`: every placement of the arrangement, further right angles allowed, is the one of section 1 after a rotation, with the labels of the text or the antipodal ones.  `twoClasses`: the two are
not congruent with their labels.
The first base has rays `rr i`; the base next to it at `rr i` has the ray `cr i`.  The sign of `inv u`, a product of six dots, separates the two classes (this replaces the count of eight choices modulo four
sign changes); `congruent`: equal signs give one isometry, and the other rays follow one after the other as common normals.
-/

open scoped InnerProductSpace
open TriangleRules
open EvenBases.Dodecahedron

-- this linter evaluates the bases, which takes minutes
set_option linter.constructorNameAsVariable false

namespace Dodecahedral

/-- The rays of the first base; for each the two others; a ray of the next base; where they are in the cyclic lists. -/
def rr : Fin 3 → Fin 30 := ![0, 1, 10]
def ar : Fin 3 → Fin 30 := ![1, 0, 0]
def br : Fin 3 → Fin 30 := ![10, 10, 1]
def cr : Fin 3 → Fin 30 := ![2, 3, 12]
def at1 : Fin 3 → Fin 12 := ![0, 0, 2]
def at2 : Fin 3 → Fin 5 := ![0, 1, 1]

theorem patch_ok : ∀ i, J (rr i) (ar i) ∧ J (rr i) (br i) ∧ J (ar i) (br i) ∧ J (rr i) (cr i) ∧ cyc (at1 i) (at2 i) = rr i ∧
    (cyc (at1 i) (at2 i + 4) = ar i ∧ cyc (at1 i) (at2 i + 1) = cr i ∨ cyc (at1 i) (at2 i + 4) = cr i ∧ cyc (at1 i) (at2 i + 1) = ar i) := by decide +kernel
theorem first_ok : ∀ i j, i ≠ j → J (rr i) (rr j) := by decide +kernel

/-- The product of two dots at one ray of the first base. -/
noncomputable def tt (u : Fin 30 → E) (i : Fin 3) : ℝ := ⟪u (ar i), u (cr i)⟫_ℝ * ⟪u (br i), u (cr i)⟫_ℝ
/-- **The invariant** of the class. -/
noncomputable def inv (u : Fin 30 → E) : ℝ := tt u 0 * tt u 1 * tt u 2

section
variable {u : Fin 30 → E} (h : Un u)
include h

theorem Un.dots (i : Fin 3) : ⟪u (ar i), u (cr i)⟫_ℝ ^ 2 = (3 - √5) / 2 ∧ ⟪u (br i), u (cr i)⟫_ℝ ^ 2 = 1 - (3 - √5) / 2 ∧
    u (cr i) = ⟪u (ar i), u (cr i)⟫_ℝ • u (ar i) + ⟪u (br i), u (cr i)⟫_ℝ • u (br i) := by
  obtain ⟨j1, j2, j3, j4, e, c⟩ := patch_ok i
  have a : ⟪u (ar i), u (cr i)⟫_ℝ ^ 2 = (3 - √5) / 2 := by
    rw [← h.forced (rr i), ← e, ← h.corner]
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rw [c1, c2]
    rw [real_inner_comm]
  have p := split (h.one _) (h.one _) (h.one _) (h.orth _ _ j1) (h.orth _ _ j2) (h.orth _ _ j3) (u (cr i)) (u (cr i))
  have q := expand (h.one _) (h.one _) (h.one _) (h.orth _ _ j1) (h.orth _ _ j2) (h.orth _ _ j3) (u (cr i))
  rw [h.one, h.orth _ _ j4] at p
  rw [h.orth _ _ j4, zero_smul, zero_add] at q
  exact ⟨a, by linear_combination -p - a, q⟩

theorem gamma : 0 < (3 - √5) / 2 ∧ (3 - √5) / 2 < 1 := by have := h.forced 0; have := h.between 0; constructor <;> linarith

theorem Un.tt_sq (i : Fin 3) : tt u i ^ 2 = (3 - √5) / 2 * (1 - (3 - √5) / 2) := by
  obtain ⟨a, b, -⟩ := h.dots i; rw [tt, mul_pow, a, b]

theorem Un.tt_ne (i : Fin 3) : tt u i ≠ 0 := fun e => by
  have := h.tt_sq i; have g := gamma h
  rw [e] at this; have := mul_pos g.1 (sub_pos.2 g.2); linarith

theorem Un.inv_ne : inv u ≠ 0 := mul_ne_zero (mul_ne_zero (h.tt_ne 0) (h.tt_ne 1)) (h.tt_ne 2)

theorem Un.onb (s : Fin 3 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) : ∃ B : OrthonormalBasis (Fin 3) ℝ E, ∀ i, B i = s i • u (rr i) := by
  have on : Orthonormal ℝ fun i => s i • u (rr i) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [real_inner_smul_left, real_inner_smul_right]
    split_ifs with ij
    · subst ij; rw [h.one]; rcases hs i with e | e <;> rw [e] <;> norm_num
    · rw [h.orth _ _ (first_ok i j ij)]; ring
  exact ⟨(basisOfOrthonormalOfCardEqFinrank on (by simp)).toOrthonormalBasis (by simpa using on), fun i => by simp⟩
end

theorem others : ∀ i : Fin 3, ∃ j k, rr j = ar i ∧ rr k = br i ∧ (i = 0 ∧ j = 1 ∧ k = 2 ∨ i = 1 ∧ j = 0 ∧ k = 2 ∨ i = 2 ∧ j = 0 ∧ k = 1) := by decide +kernel

/-- Two sides with equal squares and products that agree up to the signs of the frame. -/
theorem side {α β α' β' s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (a : α ^ 2 = α' ^ 2) (p : α * β = s * t * (α' * β')) (n : α' ≠ 0) : ∃ ε : ℝ, ε ≠ 0 ∧ α = ε * (α' * s) ∧ β = ε * (β' * t) := by
  have s1 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have t1 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  have s0 : s ≠ 0 := by rintro rfl; norm_num at s1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 a with e | e
  · refine ⟨s, s0, by rw [e]; linear_combination -α' * s1, mul_left_cancel₀ n ?_⟩
    rw [e] at p; linear_combination p
  · refine ⟨-s, neg_ne_zero.2 s0, by rw [e]; linear_combination α' * s1, mul_left_cancel₀ n ?_⟩
    rw [e] at p; linear_combination -p

/-- **Equal signs give one isometry.** -/
theorem congruent {u y : Fin 30 → E} (hu : Un u) (hy : Un y) (pos : 0 < inv u * inv y) : ∃ g : E ≃ₗᵢ[ℝ] E, ∀ v, ∃ r : ℝ, r ≠ 0 ∧ u v = r • g (y v) := by
  have sg : ∀ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ tt u i = s * tt y i := fun i => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hu.tt_sq i).trans (hy.tt_sq i).symm) with e | e
    · exact ⟨1, Or.inl rfl, by rw [e, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [e]; ring⟩
  choose s hs st using sg
  have prod : s 0 * s 1 * s 2 = 1 := by
    have e : inv u * inv y = s 0 * s 1 * s 2 * inv y ^ 2 := by rw [inv, inv, st, st, st]; ring
    rw [e] at pos
    have q : 0 < s 0 * s 1 * s 2 := pos_of_mul_pos_left pos (sq_nonneg _)
    rcases hs 0 with a | a <;> rcases hs 1 with b | b <;> rcases hs 2 with c | c <;> rw [a, b, c] at q ⊢ <;> first | (norm_num; done) | (exfalso; norm_num at q; done)
  have two : ∀ i j k : Fin 3, (i = 0 ∧ j = 1 ∧ k = 2 ∨ i = 1 ∧ j = 0 ∧ k = 2 ∨ i = 2 ∧ j = 0 ∧ k = 1) → s i = s j * s k := fun i j k c => by
    have sq : ∀ i, s i * s i = 1 := fun i => by rcases hs i with e | e <;> rw [e] <;> norm_num
    rcases c with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · linear_combination s 1 * s 2 * sq 0 - s 0 * prod
    · linear_combination s 0 * s 2 * sq 1 - s 1 * prod
    · linear_combination s 0 * s 1 * sq 2 - s 2 * prod
  obtain ⟨B, hB⟩ := hu.onb s hs
  obtain ⟨D, hD⟩ := hy.onb (fun _ => 1) fun _ => Or.inl rfl
  let g : E ≃ₗᵢ[ℝ] E := D.equiv B (Equiv.refl _)
  have hg : ∀ i, g (y (rr i)) = s i • u (rr i) := fun i => by
    have : g (D i) = B i := by simp [g]
    rwa [hD, one_smul, hB] at this
  refine ⟨g, ?_⟩
  let K : Fin 30 → Prop := fun v => ∃ r : ℝ, r ≠ 0 ∧ u v = r • g (y v)
  have face0 : ∀ i, K (rr i) := fun i => by
    have s0 : s i ≠ 0 := by rcases hs i with e | e <;> rw [e] <;> norm_num
    exact ⟨(s i)⁻¹, inv_ne_zero s0, by rw [hg, smul_smul, inv_mul_cancel₀ s0, one_smul]⟩
  have patch : ∀ i, K (cr i) := fun i => by
    obtain ⟨a1, -, e1⟩ := hu.dots i
    obtain ⟨a2, -, e2⟩ := hy.dots i
    obtain ⟨j, k, hj, hk, c⟩ := others i
    have p := st i
    rw [tt, tt, two i j k c] at p
    have n : ⟪y (ar i), y (cr i)⟫_ℝ ≠ 0 := left_ne_zero_of_mul (hy.tt_ne i)
    obtain ⟨ε, ε0, h1, h2⟩ := side (hs j) (hs k) (a1.trans a2.symm) p n
    refine ⟨ε, ε0, ?_⟩
    have e3 : g (y (cr i)) = ⟪y (ar i), y (cr i)⟫_ℝ • (s j • u (ar i)) + ⟪y (br i), y (cr i)⟫_ℝ • (s k • u (br i)) := by
      rw [← hj, ← hk, ← hg, ← hg, hj, hk]
      conv_lhs => rw [e2]
      rw [map_add, map_smul, map_smul]
    rw [e3]; refine e1.trans ?_; rw [h1, h2]; module
  have step : ∀ w a b, J w a → J w b → a ≠ b → K a → K b → K w := fun w a b ja jb ab ⟨r, r0, ha⟩ ⟨t, t0, hb⟩ => by
    have o : ∀ v (r : ℝ), J w v → u v = r • g (y v) → ⟪g (y w), u v⟫_ℝ = 0 := fun v r j e => by
      rw [e, real_inner_smul_right, LinearIsometryEquiv.inner_map_map, hy.orth _ _ j, mul_zero]
    have gn : g (y w) ≠ 0 := fun e => hy.ne w (g.map_eq_zero_iff.1 e)
    obtain ⟨q, hq⟩ := LinearRelations.parallel (hu.ne a) (hu.lines a b ab) gn (hu.orth _ _ ja) (hu.orth _ _ jb) (o a r ja ha) (o b t jb hb)
    exact ⟨q, fun e => hu.ne w (by rw [hq, e, zero_smul]), hq⟩
  change ∀ v, K v
  have k0 : K 0 := face0 0
  have k1 : K 1 := face0 1
  have k10 : K 10 := face0 2
  have k2 : K 2 := patch 0
  have k3 : K 3 := patch 1
  have k12 : K 12 := patch 2
  have k4 : K 4 := step 4 2 3 (by decide) (by decide) (by decide) k2 k3
  have k11 : K 11 := step 11 0 2 (by decide) (by decide) (by decide) k0 k2
  have k13 : K 13 := step 13 11 12 (by decide) (by decide) (by decide) k11 k12
  have k19 : K 19 := step 19 1 3 (by decide) (by decide) (by decide) k1 k3
  have k20 : K 20 := step 20 10 12 (by decide) (by decide) (by decide) k10 k12
  have k18 : K 18 := step 18 19 20 (by decide) (by decide) (by decide) k19 k20
  have k22 : K 22 := step 22 2 4 (by decide) (by decide) (by decide) k2 k4
  have k23 : K 23 := step 23 11 13 (by decide) (by decide) (by decide) k11 k13
  have k21 : K 21 := step 21 22 23 (by decide) (by decide) (by decide) k22 k23
  have k24 : K 24 := step 24 18 19 (by decide) (by decide) (by decide) k18 k19
  have k25 : K 25 := step 25 18 20 (by decide) (by decide) (by decide) k18 k20
  have k26 : K 26 := step 26 21 22 (by decide) (by decide) (by decide) k21 k22
  have k27 : K 27 := step 27 21 23 (by decide) (by decide) (by decide) k21 k23
  have k28 : K 28 := step 28 3 4 (by decide) (by decide) (by decide) k3 k4
  have k8 : K 8 := step 8 24 28 (by decide) (by decide) (by decide) k24 k28
  have k6 : K 6 := step 6 8 24 (by decide) (by decide) (by decide) k8 k24
  have k9 : K 9 := step 9 8 26 (by decide) (by decide) (by decide) k8 k26
  have k7 : K 7 := step 7 9 26 (by decide) (by decide) (by decide) k9 k26
  have k5 : K 5 := step 5 6 7 (by decide) (by decide) (by decide) k6 k7
  have k14 : K 14 := step 14 5 6 (by decide) (by decide) (by decide) k5 k6
  have k15 : K 15 := step 15 5 7 (by decide) (by decide) (by decide) k5 k7
  have k16 : K 16 := step 16 14 25 (by decide) (by decide) (by decide) k14 k25
  have k17 : K 17 := step 17 15 16 (by decide) (by decide) (by decide) k15 k16
  have k29 : K 29 := step 29 12 13 (by decide) (by decide) (by decide) k12 k13
  intro v; fin_cases v
  exacts [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29]

/-! ### The two placements -/

/-- The invariant of the placement, with labels `σ`, as a number `a + bp + (c + dp) s`. -/
def invQ (σ : Fin 30 → Fin 30) : Quad :=
  let t : Fin 3 → Quad := fun i => mul (dotQ (ray (σ (ar i))) (ray (σ (cr i)))) (dotQ (ray (σ (br i))) (ray (σ (cr i))))
  mul (mul (t 0) (t 1)) (t 2)

theorem inv_place {s : ℝ} (hs : s ^ 2 = -P) (σ : Fin 30 → Fin 30) : inv (fun v => place s (σ v)) = ev P s (invQ σ) := by
  simp only [inv, tt, invQ, place_dot hs, ev_mul P_sq hs]

theorem opposite_signs : mul (invQ id) (invQ antipode) = (4 ^ 12 * 21, 4 ^ 12 * 34, 0, 0) := by decide +kernel

theorem opposite : inv (place root) * inv (fun v => place root (antipode v)) < 0 := by
  have e : inv (place root) * inv (fun v => place root (antipode v)) = ev P root (mul (invQ id) (invQ antipode)) := by
    rw [ev_mul P_sq root_sq, ← inv_place root_sq, ← inv_place root_sq]; rfl
  have p9 : P ^ 9 = 21 + 34 * P := by
    have p3 : P ^ 3 = 1 + 2 * P := by linear_combination (P + 1) * P_sq
    calc P ^ 9 = (P ^ 3) ^ 3 := by ring
      _ = _ := by rw [p3]; linear_combination (8 * P + 20) * P_sq
  have : P ^ 9 < 0 := Odd.pow_neg (by decide) P_neg
  rw [e, opposite_signs]
  have v : ev P root (4 ^ 12 * 21, 4 ^ 12 * 34, 0, 0) = 4 ^ 12 * P ^ 9 := by rw [p9]; simp [ev]; ring
  rw [v]; nlinarith

/-- A placement with vectors of any lengths, by unit vectors. -/
theorem unit_of {x : Fin 30 → E} (hx : Placement x) : Un fun v => ‖x v‖⁻¹ • x v := by
  have n : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (hx.1.1 v)
  refine ⟨fun v => ?_, fun v w vw r e => ?_, fun v w j => ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; have := n v; field_simp
  · refine hx.1.2 v w vw (‖x w‖ * (r * ‖x v‖⁻¹)) ?_
    have := congrArg (fun q => ‖x w‖ • q) e
    simp only [smul_smul] at this
    rwa [mul_inv_cancel₀ (n w), one_smul] at this
  · obtain ⟨m, rfl⟩ := j
    obtain ⟨k, i, j, ij, h1, h2⟩ := of_mates v m
    rw [real_inner_smul_left, real_inner_smul_right, ← h2, ← h1, hx.2 k i j ij]; ring

theorem antipode_two : ∀ v, antipode (antipode v) = v := by decide +kernel
theorem antipode_mates : ∀ k i j, i ≠ j → antipode (face k i) ≠ antipode (face k j) ∧ ∃ n, mates (antipode (face k i)) n = antipode (face k j) := by decide +kernel
theorem antipode_bases : twenty.image (Finset.image antipode) = twenty := by decide +kernel

theorem placement_antipode {s : ℝ} (hs : s ^ 2 = -P) : Placement (place s ∘ antipode) :=
  ⟨⟨fun v => (placement_place hs).1.1 _, fun v w vw => (placement_place hs).1.2 _ _ fun e => vw (by rw [← antipode_two v, e, antipode_two])⟩,
    fun k i j ij => by
      obtain ⟨a, b⟩ := antipode_mates k i j ij
      exact ((place_adj hs _ _).2 ⟨a, (co_iff _ _).2 b⟩).2⟩

/-- The invariant changes by a square when the lengths and the signs change. -/
theorem inv_scale {x y : Fin 30 → E} (g : E ≃ₗᵢ[ℝ] E) (r : Fin 30 → ℝ) (h : ∀ v, x v = r v • g (y v)) : ∃ q : ℝ, inv x = q ^ 2 * inv y := by
  refine ⟨r (cr 0) * r (cr 1) * r (cr 2) * (r (rr 0) * r (rr 1) * r (rr 2)), ?_⟩
  have t : ∀ i, tt x i = r (cr i) ^ 2 * (r (ar i) * r (br i)) * tt y i := fun i => by
    simp only [tt, h, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map]; ring
  rw [inv, inv, t, t, t, show ar 0 = rr 1 from rfl, show br 0 = rr 2 from rfl, show ar 1 = rr 0 from rfl, show br 1 = rr 2 from rfl, show ar 2 = rr 0 from rfl, show br 2 = rr 1 from rfl]; ring

/-- An isometry may be replaced by a rotation. -/
theorem rotation (g : E ≃ₗᵢ[ℝ] E) : ∃ (g' : E ≃ₗᵢ[ℝ] E) (e : ℝ), e ≠ 0 ∧ LinearMap.det (g'.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∧ ∀ v, g v = e • g' v := by
  let B : OrthonormalBasis (Fin 3) ℝ E := EuclideanSpace.basisFun (Fin 3) ℝ
  have d : LinearMap.det (g.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∨ LinearMap.det (g.toLinearEquiv : E →ₗ[ℝ] E) = -1 := by
    have a := B.det_to_matrix_orthonormalBasis_real (B.map g)
    have b := B.toBasis.det_comp (g.toLinearEquiv : E →ₗ[ℝ] E) B.toBasis
    rw [Module.Basis.det_self, mul_one] at b
    rw [← b]; exact a
  rcases d with d | d
  · exact ⟨g, 1, one_ne_zero, d, fun v => (one_smul _ _).symm⟩
  · refine ⟨g.trans (LinearIsometryEquiv.neg ℝ), -1, by norm_num, ?_, fun v => by simp⟩
    have e : ((g.trans (LinearIsometryEquiv.neg ℝ)).toLinearEquiv : E →ₗ[ℝ] E) = (-1 : ℝ) • (g.toLinearEquiv : E →ₗ[ℝ] E) := by ext v; simp
    rw [e, LinearMap.det_smul, d, finrank_euclideanSpace_fin]; norm_num

/-- **Uniqueness.** -/
theorem unique : Unique := fun x hx => by
  have hu := unit_of hx
  have h0 := placement_place root_sq
  have h1 := placement_antipode root_sq
  have main : ∀ σ : Fin 30 → Fin 30, Placement (fun v => place root (σ v)) → 0 < inv (fun v => ‖x v‖⁻¹ • x v) * inv (fun v => place root (σ v)) →
      ∃ g : E ≃ₗᵢ[ℝ] E, LinearMap.det (g.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∧ ∀ v, ∃ r : ℝ, r ≠ 0 ∧ x v = r • g (place root (σ v)) := fun σ hσ pos => by
    have hy := unit_of hσ
    obtain ⟨q, hq⟩ := inv_scale (x := fun v => ‖place root (σ v)‖⁻¹ • place root (σ v)) (y := fun v => place root (σ v)) (LinearIsometryEquiv.refl ℝ E) (fun v => ‖place root (σ v)‖⁻¹) fun v => rfl
    have q0 : q ≠ 0 := by rintro rfl; exact hy.inv_ne (by rw [hq]; ring)
    obtain ⟨g, hg⟩ := congruent hu hy (by rw [hq]; have := mul_pos (pow_pos (abs_pos.2 q0) 2) pos; rw [sq_abs] at this; linarith)
    obtain ⟨g', e, e0, d, he⟩ := rotation g
    refine ⟨g', d, fun v => ?_⟩
    obtain ⟨r, r0, hr⟩ := hg v
    have n : ‖x v‖ ≠ 0 := norm_ne_zero_iff.2 (hx.1.1 v)
    refine ⟨‖x v‖ * (r * (e * ‖place root (σ v)‖⁻¹)), mul_ne_zero n (mul_ne_zero r0 (mul_ne_zero e0 (inv_ne_zero (norm_ne_zero_iff.2 (hσ.1.1 v))))), ?_⟩
    have := congrArg (fun z => ‖x v‖ • z) hr
    simp only [map_smul, he, smul_smul] at this
    rwa [mul_inv_cancel₀ n, one_smul] at this
  have o := opposite
  rcases lt_or_gt_of_ne hu.inv_ne with n | n
  · rcases lt_or_ge (inv (place root)) 0 with m | m
    · exact ⟨id, Or.inl rfl, main id h0 (mul_pos_of_neg_of_neg n m)⟩
    · exact ⟨antipode, Or.inr rfl, main antipode h1 (mul_pos_of_neg_of_neg n (by by_contra c; have := mul_nonneg m (not_lt.1 c); linarith))⟩
  · rcases lt_or_ge 0 (inv (place root)) with m | m
    · exact ⟨id, Or.inl rfl, main id h0 (mul_pos n m)⟩
    · exact ⟨antipode, Or.inr rfl, main antipode h1 (mul_pos n (by by_contra c; have := mul_nonneg_of_nonpos_of_nonpos m (not_lt.1 c); linarith))⟩

/-- **Two classes.** -/
theorem twoClasses : TwoClasses := ⟨antipode_bases, placement_antipode root_sq, fun ⟨g, hg⟩ => by
  choose r _ hr using hg
  obtain ⟨q, e⟩ := inv_scale g r hr
  have o := opposite
  rw [e] at o
  have := mul_nonneg (sq_nonneg q) (sq_nonneg (inv (place root)))
  linarith⟩

end Dodecahedral
