import ForcedProjections.Coplanar

/-! # Which pairing to use (057zzy, section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles

namespace ForcedProjections

variable {p q s t : E}

theorem Four.second (H : Four p q s t) : Four p s q t := by
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨⟨h, h0, h1, h2, h3, h4⟩, ⟨a1, a2, a3, a4, a5, a6⟩, d1, d2, d3, d4, d5, d6⟩ := H
  exact ⟨⟨h, h0, h1, h3, h2, h4⟩, ⟨a3, a6, a1, a4, by rwa [real_inner_comm], a2⟩, d3, d6, d1, d4, d5.symm' q0, d2⟩

theorem Four.third (H : Four p q s t) : Four p t q s := by
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨⟨h, h0, h1, h2, h3, h4⟩, ⟨a1, a2, a3, a4, a5, a6⟩, d1, d2, d3, d4, d5, d6⟩ := H
  exact ⟨⟨h, h0, h1, h4, h2, h3⟩, ⟨a4, a5, a1, a3, by rwa [real_inner_comm], by rwa [real_inner_comm]⟩, d4, d5, d1, d3, d6.symm' q0, d2.symm' s0⟩

/-- `Y² - Z² = (p × q) · (s × t)`. -/
theorem Four.cross (H : Four p q s t) : root p s q t ^ 2 - root p t q s ^ 2 = ⟪cr p q, cr s t⟫_ℝ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.pos
  rw [(root_pos a3 a6).2, (root_pos a4 a5).2, inner_cr_cr]

/-- The numbers are different: `Y ≠ Z`; so all three, by `Four.second` and `Four.third`. -/
theorem Four.root_ne (H : Four p q s t) : root p s q t ≠ root p t q s := fun e => by
  have k := H.cross
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨⟨h, h0, h1, h2, h3, h4⟩, -, d1, d2, -⟩ := H
  obtain ⟨r, hr⟩ := along s0 d2 h0 (cr_l s t) (cr_r s t) h3 h4
  obtain ⟨r', hr'⟩ := along p0 d1 h0 (cr_l p q) (cr_r p q) h1 h2
  have n := cr_ne s0 d2; have n' := cr_ne p0 d1
  rw [hr] at n; rw [hr'] at n'
  rw [e, sub_self, hr, hr', real_inner_smul_left, real_inner_smul_right] at k
  exact mul_ne_zero (left_ne_zero_of_smul n') (mul_ne_zero (left_ne_zero_of_smul n) (inner_self_ne_zero.2 h0)) k.symm

theorem Four.three_ne (H : Four p q s t) : root p q s t ≠ root p s q t ∧ root p s q t ≠ root p t q s ∧ root p q s t ≠ root p t q s := by
  have h1 := H.second.root_ne
  have h2 := H.third.root_ne
  have e1 : root p t s q = root p t q s := by rw [root, root, real_inner_comm q s]
  have e2 : root p q t s = root p q s t := by rw [root, root, real_inner_comm s t]
  have e3 : root p s t q = root p s q t := by rw [root, root, real_inner_comm q t]
  rw [e1] at h1
  rw [e2, e3] at h2
  exact ⟨h2, H.root_ne, h1⟩

/-- **Which pairing works**, for the three numbers in the order `A = root p q s t ≥ B = root p s q t ≥ C = root p t q s`: the pairing of the
largest number never, that of `B` exactly if `A ≥ C + 2B`, that of `C` exactly if `A ≥ B + 2C`; and some pairing exactly if `A ≥ B + 2C`. -/
theorem pairing (H : Four p q s t) (h1 : root p s q t ≤ root p q s t) (h2 : root p t q s ≤ root p s q t) :
    ¬Blocks p q s t ∧ (Blocks p s q t ↔ root p t q s + 2 * root p s q t ≤ root p q s t) ∧
      (Blocks p t q s ↔ root p s q t + 2 * root p t q s ≤ root p q s t) ∧
      ((Blocks p q s t ∨ Blocks p s q t ∨ Blocks p t q s) ↔ root p s q t + 2 * root p t q s ≤ root p q s t) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.pos
  have x := (root_pos a1 a2).1; have y := (root_pos a3 a6).1; have z := (root_pos a4 a5).1
  have e1 : root p t s q = root p t q s := by rw [root, root, real_inner_comm q s]
  have e2 : root p q t s = root p q s t := by rw [root, root, real_inner_comm s t]
  have e3 : root p s t q = root p s q t := by rw [root, root, real_inner_comm q t]
  have k1 : ¬Blocks p q s t := by
    rw [blocks_iff H, abs_of_nonneg (by linarith)]; intro h; linarith
  have k2 : Blocks p s q t ↔ root p t q s + 2 * root p s q t ≤ root p q s t := by
    rw [blocks_iff H.second, e1, abs_of_nonneg (by linarith)]; constructor <;> intro h <;> linarith
  have k3 : Blocks p t q s ↔ root p s q t + 2 * root p t q s ≤ root p q s t := by
    rw [blocks_iff H.third, e2, e3, abs_of_nonneg (by linarith)]; constructor <;> intro h <;> linarith
  refine ⟨k1, k2, k3, ?_⟩
  rw [k2, k3]
  constructor
  · rintro (h | h | h)
    · exact absurd h k1
    · linarith
    · exact h
  · exact fun h => Or.inr (Or.inr h)

/-! ### The angular order -/

variable {a b : E}

theorem inner_dir (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) (θ φ : ℝ) : ⟪dir a b θ, dir a b φ⟫_ℝ = Real.cos (θ - φ) := by
  simp only [dir, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_self_one ha, inner_self_one hb, ab,
    sw ab, Real.cos_sub]
  ring

/-- **Rays in angular order** `θ₀ < θ₁ < θ₂ < θ₃ < θ₀ + 90°` (of any lengths `c i`): the hypotheses of the theorem hold, and with the rays taken in
this order `X² - Y² = sin(θ₂-θ₁) sin(θ₃-θ₀) > 0` and `Y² - Z² = sin(θ₁-θ₀) sin(θ₃-θ₂) > 0`, times the product of the lengths.  So `X > Y > Z`: the
best pairing (that of `Z`, by `pairing`) puts the two extremes together and the two inner rays together. -/
theorem arc_order (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) {θ c : Fin 4 → ℝ} (hθ : StrictMono θ) (h3 : θ 3 < θ 0 + Real.pi / 2)
    (hc : ∀ i, 0 < c i) {r : Fin 4 → E} (hr : ∀ i, r i = c i • dir a b (θ i)) :
    Four (r 0) (r 1) (r 2) (r 3) ∧
    root (r 0) (r 1) (r 2) (r 3) ^ 2 - root (r 0) (r 2) (r 1) (r 3) ^ 2 =
      c 0 * c 1 * c 2 * c 3 * (Real.sin (θ 2 - θ 1) * Real.sin (θ 3 - θ 0)) ∧
    root (r 0) (r 2) (r 1) (r 3) ^ 2 - root (r 0) (r 3) (r 1) (r 2) ^ 2 =
      c 0 * c 1 * c 2 * c 3 * (Real.sin (θ 1 - θ 0) * Real.sin (θ 3 - θ 2)) ∧
    root (r 0) (r 2) (r 1) (r 3) < root (r 0) (r 1) (r 2) (r 3) ∧ root (r 0) (r 3) (r 1) (r 2) < root (r 0) (r 2) (r 1) (r 3) := by
  have pp := Real.pi_pos
  have m01 : θ 0 < θ 1 := hθ (by decide)
  have m12 : θ 1 < θ 2 := hθ (by decide)
  have m23 : θ 2 < θ 3 := hθ (by decide)
  have I : ∀ i j, ⟪r i, r j⟫_ℝ = c i * c j * Real.cos (θ i - θ j) := fun i j => by
    rw [hr, hr, real_inner_smul_left, real_inner_smul_right, inner_dir ha hb ab]; ring
  have C : ∀ i j, i < j → 0 < Real.cos (θ i - θ j) := fun i j hij => by
    have h1 := hθ hij
    have h2 := hθ.monotone (Fin.zero_le i)
    have h4 := hθ.monotone (Fin.le_last j)
    rw [show Fin.last 3 = 3 from rfl] at h4
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have P : ∀ i j, i < j → 0 < ⟪r i, r j⟫_ℝ := fun i j hij => by
    rw [I]; exact mul_pos (mul_pos (hc i) (hc j)) (C i j hij)
  have n0 : ∀ i, ‖r i‖ = c i := fun i => by
    have : ‖r i‖ ^ 2 = c i ^ 2 := by rw [← real_inner_self_eq_norm_sq, I, sub_self, Real.cos_zero]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (hc i).le two_ne_zero).1 this
  have D : ∀ i j, i < j → Different (r i) (r j) := fun i j hij k e => by
    have h1 := I i j
    have h2 := I j j
    have h5 := I i i
    have h6 := P i j hij
    rw [e] at h1 h2 h6
    rw [real_inner_smul_right] at h1 h6
    rw [real_inner_smul_right, real_inner_smul_left] at h2
    rw [sub_self, Real.cos_zero, mul_one] at h2 h5
    rw [h5] at h1 h2 h6
    have ci := hc i; have cj := hc j
    have k0 : 0 < k := pos_of_mul_pos_left h6 (by positivity)
    have h7 : k * c i = c j := by
      have : (k * c i) ^ 2 = c j ^ 2 := by linear_combination h2
      exact (pow_left_inj₀ (by positivity) cj.le two_ne_zero).1 this
    have h8 : Real.cos (θ i - θ j) = 1 := by
      have : c i * c j * (Real.cos (θ i - θ j) - 1) = 0 := by linear_combination -h1 + c i * h7
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · linarith
    have h9 := hθ hij
    have h2' := hθ.monotone (Fin.zero_le i)
    have h4 := hθ.monotone (Fin.le_last j)
    rw [show Fin.last 3 = 3 from rfl] at h4
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h8
    linarith
  obtain ⟨n, hn, na, nb⟩ : ∃ n : E, n ≠ 0 ∧ ⟪n, a⟫_ℝ = 0 ∧ ⟪n, b⟫_ℝ = 0 := by
    refine ⟨cr a b, cr_ne (unit_ne ha) fun k e => ?_, cr_l a b, cr_r a b⟩
    rw [e, real_inner_smul_right, inner_self_one ha, mul_one] at ab
    exact unit_ne hb (by rw [e, ab, zero_smul])
  have N : ∀ i, ⟪n, r i⟫_ℝ = 0 := fun i => by
    rw [hr, real_inner_smul_right, dir, inner_add_right, real_inner_smul_right, real_inner_smul_right, na, nb]; ring
  have H : Four (r 0) (r 1) (r 2) (r 3) := ⟨⟨n, hn, N 0, N 1, N 2, N 3⟩,
    ⟨P 0 1 (by decide), P 2 3 (by decide), P 0 2 (by decide), P 0 3 (by decide), P 1 2 (by decide), P 1 3 (by decide)⟩,
    D 0 1 (by decide), D 2 3 (by decide), D 0 2 (by decide), D 0 3 (by decide), D 1 2 (by decide), D 1 3 (by decide)⟩
  have x := root_pos (P 0 1 (by decide)) (P 2 3 (by decide))
  have y := root_pos (P 0 2 (by decide)) (P 1 3 (by decide))
  have z := root_pos (P 0 3 (by decide)) (P 1 2 (by decide))
  have E1 : root (r 0) (r 1) (r 2) (r 3) ^ 2 - root (r 0) (r 2) (r 1) (r 3) ^ 2 =
      c 0 * c 1 * c 2 * c 3 * (Real.sin (θ 2 - θ 1) * Real.sin (θ 3 - θ 0)) := by
    rw [x.2, y.2]; simp only [I, Real.cos_sub, Real.sin_sub]; ring
  have E2 : root (r 0) (r 2) (r 1) (r 3) ^ 2 - root (r 0) (r 3) (r 1) (r 2) ^ 2 =
      c 0 * c 1 * c 2 * c 3 * (Real.sin (θ 1 - θ 0) * Real.sin (θ 3 - θ 2)) := by
    rw [y.2, z.2]; simp only [I, Real.cos_sub, Real.sin_sub]; ring
  have cc : 0 < c 0 * c 1 * c 2 * c 3 := mul_pos (mul_pos (mul_pos (hc 0) (hc 1)) (hc 2)) (hc 3)
  have S : ∀ {u : ℝ}, 0 < u → u < Real.pi → 0 < Real.sin u := fun h1 h2 => Real.sin_pos_of_pos_of_lt_pi h1 h2
  refine ⟨H, E1, E2, lt_of_pow_lt_pow_left₀ 2 x.1.le ?_, lt_of_pow_lt_pow_left₀ 2 y.1.le ?_⟩
  · have := mul_pos cc (mul_pos (S (u := θ 2 - θ 1) (by linarith) (by linarith)) (S (u := θ 3 - θ 0) (by linarith) (by linarith)))
    linarith
  · have := mul_pos cc (mul_pos (S (u := θ 1 - θ 0) (by linarith) (by linarith)) (S (u := θ 3 - θ 2) (by linarith) (by linarith)))
    linarith

/-- **Every four rays of the theorem can be numbered in angular order**, in an arc shorter than a right angle. -/
theorem angular_order {r : Fin 4 → E} (H : Four (r 0) (r 1) (r 2) (r 3)) : ∃ (σ : Equiv.Perm (Fin 4)) (a b : E) (θ c : Fin 4 → ℝ),
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫_ℝ = 0 ∧ StrictMono θ ∧ θ 3 < θ 0 + Real.pi / 2 ∧ (∀ i, 0 < c i) ∧ ∀ i, r (σ i) = c i • dir a b (θ i) := by
  obtain ⟨p0, q0, s0, t0⟩ := H.ne
  obtain ⟨⟨h, h0, h1, h2, h3, h4⟩, ⟨a1, a2, a3, a4, a5, a6⟩, d1, d2, d3, d4, d5, d6⟩ := H
  have pp := Real.pi_pos
  have pos : ∀ i j, 0 < ⟪r i, r j⟫_ℝ := fun i j => by
    fin_cases i <;> fin_cases j <;> first | assumption | (rwa [real_inner_comm]) | (exact real_inner_self_pos.2 (by assumption))
  have hr : ∀ i, ⟪h, r i⟫_ℝ = 0 := fun i => by fin_cases i <;> assumption
  have df : ∀ i j, i ≠ j → Different (r i) (r j) := fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (exact Different.symm' (by assumption) (by assumption))
  -- an orthonormal pair in the plane
  have hd : Different h (r 0) := fun k e => by
    have := h1; rw [e, real_inner_smul_right] at this
    exact p0 (by rw [e, (mul_eq_zero.1 this).resolve_right (inner_self_ne_zero.2 h0), zero_smul])
  have m0 := cr_ne h0 hd
  have F : IsFrame (nz h) (nz (r 0)) (nz (cr h (r 0))) :=
    ⟨norm_nz h0, norm_nz p0, norm_nz m0, inner_nz_zero h1, inner_nz_zero (inner_cr_left _ _), inner_nz_zero (inner_cr_right _ _)⟩
  obtain ⟨-, f2, f3, f4, f5, f6⟩ := id F
  have rep : ∀ i, ∃ φ k : ℝ, 0 < k ∧ -(Real.pi / 2) < φ ∧ φ < Real.pi / 2 ∧ r i = k • dir (nz (r 0)) (nz (cr h (r 0))) φ := fun i => by
    have α0 : 0 < ⟪nz (r 0), r i⟫_ℝ := by
      rw [nz, real_inner_smul_left]; exact mul_pos (inv_pos.2 (norm_pos_iff.2 p0)) (pos 0 i)
    have e : r i = ⟪nz (r 0), r i⟫_ℝ • nz (r 0) + ⟪nz (cr h (r 0)), r i⟫_ℝ • nz (cr h (r 0)) := by
      have o : ⟪nz h, r i⟫_ℝ = 0 := by rw [nz, real_inner_smul_left, hr, mul_zero]
      refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      rw [F.inner]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_self_one f2, inner_self_one f3, f6, sw f4, sw f5, sw f6,
        real_inner_comm (nz (r 0)) (r i), real_inner_comm (nz (cr h (r 0))) (r i), sw o]
      ring
    generalize ⟪nz (r 0), r i⟫_ℝ = α at *
    generalize ⟪nz (cr h (r 0)), r i⟫_ℝ = β at *
    have w : 0 < √(1 + (β / α) ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨Real.arctan (β / α), α * √(1 + (β / α) ^ 2), by positivity, Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _, ?_⟩
    rw [dir, Real.cos_arctan, Real.sin_arctan, smul_add, smul_smul, smul_smul]
    refine e.trans ?_
    congr 2
    · field_simp
    · field_simp
  choose φ k k0 φ1 φ2 e using rep
  have inj : Function.Injective φ := fun i j hij => by
    by_contra hn
    refine df i j hn (k j * (k i)⁻¹) ?_
    rw [e j, e i, hij, smul_smul, mul_assoc, inv_mul_cancel₀ (k0 i).ne', mul_one]
  have M : StrictMono (φ ∘ Tuple.sort φ) := (Tuple.monotone_sort φ).strictMono_of_injective (inj.comp (Tuple.sort φ).injective)
  refine ⟨Tuple.sort φ, _, _, φ ∘ Tuple.sort φ, k ∘ Tuple.sort φ, f2, f3, f6, M, ?_, fun i => k0 _, fun i => e _⟩
  by_contra hn
  have h5 := pos (Tuple.sort φ 3) (Tuple.sort φ 0)
  rw [e, e (Tuple.sort φ 0), real_inner_smul_left, real_inner_smul_right, inner_dir f2 f3 f6] at h5
  have h6 := pos_of_mul_pos_right (pos_of_mul_pos_right h5 (k0 _).le) (k0 _).le
  have h7 := φ1 (Tuple.sort φ 0)
  have h8 := φ2 (Tuple.sort φ 3)
  simp only [Function.comp] at hn
  exact h6.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))

/-- **The best pairing, for any four rays of the theorem**: numbered in angular order, some pairing works if and only if the pairing
"extremes together, inner two together" works; "`0,1` together and `2,3` together" never works. -/
theorem best_pairing {r : Fin 4 → E} (H : Four (r 0) (r 1) (r 2) (r 3)) : ∃ (σ : Equiv.Perm (Fin 4)) (a b : E) (θ c : Fin 4 → ℝ),
    (‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫_ℝ = 0 ∧ StrictMono θ ∧ θ 3 < θ 0 + Real.pi / 2 ∧ (∀ i, 0 < c i) ∧ ∀ i, r (σ i) = c i • dir a b (θ i)) ∧
    (∀ τ : Equiv.Perm (Fin 4), Blocks (r (τ 0)) (r (τ 1)) (r (τ 2)) (r (τ 3)) → Blocks (r (σ 0)) (r (σ 3)) (r (σ 1)) (r (σ 2))) ∧
    ¬Blocks (r (σ 0)) (r (σ 1)) (r (σ 2)) (r (σ 3)) := by
  obtain ⟨σ, a, b, θ, c, ha, hb, ab, hθ, h3, hc, hr⟩ := angular_order H
  obtain ⟨H', -, -, o1, o2⟩ := arc_order ha hb ab hθ h3 hc (r := r ∘ σ) hr
  obtain ⟨k1, -, k3, k4⟩ := pairing H' o1.le o2.le
  refine ⟨σ, a, b, θ, c, ⟨ha, hb, ab, hθ, h3, hc, hr⟩, fun τ B => k3.2 (k4.1 ?_), k1⟩
  -- the symmetries of `Blocks`
  have s1 : ∀ {p q s t : E}, Blocks p q s t → Blocks q p s t := fun ⟨f, g, B⟩ =>
    ⟨![f 0, f 2, f 1], g, ⟨all_fin (P := fun a => a ≠ 0) (B.f_ne 0) (B.f_ne 2) (B.f_ne 1), B.g_ne,
      orth_fin (B.f_orth 0 2 (by decide)) (B.f_orth 0 1 (by decide)) (B.f_orth 2 1 (by decide)), B.g_orth, B.xy, B.qv, B.pu, B.sw, B.tz⟩⟩
  have s2 : ∀ {p q s t : E}, Blocks p q s t → Blocks s t p q := fun ⟨f, g, B⟩ =>
    ⟨g, f, ⟨B.g_ne, B.f_ne, B.g_orth, B.f_orth, sw B.xy, B.sw, B.tz, B.pu, B.qv⟩⟩
  have s3 : ∀ {p q s t : E}, Blocks p q s t → Blocks p q t s := fun B => s2 (s1 (s2 B))
  have key : ∀ ρ : Equiv.Perm (Fin 4), ∀ r' : Fin 4 → E, Blocks (r' (ρ 0)) (r' (ρ 1)) (r' (ρ 2)) (r' (ρ 3)) →
      Blocks (r' 0) (r' 1) (r' 2) (r' 3) ∨ Blocks (r' 0) (r' 2) (r' 1) (r' 3) ∨ Blocks (r' 0) (r' 3) (r' 1) (r' 2) := by
    intro ρ r'
    have i1 : ρ 0 ≠ ρ 1 := ρ.injective.ne (by decide)
    have i2 : ρ 0 ≠ ρ 2 := ρ.injective.ne (by decide)
    have i3 : ρ 0 ≠ ρ 3 := ρ.injective.ne (by decide)
    have i4 : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
    have i5 : ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
    have i6 : ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
    generalize ρ 0 = i at *; generalize ρ 1 = j at *; generalize ρ 2 = k at *; generalize ρ 3 = l at *
    intro B
    have B1 := s1 B; have B2 := s3 B; have B3 := s3 B1
    have C0 := s2 B; have C1 := s2 B1; have C2 := s2 B2; have C3 := s2 B3
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl i1
      | (fin_cases k <;> first
          | exact absurd rfl i2
          | exact absurd rfl i4
          | (fin_cases l <;> first
              | exact absurd rfl i3
              | exact absurd rfl i5
              | exact absurd rfl i6
              | (first
                  | exact Or.inl (by assumption)
                  | exact Or.inr (Or.inl (by assumption))
                  | exact Or.inr (Or.inr (by assumption)))))
  refine key (τ.trans σ.symm) (r ∘ σ) ?_
  simpa using B

end ForcedProjections
