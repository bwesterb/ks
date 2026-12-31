import FourAngles.Perturb
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field

/-! # The quartic over `K` and its multiple roots (057zzr, sections 2 and 3) -/

open scoped InnerProductSpace Topology
open TriangleRules ThreeSquares LinearRelations Polynomial

namespace FourAngles

variable {K : Subfield ℝ}

/-! ### Multiple roots of a quartic -/

theorem mem_roots {D : ℝ} {r : ℝ} (hr : r ∈ K) : r ∈ rootsField K {D} := Subfield.subset_closure (Or.inl hr)

theorem sqrt_mem (D : ℝ) : √D ∈ rootsField K {D} := Subfield.subset_closure (Or.inr ⟨D, rfl, rfl⟩)

theorem roots_le {L : Subfield ℝ} (h : K ≤ L) {D : ℝ} (hD : √D ∈ L) : rootsField K {D} ≤ L := by
  refine Subfield.closure_le.2 ?_
  rintro r (hr | ⟨x, hx, rfl⟩)
  · exact h hr
  · rw [Set.mem_singleton_iff.1 hx]; exact hD

theorem two_mem (L : Subfield ℝ) : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2

theorem four_mem (L : Subfield ℝ) : (4 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 4

/-- **A multiple root of a polynomial over `K` of degree 4 has degree at most two over `K`.** -/
theorem multiple_root {d : K[X]} (hd : d.natDegree = 4) {T : ℝ} (h0 : aeval T d = 0) (h1 : aeval T (derivative d) = 0) :
    ∃ D ∈ K, 0 ≤ D ∧ T ∈ rootsField K {D} := by
  have d0 : d ≠ 0 := by rintro rfl; simp at hd
  have int : IsIntegral K T := (show IsAlgebraic K T from ⟨d, d0, h0⟩).isIntegral
  set m := minpoly K T with hm
  have irr := minpoly.irreducible int
  obtain ⟨e, he⟩ := minpoly.dvd K T h0
  have m1 : aeval T (derivative m) ≠ 0 := irr.separable.aeval_derivative_ne_zero (minpoly.aeval K T)
  have e1 : aeval T e = 0 := by
    rw [he, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left m1
  obtain ⟨e', he'⟩ := minpoly.dvd K T e1
  have mm := minpoly.monic int
  have e0 : e' ≠ 0 := by rintro rfl; rw [he', mul_zero, mul_zero] at he; exact d0 he
  have deg : m.natDegree ≤ 2 := by
    have : d.natDegree = m.natDegree + (m.natDegree + e'.natDegree) := by
      rw [he, he', natDegree_mul mm.ne_zero (mul_ne_zero mm.ne_zero e0), natDegree_mul mm.ne_zero e0]
    omega
  have pos := minpoly.natDegree_pos int
  have ev := minpoly.aeval K T
  rw [← hm] at ev pos mm
  rw [aeval_eq_sum_range] at ev
  have lc : m.coeff m.natDegree = 1 := mm.coeff_natDegree
  interval_cases hn : m.natDegree
  · refine ⟨0, K.zero_mem, le_rfl, mem_roots ?_⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Subfield.smul_def, smul_eq_mul, lc] at ev
    have : T = -(m.coeff 0 : ℝ) := by push_cast at ev; linarith
    rw [this]; exact K.neg_mem (m.coeff 0).2
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Subfield.smul_def, smul_eq_mul, lc] at ev
    push_cast at ev
    set B : ℝ := (m.coeff 1 : ℝ) with hB
    set C : ℝ := (m.coeff 0 : ℝ) with hC
    have BK : B ∈ K := (m.coeff 1).2
    have CK : C ∈ K := (m.coeff 0).2
    have sq : (2 * T + B) ^ 2 = B ^ 2 - 4 * C := by linear_combination 4 * ev
    refine ⟨B ^ 2 - 4 * C, K.sub_mem (K.pow_mem BK 2) (K.mul_mem (four_mem K) CK), sq ▸ sq_nonneg _, ?_⟩
    have two : (2 : ℝ) ∈ rootsField K {B ^ 2 - 4 * C} := two_mem _
    have abs : |2 * T + B| ∈ rootsField K {B ^ 2 - 4 * C} := by rw [← Real.sqrt_sq_eq_abs, sq]; exact sqrt_mem _
    have h2 : 2 * T + B ∈ rootsField K {B ^ 2 - 4 * C} := by
      rcases abs_choice (2 * T + B) with h | h <;> rw [h] at abs
      · exact abs
      · simpa using neg_mem abs
    have : T = (2 * T + B - B) / 2 := by ring
    rw [this]; exact div_mem (sub_mem h2 (mem_roots BK)) two

/-- At most two different multiple roots. -/
theorem two_multiple {d : K[X]} (hd : d.natDegree = 4) {T : Fin 3 → ℝ} (h0 : ∀ i, aeval (T i) d = 0)
    (h1 : ∀ i, aeval (T i) (derivative d) = 0) : ∃ i j, i ≠ j ∧ T i = T j := by
  classical
  by_contra hn
  push Not at hn
  have d0 : d ≠ 0 := by rintro rfl; simp at hd
  set D := d.map (algebraMap K ℝ) with hD
  have D0 : D ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K ℝ).injective).2 d0
  have mul : ∀ i, 2 ≤ D.roots.count (T i) := fun i => by
    rw [count_roots]
    refine (one_lt_rootMultiplicity_iff_isRoot D0).2 ⟨?_, ?_⟩
    · rw [hD, IsRoot.def, eval_map_algebraMap]; exact h0 i
    · rw [hD, derivative_map, IsRoot.def, eval_map_algebraMap]; exact h1 i
  have le : ∑ i, D.roots.count (T i) ≤ D.roots.card := by
    have inj : Function.Injective T := fun i j h => by by_contra hij; exact hn i j hij h
    rw [← Multiset.toFinset_sum_count_eq, ← Finset.sum_image (f := fun a => D.roots.count a) (g := T) (fun i _ j _ h => inj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun _ _ _ => Nat.zero_le _)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact Multiset.mem_toFinset.2 (Multiset.count_pos.1 (by have := mul i; omega))
  have c := D.card_roots'
  rw [natDegree_map, hd] at c
  rw [Fin.sum_univ_three] at le
  have := mul 0; have := mul 1; have := mul 2
  omega

/-- The polynomial with the given coefficients. -/
theorem quartic_poly (c₀ c₁ c₂ c₃ c₄ : K) (h : (c₄ : ℝ) ≠ 0) : ∃ d : K[X], d.natDegree = 4 ∧ d.leadingCoeff = c₄ ∧
    ∀ T : ℝ, aeval T d = c₄ * T ^ 4 + c₃ * T ^ 3 + c₂ * T ^ 2 + c₁ * T + c₀ := by
  have h : c₄ ≠ 0 := fun e => h (by rw [e]; rfl)
  have n : (C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ : K[X]).natDegree = 4 := by compute_degree!
  refine ⟨_, n, ?_, fun T => by simp [Subfield.smul_def]; rfl⟩
  rw [leadingCoeff, n]; compute_degree!

/-! ### Vectors over `K` -/

variable {b : Module.Basis (Fin 3) ℝ E} {p q s t : E}

theorem _root_.LinearRelations.KVec.ray {v : E} (h : KVec K b v) (h0 : v ≠ 0) : IsKRay K b v := isKRay_iff.2 ⟨h0, v, h, 1, (one_smul _ _).symm⟩

theorem ray_smul {v : E} (h : IsKRay K b v) {r : ℝ} (r0 : r ≠ 0) : IsKRay K b (r • v) := by
  obtain ⟨h0, w, hw, c, e⟩ := isKRay_iff.1 h
  exact isKRay_iff.2 ⟨smul_ne_zero r0 h0, w, hw, r * c, by rw [e, smul_smul]⟩

theorem ray_mono {L : Subfield ℝ} (h : K ≤ L) {v : E} (hv : IsKRay K b v) : IsKRay L b v :=
  ⟨hv.1, hv.2.choose, hv.2.choose_spec.1, fun i => h (hv.2.choose_spec.2 i)⟩

theorem vec_mono {L : Subfield ℝ} (h : K ≤ L) {v : E} (hv : KVec K b v) : KVec L b v := fun i => h (hv i)

/-- The scale `k` for which `k (p × q)` has coordinates in `K`. -/
theorem exists_scale (hG : GramIn K b) (hp : KVec K b p) (hq : KVec K b q) (p0 : p ≠ 0) (q0 : q ≠ 0) (h : Different p q) :
    ∃ k : ℝ, k ≠ 0 ∧ KVec K b (k • cr p q) := by
  obtain ⟨n, hn, n0, c, c0, e⟩ := (kray_of_two hG (cr_ne p0 h) (hp.ray p0) (hq.ray q0) h (cr_l _ _) (cr_r _ _)).vec
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [e, smul_smul, inv_mul_cancel₀ c0, one_smul]; exact hn⟩

theorem scale_sq (hG : GramIn K b) (hp : KVec K b p) (hq : KVec K b q) (p0 : p ≠ 0) (h : Different p q) {k : ℝ}
    (hk : KVec K b (k • cr p q)) : k ^ 2 ∈ K := by
  have g := gram_pos p0 h
  have e : ⟪k • cr p q, k • cr p q⟫_ℝ = k ^ 2 * (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2) := by
    rw [real_inner_smul_left, real_inner_smul_right, crn]; ring
  have : k ^ 2 = ⟪k • cr p q, k • cr p q⟫_ℝ / (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2) := by rw [e, mul_div_cancel_right₀ _ g.ne']
  rw [this]
  exact K.div_mem (hk.inner hG hk) (K.sub_mem (K.mul_mem (hp.inner hG hp) (hq.inner hG hq)) (K.pow_mem (hp.inner hG hq) 2))

theorem par_vec (hG : GramIn K b) (hp : KVec K b p) (hq : KVec K b q) (p0 : p ≠ 0) (h : Different p q) {k T : ℝ}
    (hk : KVec K b (k • cr p q)) (hT : T ∈ K) : KVec K b (par p q k T) :=
  ((hp.smul (K.mul_mem (K.mul_mem (hp.inner hG hq) (scale_sq hG hp hq p0 h hk)) (K.pow_mem hT 2))).add (hk.smul hT)).add hq

/-- `p` itself is no first ray of a placement, so the leading coefficient is positive. -/
theorem dual_p_pos (h : Clean p q s t) : 0 < dual s t p := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  by_contra hn
  obtain ⟨y, y0, py, hy⟩ := exists_second p0 (not_lt.1 hn)
  obtain ⟨F, G, P, hF, -⟩ := exists_placement h p0 y0 py (by rw [con, real_inner_comm p q]; ring) hy
  exact (h.no_meet F G P).1 ‖p‖⁻¹ hF

/-- **The quartic.** -/
theorem exists_quartic (hG : GramIn K b) (hp : KVec K b p) (hq : KVec K b q) (hs : KVec K b s) (ht : KVec K b t) (h : Clean p q s t)
    {k : ℝ} (k0 : k ≠ 0) (hk : KVec K b (k • cr p q)) : ∃ d : K[X], d.natDegree = 4 ∧ 0 < (d.leadingCoeff : ℝ) ∧
      ∀ T : ℝ, aeval T d = dual s t (par p q k T) := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have k2 := scale_sq hG hp hq p0 h.pq' hk
  -- the numbers in `K`
  obtain ⟨c, hc⟩ : ∃ c : K, (c : ℝ) = ⟪p, q⟫_ℝ * k ^ 2 := ⟨⟨_, K.mul_mem (hp.inner hG hq) k2⟩, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c : K, (c : ℝ) = ⟪s, t⟫_ℝ := ⟨⟨_, hs.inner hG ht⟩, rfl⟩
  obtain ⟨a, ha⟩ : ∃ c : K, (c : ℝ) = ⟪p, q⟫_ℝ := ⟨⟨_, hp.inner hG hq⟩, rfl⟩
  obtain ⟨SS, hSS⟩ : ∃ c : K, (c : ℝ) = ⟪s, s⟫_ℝ := ⟨⟨_, hs.inner hG hs⟩, rfl⟩
  obtain ⟨TT, hTT⟩ : ∃ c : K, (c : ℝ) = ⟪t, t⟫_ℝ := ⟨⟨_, ht.inner hG ht⟩, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ c : K, (c : ℝ) = ⟪p, p⟫_ℝ := ⟨⟨_, hp.inner hG hp⟩, rfl⟩
  obtain ⟨QQ, hQQ⟩ : ∃ c : K, (c : ℝ) = ⟪q, q⟫_ℝ := ⟨⟨_, hq.inner hG hq⟩, rfl⟩
  obtain ⟨N, hN⟩ : ∃ c : K, (c : ℝ) = ⟪k • cr p q, k • cr p q⟫_ℝ := ⟨⟨_, hk.inner hG hk⟩, rfl⟩
  obtain ⟨s₂, h2⟩ : ∃ c : K, (c : ℝ) = ⟪s, p⟫_ℝ := ⟨⟨_, hs.inner hG hp⟩, rfl⟩
  obtain ⟨s₁, h1⟩ : ∃ c : K, (c : ℝ) = ⟪s, k • cr p q⟫_ℝ := ⟨⟨_, hs.inner hG hk⟩, rfl⟩
  obtain ⟨s₀, h0⟩ : ∃ c : K, (c : ℝ) = ⟪s, q⟫_ℝ := ⟨⟨_, hs.inner hG hq⟩, rfl⟩
  obtain ⟨t₂, g2⟩ : ∃ c : K, (c : ℝ) = ⟪t, p⟫_ℝ := ⟨⟨_, ht.inner hG hp⟩, rfl⟩
  obtain ⟨t₁, g1⟩ : ∃ c : K, (c : ℝ) = ⟪t, k • cr p q⟫_ℝ := ⟨⟨_, ht.inner hG hk⟩, rfl⟩
  obtain ⟨t₀, g0⟩ : ∃ c : K, (c : ℝ) = ⟪t, q⟫_ℝ := ⟨⟨_, ht.inner hG hq⟩, rfl⟩
  have S : ∀ T : ℝ, ⟪s, par p q k T⟫_ℝ = c * s₂ * T ^ 2 + s₁ * T + s₀ := fun T => by
    rw [hc, h2, h1, h0, par, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right s (k • cr p q) T]; ring
  have T' : ∀ T : ℝ, ⟪t, par p q k T⟫_ℝ = c * t₂ * T ^ 2 + t₁ * T + t₀ := fun T => by
    rw [hc, g2, g1, g0, par, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right t (k • cr p q) T]; ring
  have XX : ∀ T : ℝ, ⟪par p q k T, par p q k T⟫_ℝ = c ^ 2 * PP * T ^ 4 + (N + 2 * c * a) * T ^ 2 + QQ := fun T => by
    rw [hc, hPP, hN, ha, hQQ]
    simp only [par, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, inner_cr_left, inner_cr_right, cr_l,
      cr_r, real_inner_comm p q]
    ring
  have tw : ((2 : K) : ℝ) = 2 := rfl
  have L : ((2 * c' * (c * s₂) * (c * t₂) + SS * (c * t₂) ^ 2 + TT * (c * s₂) ^ 2 + (c' ^ 2 - SS * TT) * (c ^ 2 * PP) : K) : ℝ) =
      (⟪p, q⟫_ℝ * k ^ 2) ^ 2 * dual s t p := by
    push_cast
    rw [tw, dual, hc, hc', h2, g2, hSS, hTT, hPP]; ring
  have Lp : 0 < (⟪p, q⟫_ℝ * k ^ 2) ^ 2 * dual s t p := mul_pos (sq_pos_of_ne_zero (mul_ne_zero h.pq (pow_ne_zero 2 k0))) (dual_p_pos h)
  obtain ⟨d, d1, d2, d3⟩ := quartic_poly
    (2 * c' * s₀ * t₀ + SS * t₀ ^ 2 + TT * s₀ ^ 2 + (c' ^ 2 - SS * TT) * QQ)
    (2 * c' * (s₁ * t₀ + s₀ * t₁) + 2 * SS * t₁ * t₀ + 2 * TT * s₁ * s₀)
    (2 * c' * (c * s₂ * t₀ + s₁ * t₁ + s₀ * (c * t₂)) + SS * (2 * (c * t₂) * t₀ + t₁ ^ 2) + TT * (2 * (c * s₂) * s₀ + s₁ ^ 2)
      + (c' ^ 2 - SS * TT) * (N + 2 * c * a))
    (2 * c' * (c * s₂ * t₁ + s₁ * (c * t₂)) + 2 * SS * (c * t₂) * t₁ + 2 * TT * (c * s₂) * s₁)
    (2 * c' * (c * s₂) * (c * t₂) + SS * (c * t₂) ^ 2 + TT * (c * s₂) ^ 2 + (c' ^ 2 - SS * TT) * (c ^ 2 * PP)) (by rw [L]; exact Lp.ne')
  refine ⟨d, d1, by rw [d2, L]; exact Lp, fun T => ?_⟩
  rw [d3, dual, S, T', XX, ← hc', ← hSS, ← hTT]
  push_cast
  rw [tw]
  ring

/-- **The second base over `L(√D)`.**  `x, s, t` over `L`; `y` is orthogonal to `x` and on the second conic. -/
theorem second_ray {L : Subfield ℝ} (hG : GramIn L b) (hs : KVec L b s) (ht : KVec L b t) (hc : ⟪s, t⟫_ℝ ≠ 0) {x y : E}
    (hx : KVec L b x) (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : ⟪x, y⟫_ℝ = 0) (hy : con s t y = 0) :
    ∃ D ∈ L, 0 ≤ D ∧ (dual s t x = 0 → D = 0) ∧ IsKRay (rootsField L {D}) b y := by
  obtain ⟨e, f, he, hf, xe, xf, ind⟩ := exists_plane hG hx x0
  have e0 : e ≠ 0 := by rintro rfl; exact one_ne_zero (ind 1 0 (by simp)).1
  have df : Different e f := fun r h => one_ne_zero (ind (-r) 1 (by rw [h]; module)).2
  obtain ⟨a, c, rfl⟩ := span_plane x0 xe xf ind xy
  have mc : ∀ {v}, KVec L b v → con s t v ∈ L := fun hv =>
    L.sub_mem (L.mul_mem (hs.inner hG hv) (ht.inner hG hv)) (L.mul_mem (hs.inner hG ht) (hv.inner hG hv))
  have mp : pol s t e f ∈ L := by
    refine L.sub_mem (L.div_mem (L.add_mem (L.mul_mem (hs.inner hG he) (ht.inner hG hf)) (L.mul_mem (hs.inner hG hf) (ht.inner hG he)))
      (two_mem L)) (L.mul_mem (hs.inner hG ht) (he.inner hG hf))
  have nl := fun h1 h2 h3 => no_line hc e0 df h1 h2 h3
  obtain ⟨r, hr⟩ : ∃ r : ℝ, cr e f = r • x := parallel e0 df x0 (cr_l _ _) (cr_r _ _) xe xf
  have dd := dual_cr s t e f
  rw [hr, dual_smul] at dd
  rw [con_comb] at hy
  have mA := mc he; have mC := mc hf
  generalize con s t e = A at *
  generalize con s t f = C at *
  generalize pol s t e f = B at *
  have D0 : 0 ≤ B ^ 2 - A * C := by
    by_contra hn
    by_cases a0 : a = 0
    · subst a0
      have c0 : c ≠ 0 := by rintro rfl; simp at y0
      have : C = 0 := (mul_eq_zero.1 (by linarith : c ^ 2 * C = 0)).resolve_left (pow_ne_zero 2 c0)
      subst this; nlinarith [sq_nonneg B]
    · have h1 : (a * A + c * B) ^ 2 + (A * C - B ^ 2) * c ^ 2 = 0 := by linear_combination A * hy
      have h2 := mul_nonneg (not_le.1 hn |> fun h => (by linarith : 0 ≤ A * C - B ^ 2)) (sq_nonneg c)
      have h3 : (a * A + c * B) ^ 2 = 0 := by nlinarith [sq_nonneg (a * A + c * B)]
      have h4 : (A * C - B ^ 2) * c ^ 2 = 0 := by linarith
      have c0 : c = 0 := by
        rcases mul_eq_zero.1 h4 with h | h
        · linarith
        · exact pow_eq_zero_iff two_ne_zero |>.1 h
      rw [c0] at h3
      have : a * A = 0 := by have := pow_eq_zero_iff two_ne_zero |>.1 h3; linarith
      have A0 := (mul_eq_zero.1 this).resolve_left a0
      subst A0; nlinarith [sq_nonneg B]
  have mD : B ^ 2 - A * C ∈ L := L.sub_mem (L.pow_mem mp 2) (L.mul_mem mA mC)
  refine ⟨_, mD, D0, fun h => by rw [h, mul_zero] at dd; linarith, ?_⟩
  have up : ∀ {v}, KVec L b v → KVec (rootsField L {B ^ 2 - A * C}) b v := fun hv => vec_mono (fun r hr => mem_roots hr) hv
  have mR := sqrt_mem (K := L) (B ^ 2 - A * C)
  have sR := Real.sq_sqrt D0
  set R := √(B ^ 2 - A * C) with hR
  by_cases A0 : A = 0
  · subst A0
    by_cases c0 : c = 0
    · subst c0
      exact isKRay_iff.2 ⟨y0, e, up he, a, by simp⟩
    · have h1 : 2 * a * B + c * C = 0 := by
        refine (mul_eq_zero.1 (?_ : c * _ = 0)).resolve_left c0; linear_combination hy
      have B0 : B ≠ 0 := by
        rintro rfl
        have : C = 0 := (mul_eq_zero.1 (by linarith : c * C = 0)).resolve_left c0
        exact nl rfl this rfl
      refine isKRay_iff.2 ⟨y0, (-C) • e + (2 * B) • f, up ((he.smul (L.neg_mem mC)).add (hf.smul (L.mul_mem (two_mem L) mp))),
        c / (2 * B), ?_⟩
      rw [smul_add, smul_smul, smul_smul]
      congr 2
      · field_simp; linarith
      · field_simp
  · have h1 : (a * A + c * B - c * R) * (a * A + c * B + c * R) = 0 := by linear_combination A * hy - c ^ 2 * sR
    have fin : ∀ R' : ℝ, R' ∈ rootsField L {B ^ 2 - A * C} → a * A + c * B = c * R' → IsKRay (rootsField L {B ^ 2 - A * C}) b (a • e + c • f) := by
      intro R' mR' h
      refine isKRay_iff.2 ⟨y0, (R' - B) • e + A • f, ((up he).smul (sub_mem mR' (mem_roots mp))).add ((up hf).smul (mem_roots mA)), c / A, ?_⟩
      rw [smul_add, smul_smul, smul_smul]
      congr 2
      · field_simp; linarith
      · field_simp
    rcases mul_eq_zero.1 h1 with h | h
    · exact fin R mR (by linarith)
    · exact fin (-R) (neg_mem mR) (by linarith)

end FourAngles
