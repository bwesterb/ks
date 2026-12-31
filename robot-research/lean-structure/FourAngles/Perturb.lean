import FourAngles.Conic

/-! # Placements near a given placement (057zzr, section 3)

No compactness is needed: the second base is given by a formula with one small unknown `σ`, a root of a quadratic equation. -/

open scoped InnerProductSpace Topology
open TriangleRules ThreeSquares LinearRelations Filter

namespace FourAngles

/-! ### A small root -/

/-- `A σ² + 2 B σ + C = 0` has a small root if `C` is small, `A C ≤ B²` and not both `A` and `B` are small. -/
theorem small_root {A B C : ℝ → ℝ} {a : ℝ} (hA : ContinuousAt A a) (hB : ContinuousAt B a) (hC : ContinuousAt C a) (c0 : C a = 0)
    (h : A a ≠ 0 ∨ B a ≠ 0) {δ : ℝ} (d0 : 0 < δ) :
    ∀ᶠ t in 𝓝 a, A t * C t ≤ B t ^ 2 → ∃ u : ℝ, |u| < δ ∧ A t * u ^ 2 + 2 * B t * u + C t = 0 := by
  have cR : ContinuousAt (fun t => √(B t ^ 2 - A t * C t)) a := ((hB.pow 2).sub (hA.mul hC)).sqrt
  have small : ∀ {u : ℝ → ℝ}, ContinuousAt u a → u a = 0 → ∀ᶠ t in 𝓝 a, |u t| < δ := fun {u} hu h0 => by
    have : ContinuousAt (fun t => |u t|) a := hu.abs
    exact this.eventually_lt continuousAt_const (by simpa [h0] using d0)
  have Ra : √(B a ^ 2 - A a * C a) = |B a| := by rw [c0, mul_zero, sub_zero, Real.sqrt_sq_eq_abs]
  by_cases b0 : B a = 0
  · have a0 := h.resolve_right (not_not.2 b0)
    have cu : ContinuousAt (fun t => (-B t + √(B t ^ 2 - A t * C t)) / A t) a := (hB.neg.add cR).div hA a0
    filter_upwards [small cu (by rw [Ra, b0]; simp), hA.eventually_ne a0] with t h1 h2 h3
    refine ⟨_, h1, ?_⟩
    have := Real.sq_sqrt (sub_nonneg.2 h3)
    field_simp
    linear_combination this
  · rcases lt_or_gt_of_ne b0 with b | b
    · have n : B a - √(B a ^ 2 - A a * C a) ≠ 0 := by rw [Ra, abs_of_neg b]; intro h; linarith
      have cd := hB.sub cR
      have cu : ContinuousAt (fun t => -C t / (B t - √(B t ^ 2 - A t * C t))) a := hC.neg.div cd n
      filter_upwards [small cu (by simp [c0]), cd.eventually_ne n] with t h1 h2 h3
      have h2 : B t - √(B t ^ 2 - A t * C t) ≠ 0 := h2
      refine ⟨_, h1, ?_⟩
      have := Real.sq_sqrt (sub_nonneg.2 h3)
      field_simp
      linear_combination C t * this
    · have n : B a + √(B a ^ 2 - A a * C a) ≠ 0 := by rw [Ra, abs_of_pos b]; intro h; linarith
      have cd := hB.add cR
      have cu : ContinuousAt (fun t => -C t / (B t + √(B t ^ 2 - A t * C t))) a := hC.neg.div cd n
      filter_upwards [small cu (by simp [c0]), cd.eventually_ne n] with t h1 h2 h3
      have h2 : B t + √(B t ^ 2 - A t * C t) ≠ 0 := h2
      refine ⟨_, h1, ?_⟩
      have := Real.sq_sqrt (sub_nonneg.2 h3)
      field_simp
      linear_combination C t * this

/-! ### Placements from two directions -/

variable {p q s t : E} {F G F' G' : Fin 3 → E}

theorem Clean.ne (h : Clean p q s t) : p ≠ 0 ∧ q ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  exacts [h.pq (inner_zero_left _), h.pq (inner_zero_right _), h.st (inner_zero_left _), h.st (inner_zero_right _)]

theorem nz_unit {u : E} (h : ‖u‖ = 1) : nz u = u := by rw [nz, h, inv_one, one_smul]

theorem unit_ne {u : E} (h : ‖u‖ = 1) : u ≠ 0 := by rintro rfl; simp at h

/-- The placement given by `x` and `y`; the numbers `r` fix the signs. -/
noncomputable def place (p q s t : E) (r : Fin 4 → ℝ) (x y : E) : (Fin 3 → E) × (Fin 3 → E) :=
  (![nz x, nz (r 0 • cr x p), nz (r 1 • cr x q)], ![nz y, nz (r 2 • cr y s), nz (r 3 • cr y t)])

theorem perp_nz' {a u : E} (h : ⟪u, a⟫_ℝ = 0) : ⟪nz u, a⟫_ℝ = 0 := sw (perp_nz (sw h))

theorem orth_fin {a b c : E} (h1 : ⟪a, b⟫_ℝ = 0) (h2 : ⟪a, c⟫_ℝ = 0) (h3 : ⟪b, c⟫_ℝ = 0) :
    ∀ i j : Fin 3, i ≠ j → ⟪(![a, b, c] : Fin 3 → E) i, (![a, b, c] : Fin 3 → E) j⟫_ℝ = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h1 | exact h2 | exact h3 | exact sw h1 | exact sw h2 | exact sw h3

theorem all_fin {P : E → Prop} {a b c : E} (h1 : P a) (h2 : P b) (h3 : P c) : ∀ i : Fin 3, P ((![a, b, c] : Fin 3 → E) i) := by
  intro i; fin_cases i <;> assumption

/-- Two orthogonal directions on the two conics: a placement. -/
theorem exists_placement (h : Clean p q s t) {x y : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : ⟪x, y⟫_ℝ = 0) (hx : con p q x = 0)
    (hy : con s t y = 0) : ∃ F G, Placement p q s t F G ∧ F 0 = nz x ∧ G 0 = nz y := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  obtain ⟨u, v, u0, v0, h1, h2, h3, h4, h5⟩ := base_of_con p0 q0 h.pq' x0 hx
  obtain ⟨w, z, w0, z0, k1, k2, k3, k4, k5⟩ := base_of_con s0 t0 h.st' y0 hy
  refine ⟨![nz x, nz u, nz v], ![nz y, nz w, nz z], ⟨⟨all_fin (P := fun a => a ≠ 0) (unit_ne (norm_nz x0)) (unit_ne (norm_nz u0))
    (unit_ne (norm_nz v0)), all_fin (P := fun a => a ≠ 0) (unit_ne (norm_nz y0)) (unit_ne (norm_nz w0)) (unit_ne (norm_nz z0)),
    orth_fin (inner_nz_zero h1) (inner_nz_zero h2) (inner_nz_zero h3), orth_fin (inner_nz_zero k1) (inner_nz_zero k2) (inner_nz_zero k3),
    inner_nz_zero xy, perp_nz h4, perp_nz h5, perp_nz k4, perp_nz k5⟩,
    all_fin (P := fun a => ‖a‖ = 1) (norm_nz x0) (norm_nz u0) (norm_nz v0),
    all_fin (P := fun a => ‖a‖ = 1) (norm_nz y0) (norm_nz w0) (norm_nz z0)⟩, rfl, rfl⟩

theorem Different.unscale {a x : E} (h : Different a (nz x)) : Different a x := fun r e => h (‖x‖⁻¹ * r) (by
  rw [nz, mul_smul, ← e])

/-- Such directions never meet `p, q` or `s, t`. -/
theorem Clean.away (h : Clean p q s t) {x y : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : ⟪x, y⟫_ℝ = 0) (hx : con p q x = 0)
    (hy : con s t y = 0) : cr x p ≠ 0 ∧ cr x q ≠ 0 ∧ cr y s ≠ 0 ∧ cr y t ≠ 0 := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  obtain ⟨F, G, P, hF, hG⟩ := exists_placement h x0 y0 xy hx hy
  obtain ⟨h1, h2, h3, h4⟩ := h.no_meet F G P
  rw [hF] at h1 h2; rw [hG] at h3 h4
  exact ⟨cr_ne x0 (h1.unscale.symm' p0), cr_ne x0 (h2.unscale.symm' q0), cr_ne y0 (h3.unscale.symm' s0), cr_ne y0 (h4.unscale.symm' t0)⟩

theorem place_placement (h : Clean p q s t) {r : Fin 4 → ℝ} (r0 : ∀ i, r i ≠ 0) {x y : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : ⟪x, y⟫_ℝ = 0)
    (hx : con p q x = 0) (hy : con s t y = 0) : Placement p q s t (place p q s t r x y).1 (place p q s t r x y).2 := by
  obtain ⟨a1, a2, a3, a4⟩ := h.away x0 y0 xy hx hy
  have b1 := smul_ne_zero (r0 0) a1; have b2 := smul_ne_zero (r0 1) a2; have b3 := smul_ne_zero (r0 2) a3; have b4 := smul_ne_zero (r0 3) a4
  have o : ∀ {a b : E} (c : ℝ), ⟪a, b⟫_ℝ = 0 → ⟪a, c • b⟫_ℝ = 0 := fun c e => by rw [real_inner_smul_right, e, mul_zero]
  have key : ∀ {p q x : E}, con p q x = 0 → ⟪cr x p, cr x q⟫_ℝ = 0 := fun {p q x} hx => by
    rw [inner_cr_cr, real_inner_comm q x]; rw [con] at hx; linarith
  have o' : ∀ {a b : E} (c d : ℝ), ⟪a, b⟫_ℝ = 0 → ⟪c • a, d • b⟫_ℝ = 0 := fun c d e => by
    rw [real_inner_smul_left, real_inner_smul_right, e, mul_zero, mul_zero]
  exact ⟨⟨all_fin (P := fun a => a ≠ 0) (unit_ne (norm_nz x0)) (unit_ne (norm_nz b1)) (unit_ne (norm_nz b2)),
    all_fin (P := fun a => a ≠ 0) (unit_ne (norm_nz y0)) (unit_ne (norm_nz b3)) (unit_ne (norm_nz b4)),
    orth_fin (inner_nz_zero (o _ (inner_cr_left _ _))) (inner_nz_zero (o _ (inner_cr_left _ _))) (inner_nz_zero (o' _ _ (key hx))),
    orth_fin (inner_nz_zero (o _ (inner_cr_left _ _))) (inner_nz_zero (o _ (inner_cr_left _ _))) (inner_nz_zero (o' _ _ (key hy))),
    inner_nz_zero xy, perp_nz (o _ (inner_cr_right _ _)), perp_nz (o _ (inner_cr_right _ _)), perp_nz (o _ (inner_cr_right _ _)),
    perp_nz (o _ (inner_cr_right _ _))⟩, all_fin (P := fun a => ‖a‖ = 1) (norm_nz x0) (norm_nz b1) (norm_nz b2),
    all_fin (P := fun a => ‖a‖ = 1) (norm_nz y0) (norm_nz b3) (norm_nz b4)⟩

/-- Two directions at right angles to the same two different directions. -/
theorem along {a b u w : E} (a0 : a ≠ 0) (h : Different a b) (w0 : w ≠ 0) (h1 : ⟪u, a⟫_ℝ = 0) (h2 : ⟪u, b⟫_ℝ = 0) (h3 : ⟪w, a⟫_ℝ = 0)
    (h4 : ⟪w, b⟫_ℝ = 0) : ∃ r : ℝ, u = r • w := parallel a0 h w0 h1 h2 h3 h4

/-- What a placement gives: both conics, and `u, v, w, z` as cross products. -/
theorem Placement.data (h : Clean p q s t) (P : Placement p q s t F G) : con p q (F 0) = 0 ∧ con s t (G 0) = 0 ∧
    ∃ r : Fin 4 → ℝ, (∀ i, r i ≠ 0) ∧ F 1 = r 0 • cr (F 0) p ∧ F 2 = r 1 • cr (F 0) q ∧ G 1 = r 2 • cr (G 0) s ∧ G 2 = r 3 • cr (G 0) t := by
  have B := P.bases
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have cx := con_of_base B.f_ne B.f_orth B.pu B.qv
  have cy := con_of_base B.g_ne B.g_orth B.sw B.tz
  obtain ⟨h1, h2, h3, h4⟩ := h.no_meet F G P
  obtain ⟨a1, a2, a3, a4⟩ := h.away (B.f_ne 0) (B.g_ne 0) B.xy cx cy
  obtain ⟨r1, e1⟩ := along p0 h1 a1 (sw B.pu) (B.f_orth 1 0 (by decide)) (cr_r _ _) (cr_l _ _)
  obtain ⟨r2, e2⟩ := along q0 h2 a2 (sw B.qv) (B.f_orth 2 0 (by decide)) (cr_r _ _) (cr_l _ _)
  obtain ⟨r3, e3⟩ := along s0 h3 a3 (sw B.sw) (B.g_orth 1 0 (by decide)) (cr_r _ _) (cr_l _ _)
  obtain ⟨r4, e4⟩ := along t0 h4 a4 (sw B.tz) (B.g_orth 2 0 (by decide)) (cr_r _ _) (cr_l _ _)
  refine ⟨cx, cy, ![r1, r2, r3, r4], fun i => ?_, e1, e2, e3, e4⟩
  fin_cases i <;> rintro (rfl : _ = (0 : ℝ))
  · exact B.f_ne 1 (by rw [e1, zero_smul])
  · exact B.f_ne 2 (by rw [e2, zero_smul])
  · exact B.g_ne 1 (by rw [e3, zero_smul])
  · exact B.g_ne 2 (by rw [e4, zero_smul])

theorem cont_nz {X : Type*} [TopologicalSpace X] {f : X → E} {a : X} (hf : ContinuousAt f a) (h : f a ≠ 0) :
    ContinuousAt (fun x => nz (f x)) a := (hf.norm.inv₀ (norm_ne_zero_iff.2 h)).smul hf

theorem cont_cr {X : Type*} [TopologicalSpace X] {f g : X → E} {a : X} (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x => cr (f x) (g x)) a := by
  have c : Continuous fun z : E × E => cr z.1 z.2 := by unfold cr; fun_prop
  exact ContinuousAt.comp (f := fun x => (f x, g x)) c.continuousAt (hf.prodMk hg)

/-- The formula `place` is continuous and gives back the placement we started from. -/
theorem near_place (h : Clean p q s t) (P : Placement p q s t F G) : ∃ r : Fin 4 → ℝ, (∀ i, r i ≠ 0) ∧ ∀ ε > 0,
    ∀ᶠ z in 𝓝 (F 0, G 0), Near ε F G (place p q s t r z.1 z.2).1 (place p q s t r z.1 z.2).2 := by
  obtain ⟨cx, cy, r, r0, e1, e2, e3, e4⟩ := P.data h
  refine ⟨r, r0, fun ε hε => ?_⟩
  have B := P.bases
  have near : ∀ {φ : E × E → E} {u : E}, ContinuousAt φ (F 0, G 0) → φ (F 0, G 0) = u → ‖u‖ = 1 →
      ∀ᶠ z in 𝓝 (F 0, G 0), ‖nz (φ z) - u‖ < ε := fun {φ u} hφ e hu => by
    have c := cont_nz hφ (by rw [e]; exact unit_ne hu)
    have : ContinuousAt (fun z => ‖nz (φ z) - u‖) (F 0, G 0) := (c.sub continuousAt_const).norm
    exact this.eventually_lt continuousAt_const (by simpa [e, nz_unit hu] using hε)
  have c1 : ContinuousAt (fun z : E × E => z.1) (F 0, G 0) := continuousAt_fst
  have c2 : ContinuousAt (fun z : E × E => z.2) (F 0, G 0) := continuousAt_snd
  have k : ∀ {φ : E × E → E} (c : ℝ) (w : E), ContinuousAt φ (F 0, G 0) → ContinuousAt (fun z => c • cr (φ z) w) (F 0, G 0) :=
    fun c w hφ => (cont_cr hφ continuousAt_const).const_smul c
  filter_upwards [near c1 rfl (P.F_unit 0), near (k (r 0) p c1) e1.symm (P.F_unit 1), near (k (r 1) q c1) e2.symm (P.F_unit 2),
    near c2 rfl (P.G_unit 0), near (k (r 2) s c2) e3.symm (P.G_unit 1), near (k (r 3) t c2) e4.symm (P.G_unit 2)] with z a1 a2 a3 a4 a5 a6
  constructor <;> intro i <;> fin_cases i <;> assumption

/-! ### Along the first conic -/

theorem cont_par (p q : E) (k : ℝ) : Continuous (par p q k) := by unfold par; fun_prop

/-- **The second base follows.**  Near the parameter of a placement every parameter with `dual ≤ 0` belongs to a placement near the
given one. -/
theorem nearby (h : Clean p q s t) (P : Placement p q s t F G) {k r₀ T₀ : ℝ} (r0 : r₀ ≠ 0) (e : F 0 = r₀ • par p q k T₀) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T in 𝓝 T₀, dual s t (par p q k T) ≤ 0 →
      ∃ F' G', Placement p q s t F' G' ∧ Near ε F G F' G' ∧ ∃ r : ℝ, r ≠ 0 ∧ F' 0 = r • par p q k T := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  obtain ⟨cx, cy, -⟩ := P.data h
  obtain ⟨r, r1, N⟩ := near_place h P
  have B := P.bases
  let x : ℝ → E := fun T => r₀ • par p q k T
  have xe : x T₀ = F 0 := e.symm
  have xn : ∀ T, x T ≠ 0 := fun T => smul_ne_zero r0 (par_ne p0 h.pq' T)
  have xc : Continuous x := (cont_par p q k).const_smul r₀
  let e₁ : ℝ → E := fun T => G 0 - (⟪x T, G 0⟫_ℝ / ⟪x T, x T⟫_ℝ) • x T
  let e₂ : ℝ → E := fun T => cr (x T) (G 0)
  have qc : ContinuousAt (fun T => ⟪x T, G 0⟫_ℝ / ⟪x T, x T⟫_ℝ) T₀ :=
    ContinuousAt.div (xc.inner continuous_const).continuousAt (xc.inner xc).continuousAt (inner_self_ne_zero.2 (xn _))
  have ec₁ : ContinuousAt e₁ T₀ := continuousAt_const.sub (qc.smul xc.continuousAt)
  have ec₂ : ContinuousAt e₂ T₀ := cont_cr xc.continuousAt continuousAt_const
  have e₁0 : e₁ T₀ = G 0 := by simp only [e₁]; rw [xe, B.xy]; simp
  have o₁ : ∀ T, ⟪x T, e₁ T⟫_ℝ = 0 := fun T => by
    simp only [e₁]; rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.2 (xn T)), sub_self]
  have o₂ : ∀ T, ⟪x T, e₂ T⟫_ℝ = 0 := fun T => inner_cr_left _ _
  have e₂1 : ∀ T, e₂ T = cr (x T) (e₁ T) := fun T => by
    simp only [e₁, e₂]; ext i; fin_cases i <;> simp [cr] <;> ring
  -- continuity of the pair
  have pc : ContinuousAt (fun z : ℝ × ℝ => (x z.1, e₁ z.1 + z.2 • e₂ z.1)) (T₀, 0) := by
    have f1 : ContinuousAt (fun z : ℝ × ℝ => z.1) (T₀, 0) := continuousAt_fst
    have g1 : ContinuousAt (fun z : ℝ × ℝ => e₁ z.1) (T₀, 0) := ContinuousAt.comp (f := fun z : ℝ × ℝ => z.1) (x := (T₀, 0)) ec₁ f1
    have g2 : ContinuousAt (fun z : ℝ × ℝ => e₂ z.1) (T₀, 0) := ContinuousAt.comp (f := fun z : ℝ × ℝ => z.1) (x := (T₀, 0)) ec₂ f1
    exact ContinuousAt.prodMk (xc.continuousAt.comp f1) (g1.add (continuousAt_snd.smul g2))
  have ev := pc.eventually (p := fun z => Near ε F G (place p q s t r z.1 z.2).1 (place p q s t r z.1 z.2).2)
    (by simp only [zero_smul, add_zero]; rw [xe, e₁0]; exact N ε hε)
  rw [nhds_prod_eq, eventually_prod_iff] at ev
  obtain ⟨pa, ha, pb, hb, hab⟩ := ev
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 hb
  -- the quadratic equation
  have dc : Continuous fun z : E × E => pol s t z.1 z.2 := by unfold pol; fun_prop
  have cc : Continuous fun z : E => con s t z := by unfold con; fun_prop
  have R := small_root (A := fun T => con s t (e₂ T)) (B := fun T => pol s t (e₁ T) (e₂ T)) (C := fun T => con s t (e₁ T)) (a := T₀)
    (cc.continuousAt.comp ec₂) (ContinuousAt.comp (f := fun T => (e₁ T, e₂ T)) dc.continuousAt (ec₁.prodMk ec₂)) (cc.continuousAt.comp ec₁)
    (by simp only [e₁0]; exact cy) (by
      by_contra hn
      push Not at hn
      simp only [e₁0] at hn
      refine no_line h.st (B.g_ne 0) (fun c hc => ?_) cy hn.1 hn.2
      have h1 : ⟪G 0, e₂ T₀⟫_ℝ = 0 := inner_cr_right _ _
      rw [hc, real_inner_smul_right] at h1
      have c0 := (mul_eq_zero.1 h1).resolve_right (inner_self_ne_zero.2 (B.g_ne 0))
      have h2 := inner_cr_cr (x T₀) (G 0) (x T₀) (G 0)
      have h3 : cr (x T₀) (G 0) = 0 := by rw [show cr (x T₀) (G 0) = e₂ T₀ from rfl, hc, c0, zero_smul]
      rw [h3, inner_zero_left, xe, B.xy, zero_mul, sub_zero] at h2
      exact mul_ne_zero (inner_self_ne_zero.2 (B.f_ne 0)) (inner_self_ne_zero.2 (B.g_ne 0)) h2.symm) d0
  have e1n : ∀ᶠ T in 𝓝 T₀, e₁ T ≠ 0 := ec₁.eventually_ne (by rw [e₁0]; exact B.g_ne 0)
  filter_upwards [ha, R, e1n] with T a1 a2 a3 hd
  have dx : dual s t (x T) ≤ 0 := by
    simp only [x]; rw [dual_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd
  obtain ⟨u, hu, eu⟩ := a2 (by
    have k := dual_cr s t (e₁ T) (cr (x T) (e₁ T))
    rw [cr_cr, o₁, zero_smul, sub_zero, dual_smul, ← e₂1] at k
    have := mul_nonneg (sq_nonneg ⟪e₁ T, e₁ T⟫_ℝ) (neg_nonneg.2 dx)
    linarith)
  have nr := hab a1 (hδ (show dist u 0 < δ by rwa [Real.dist_eq, sub_zero]))
  set y := e₁ T + u • e₂ T with hy
  have y0 : y ≠ 0 := fun h0 => by
    have h1 := congrArg (fun v => ⟪e₁ T, v⟫_ℝ) h0
    simp only [hy, inner_add_right, real_inner_smul_right, inner_zero_right] at h1
    rw [e₂1, inner_cr_right, mul_zero, add_zero] at h1
    exact a3 (inner_self_eq_zero.1 h1)
  have cy' : con s t y = 0 := by
    have := con_comb s t (e₁ T) (e₂ T) 1 u
    rw [one_smul] at this
    rw [hy, this]; linarith
  have cx' : con p q (x T) = 0 := by simp only [x]; rw [con_smul, par_con, mul_zero]
  have xy : ⟪x T, y⟫_ℝ = 0 := by rw [hy, inner_add_right, real_inner_smul_right, o₁, o₂]; ring
  refine ⟨_, _, place_placement h r1 (xn T) y0 xy cx' cy', nr, ‖x T‖⁻¹ * r₀, mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (xn T))) r0, ?_⟩
  show nz (x T) = _
  rw [mul_smul]; rfl

/-! ### Uniqueness -/

/-- Placements with the same `x`, where the second conic touches the plane of `x`: the same six rays. -/
theorem same_rays (h : Clean p q s t) (P : Placement p q s t F G) (P' : Placement p q s t F' G') (hd : dual s t (F 0) = 0)
    (e : ∃ r : ℝ, F' 0 = r • F 0) : (∀ i, ∃ r : ℝ, F' i = r • F i) ∧ ∀ i, ∃ r : ℝ, G' i = r • G i := by
  have B := P.bases; have B' := P'.bases
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  obtain ⟨cx, cy, -⟩ := P.data h
  obtain ⟨cx', cy', -⟩ := P'.data h
  obtain ⟨h1, h2, h3, h4⟩ := h.no_meet F G P
  have tr : ∀ {a b c : E}, (∃ r : ℝ, a = r • b) → a ≠ 0 → ⟪c, a⟫_ℝ = 0 → ⟪c, b⟫_ℝ = 0 := fun ⟨r, e⟩ a0 hc => by
    rw [e, real_inner_smul_right] at hc
    exact (mul_eq_zero.1 hc).resolve_left (by rintro rfl; rw [zero_smul] at e; exact a0 e)
  have e' := second_unique h.st (B.f_ne 0) hd (B.g_ne 0) B.xy (sw (tr e (B'.f_ne 0) (sw B'.xy))) cy cy'
  constructor <;> intro i <;> fin_cases i
  · exact e
  · exact along p0 h1 (B.f_ne 1) (sw B'.pu) (tr e (B'.f_ne 0) (B'.f_orth 1 0 (by decide))) (sw B.pu) (B.f_orth 1 0 (by decide))
  · exact along q0 h2 (B.f_ne 2) (sw B'.qv) (tr e (B'.f_ne 0) (B'.f_orth 2 0 (by decide))) (sw B.qv) (B.f_orth 2 0 (by decide))
  · exact e'
  · exact along s0 h3 (B.g_ne 1) (sw B'.sw) (tr e' (B'.g_ne 0) (B'.g_orth 1 0 (by decide))) (sw B.sw) (B.g_orth 1 0 (by decide))
  · exact along t0 h4 (B.g_ne 2) (sw B'.tz) (tr e' (B'.g_ne 0) (B'.g_orth 2 0 (by decide))) (sw B.tz) (B.g_orth 2 0 (by decide))

theorem unit_sign {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : ∃ r : ℝ, b = r • a) : b = a ∨ b = -a := by
  obtain ⟨r, rfl⟩ := h
  rw [norm_smul, ha, mul_one, Real.norm_eq_abs] at hb
  rcases (abs_eq zero_le_one).1 hb with rfl | rfl
  · left; rw [one_smul]
  · right; rw [neg_one_smul]

theorem unit_eq {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : ∃ r : ℝ, b = r • a) (hd : ‖b - a‖ < 1) : b = a := by
  rcases unit_sign ha hb h with e | e
  · exact e
  · exfalso
    have : b - a = (-2 : ℝ) • a := by rw [e]; module
    rw [this, norm_smul, ha] at hd
    norm_num at hd

/-- If near the parameter of a placement no other parameter has `dual ≤ 0`, and `dual = 0` there, the placement is isolated. -/
theorem isolated_of (h : Clean p q s t) (P : Placement p q s t F G) {k r₀ T₀ : ℝ} (k0 : k ≠ 0) (r0 : r₀ ≠ 0)
    (e : F 0 = r₀ • par p q k T₀) (hd : dual s t (par p q k T₀) = 0) (hn : ∀ᶠ T in 𝓝 T₀, dual s t (par p q k T) ≤ 0 → T = T₀) :
    Isolated p q s t F G := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have g := gram_pos p0 h.pq'
  -- the parameter as a function of `x`
  let τ : E → ℝ := fun x => ⟪cr p q, x⟫_ℝ / (k * (⟪p, p⟫_ℝ * ⟪q, x⟫_ℝ - ⟪p, q⟫_ℝ * ⟪p, x⟫_ℝ))
  have τe : ∀ {r T : ℝ}, r ≠ 0 → τ (r • par p q k T) = T := fun {r T} hr => by
    simp only [τ, real_inner_smul_right]
    have h1 := par_m (p := p) (q := q) (k := k) T
    have h2 := par_n (p := p) (q := q) (k := k) T
    rw [h2, show k * (⟪p, p⟫_ℝ * (r * ⟪q, par p q k T⟫_ℝ) - ⟪p, q⟫_ℝ * (r * ⟪p, par p q k T⟫_ℝ)) =
      k * (r * (⟪p, p⟫_ℝ * ⟪q, par p q k T⟫_ℝ - ⟪p, q⟫_ℝ * ⟪p, par p q k T⟫_ℝ)) by ring, h1]
    have := g.ne'
    field_simp
  have τc : ContinuousAt τ (F 0) := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [e, real_inner_smul_right, real_inner_smul_right]
    have h1 := par_m (p := p) (q := q) (k := k) T₀
    have : k * (⟪p, p⟫_ℝ * (r₀ * ⟪q, par p q k T₀⟫_ℝ) - ⟪p, q⟫_ℝ * (r₀ * ⟪p, par p q k T₀⟫_ℝ)) =
      k * (r₀ * (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2)) := by rw [← h1]; ring
    rw [this]; exact mul_ne_zero k0 (mul_ne_zero r0 g.ne')
  have ev := τc.eventually (p := fun T => dual s t (par p q k T) ≤ 0 → T = T₀) (by rw [e, τe r0]; exact hn)
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨P, min ε 1, lt_min e0 one_pos, fun F' G' P' N => ?_⟩
  obtain ⟨cx', cy', -⟩ := P'.data h
  obtain ⟨T, r, hr, eT⟩ := par_surj h.pq p0 h.pq' k0 (P'.bases.f_ne 0) cx' (h.no_meet F' G' P').1
  have h1 := hε (show dist (F' 0) (F 0) < ε by rw [dist_eq_norm]; exact (N.1 0).trans_le (min_le_left _ _))
  rw [eT, τe hr] at h1
  have h2 : T = T₀ := h1 (by
    have := dual_nonpos (P'.bases.g_ne 0) P'.bases.xy cy'
    rw [eT, dual_smul] at this
    by_contra hcon
    linarith [mul_pos (sq_pos_of_ne_zero hr) (not_le.1 hcon)])
  subst h2
  obtain ⟨S1, S2⟩ := same_rays h P P' (by rw [e, dual_smul, hd, mul_zero]) ⟨r * r₀⁻¹, by
    rw [eT, e, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one]⟩
  exact ⟨funext fun i => unit_eq (P.F_unit i) (P'.F_unit i) (S1 i) ((N.1 i).trans_le (min_le_right _ _)),
    funext fun i => unit_eq (P.G_unit i) (P'.G_unit i) (S2 i) ((N.2 i).trans_le (min_le_right _ _))⟩

end FourAngles
