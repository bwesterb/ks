import RepeatedSupports.Test
import FourAngles.FieldMain

/-!
# One square root at a cut with repeated supports (049zl, section 3)

057zzr treats two bases whose placements never meet the lines of the four supports (`FourAngles.Clean`).  With repeated supports some
placements do meet them, so here this is asked only of the placement considered (`Away`), and the quartic may vanish identically.
The first part repeats the lemmas of `FourAngles.Perturb`, `Quartic` and `FieldCore` under these weaker hypotheses.
-/

open scoped InnerProductSpace Topology
open TriangleRules ThreeSquares LinearRelations Polynomial Filter FourAngles ForcedProjections TwoBaseMatrix

namespace RepeatedSupports.Field

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {p q s t : E} {F G F' G' : Fin 3 → E} {k : ℝ} {d : K[X]} {r₀ T₀ : ℝ}

theorem Loose.ne (h : Loose p q s t) : p ≠ 0 ∧ q ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  exacts [h.pq (inner_zero_left _), h.pq (inner_zero_right _), h.st (inner_zero_left _), h.st (inner_zero_right _)]

theorem diff_of_cr {a x : E} (h : cr x a ≠ 0) : Different a x := fun r e => h (by rw [e]; ext i; fin_cases i <;> simp [cr] <;> ring)

theorem diff_nz {a x : E} (h : cr x a ≠ 0) : Different a (nz x) := fun r e => by
  have x0 : x ≠ 0 := by rintro rfl; exact h (by ext i; fin_cases i <;> simp [cr])
  refine diff_of_cr h (‖x‖ * r) ?_
  rw [mul_smul, ← e, nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 x0), one_smul]

theorem away_of {r : Fin 4 → ℝ} {x y : E} (h : cr x p ≠ 0 ∧ cr x q ≠ 0 ∧ cr y s ≠ 0 ∧ cr y t ≠ 0) :
    Away p q s t (place p q s t r x y).1 (place p q s t r x y).2 := ⟨diff_nz h.1, diff_nz h.2.1, diff_nz h.2.2.1, diff_nz h.2.2.2⟩

theorem Away.cross (h : Loose p q s t) (A : Away p q s t F G) (P : Placement p q s t F G) :
    cr (F 0) p ≠ 0 ∧ cr (F 0) q ≠ 0 ∧ cr (G 0) s ≠ 0 ∧ cr (G 0) t ≠ 0 := by
  have B := P.bases
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  exact ⟨cr_ne (B.f_ne 0) (A.1.symm' p0), cr_ne (B.f_ne 0) (A.2.1.symm' q0), cr_ne (B.g_ne 0) (A.2.2.1.symm' s0), cr_ne (B.g_ne 0) (A.2.2.2.symm' t0)⟩

theorem exists_placement (h : Loose p q s t) {x y : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : ⟪x, y⟫_ℝ = 0) (hx : con p q x = 0)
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

theorem place_placement (h : Loose p q s t) {r : Fin 4 → ℝ} (r0 : ∀ i, r i ≠ 0) {x y : E} (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : ⟪x, y⟫_ℝ = 0)
    (hx : con p q x = 0) (hy : con s t y = 0)
    (A : cr x p ≠ 0 ∧ cr x q ≠ 0 ∧ cr y s ≠ 0 ∧ cr y t ≠ 0) : Placement p q s t (place p q s t r x y).1 (place p q s t r x y).2 := by
  obtain ⟨a1, a2, a3, a4⟩ := A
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

theorem data (h : Loose p q s t) (P : Placement p q s t F G) (A : Away p q s t F G) : con p q (F 0) = 0 ∧ con s t (G 0) = 0 ∧
    ∃ r : Fin 4 → ℝ, (∀ i, r i ≠ 0) ∧ F 1 = r 0 • cr (F 0) p ∧ F 2 = r 1 • cr (F 0) q ∧ G 1 = r 2 • cr (G 0) s ∧ G 2 = r 3 • cr (G 0) t := by
  have B := P.bases
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have cx := con_of_base B.f_ne B.f_orth B.pu B.qv
  have cy := con_of_base B.g_ne B.g_orth B.sw B.tz
  obtain ⟨h1, h2, h3, h4⟩ := id A
  obtain ⟨a1, a2, a3, a4⟩ := A.cross h P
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

theorem near_place (h : Loose p q s t) (P : Placement p q s t F G) (A : Away p q s t F G) : ∃ r : Fin 4 → ℝ, (∀ i, r i ≠ 0) ∧ ∀ ε > 0,
    ∀ᶠ z in 𝓝 (F 0, G 0), Near ε F G (place p q s t r z.1 z.2).1 (place p q s t r z.1 z.2).2 ∧
      cr z.1 p ≠ 0 ∧ cr z.1 q ≠ 0 ∧ cr z.2 s ≠ 0 ∧ cr z.2 t ≠ 0 := by
  obtain ⟨cx, cy, r, r0, e1, e2, e3, e4⟩ := data h P A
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
  obtain ⟨n1, n2, n3, n4⟩ := A.cross h P
  filter_upwards [near c1 rfl (P.F_unit 0), near (k (r 0) p c1) e1.symm (P.F_unit 1), near (k (r 1) q c1) e2.symm (P.F_unit 2),
    near c2 rfl (P.G_unit 0), near (k (r 2) s c2) e3.symm (P.G_unit 1), near (k (r 3) t c2) e4.symm (P.G_unit 2),
    (cont_cr c1 continuousAt_const).eventually_ne n1, (cont_cr c1 continuousAt_const).eventually_ne n2,
    (cont_cr c2 continuousAt_const).eventually_ne n3, (cont_cr c2 continuousAt_const).eventually_ne n4] with z a1 a2 a3 a4 a5 a6 b1 b2 b3 b4
  refine ⟨?_, b1, b2, b3, b4⟩
  constructor <;> intro i <;> fin_cases i <;> assumption

theorem nearby (h : Loose p q s t) (P : Placement p q s t F G) (A : Away p q s t F G) {k r₀ T₀ : ℝ} (r0 : r₀ ≠ 0) (e : F 0 = r₀ • par p q k T₀) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T in 𝓝 T₀, dual s t (par p q k T) ≤ 0 →
      ∃ F' G', Placement p q s t F' G' ∧ Away p q s t F' G' ∧ Near ε F G F' G' ∧ ∃ r : ℝ, r ≠ 0 ∧ F' 0 = r • par p q k T := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  obtain ⟨cx, cy, -⟩ := data h P A
  obtain ⟨r, r1, N⟩ := near_place h P A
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
  have ev := pc.eventually (p := fun z => Near ε F G (place p q s t r z.1 z.2).1 (place p q s t r z.1 z.2).2 ∧
    cr z.1 p ≠ 0 ∧ cr z.1 q ≠ 0 ∧ cr z.2 s ≠ 0 ∧ cr z.2 t ≠ 0)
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
  refine ⟨_, _, place_placement h r1 (xn T) y0 xy cx' cy' nr.2, away_of nr.2, nr.1, ‖x T‖⁻¹ * r₀, mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (xn T))) r0, ?_⟩
  show nz (x T) = _
  rw [mul_smul]; rfl

theorem same_rays (h : Loose p q s t) (P : Placement p q s t F G) (A : Away p q s t F G) (P' : Placement p q s t F' G') (hd : dual s t (F 0) = 0)
    (e : ∃ r : ℝ, F' 0 = r • F 0) : (∀ i, ∃ r : ℝ, F' i = r • F i) ∧ ∀ i, ∃ r : ℝ, G' i = r • G i := by
  have B := P.bases; have B' := P'.bases
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  obtain ⟨cx, cy, -⟩ := data h P A
  have cx' := con_of_base B'.f_ne B'.f_orth B'.pu B'.qv
  have cy' := con_of_base B'.g_ne B'.g_orth B'.sw B'.tz
  obtain ⟨h1, h2, h3, h4⟩ := A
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

theorem isolated_of (h : Loose p q s t) (P : Placement p q s t F G) (A : Away p q s t F G) {k r₀ T₀ : ℝ} (k0 : k ≠ 0) (r0 : r₀ ≠ 0)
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
  have ev0 := τc.eventually (p := fun T => dual s t (par p q k T) ≤ 0 → T = T₀) (by rw [e, τe r0]; exact hn)
  have ev1 : ∀ᶠ x in 𝓝 (F 0), cr x p ≠ 0 := (cont_cr continuousAt_id continuousAt_const).eventually_ne (A.cross h P).1
  have ev := ev0.and ev1
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨P, min ε 1, lt_min e0 one_pos, fun F' G' P' N => ?_⟩
  have cx' := con_of_base P'.bases.f_ne P'.bases.f_orth P'.bases.pu P'.bases.qv
  have cy' := con_of_base P'.bases.g_ne P'.bases.g_orth P'.bases.sw P'.bases.tz
  have h0 := hε (show dist (F' 0) (F 0) < ε by rw [dist_eq_norm]; exact (N.1 0).trans_le (min_le_left _ _))
  obtain ⟨T, r, hr, eT⟩ := par_surj h.pq p0 h.pq' k0 (P'.bases.f_ne 0) cx' (diff_of_cr h0.2)
  have h1 := h0.1
  rw [eT, τe hr] at h1
  have h2 : T = T₀ := h1 (by
    have := dual_nonpos (P'.bases.g_ne 0) P'.bases.xy cy'
    rw [eT, dual_smul] at this
    by_contra hcon
    linarith [mul_pos (sq_pos_of_ne_zero hr) (not_le.1 hcon)])
  subst h2
  obtain ⟨S1, S2⟩ := same_rays h P A P' (by rw [e, dual_smul, hd, mul_zero]) ⟨r * r₀⁻¹, by
    rw [eT, e, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one]⟩
  exact ⟨funext fun i => unit_eq (P.F_unit i) (P'.F_unit i) (S1 i) ((N.1 i).trans_le (min_le_right _ _)),
    funext fun i => unit_eq (P.G_unit i) (P'.G_unit i) (S2 i) ((N.2 i).trans_le (min_le_right _ _))⟩

theorem quartic_poly (c₀ c₁ c₂ c₃ c₄ : K) : ∃ d : K[X], d.natDegree ≤ 4 ∧
    ∀ T : ℝ, aeval T d = c₄ * T ^ 4 + c₃ * T ^ 3 + c₂ * T ^ 2 + c₁ * T + c₀ :=
  ⟨C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀, by compute_degree, fun T => by simp [Subfield.smul_def]; rfl⟩

/-- The quartic; it may vanish identically. -/
theorem exists_quartic (hG : GramIn K b) (hp : KVec K b p) (hq : KVec K b q) (hs : KVec K b s) (ht : KVec K b t) (h : Loose p q s t)
    {k : ℝ} (hk : KVec K b (k • cr p q)) : ∃ d : K[X], d.natDegree ≤ 4 ∧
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
  obtain ⟨d, d1, d3⟩ := quartic_poly
    (2 * c' * s₀ * t₀ + SS * t₀ ^ 2 + TT * s₀ ^ 2 + (c' ^ 2 - SS * TT) * QQ)
    (2 * c' * (s₁ * t₀ + s₀ * t₁) + 2 * SS * t₁ * t₀ + 2 * TT * s₁ * s₀)
    (2 * c' * (c * s₂ * t₀ + s₁ * t₁ + s₀ * (c * t₂)) + SS * (2 * (c * t₂) * t₀ + t₁ ^ 2) + TT * (2 * (c * s₂) * s₀ + s₁ ^ 2)
      + (c' ^ 2 - SS * TT) * (N + 2 * c * a))
    (2 * c' * (c * s₂ * t₁ + s₁ * (c * t₂)) + 2 * SS * (c * t₂) * t₁ + 2 * TT * (c * s₂) * s₁)
    (2 * c' * (c * s₂) * (c * t₂) + SS * (c * t₂) ^ 2 + TT * (c * s₂) ^ 2 + (c' ^ 2 - SS * TT) * (c ^ 2 * PP))
  refine ⟨d, d1, fun T => ?_⟩
  rw [d3, dual, S, T', XX, ← hc', ← hSS, ← hTT]
  push_cast
  rw [tw]
  ring

/-- A multiple root of a nonzero polynomial over `K` of degree at most 4 has degree at most two over `K`. -/
theorem multiple_root {d : K[X]} (d0 : d ≠ 0) (hd : d.natDegree ≤ 4) {T : ℝ} (h0 : aeval T d = 0) (h1 : aeval T (derivative d) = 0) :
    ∃ D ∈ K, 0 ≤ D ∧ T ∈ rootsField K {D} := by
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

theorem two_multiple {d : K[X]} (d0 : d ≠ 0) (hd : d.natDegree ≤ 4) {T : Fin 3 → ℝ} (h0 : ∀ i, aeval (T i) d = 0)
    (h1 : ∀ i, aeval (T i) (derivative d) = 0) : ∃ i j, i ≠ j ∧ T i = T j := by
  classical
  by_contra hn
  push Not at hn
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
  rw [natDegree_map] at c
  rw [Fin.sum_univ_three] at le
  have := mul 0; have := mul 1; have := mul 2
  omega

theorem reduce (hp : IsKRay K b p) (hq : IsKRay K b q) (hs : IsKRay K b s) (ht : IsKRay K b t) (h : Loose p q s t) :
    ∃ p' q' s' t', KVec K b p' ∧ KVec K b q' ∧ KVec K b s' ∧ KVec K b t' ∧ Loose p' q' s' t' ∧
      Placement p q s t = Placement p' q' s' t' ∧ ∀ F G, Away p q s t F G → Away p' q' s' t' F G := by
  obtain ⟨p', kp, -, a, a0, rfl⟩ := hp.vec
  obtain ⟨q', kq, -, c, c0, rfl⟩ := hq.vec
  obtain ⟨s', ks, -, d, d0, rfl⟩ := hs.vec
  obtain ⟨t', kt, -, e, e0, rfl⟩ := ht.vec
  have E : Placement (a • p') (c • q') (d • s') (e • t') = Placement p' q' s' t' :=
    funext fun F => funext fun G => propext (placement_scale a0 c0 d0 e0)
  refine ⟨p', q', s', t', kp, kq, ks, kt, ⟨fun h0 => h.pq ?_, fun h0 => h.st ?_, h.pq'.of_smul a0, h.st'.of_smul d0⟩, E,
    fun F G ⟨h1, h2, h3, h4⟩ => ⟨h1.of_smul' a0, h2.of_smul' c0, h3.of_smul' d0, h4.of_smul' e0⟩⟩
  · rw [real_inner_smul_left, real_inner_smul_right, h0]; simp
  · rw [real_inner_smul_left, real_inner_smul_right, h0]; simp

theorem F_rays (hG : GramIn K b) (P : Placement p q s t F G) (A : Away p q s t F G) (hp : IsKRay K b p) (hq : IsKRay K b q)
    (h0 : IsKRay K b (F 0)) : ∀ i, IsKRay K b (F i) := by
  have B := P.bases
  obtain ⟨h1, h2, -, -⟩ := A
  intro i; fin_cases i
  · exact h0
  · exact kray_of_two hG (B.f_ne 1) hp h0 h1 (sw B.pu) (B.f_orth 1 0 (by decide))
  · exact kray_of_two hG (B.f_ne 2) hq h0 h2 (sw B.qv) (B.f_orth 2 0 (by decide))

theorem G_rays (hG : GramIn K b) (P : Placement p q s t F G) (A : Away p q s t F G) (hs : IsKRay K b s) (ht : IsKRay K b t)
    (h0 : IsKRay K b (G 0)) : ∀ i, IsKRay K b (G i) := by
  have B := P.bases
  obtain ⟨-, -, h1, h2⟩ := A
  intro i; fin_cases i
  · exact h0
  · exact kray_of_two hG (B.g_ne 1) hs h0 h1 (sw B.sw) (B.g_orth 1 0 (by decide))
  · exact kray_of_two hG (B.g_ne 2) ht h0 h2 (sw B.tz) (B.g_orth 2 0 (by decide))

theorem G_field (hG : GramIn K b) (h : Loose p q s t) (P : Placement p q s t F G) (A : Away p q s t F G) (hs : KVec K b s) (ht : KVec K b t)
    (h0 : IsKRay K b (F 0)) : ∃ D ∈ K, 0 ≤ D ∧ (dual s t (F 0) = 0 → D = 0) ∧ ∀ i, IsKRay (rootsField K {D}) b (G i) := by
  obtain ⟨-, -, s0, t0⟩ := h.ne
  have B := P.bases
  obtain ⟨-, cy, -⟩ := data h P A
  obtain ⟨x, kx, x0, r, r0, e⟩ := h0.vec
  obtain ⟨D, D1, D2, D3, D4⟩ := second_ray hG hs ht h.st kx x0 (B.g_ne 0) (by
    have := B.xy; rw [e, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left r0) cy
  refine ⟨D, D1, D2, fun hd => D3 ?_, ?_⟩
  · rw [e, dual_smul] at hd; exact (mul_eq_zero.1 hd).resolve_left (pow_ne_zero 2 r0)
  · have le : K ≤ rootsField K {D} := fun r hr => mem_roots hr
    exact G_rays (gram_mono le hG) P A (ray_mono le (hs.ray s0)) (ray_mono le (ht.ray t0)) D4

theorem case_moving (hG : GramIn K b) (h : Loose p q s t) (hp : KVec K b p) (hq : KVec K b q) (hs : KVec K b s) (ht : KVec K b t)
    (hk : KVec K b (k • cr p q)) (hd : ∀ T : ℝ, aeval T d = dual s t (par p q k T)) (k0 : k ≠ 0)
    (P : Placement p q s t F G) (A : Away p q s t F G) (r0 : r₀ ≠ 0) (e : F 0 = r₀ • par p q k T₀) (hf : ∃ᶠ T in 𝓝 T₀, ∀ᶠ T' in 𝓝 T, aeval T' d ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ F' G', Placement p q s t F' G' ∧ Away p q s t F' G' ∧ Near ε F G F' G' ∧ F' ≠ F ∧ (∀ i, IsKRay K b (F' i)) ∧
      (∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (G' i)) ∧
      ∃ T r : ℝ, r ≠ 0 ∧ F' 0 = r • par p q k T ∧ ∀ᶠ T' in 𝓝 T, aeval T' d ≤ 0 := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have N := nearby h P A r0 e hε
  obtain ⟨T₁, h1, h2⟩ := (hf.and_eventually N.eventually_nhds).exists
  have h3 := h1.eventually_nhds
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
  obtain ⟨T, hT, hT', hT0⟩ : ∃ T : ℝ, T ∈ K ∧ dist T T₁ < η ∧ T ≠ T₀ := by
    obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show T₁ < T₁ + η by linarith)
    obtain ⟨c, c1, c2⟩ := exists_rat_btwn (show T₁ < (a : ℝ) from a1)
    have m : ∀ a : ℚ, (a : ℝ) ∈ K := fun a => SubfieldClass.ratCast_mem K a
    by_cases ha : (a : ℝ) = T₀
    · exact ⟨c, m c, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith, fun h => by rw [h, ← ha] at c2; exact lt_irrefl _ c2⟩
    · exact ⟨a, m a, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith, ha⟩
  obtain ⟨g1, g2⟩ := hη hT'
  obtain ⟨F', G', P', A', N', r, r1, e'⟩ := g1 (by rw [← hd]; exact g2.self_of_nhds)
  have ray : IsKRay K b (F' 0) := by
    rw [e']; exact ray_smul ((par_vec hG hp hq p0 h.pq' hk hT).ray (par_ne p0 h.pq' T)) r1
  obtain ⟨D, D1, D2, -, D4⟩ := G_field hG h P' A' hs ht ray
  refine ⟨F', G', P', A', N', fun hF => hT0 ?_, F_rays hG P' A' (hp.ray p0) (hq.ray q0) ray, ⟨D, D1, D2, D4⟩, T, r, r1, e', g2⟩
  refine par_inj (r := r⁻¹ * r₀) p0 h.pq' k0 ?_
  rw [mul_smul, ← e, ← hF, e', smul_smul, inv_mul_cancel₀ r1, one_smul]

theorem case_isolated (h : Loose p q s t) (hd : ∀ T : ℝ, aeval T d = dual s t (par p q k T)) (k0 : k ≠ 0)     (P : Placement p q s t F G) (A : Away p q s t F G) (r0 : r₀ ≠ 0) (e : F 0 = r₀ • par p q k T₀) (hf : ¬∃ᶠ T in 𝓝 T₀, ∀ᶠ T' in 𝓝 T, aeval T' d ≤ 0) :
    d ≠ 0 ∧ aeval T₀ d = 0 ∧ aeval T₀ (derivative d) = 0 ∧ Isolated p q s t F G := by
  have B := P.bases
  obtain ⟨-, cy, -⟩ := data h P A
  have d0 : d ≠ 0 := by rintro rfl; exact hf (Eventually.of_forall fun T => Eventually.of_forall fun T' => by simp).frequently
  have cd : Continuous fun T : ℝ => aeval T d := d.continuous_aeval
  have hf : ¬∃ᶠ T in 𝓝 T₀, aeval T d < 0 := fun h => hf (h.mono fun T hT =>
    (cd.continuousAt.eventually_lt continuousAt_const hT).mono fun _ h => h.le)
  rw [not_frequently] at hf
  have le : aeval T₀ d ≤ 0 := by
    have := dual_nonpos (B.g_ne 0) B.xy cy
    rw [e, dual_smul] at this
    rw [hd]
    by_contra hcon
    linarith [mul_pos (sq_pos_of_ne_zero r0) (not_le.1 hcon)]
  have z : aeval T₀ d = 0 := le_antisymm le (not_lt.1 hf.self_of_nhds)
  refine ⟨d0, z, ?_, isolated_of h P A k0 r0 e (by rw [← hd]; exact z) ?_⟩
  · have m : IsLocalMin (fun T : ℝ => aeval T d) T₀ := by
      filter_upwards [hf] with T hT
      rw [z]; exact not_lt.1 hT
    rw [← (d.hasDerivAt_aeval T₀).deriv]; exact m.deriv_eq_zero
  · have fin : (d.rootSet ℝ \ {T₀}).Finite := (d.rootSet_finite ℝ).subset Set.sdiff_subset
    have nb : (d.rootSet ℝ \ {T₀})ᶜ ∈ 𝓝 T₀ := fin.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hf, nb] with T h1 h2 h3
    rw [← hd] at h3
    by_contra hne
    exact h2 ⟨(mem_rootSet.2 ⟨d0, le_antisymm h3 (not_lt.1 h1)⟩), hne⟩

theorem isolated_field (hG : GramIn K b) (h : Loose p q s t) (hp : KVec K b p) (hq : KVec K b q) (hs : KVec K b s) (ht : KVec K b t)
    {k r₀ T₀ : ℝ} (hk : KVec K b (k • cr p q)) (P : Placement p q s t F G) (A : Away p q s t F G) (r0 : r₀ ≠ 0) (e : F 0 = r₀ • par p q k T₀)
    (z : dual s t (par p q k T₀) = 0) {D : ℝ} (hT : T₀ ∈ rootsField K {D}) :
    ∀ i, IsKRay (rootsField K {D}) b (F i) ∧ IsKRay (rootsField K {D}) b (G i) := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have le : K ≤ rootsField K {D} := fun r hr => mem_roots hr
  have hG' := gram_mono le hG
  have ray : IsKRay (rootsField K {D}) b (F 0) := by
    rw [e]; exact ray_smul ((par_vec hG' (vec_mono le hp) (vec_mono le hq) p0 h.pq' (vec_mono le hk) hT).ray (par_ne p0 h.pq' _)) r0
  obtain ⟨D', -, -, D3, D4⟩ := G_field hG' h P A (vec_mono le hs) (vec_mono le ht) ray
  have D3 := D3 (by rw [e, dual_smul, z, mul_zero])
  subst D3
  have le' : rootsField (rootsField K {D}) {0} ≤ rootsField K {D} := roots_le le_rfl (by rw [Real.sqrt_zero]; exact zero_mem _)
  exact fun i => ⟨F_rays hG' P A (ray_mono le (hp.ray p0)) (ray_mono le (hq.ray q0)) ray i, ray_mono le' (D4 i)⟩

/-! ### The theorem -/

/-- **The alternative.**  `p, q, s, t` rays over `K`, coincidences between the pairs allowed; a placement whose bridge directions avoid the
lines of their supports.  Then it is isolated and all six rays lie over `K(√D)`, or there are placements arbitrarily near, with another first
base, avoiding the lines too, not isolated, with the first base over `K` and the second over some `K(√D)`. -/
theorem placement_alternative (hG : GramIn K b) (hp : IsKRay K b p) (hq : IsKRay K b q) (hs : IsKRay K b s) (ht : IsKRay K b t)
    (h : Loose p q s t) (P : Placement p q s t F G) (A : Away p q s t F G) :
    (Isolated p q s t F G ∧ ∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (F i) ∧ IsKRay (rootsField K {D}) b (G i)) ∨
    ∀ ε > 0, ∃ F' G', Placement p q s t F' G' ∧ Near ε F G F' G' ∧ F' ≠ F ∧ ¬Isolated p q s t F' G' ∧ (∀ i, IsKRay K b (F' i)) ∧
      ∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (G' i) := by
  obtain ⟨p', q', s', t', kp, kq, ks, kt, h', E, tA⟩ := reduce hp hq hs ht h
  have A := tA F G A
  simp only [Isolated, E] at P ⊢
  obtain ⟨p0, q0, s0, t0⟩ := h'.ne
  obtain ⟨k, k0, hk⟩ := exists_scale hG kp kq p0 q0 h'.pq'
  obtain ⟨d, d4, hd⟩ := exists_quartic hG kp kq ks kt h' hk
  obtain ⟨T, r, r0, e⟩ := par_surj h'.pq p0 h'.pq' k0 (P.bases.f_ne 0) (data h' P A).1 A.1
  by_cases hf : ∃ᶠ T in 𝓝 T, ∀ᶠ T' in 𝓝 T, aeval T' d ≤ 0
  · right
    intro ε hε
    obtain ⟨F', G', P', A', N, ne, h1, h2, T', r', r1, e', neg⟩ := case_moving hG h' kp kq ks kt hk hd k0 P A r0 e hf hε
    refine ⟨F', G', P', N, ne, ?_, h1, h2⟩
    rintro ⟨-, δ, δ0, H⟩
    obtain ⟨F'', G'', P'', -, N'', ne'', -⟩ := case_moving hG h' kp kq ks kt hk hd k0 P' A' r1 e' neg.eventually_nhds.frequently δ0
    exact ne'' (H F'' G'' P'' N'').1
  · left
    obtain ⟨d0, z, z', I⟩ := case_isolated h' hd k0 P A r0 e hf
    obtain ⟨D, D1, D2, D3⟩ := multiple_root d0 d4 z z'
    exact ⟨I, D, D1, D2, isolated_field hG h' kp kq ks kt hk P A r0 e (by rw [← hd]; exact z) D3⟩

/-- **An isolated placement has degree at most two.** -/
theorem isolated_degree (hG : GramIn K b) (hp : IsKRay K b p) (hq : IsKRay K b q) (hs : IsKRay K b s) (ht : IsKRay K b t)
    (h : Loose p q s t) (hI : Isolated p q s t F G) (A : Away p q s t F G) :
    ∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (F i) ∧ IsKRay (rootsField K {D}) b (G i) := by
  rcases placement_alternative hG hp hq hs ht h hI.1 A with ⟨-, h⟩ | H
  · exact h
  · obtain ⟨-, ε, ε0, U⟩ := hI
    obtain ⟨F', G', P', N, ne, -⟩ := H ε ε0
    exact absurd (U F' G' P' N).1 ne

/-- **At most two isolated placements** avoiding the lines, as sets of six rays: among any three some two agree. -/
theorem isolated_two (h : Loose p q s t) {F G : Fin 3 → Fin 3 → E} (hI : ∀ n, Isolated p q s t (F n) (G n)) (hA : ∀ n, Away p q s t (F n) (G n)) :
    ∃ m n, m ≠ n ∧ SameRays (F m) (G m) (F n) (G n) := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hG : GramIn ⊤ B := fun _ _ => trivial
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have kv : ∀ v : E, KVec ⊤ B v := fun v i => trivial
  obtain ⟨k, k0, hk⟩ := exists_scale hG (kv p) (kv q) p0 q0 h.pq'
  obtain ⟨d, d4, hd⟩ := exists_quartic hG (kv p) (kv q) (kv s) (kv t) h hk
  have ex : ∀ n, ∃ T r : ℝ, r ≠ 0 ∧ F n 0 = r • par p q k T ∧ d ≠ 0 ∧ aeval T d = 0 ∧ aeval T (derivative d) = 0 := fun n => by
    obtain ⟨P, ε, ε0, U⟩ := hI n
    obtain ⟨T, r, r0, e⟩ := par_surj h.pq p0 h.pq' k0 (P.bases.f_ne 0) (data h P (hA n)).1 (hA n).1
    have hf : ¬∃ᶠ T in 𝓝 T, ∀ᶠ T' in 𝓝 T, aeval T' d ≤ 0 := fun hf => by
      obtain ⟨F', G', P', -, N, ne, -⟩ := case_moving hG h (kv p) (kv q) (kv s) (kv t) hk hd k0 P (hA n) r0 e hf ε0
      exact ne (U F' G' P' N).1
    obtain ⟨d0, z, z', -⟩ := case_isolated h hd k0 P (hA n) r0 e hf
    exact ⟨T, r, r0, e, d0, z, z'⟩
  choose T r r0 e d0 z z' using ex
  obtain ⟨m, n, hmn, hT⟩ := two_multiple (d0 0) d4 z z'
  obtain ⟨S1, S2⟩ := same_rays h (hI m).1 (hA m) (hI n).1 (by rw [e, dual_smul, ← hd, z, mul_zero]) ⟨r n * (r m)⁻¹, by
    rw [e, e m, ← hT, smul_smul, mul_assoc, inv_mul_cancel₀ (r0 m), mul_one]⟩
  exact ⟨m, n, hmn, fun i => unit_sign ((hI m).1.F_unit i) ((hI n).1.F_unit i) (S1 i),
    fun i => unit_sign ((hI m).1.G_unit i) ((hI n).1.G_unit i) (S2 i)⟩

/-! ### Equality in (1): no square root -/

/-- The best bridge direction, as a vector over `K`. -/
theorem best_over {t : E} (hG : GramIn K b) (kp : KVec K b p) (kq : KVec K b q) (kt : KVec K b t) (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ)
    (hC : 0 < ⟪q, t⟫_ℝ) (d1 : Different p q) (h : eta p q t ^ 2 + 6 * √3 * |r p q t| = 9) (hR : r p q t ≠ 0) {e : ℝ}
    (he : e * r p q t = |r p q t|) : KVec K b (bridge p q (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ) 1) := by
  have p0 := (st_ne hA.ne').1; have q0 := (st_ne hA.ne').2
  have hN : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 p0
  obtain ⟨k, k0, hk⟩ := exists_scale hG kp kq p0 q0 d1
  have k2 := scale_sq hG kp kq p0 d1 hk
  have mA := kp.inner hG kq; have mB := kp.inner hG kt; have mC := kq.inner hG kt; have mN := kp.inner hG kp
  have mD := hk.inner hG kt
  rw [real_inner_smul_left] at mD
  have e2 : eta p q t ^ 2 = ⟪p, p⟫_ℝ * ⟪q, t⟫_ℝ / (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ) := by rw [eta, Real.sq_sqrt (by positivity)]
  have mE : eta p q t ^ 2 ∈ K := by rw [e2]; exact K.div_mem (K.mul_mem mN mC) (K.mul_mem mA mB)
  have a2 := Real.sq_sqrt hA.le; have b2 := Real.sq_sqrt hB.le; have c2 := Real.sq_sqrt hC.le
  have a0 := (Real.sqrt_pos.2 hA).ne'; have b0 := (Real.sqrt_pos.2 hB).ne'; have c0 := (Real.sqrt_pos.2 hC).ne'
  have eR : r p q t = ⟪cr p q, t⟫_ℝ / (2 * (√⟪p, q⟫_ℝ * √⟪p, t⟫_ℝ * √⟪q, t⟫_ℝ)) := by
    rw [r, vol_eq, Real.sqrt_mul (mul_pos hA hB).le, Real.sqrt_mul hA.le]
  have D0 : ⟪cr p q, t⟫_ℝ ≠ 0 := fun h0 => hR (by rw [eR, h0, zero_div])
  have s := s3p.ne'
  have n9 : ∀ n : ℕ, (n : ℝ) ∈ K := fun n => natCast_mem K n
  -- the coefficient of the cross product
  have w : (√⟪p, q⟫_ℝ)⁻¹ * (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ) =
      -(⟪q, t⟫_ℝ * (9 - eta p q t ^ 2) / (9 * (k * ⟪cr p q, t⟫_ℝ))) * k := by
    have h1 : 9 - eta p q t ^ 2 = 6 * √3 * (e * r p q t) := by rw [he]; linarith
    rw [h1, eR]
    have s2 := s3
    generalize √⟪p, q⟫_ℝ = A at *; generalize √⟪p, t⟫_ℝ = B at *; generalize √⟪q, t⟫_ℝ = C at *
    rw [← c2]
    field_simp
    linear_combination (6 * e) * s2
  have sq' : (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ) ^ 2 = ⟪q, t⟫_ℝ / (3 * ⟪p, t⟫_ℝ) := by
    have e1 : e ^ 2 = 1 := by
      have := congrArg (· ^ 2) he
      simp only [mul_pow, sq_abs] at this
      exact mul_right_cancel₀ (pow_ne_zero 2 hR) (by rw [this, one_mul])
    rw [div_pow, mul_pow, div_pow, neg_sq, e1, s3, b2, c2]; field_simp
  have form : bridge p q (-e / √3 * √⟪q, t⟫_ℝ / √⟪p, t⟫_ℝ) 1 = (⟪q, t⟫_ℝ / (3 * ⟪p, t⟫_ℝ)) • p + q
      + (-(⟪q, t⟫_ℝ * (9 - eta p q t ^ 2) / (9 * (k * ⟪cr p q, t⟫_ℝ)))) • (k • cr p q) := by
    rw [smul_smul, ← w, ← sq', bridge, vec]
    simp only [mul_one, one_mul, one_pow, one_smul]
  rw [form]
  exact ((kp.smul (K.div_mem mC (K.mul_mem (n9 3) mB))).add kq).add
    (hk.smul (K.neg_mem (K.div_mem (K.mul_mem mC (K.sub_mem (n9 9) mE)) (K.mul_mem (n9 9) mD))))

/-- **Equality in (1), `R ≠ 0`: the placement lies over `K` itself.**  Vectors over `K`. -/
theorem equality_vec {t : E} (hG : GramIn K b) (kp : KVec K b p) (kq : KVec K b q) (kt : KVec K b t) (hA : 0 < ⟪p, q⟫_ℝ) (hB : 0 < ⟪p, t⟫_ℝ)
    (hC : 0 < ⟪q, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t) (h : eta p q t ^ 2 + 6 * √3 * |r p q t| = 9) (hR : r p q t ≠ 0)
    (P : Placement p q p t F G) (A : Away p q p t F G) : (∀ i, IsKRay K b (F i)) ∧ ∀ i, IsKRay K b (G i) := by
  obtain ⟨e, he1, he⟩ := sign_of (x := r p q t)
  have p0 := (st_ne hA.ne').1
  obtain ⟨⟨l, h1⟩, l', h2⟩ := equality_rays hA hB hC d1 d2 h hR he (by rw [← sq_abs, he1, one_pow]) P.bases
  have v1 := best_over hG kp kq kt hA hB hC d1 h hR he
  have rs : r p t q = -r p q t := by
    have v : vol p t q = -vol p q t := by simp only [vol, Matrix.det_fin_three]; simp; ring
    rw [r, r, v, real_inner_comm q t, neg_div, mul_comm ⟪p, t⟫_ℝ]
  have es : eta p t q = eta p q t := by rw [eta, eta, real_inner_comm q t, mul_comm ⟪p, t⟫_ℝ]
  have v2 := best_over (e := -e) hG kp kt kq hB hA (by rw [real_inner_comm]; exact hC) d2 (by rw [es, rs, abs_neg]; exact h)
    (by rw [rs]; exact neg_ne_zero.2 hR) (by rw [rs, abs_neg, neg_mul_neg]; exact he)
  rw [neg_neg, real_inner_comm q t] at v2
  have ray : ∀ {v X : E} {l : ℝ}, v ≠ 0 → v = l • X → KVec K b X → IsKRay K b v := fun v0 e k => isKRay_iff.2 ⟨v0, _, k, _, e⟩
  exact ⟨F_rays hG P A (kp.ray p0) (kq.ray (st_ne hA.ne').2) (ray (P.bases.f_ne 0) h1 v1),
    G_rays hG P A (kp.ray p0) (kt.ray (st_ne hB.ne').2) (ray (P.bases.g_ne 0) h2 v2)⟩

/-- The two numbers do not depend on lengths. -/
theorem scale_free {t : E} {a c e : ℝ} (a0 : 0 < a) (c0 : 0 < c) (e0 : 0 < e) : eta (a • p) (c • q) (e • t) = eta p q t ∧
    r (a • p) (c • q) (e • t) = r p q t := by
  have v : vol (a • p) (c • q) (e • t) = a * c * e * vol p q t := by simp only [vol, Matrix.det_fin_three]; simp; ring
  constructor
  · rw [eta, eta]; congr 1
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [show a * (a * ⟪p, p⟫_ℝ) * (e * (c * ⟪q, t⟫_ℝ)) = (a * c * (a * e)) * (⟪p, p⟫_ℝ * ⟪q, t⟫_ℝ) by ring,
      show c * (a * ⟪p, q⟫_ℝ) * (e * (a * ⟪p, t⟫_ℝ)) = (a * c * (a * e)) * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ) by ring, mul_div_mul_left _ _ (by positivity)]
  · rw [r, r, v]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [show c * (a * ⟪p, q⟫_ℝ) * (e * (a * ⟪p, t⟫_ℝ)) * (e * (c * ⟪q, t⟫_ℝ)) = (a * c * e) ^ 2 * (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), show 2 * (a * c * e * √(⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ)) =
      (a * c * e) * (2 * √(⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ * ⟪q, t⟫_ℝ)) by ring, mul_div_mul_left _ _ (by positivity)]

/-- A `K`-ray is a positive multiple of a vector over `K`. -/
theorem pos_vec {v : E} (h : IsKRay K b v) : ∃ w, KVec K b w ∧ ∃ c : ℝ, 0 < c ∧ v = c • w := by
  obtain ⟨w, kw, -, c, c0, rfl⟩ := h.vec
  rcases lt_or_gt_of_ne c0 with h | h
  · exact ⟨-w, by simpa using kw.smul (K.neg_mem K.one_mem), -c, by linarith, by rw [neg_smul_neg]⟩
  · exact ⟨w, kw, c, h, rfl⟩

/-- **Equality in (1), `R ≠ 0`: a placement avoiding the lines of its supports lies over `K` itself.** -/
theorem equality_over {t : E} (hG : GramIn K b) (hp : IsKRay K b p) (hq : IsKRay K b q) (ht : IsKRay K b t) (hA : 0 < ⟪p, q⟫_ℝ)
    (hB : 0 < ⟪p, t⟫_ℝ) (hC : 0 < ⟪q, t⟫_ℝ) (d1 : Different p q) (d2 : Different p t) (h : eta p q t ^ 2 + 6 * √3 * |r p q t| = 9)
    (hR : r p q t ≠ 0) (P : Placement p q p t F G) (A : Away p q p t F G) : (∀ i, IsKRay K b (F i)) ∧ ∀ i, IsKRay K b (G i) := by
  obtain ⟨p', kp, a, a0, rfl⟩ := pos_vec hp
  obtain ⟨q', kq, c, c0, rfl⟩ := pos_vec hq
  obtain ⟨t', kt, e, e0, rfl⟩ := pos_vec ht
  obtain ⟨s1, s2⟩ := scale_free (p := p') (q := q') (t := t') a0 c0 e0
  rw [s1, s2] at h; rw [s2] at hR
  have pos : ∀ {x y : E} {a c : ℝ}, 0 < a → 0 < c → 0 < ⟪a • x, c • y⟫_ℝ → 0 < ⟪x, y⟫_ℝ := fun {x y a c} a0 c0 h => by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at h
    exact pos_of_mul_pos_right h (by positivity) |> fun h => h
  exact equality_vec hG kp kq kt (pos a0 c0 hA) (pos a0 e0 hB) (pos c0 e0 hC) (d1.of_smul a0.ne') (d2.of_smul a0.ne') h hR
    ((placement_scale a0.ne' c0.ne' a0.ne' e0.ne').1 P) ⟨A.1.of_smul' a0.ne', A.2.1.of_smul' c0.ne', A.2.2.1.of_smul' a0.ne', A.2.2.2.of_smul' e0.ne'⟩

/-! ### The system -/

section
open BowTies NoMatchingPartition
variable {V : Type} [Fintype V] {x : V → E} {S : Set V} {f g : Fin 3 → V} {p q s t : V}

omit [Fintype V] in
/-- Being uncolourable, or ray-critical, depends only on the right angles (for different rays). -/
theorem critical_of_orth {y : V → E} (C : RayCritical x) (R : IsRays y) (h : ∀ v w, Orth y v w ↔ Orth x v w) : RayCritical y := by
  have e : ∀ S c, IsColouring y S c ↔ IsColouring x S c := fun S c => by
    constructor <;> rintro ⟨h1, h2, h3⟩
    · exact ⟨h1, fun v hv w hw n o => h2 v hv w hw n ((h v w).2 o), fun T hT => h3 T fun i j n => (h _ _).2 (hT i j n)⟩
    · exact ⟨h1, fun v hv w hw n o => h2 v hv w hw n ((h v w).1 o), fun T hT => h3 T fun i j n => (h _ _).1 (hT i j n)⟩
  exact ⟨R, fun ⟨c, hc⟩ => C.uncolourable ⟨c, (e _ _).1 hc⟩, fun v => (C.deleted v).imp fun c hc => (e _ _).2 hc⟩

/-- **Section 3 of 049zl for a ray-critical system** with the six-vertex exception (`ContactPartition`, contacts possibly repeated), the
rays of the large group over `K`.  For every `ε > 0` there is a ray-critical system `y` with the same large group and exactly the same right
angles, whose two bases are `ε`-near to those of `x` (as unit vectors), and all rays over `K(√D)` for some `D ≥ 0` in `K`. -/
theorem one_square_root (C : RayCritical x) (h : ContactPartition x S f g p q s t) (hG : GramIn K b)
    (hS : ∀ v ∈ S, IsKRay K b (x v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : V → E, RayCritical y ∧ (∀ v ∈ S, y v = x v) ∧ (∀ v w, Orth y v w ↔ Orth x v w) ∧ ContactPartition y S f g p q s t ∧
      (∀ i, ‖y (f i) - nz (x (f i))‖ < ε ∧ ‖y (g i) - nz (x (g i))‖ < ε) ∧
      ∃ D ∈ K, 0 ≤ D ∧ ∀ v, IsKRay (rootsField K {D}) b (y v) := by
  classical
  have R := C.rays
  have n0 := R.ne_zero
  obtain ⟨pS, hp⟩ := h.u; obtain ⟨qS, hq⟩ := h.v; obtain ⟨sS, hs⟩ := h.w; obtain ⟨tS, ht⟩ := h.z
  obtain ⟨F1, F2, F3, F4⟩ := h.forced_contacts R C.uncolourable
  obtain ⟨c₀, hc₀⟩ := C.part (h.f_out 0)
  have nor : ∀ {a a' : V}, ForcedOneIn x S a → ForcedOneIn x S a' → a ≠ a' → ⟪x a, x a'⟫_ℝ ≠ 0 := fun ha ha' n =>
    hc₀.not_orth _ (ha.2 _ hc₀) _ (ha'.2 _ hc₀) n
  have pq := h.pq R; have st := h.st R
  have L : Loose (x p) (x q) (x s) (x t) := ⟨nor F1 F2 pq, nor F3 F4 st, R.not_parallel _ _ pq, R.not_parallel _ _ st⟩
  have u0 : ∀ v, ‖x v‖⁻¹ ≠ 0 := fun v => inv_ne_zero (norm_ne_zero_iff.2 (n0 v))
  have P : Placement (x p) (x q) (x s) (x t) (fun i => nz (x (f i))) (fun i => nz (x (g i))) :=
    ⟨⟨fun i => unit_ne (norm_nz (n0 _)), fun i => unit_ne (norm_nz (n0 _)), fun i j hij => inner_nz_zero (h.f_base i j hij),
      fun i j hij => inner_nz_zero (h.g_base i j hij), inner_nz_zero ((h.one_edge 0 0).2 ⟨rfl, rfl⟩), perp_nz ((hp _ pS).2 rfl),
      perp_nz ((hq _ qS).2 rfl), perp_nz ((hs _ sS).2 rfl), perp_nz ((ht _ tS).2 rfl)⟩, fun i => norm_nz (n0 _), fun i => norm_nz (n0 _)⟩
  have aw : ∀ {a v : V}, a ≠ v → Different (x a) (nz (x v)) := fun {a v} n r e => R.not_parallel a v n (‖x v‖ * r) (by
    rw [mul_smul, ← e, nz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (n0 v)), one_smul])
  have A : Away (x p) (x q) (x s) (x t) (fun i => nz (x (f i))) (fun i => nz (x (g i))) :=
    ⟨aw fun e => h.f_out 0 (e ▸ pS), aw fun e => h.f_out 0 (e ▸ qS), aw fun e => h.g_out 0 (e ▸ sS), aw fun e => h.g_out 0 (e ▸ tS)⟩
  -- the system belonging to a placement
  let Y : (Fin 3 → E) × (Fin 3 → E) → V → E := fun z v =>
    if hv : ∃ i, v = f i then z.1 hv.choose else if hv : ∃ i, v = g i then z.2 hv.choose else x v
  have Yf : ∀ z i, Y z (f i) = z.1 i := fun z i => by
    have hv : ∃ j, f i = f j := ⟨i, rfl⟩
    simp only [Y, dif_pos hv]; rw [← h.f_inj hv.choose_spec]
  have Yg : ∀ z i, Y z (g i) = z.2 i := fun z i => by
    have hv : ∃ j, g i = g j := ⟨i, rfl⟩
    have hn : ¬∃ j, g i = f j := fun ⟨j, e⟩ => h.apart j i e.symm
    simp only [Y, dif_neg hn, dif_pos hv]; rw [← h.g_inj hv.choose_spec]
  have YS : ∀ z, ∀ v ∈ S, Y z v = x v := fun z v hv => by
    have h1 : ¬∃ j, v = f j := fun ⟨j, e⟩ => h.f_out j (e ▸ hv)
    have h2 : ¬∃ j, v = g j := fun ⟨j, e⟩ => h.g_out j (e ▸ hv)
    simp only [Y, dif_neg h1, dif_neg h2]
  have Yc : ∀ v, Continuous fun z => Y z v := fun v => by
    rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [fun z => YS z v hv]; exact continuous_const
    · simp only [Yf]; exact (continuous_apply i).comp continuous_fst
    · simp only [Yg]; exact (continuous_apply i).comp continuous_snd
  set z₀ : (Fin 3 → E) × (Fin 3 → E) := (fun i => nz (x (f i)), fun i => nz (x (g i))) with hz₀
  have Y0 : ∀ v, ∃ r : ℝ, r ≠ 0 ∧ Y z₀ v = r • x v := fun v => by
    rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨1, one_ne_zero, by rw [YS _ v hv, one_smul]⟩
    · exact ⟨_, u0 _, by rw [Yf]; rfl⟩
    · exact ⟨_, u0 _, by rw [Yg]; rfl⟩
  -- near `z₀`: no new right angle, no coincidence
  have ev1 : ∀ᶠ z in 𝓝 z₀, ∀ v w, ⟪x v, x w⟫_ℝ ≠ 0 → ⟪Y z v, Y z w⟫_ℝ ≠ 0 := by
    rw [eventually_all]; intro v; rw [eventually_all]; intro w
    by_cases o : ⟪x v, x w⟫_ℝ = 0
    · exact Eventually.of_forall fun z hn => absurd o hn
    · have : ContinuousAt (fun z => ⟪Y z v, Y z w⟫_ℝ) z₀ := ((Yc v).inner (Yc w)).continuousAt
      filter_upwards [this.eventually_ne (by
        obtain ⟨r, r0, e⟩ := Y0 v; obtain ⟨r', r0', e'⟩ := Y0 w
        rw [e, e', real_inner_smul_left, real_inner_smul_right]
        exact mul_ne_zero r0 (mul_ne_zero r0' o))] with z hz _
      exact hz
  have ev2 : ∀ᶠ z in 𝓝 z₀, ∀ v w, v ≠ w → cr (Y z w) (Y z v) ≠ 0 := by
    rw [eventually_all]; intro v; rw [eventually_all]; intro w
    by_cases o : v = w
    · exact Eventually.of_forall fun z hn => absurd o hn
    · filter_upwards [(cont_cr (Yc w).continuousAt (Yc v).continuousAt).eventually_ne (x := z₀) (by
        obtain ⟨r, r0, e⟩ := Y0 v; obtain ⟨r', r0', e'⟩ := Y0 w
        rw [e, e']
        refine cr_ne (smul_ne_zero r0' (n0 w)) fun k hk => R.not_parallel w v (Ne.symm o) (r⁻¹ * (k * r')) ?_
        rw [mul_smul, mul_smul, ← hk, smul_smul, inv_mul_cancel₀ r0, one_smul])] with z hz _
      exact hz
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  obtain ⟨F, G, PF, N, D, D1, D2, D3⟩ : ∃ F G, Placement (x p) (x q) (x s) (x t) F G ∧ Near (min δ ε) z₀.1 z₀.2 F G ∧
      ∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (F i) ∧ IsKRay (rootsField K {D}) b (G i) := by
    have m0 : 0 < min δ ε := lt_min δ0 hε
    rcases placement_alternative hG (hS p pS) (hS q qS) (hS s sS) (hS t tS) L P A with ⟨-, H⟩ | H
    · exact ⟨_, _, P, ⟨fun i => by simpa [hz₀] using m0, fun i => by simpa [hz₀] using m0⟩, H⟩
    · obtain ⟨F, G, h1, h2, -, -, h3, D, D1, D2, D3⟩ := H _ m0
      exact ⟨F, G, h1, h2, D, D1, D2, fun i => ⟨ray_mono (fun r hr => mem_roots hr) (h3 i), D3 i⟩⟩
  have near : dist (F, G) z₀ < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff δ0, dist_pi_lt_iff δ0]
    exact ⟨fun i => by rw [dist_eq_norm]; exact (N.1 i).trans_le (min_le_left _ _),
      fun i => by rw [dist_eq_norm]; exact (N.2 i).trans_le (min_le_left _ _)⟩
  obtain ⟨NO, NC⟩ := hδ near
  set y := Y (F, G) with hy
  have B := PF.bases
  have yS : ∀ v ∈ S, y v = x v := YS _
  have yf : ∀ i, y (f i) = F i := Yf _
  have yg : ∀ i, y (g i) = G i := Yg _
  have Ry : IsRays y := by
    refine ⟨fun v e => ?_, fun v w n => diff_of_cr (NC v w n)⟩
    rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [yS v hv] at e; exact n0 v e
    · rw [yf] at e; exact B.f_ne i e
    · rw [yg] at e; exact B.g_ne i e
  have sy : ∀ {v w}, Orth y v w → Orth y w v := fun h => orth_symm h
  -- a right angle of `x` between `S` and the bases, or inside
  have c1 : ∀ a ∈ S, ∀ i, Orth x a (f i) → Orth y a (f i) := fun a ha i o => by
    show ⟪y a, y (f i)⟫_ℝ = 0
    rw [yS a ha, yf]
    fin_cases i
    · exact absurd o (h.x_free a ha)
    · rw [(hp a ha).1 o]; exact B.pu
    · rw [(hq a ha).1 o]; exact B.qv
  have c2 : ∀ a ∈ S, ∀ i, Orth x a (g i) → Orth y a (g i) := fun a ha i o => by
    show ⟪y a, y (g i)⟫_ℝ = 0
    rw [yS a ha, yg]
    fin_cases i
    · exact absurd o (h.y_free a ha)
    · rw [(hs a ha).1 o]; exact B.sw
    · rw [(ht a ha).1 o]; exact B.tz
  have c3 : ∀ i j, Orth x (f i) (g j) → Orth y (f i) (g j) := fun i j o => by
    obtain ⟨rfl, rfl⟩ := (h.one_edge i j).1 o
    show ⟪y (f 0), y (g 0)⟫_ℝ = 0
    rw [yf, yg]; exact B.xy
  have self : ∀ {v w}, Orth x v w → v ≠ w := fun {v w} o e => n0 v (by rw [← e] at o; exact inner_self_eq_zero.1 o)
  have same : ∀ v w, Orth y v w ↔ Orth x v w := fun v w => by
    refine ⟨fun o => by by_contra hn; exact NO v w hn o, fun o => ?_⟩
    rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases h.cover w with hw | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · show ⟪y v, y w⟫_ℝ = 0
      rw [yS v hv, yS w hw]; exact o
    · exact c1 v hv j o
    · exact c2 v hv j o
    · exact sy (c1 w hw i (orth_symm o))
    · show ⟪y (f i), y (f j)⟫_ℝ = 0
      rw [yf, yf]; exact B.f_orth i j fun e => self o (by rw [e])
    · exact c3 i j o
    · exact sy (c2 w hw i (orth_symm o))
    · exact sy (c3 j i (orth_symm o))
    · show ⟪y (g i), y (g j)⟫_ℝ = 0
      rw [yg, yg]; exact B.g_orth i j fun e => self o (by rw [e])
  refine ⟨y, critical_of_orth C Ry same, yS, same, ?_, fun i => ⟨?_, ?_⟩, D, D1, D2, fun v => ?_⟩
  · exact ⟨h.cover, h.f_out, h.g_out, h.f_inj, h.g_inj, h.apart, fun i j n => (same _ _).2 (h.f_base i j n), fun i j n => (same _ _).2 (h.g_base i j n),
      fun i j => (same _ _).trans (h.one_edge i j), fun a ha o => h.x_free a ha ((same _ _).1 o), fun a ha o => h.y_free a ha ((same _ _).1 o),
      ⟨pS, fun a ha => (same _ _).trans (hp a ha)⟩, ⟨qS, fun a ha => (same _ _).trans (hq a ha)⟩, ⟨sS, fun a ha => (same _ _).trans (hs a ha)⟩,
      ⟨tS, fun a ha => (same _ _).trans (ht a ha)⟩⟩
  · rw [yf]; exact (N.1 i).trans_le (min_le_right _ _)
  · rw [yg]; exact (N.2 i).trans_le (min_le_right _ _)
  · rcases h.cover v with hv | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [yS v hv]; exact ray_mono (fun r hr => mem_roots hr) (hS v hv)
    · rw [yf]; exact (D3 i).1
    · rw [yg]; exact (D3 i).2

end

end RepeatedSupports.Field
