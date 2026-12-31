import TwelveUnknown.Rays

/-! # One wing in polynomials (072f sections 1 and 2, with any metric over `K`)

The leaf `u` is `e + t f` in the plane of its fixed ray `a`; the other leaf `v` is linear in `t` as well, and `x` spans the line at right angles to both.
All conditions on rays at right angles to `x` are written in the basis `u, v` of that plane.  They are polynomials in `t` over `K`; modulo the irreducible
polynomial `u · u` they are products of linear polynomials, therefore not 0. -/

open scoped InnerProductSpace
open Polynomial TriangleRules LinearRelations OneOffPlanes RaySign

namespace TwelveUnknown

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {t : ℝ} {n m : ℕ} {p q w x y z u v a c d e f g : E}

theorem sw {p q : E} (h : ⟪p, q⟫_ℝ = 0) : ⟪q, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

/-- Different rays. -/
abbrev Differ (p q : E) : Prop := ∀ r : ℝ, q ≠ r • p

theorem poly_ext {F G : K[X]} (h : ∀ s : ℝ, aeval s F = aeval s G) : F = G := by
  apply Polynomial.map_injective K.subtype Subtype.val_injective
  refine Polynomial.funext fun s => ?_
  rw [eval_map, eval_map]; exact h s

/-- Parseval in an orthogonal basis. -/
theorem parseval (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0) (uv : ⟪u, v⟫_ℝ = 0) (uw : ⟪u, w⟫_ℝ = 0) (vw : ⟪v, w⟫_ℝ = 0) (p q : E) :
    ⟪p, q⟫_ℝ = ⟪u, p⟫_ℝ * ⟪u, q⟫_ℝ / ⟪u, u⟫_ℝ + ⟪v, p⟫_ℝ * ⟪v, q⟫_ℝ / ⟪v, v⟫_ℝ + ⟪w, p⟫_ℝ * ⟪w, q⟫_ℝ / ⟪w, w⟫_ℝ := by
  have U : ⟪u, u⟫_ℝ ≠ 0 := inner_self_ne_zero.2 u0
  have V : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.2 v0
  have W : ⟪w, w⟫_ℝ ≠ 0 := inner_self_ne_zero.2 w0
  have hi : Indep v w := fun s t h => by
    have h1 := congrArg (fun z => ⟪v, z⟫_ℝ) h
    have h2 := congrArg (fun z => ⟪w, z⟫_ℝ) h
    simp only [inner_add_right, real_inner_smul_right, vw, sw vw, inner_zero_right, mul_zero, add_zero, zero_add, mul_eq_zero, or_iff_left V, or_iff_left W] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨s, t, h⟩ := span_plane (p := p - (⟪u, p⟫_ℝ / ⟪u, u⟫_ℝ) • u) u0 uv uw hi (by
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ U, sub_self])
  have hp : p = (⟪u, p⟫_ℝ / ⟪u, u⟫_ℝ) • u + (s • v + t • w) := by rw [← h]; module
  have s1 : ⟪v, p⟫_ℝ = s * ⟪v, v⟫_ℝ := by
    rw [hp]; simp only [inner_add_right, real_inner_smul_right, vw, sw uv, mul_zero, add_zero, zero_add]
  have t1 : ⟪w, p⟫_ℝ = t * ⟪w, w⟫_ℝ := by
    rw [hp]; simp only [inner_add_right, real_inner_smul_right, sw vw, sw uw, mul_zero, add_zero, zero_add]
  rw [s1, t1]
  nth_rw 1 [hp]
  simp only [inner_add_left, real_inner_smul_left]
  field_simp; ring

/-- The conic of a base with two fixed contacts. -/
theorem conic (y0 : y ≠ 0) (u0 : u ≠ 0) (v0 : v ≠ 0) (yu : ⟪y, u⟫_ℝ = 0) (yv : ⟪y, v⟫_ℝ = 0) (uv : ⟪u, v⟫_ℝ = 0) (cu : ⟪c, u⟫_ℝ = 0)
    (dv : ⟪d, v⟫_ℝ = 0) : ⟪c, y⟫_ℝ * ⟪d, y⟫_ℝ = ⟪c, d⟫_ℝ * ⟪y, y⟫_ℝ := by
  have Y : ⟪y, y⟫_ℝ ≠ 0 := inner_self_ne_zero.2 y0
  rw [parseval y0 u0 v0 yu yv uv c d, sw cu, sw dv, real_inner_comm c y, real_inner_comm d y]
  field_simp; ring

/-- The slope of a ray outside `K` in a plane over `K`. -/
theorem slope (hG : GramIn K b) (ka : KVec K b a) (a0 : a ≠ 0) (p0 : p ≠ 0) (hp : ¬IsKRay K b p) (o : ⟪a, p⟫_ℝ = 0) :
    ∃ e f, KVec K b e ∧ KVec K b f ∧ ⟪a, e⟫_ℝ = 0 ∧ ⟪a, f⟫_ℝ = 0 ∧ Indep e f ∧ ∃ t c : ℝ, c ≠ 0 ∧ p = c • (e + t • f) := by
  obtain ⟨e, f, ke, kf, ae, af, hi⟩ := exists_plane hG ka a0
  obtain ⟨s, t, h⟩ := span_plane a0 ae af hi o
  have hs : s ≠ 0 := by rintro rfl; exact not_kray p0 hp kf t (by rw [h, zero_smul, zero_add])
  exact ⟨e, f, ke, kf, ae, af, hi, t / s, s, hs, by rw [h, smul_add, smul_smul, mul_div_cancel₀ t hs]⟩

/-- An orthogonal basis over `K` that begins with a given vector. -/
theorem orth_basis (hG : GramIn K b) (kc : KVec K b c) (c0 : c ≠ 0) :
    ∃ g h, KVec K b g ∧ KVec K b h ∧ g ≠ 0 ∧ h ≠ 0 ∧ ⟪c, g⟫_ℝ = 0 ∧ ⟪c, h⟫_ℝ = 0 ∧ ⟪g, h⟫_ℝ = 0 := by
  obtain ⟨e, f, ke, kf, ce, cf, hi⟩ := exists_plane hG kc c0
  have e0 : e ≠ 0 := by rintro rfl; exact one_ne_zero (hi 1 0 (by simp)).1
  have ee : ⟪e, e⟫_ℝ ≠ 0 := inner_self_ne_zero.2 e0
  refine ⟨e, ⟪e, e⟫_ℝ • f - ⟪e, f⟫_ℝ • e, ke, (kf.smul (ke.inner hG ke)).sub (ke.smul (ke.inner hG kf)), e0, fun h => ee ?_, ce, ?_, ?_⟩
  · exact (hi (-⟪e, f⟫_ℝ) ⟪e, e⟫_ℝ (by rw [← h]; module)).2
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ce, cf]; ring
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring

/-- The two leaves of a wing as polynomials; `N = u · u`. -/
structure Leaves (hG : GramIn K b) (t : ℝ) (u v a c : E) (U V : Fin 3 → K[X]) : Prop where
  degU : ∀ i, (U i).natDegree ≤ 1
  degV : ∀ i, (V i).natDegree ≤ 1
  hu : ∃ k : ℝ, k ≠ 0 ∧ u = k • pt b t U
  hv : ∃ k : ℝ, k ≠ 0 ∧ v = k • pt b t V
  prime : Prime (dotP hG U U)
  small : ∀ F : K[X], F.natDegree ≤ 1 → dotP hG U U ∣ F → F = 0
  other : ∀ {g} (kg : KVec K b g), Differ a g → dotP hG (cst kg) U ≠ 0
  square : ¬dotP hG U U ∣ dotP hG V V

theorem exists_leaves (hG : GramIn K b) (ka : KVec K b a) (kc : KVec K b c) (a0 : a ≠ 0) (c0 : c ≠ 0) (ac : Differ a c) (u0 : u ≠ 0) (v0 : v ≠ 0)
    (hu : ¬IsKRay K b u) (uv : ⟪u, v⟫_ℝ = 0) (au : ⟪a, u⟫_ℝ = 0) (cv : ⟪c, v⟫_ℝ = 0) : ∃ t U V, Leaves hG t u v a c U V := by
  obtain ⟨e, f, ke, kf, ae, af, hi, t, k, hk, eu⟩ := slope hG ka a0 u0 hu au
  obtain ⟨g, h, kg, kh, g0, h0, cg, ch, gh⟩ := orth_basis hG kc c0
  have e0 : e ≠ 0 := by rintro rfl; exact one_ne_zero (hi 1 0 (by simp)).1
  have ff : ⟪f, f⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (by rintro rfl; exact one_ne_zero (hi 0 1 (by simp)).2)
  have kv1 : KVec K b (⟪h, e⟫_ℝ • g - ⟪g, e⟫_ℝ • h) := (kg.smul (kh.inner hG ke)).sub (kh.smul (kg.inner hG ke))
  have kv2 : KVec K b (⟪h, f⟫_ℝ • g - ⟪g, f⟫_ℝ • h) := (kg.smul (kh.inner hG kf)).sub (kh.smul (kg.inner hG kf))
  set U := lin ke kf with hU
  set V := lin kv1 kv2 with hV
  have aU : ∀ s, pt b s U = e + s • f := fun s => lin_at ke kf s
  have aV : ∀ s, pt b s V = ⟪h, e + s • f⟫_ℝ • g - ⟪g, e + s • f⟫_ℝ • h := fun s => by
    rw [hV, lin_at]; simp only [inner_add_right, real_inner_smul_right]; module
  have U0 : ∀ s, pt b s U ≠ 0 := fun s h => one_ne_zero (hi 1 s (by rw [one_smul, ← aU, h])).1
  have other : ∀ {g} (kg : KVec K b g), Differ a g → dotP hG (cst kg) U ≠ 0 := fun {g} kg ag h => by
    have H : ∀ s : ℝ, ⟪g, e + s • f⟫_ℝ = 0 := fun s => by
      have := dotP_at hG (cst kg) U s; rw [h, map_zero, cst_at, aU] at this; exact this.symm
    have h1 := H 0; have h2 := H 1
    rw [zero_smul, add_zero] at h1
    rw [one_smul, inner_add_right, h1, zero_add] at h2
    obtain ⟨r, hr⟩ := parallel (u := g) (w := a) (p := e) (q := f) e0 (fun r h => one_ne_zero (hi (-r) 1 (by rw [h]; module)).2) a0 h1 h2 ae af
    exact ag r hr
  have N0 : dotP hG U U = C ⟨⟪e, e⟫_ℝ, ke.inner hG ke⟩ + C ⟨2 * ⟪e, f⟫_ℝ, K.mul_mem (ofNat_mem K 2) (ke.inner hG kf)⟩ * X + C ⟨⟪f, f⟫_ℝ, kf.inner hG kf⟩ * X ^ 2 := by
    refine poly_ext fun s => ?_
    rw [dotP_at, aU]
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e f]
    show _ = ⟪e, e⟫_ℝ + 2 * ⟪e, f⟫_ℝ * s + ⟪f, f⟫_ℝ * s ^ 2
    ring
  have ff' : (⟨⟪f, f⟫_ℝ, kf.inner hG kf⟩ : K) ≠ 0 := fun h => ff (congrArg Subtype.val h)
  have deg : (dotP hG U U).natDegree = 2 := by
    rw [N0]; generalize (⟨⟪f, f⟫_ℝ, kf.inner hG kf⟩ : K) = r at ff' ⊢; compute_degree!
  have N1 : dotP hG U U ≠ 0 := fun h => by rw [h] at deg; simp at deg
  have irr : Irreducible (dotP hG U U) := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
    have := (mem_roots N1).1 hr
    have h2 := dotP_at hG U U (r : ℝ)
    rw [show aeval (r : ℝ) (dotP hG U U) = algebraMap K ℝ (eval r (dotP hG U U)) from aeval_algebraMap_apply_eq_algebraMap_eval r _, this.eq_zero, map_zero] at h2
    exact U0 r (inner_self_eq_zero.1 h2.symm)
  have small : ∀ F : K[X], F.natDegree ≤ 1 → dotP hG U U ∣ F → F = 0 := fun F hF hd => by
    by_contra h0; have := natDegree_le_of_dvd hd h0; omega
  have cc : ⟪c, c⟫_ℝ ≠ 0 := inner_self_ne_zero.2 c0
  have gg : ⟪g, g⟫_ℝ ≠ 0 := inner_self_ne_zero.2 g0
  have hh : ⟪h, h⟫_ℝ ≠ 0 := inner_self_ne_zero.2 h0
  have N2 : C ⟨⟪c, c⟫_ℝ, kc.inner hG kc⟩ * dotP hG V V = C ⟨⟪g, g⟫_ℝ * ⟪h, h⟫_ℝ, K.mul_mem (kg.inner hG kg) (kh.inner hG kh)⟩ *
      (C ⟨⟪c, c⟫_ℝ, kc.inner hG kc⟩ * dotP hG U U - dotP hG (cst kc) U ^ 2) := by
    refine poly_ext fun s => ?_
    simp only [map_mul, map_sub, map_pow, dotP_at, cst_at, aeval_C]
    show ⟪c, c⟫_ℝ * _ = (⟪g, g⟫_ℝ * ⟪h, h⟫_ℝ) * (⟪c, c⟫_ℝ * _ - _)
    rw [aV, ← aU]
    generalize pt b s U = z
    rw [parseval c0 g0 h0 cg ch gh z z]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, gh, sw gh]
    field_simp; ring
  refine ⟨t, U, V, lin_deg ke kf, lin_deg kv1 kv2, ⟨k, hk, by rw [aU]; exact eu⟩, ?_, irr.prime, small, other, fun hd => ?_⟩
  · -- `v` is at right angles to `c` and `u`
    have cu : Differ c u := fun r h => hu (isKRay_iff.2 ⟨u0, c, kc, r, h⟩)
    have vU : ⟪v, pt b t U⟫_ℝ = 0 := by
      rw [aU]; rw [eu, real_inner_smul_left] at uv; exact sw ((mul_eq_zero.1 uv).resolve_left hk)
    have cU : Differ c (pt b t U) := fun r h => cu (k * r) (by rw [eu, ← aU, h, smul_smul])
    have V1 : ⟪pt b t V, c⟫_ℝ = 0 := by rw [aV, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sw cg, sw ch]; ring
    have V2 : ⟪pt b t V, pt b t U⟫_ℝ = 0 := by rw [aV, inner_sub_left, real_inner_smul_left, real_inner_smul_left, aU]; ring
    have V0 : pt b t V ≠ 0 := fun h1 => by
      have h2 := congrArg (fun z => ⟪g, z⟫_ℝ) h1
      have h3 := congrArg (fun z => ⟪h, z⟫_ℝ) h1
      simp only [aV, inner_sub_right, real_inner_smul_right, gh, sw gh, inner_zero_right, mul_zero, sub_zero, zero_sub, neg_eq_zero, mul_eq_zero, or_iff_left gg,
        or_iff_left hh] at h2 h3
      -- then `u` is on the line of `c`
      obtain ⟨r, hr⟩ := parallel (u := e + t • f) (w := c) (p := g) (q := h) g0
        (fun r h => h0 (inner_self_eq_zero (𝕜 := ℝ).1 (by nth_rw 1 [h]; rw [real_inner_smul_left, gh, mul_zero]))) c0 (sw h3) (sw h2) cg ch
      exact cU r (by rw [aU]; exact hr)
    obtain ⟨r, hr⟩ := parallel c0 cU V0 (sw cv) vU V1 V2
    exact ⟨r, by rintro rfl; exact v0 (by rw [hr, zero_smul]), hr⟩
  · have hd := hd.mul_left (C (⟨⟪c, c⟫_ℝ, kc.inner hG kc⟩ : K))
    rw [N2] at hd
    rcases irr.prime.dvd_or_dvd hd with h1 | h1
    · have := small _ (by rw [natDegree_C]; exact zero_le_one) h1
      rw [C_eq_zero] at this
      exact mul_ne_zero gg hh (congrArg Subtype.val this)
    · have h2 := (dvd_sub_right (Dvd.intro_left _ rfl)).1 h1
      exact other kc ac (small _ (dotP_deg hG (m := 0) (n := 1) (fun i => (natDegree_C _).le) (lin_deg ke kf)) (irr.prime.dvd_of_dvd_pow h2))

end TwelveUnknown
