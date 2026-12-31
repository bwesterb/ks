import LinkedWings.Cores

/-!
# Local field tests with one parameter: main theorems (math-model 072h section 1, and 072i)

No Kochen-Specker hypothesis.  `K` is any subfield of the real numbers, `b` any basis with inner products in `K`.

* `three_groups_degree` (072h, section 1): three groups of marks with a contact between every two: degree at most two;
* `one_basis_degree` (072i, sections 1 and 2): degree at most three;
* `two_bases_degree` (072i, sections 1 and 3): degree at most four.

The versions `..._root` say in addition that the common field of all rays is `K(t)` for one number `t` outside `K`.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes

namespace LinkedWings

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {n : ℕ} {t : ℝ}

/-! ### Rays with one parameter -/

/-- The ray `p` has the linear formula `f`, at the parameter `t`. -/
def Moves (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (t : ℝ) (p : E) (f : ℝ → ℝ → E) : Prop :=
  Lin K b f ∧ LinForm f ∧ ∃ c : ℝ, c ≠ 0 ∧ p = c • f 1 t

theorem moves {p : E} (h : LinAt K b t p) (hp : Unknown K b p) : ∃ f, Moves K b t p f := h.form hp.1 hp.2

theorem Moves.orth (hG : GramIn K b) (hn : ¬RootOfDegree K n t) (h2 : 2 ≤ n) {p q : E} {f g : ℝ → ℝ → E} (hf : Moves K b t p f)
    (hg : Moves K b t q g) (o : ⟪p, q⟫_ℝ = 0) : ∀ s t, ⟪f s t, g s t⟫_ℝ = 0 := by
  obtain ⟨f1, -, c, hc, e⟩ := hf
  obtain ⟨g1, -, c', hc', e'⟩ := hg
  rw [e, e', real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right hc, or_iff_right hc'] at o
  exact lin_lin hG hn h2 f1 g1 o

theorem Moves.normal (hG : GramIn K b) (hn : ¬RootOfDegree K n t) (h2 : 2 ≤ n) {p m : E} {f : ℝ → ℝ → E} (hf : Moves K b t p f)
    (hm : IsKRay K b m) (o : ⟪m, p⟫_ℝ = 0) : ∀ s t, ⟪m, f s t⟫_ℝ = 0 := by
  obtain ⟨f1, -, c, hc, e⟩ := hf
  obtain ⟨k, kk, -, c', hc', e'⟩ := hm.vec
  rw [e, e', real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right hc', or_iff_right hc] at o
  intro s t
  rw [e', real_inner_smul_left, sw (lin_const hG hn h2 f1 kk (sw o) s t), mul_zero]

/-- What holds for all parameters holds for the ray. -/
theorem Moves.back {p m : E} {f : ℝ → ℝ → E} (hf : Moves K b t p f) (h : ∀ s t, ⟪m, f s t⟫_ℝ = 0) : ⟪m, p⟫_ℝ = 0 := by
  obtain ⟨-, -, c, hc, e⟩ := hf
  rw [e, real_inner_smul_right, h, mul_zero]

theorem LinForm.zero {f : ℝ → ℝ → E} (h : LinForm f) : f 0 0 = 0 := by
  obtain ⟨a, d, -, h⟩ := h
  rw [h]; simp

/-- The next mark along a right angle (049h, section 1: the projective isomorphism of the two planes). -/
theorem mark_step (hG : GramIn K b) {p q : E} (h : LinAt K b t p) (hp : Unknown K b p) (hq : Mark K b q) (o : ⟪p, q⟫_ℝ = 0) : LinAt K b t q := by
  obtain ⟨a, d, h⟩ := h
  obtain ⟨a', d', h', -⟩ := h.step hG hp.1 hq.1.1 hp.2 hq.1.2 hq.2 o
  exact ⟨a', d', h'⟩

/-- The cross product and the normal over `K` have the same direction. -/
theorem cr_eq_nor {d : Fin 3 → E} (hd : ∀ i j, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0) {f g : ℝ → ℝ → E} (hf : LinForm f) (hg : LinForm g)
    (o : ∀ s t, ⟪f s t, g s t⟫_ℝ = 0) (s t : ℝ) : ∃ r : ℝ, cr (f s t) (g s t) = r • nor b d (f s t) (g s t) := by
  by_cases h : s ≠ 0 ∨ t ≠ 0
  · have D := differ_of_orth (hg.ne h) (o s t)
    obtain ⟨r, -, h⟩ := eq_nor hd (hf.ne h) D (cr_ne (hf.ne h) D) (cr_left _ _) (cr_right _ _)
    exact ⟨r, h⟩
  · push Not at h
    refine ⟨0, ?_⟩
    rw [h.1, h.2, LinkedWings.LinForm.zero hf]
    apply ext3 <;> simp [cr0, cr1, cr2]

/-- The third ray of a base with two marks. -/
theorem quad_third (hG : GramIn K b) {x u v : E} (x0 : x ≠ 0) (h : Base x u v) (hu : Unknown K b u) (hv : Unknown K b v) (lu : LinAt K b t u)
    (lv : LinAt K b t v) : QuadAt K b t x := by
  obtain ⟨d, kd, hd⟩ := exists_dual hG
  obtain ⟨f, lf, -, c, hc, e⟩ := moves lu hu
  obtain ⟨g, lg, -, c', hc', e'⟩ := moves lv hv
  obtain ⟨r, r0, hr⟩ := eq_nor hd hu.1 (differ_of_orth hv.1 h.uv) x0 h.xu h.xv
  exact ⟨_, lf.nor kd lg, r * (c * c'), mul_ne_zero r0 (mul_ne_zero hc hc'), by rw [hr, e, e', nor_smul, smul_smul]⟩

/-- Two `K`-rays at right angles to a ray outside `K` are the same. -/
theorem same_normal (hG : GramIn K b) {p m h : E} (hp : Unknown K b p) (hm : IsKRay K b m) (hh : IsKRay K b h) (h1 : ⟪m, p⟫_ℝ = 0)
    (h2 : ⟪h, p⟫_ℝ = 0) : ∃ r : ℝ, h = r • m := by
  by_contra hc; push Not at hc
  exact hp.2 (kray_of_two hG hp.1 hm hh hc (sw h1) (sw h2))

theorem Mark.normal (hG : GramIn K b) {p : E} (h : Mark K b p) : ∃ m, IsKRay K b m ∧ ⟪m, p⟫_ℝ = 0 := (onKPlane_iff hG p).1 h.2

theorem mark_of_normal (hG : GramIn K b) {p m : E} (hp : Unknown K b p) (hm : IsKRay K b m) (h : ⟪m, p⟫_ℝ = 0) : Mark K b p :=
  ⟨hp, (onKPlane_iff hG p).2 ⟨m, hm, h⟩⟩

/-- **The mates are marks automatically.** -/
theorem Mate.mark (hG : GramIn K b) {u u' : E} (hu : Unknown K b u) (h : Mate K b u u') : Mark K b u' := by
  obtain ⟨m, hm, h1, h2⟩ := h.plane
  refine mark_of_normal hG ⟨h.ne, fun hk => ?_⟩ hm h2
  exact hu.2 (kray_of_two hG hu.1 hm hk (differ_of_orth h.ne h2) (sw h1) h.orth)

/-- One number for all rays. -/
theorem oneRoot {C : Set E} {p : E} (hp : p ∈ C) (hu : Unknown K b p) (ht : t ∉ K) (hr : RootOfDegree K n t) (hl : LinAt K b t p)
    (hq : ∀ w ∈ C, QuadAt K b t w) : OneRoot K b n C :=
  ⟨t, ht, hr, partField_eq (y := id) hp hu.1 hu.2 ht hl hq⟩

theorem OneRoot.degree {C : Set E} (h : OneRoot K b n C) : DegreeAtMost K b n C := by
  obtain ⟨t, -, h, e⟩ := h
  rw [DegreeAtMost, e]; exact degree_le h

/-! ### 072i, first pattern -/

theorem one_basis_root {x u v z p q : E} (hG : GramIn K b) (h : OneBasis K b x u v z p q) : OneRoot K b 3 {x, u, v, z, p, q} := by
  obtain ⟨t, ht, a, d, hp⟩ := exists_par hG h.u_mark.1.1 h.u_mark.1.2 h.u_mark.2
  have lu : LinAt K b t u := ⟨a, d, hp⟩
  have lv := mark_step hG lu h.u_mark.1 h.v_mark h.base.uv
  have lp := mark_step hG lu h.u_mark.1 h.p_mark h.up
  have lq := mark_step hG lp h.p_mark.1 h.q_mark h.pq
  have lz := mark_step hG lq h.q_mark.1 h.z_mark h.qz
  refine oneRoot (p := u) (by simp) h.u_mark.1 ht ?_ lu ?_
  · by_contra hn
    obtain ⟨U, mu⟩ := moves lu h.u_mark.1
    obtain ⟨V, mv⟩ := moves lv h.v_mark.1
    obtain ⟨Z, mz⟩ := moves lz h.z_mark.1
    obtain ⟨P, mp⟩ := moves lp h.p_mark.1
    obtain ⟨Q, mq⟩ := moves lq h.q_mark.1
    have or := fun {p q : E} {f g : ℝ → ℝ → E} => Moves.orth hG hn (by norm_num) (p := p) (q := q) (f := f) (g := g)
    have no := fun {p m : E} {f : ℝ → ℝ → E} => Moves.normal hG hn (by norm_num) (p := p) (m := m) (f := f)
    obtain ⟨m, hm, um⟩ := h.u_mark.normal hG
    obtain ⟨g, hg, pg, qg⟩ := h.common
    -- `x`, `u` and `v` at the parameter; `z` is at a right angle to the common normal of `u` and `v`
    obtain ⟨d, kd, hd⟩ := exists_dual hG
    have UV := or mu mv h.base.uv
    have UVZ : ∀ s t, ⟪cr (U s t) (V s t), Z s t⟫_ℝ = 0 := fun s t' => by
      obtain ⟨r, hr⟩ := cr_eq_nor hd mu.2.1 mv.2.1 UV s t'
      rw [hr, real_inner_smul_left]
      refine mul_eq_zero_of_right _ (sw (lin_quad hG hn le_rfl mz.1 (mu.1.nor kd mv.1) ?_ s t'))
      obtain ⟨-, -, c, hc, e⟩ := mu
      obtain ⟨-, -, c', hc', e'⟩ := mv
      obtain ⟨-, -, c'', hc'', e''⟩ := mz
      obtain ⟨r, r0, hr⟩ := eq_nor hd h.u_mark.1.1 (differ_of_orth h.v_mark.1.1 h.base.uv) h.x_unknown.1 h.base.xu h.base.xv
      have o := sw h.xz
      rw [hr, e, e', e'', nor_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right] at o
      exact (((mul_eq_zero.1 o).resolve_left hc'' |> mul_eq_zero.1).resolve_left r0 |> mul_eq_zero.1).resolve_left (mul_ne_zero hc hc')
    -- a parameter at which `u` is at a right angle to `g`: there `u` and `q` have the same direction
    obtain ⟨s, t', hst, h0⟩ := mu.2.1.meet g
    have UZ : ⟪U s t', Z s t'⟫_ℝ = 0 := by
      have p0 := mp.2.1.ne hst
      obtain ⟨r, hr⟩ := parallel hg.1 (differ_of_orth p0 (no mp hg pg s t')) (mq.2.1.ne hst) h0 (or mu mp h.up s t') (sw (no mq hg qg s t'))
        (sw (or mp mq h.pq s t'))
      rw [hr, real_inner_smul_left, or mq mz h.qz, mul_zero]
    rcases one_basis_core mu.2.1 mv.2.1 mz.2.1 (no mu hm um) UV UVZ ⟨s, t', hst, UZ⟩ with h1 | h1
    · -- the planes of `u` and `v` are different
      have vm := mv.back h1
      obtain ⟨r, hr⟩ := parallel h.u_mark.1.1 (differ_of_orth h.v_mark.1.1 h.base.uv) hm.1 h.base.xu h.base.xv um vm
      obtain ⟨k, kk, -, c, hc, e⟩ := hm.vec
      exact not_kray h.x_unknown.1 h.x_unknown.2 kk (r * c) (by rw [hr, e, smul_smul])
    · -- `z` is not at a right angle to `u`
      have uz : ⟪u, z⟫_ℝ = 0 := by
        obtain ⟨-, -, c, -, e⟩ := mu
        obtain ⟨-, -, c', -, e'⟩ := mz
        rw [e, e', real_inner_smul_left, real_inner_smul_right, h1]; ring
      obtain ⟨r, hr⟩ := parallel h.x_unknown.1 (differ_of_orth h.u_mark.1.1 h.base.xu) h.v_mark.1.1 (sw h.xz) (sw uz) (sw h.base.xv) (sw h.base.uv)
      exact h.another r hr
  · rintro w (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [quad_third hG h.x_unknown.1 h.base h.u_mark.1 h.v_mark.1 lu lv, lu.quad, lv.quad, lz.quad, lp.quad, lq.quad]

/-- **One basis: all six rays together have degree at most three over `K`.** -/
theorem one_basis_degree {x u v z p q : E} (hG : GramIn K b) (h : OneBasis K b x u v z p q) : DegreeAtMost K b 3 {x, u, v, z, p, q} :=
  (one_basis_root hG h).degree

/-! ### 072i, second pattern -/

/-- `u'` and `p'` are the mates of `u` and `p`.  All eight rays. -/
theorem two_bases_root {x u v y p q u' p' : E} (hG : GramIn K b) (h : TwoBases K b x u v y p q) (hu : Mate K b u u') (hp : Mate K b p p')
    (contact : ⟪u', p⟫_ℝ = 0 ∨ ⟪u', p'⟫_ℝ = 0) : OneRoot K b 4 {x, u, v, y, p, q, u', p'} := by
  have hu' := hu.mark hG h.u_mark.1
  have hp' := hp.mark hG h.p_mark.1
  obtain ⟨t, ht, a, d, hpar⟩ := exists_par hG h.u_mark.1.1 h.u_mark.1.2 h.u_mark.2
  have lu : LinAt K b t u := ⟨a, d, hpar⟩
  have lv := mark_step hG lu h.u_mark.1 h.v_mark h.base.uv
  have lu' := mark_step hG lu h.u_mark.1 hu' hu.orth
  have lpp : LinAt K b t p ∧ LinAt K b t p' := by
    rcases contact with c | c
    · have lp := mark_step hG lu' hu'.1 h.p_mark c
      exact ⟨lp, mark_step hG lp h.p_mark.1 hp' hp.orth⟩
    · have lp' := mark_step hG lu' hu'.1 hp' c
      exact ⟨mark_step hG lp' hp'.1 h.p_mark (sw hp.orth), lp'⟩
  obtain ⟨lp, lp'⟩ := lpp
  have lq := mark_step hG lp h.p_mark.1 h.q_mark h.base'.uv
  refine oneRoot (p := u) (by simp) h.u_mark.1 ht ?_ lu ?_
  · by_contra hn
    obtain ⟨U, mu⟩ := moves lu h.u_mark.1
    obtain ⟨V, mv⟩ := moves lv h.v_mark.1
    obtain ⟨P, mp⟩ := moves lp h.p_mark.1
    obtain ⟨Q, mq⟩ := moves lq h.q_mark.1
    obtain ⟨W, mw⟩ := moves lu' hu'.1
    obtain ⟨R, mr⟩ := moves lp' hp'.1
    have or := fun {p q : E} {f g : ℝ → ℝ → E} => Moves.orth hG hn (by norm_num) (p := p) (q := q) (f := f) (g := g)
    have no := fun {p m : E} {f : ℝ → ℝ → E} => Moves.normal hG hn (by norm_num) (p := p) (m := m) (f := f)
    obtain ⟨m, hm, um, um'⟩ := hu.plane
    obtain ⟨g, hg, pg, pg'⟩ := hp.plane
    obtain ⟨d, kd, hd⟩ := exists_dual hG
    have UV := or mu mv h.base.uv
    have PQ := or mp mq h.base'.uv
    have XY : ∀ s t, ⟪cr (U s t) (V s t), cr (P s t) (Q s t)⟫_ℝ = 0 := fun s t' => by
      obtain ⟨r, hr⟩ := cr_eq_nor hd mu.2.1 mv.2.1 UV s t'
      obtain ⟨r', hr'⟩ := cr_eq_nor hd mp.2.1 mq.2.1 PQ s t'
      rw [hr, hr', real_inner_smul_left, real_inner_smul_right]
      refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (quad_quad hG hn le_rfl (mu.1.nor kd mv.1) (mp.1.nor kd mq.1) ?_ s t'))
      obtain ⟨-, -, c, hc, e⟩ := mu
      obtain ⟨-, -, c', hc', e'⟩ := mv
      obtain ⟨-, -, k, hk, i⟩ := mp
      obtain ⟨-, -, k', hk', i'⟩ := mq
      obtain ⟨r, r0, hr⟩ := eq_nor hd h.u_mark.1.1 (differ_of_orth h.v_mark.1.1 h.base.uv) h.x_unknown.1 h.base.xu h.base.xv
      obtain ⟨r', r0', hr'⟩ := eq_nor hd h.p_mark.1.1 (differ_of_orth h.q_mark.1.1 h.base'.uv) h.y_unknown.1 h.base'.xu h.base'.xv
      have o := h.xy
      rw [hr, hr', e, e', i, i', nor_smul, nor_smul, smul_smul, smul_smul, real_inner_smul_left, real_inner_smul_right] at o
      exact ((mul_eq_zero.1 o).resolve_left (mul_ne_zero r0 (mul_ne_zero hc hc')) |> mul_eq_zero.1).resolve_left
        (mul_ne_zero r0' (mul_ne_zero hk hk'))
    -- `u` is at a right angle neither to `p` nor to `q`: four-cycle with `x`, `y`
    have up : ⟪u, p⟫_ℝ ≠ 0 := fun o => no_square h.x_unknown.1 h.u_mark.1.1 (h.disjoint x (by simp) p (by simp)) (h.disjoint u (by simp) y (by simp))
      (sw h.base.xu) o (sw h.xy) h.base'.xu
    have uq : ⟪u, q⟫_ℝ ≠ 0 := fun o => no_square h.x_unknown.1 h.u_mark.1.1 (h.disjoint x (by simp) q (by simp)) (h.disjoint u (by simp) y (by simp))
      (sw h.base.xu) o (sw h.xy) h.base'.xv
    have con : (∀ s t, ⟪W s t, P s t⟫_ℝ = 0) ∨ ((∀ s t, ⟪W s t, R s t⟫_ℝ = 0) ∧ (∀ s t, ⟪P s t, R s t⟫_ℝ = 0) ∧
        ∃ h : E, h ≠ 0 ∧ (∀ s t, ⟪h, P s t⟫_ℝ = 0) ∧ ∀ s t, ⟪h, R s t⟫_ℝ = 0) := by
      rcases contact with c | c
      · exact Or.inl (or mw mp c)
      · exact Or.inr ⟨or mw mr c, or mp mr hp.orth, g, hg.1, no mp hg pg, no mr hg pg'⟩
    -- a ray in the plane of `u`, at a right angle to `u'`, is `u`
    have eu : ∀ w, ⟪u', w⟫_ℝ = 0 → ⟪m, w⟫_ℝ = 0 → ∃ r : ℝ, w = r • u := fun w h1 h2 =>
      parallel hm.1 (differ_of_orth hu.ne um') h.u_mark.1.1 (sw h2) (sw h1) (sw um) hu.orth
    -- `p` is not in the plane of `u`
    have pm : ⟪m, p⟫_ℝ ≠ 0 := fun o => by
      obtain ⟨r, hr⟩ := same_normal hG h.p_mark.1 hm hg o pg
      have r0 : r ≠ 0 := by rintro rfl; exact hg.1 (by rw [hr, zero_smul])
      have o' : ⟪m, p'⟫_ℝ = 0 := by
        have := pg'; rw [hr, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left r0
      rcases contact with c | c
      · obtain ⟨r, hr⟩ := eu p c o
        exact h.disjoint u (by simp) p (by simp) r hr
      · obtain ⟨r, hr⟩ := eu p' c o'
        have r0 : r ≠ 0 := by rintro rfl; exact hp.ne (by rw [hr, zero_smul])
        have := hp.orth
        rw [hr, real_inner_smul_right] at this
        exact up (sw ((mul_eq_zero.1 this).resolve_left r0))
    rcases two_bases_core mu.2.1 mv.2.1 mp.2.1 mq.2.1 mr.2.1 mw.2.1 (no mu hm um) (no mw hm um') hm.1 (or mu mw hu.orth) UV PQ XY con with
      h1 | h1 | ⟨h2, h1⟩ | ⟨h2, h1⟩
    · have vm := mv.back h1
      obtain ⟨r, hr⟩ := parallel h.u_mark.1.1 (differ_of_orth h.v_mark.1.1 h.base.uv) hm.1 h.base.xu h.base.xv um vm
      obtain ⟨k, kk, -, c, hc, e⟩ := hm.vec
      exact not_kray h.x_unknown.1 h.x_unknown.2 kk (r * c) (by rw [hr, e, smul_smul])
    · exact pm (mp.back h1)
    · -- `q` would be the mate `u'`
      have qm := mq.back h1
      have wp : ⟪u', p⟫_ℝ = 0 := by
        obtain ⟨-, -, c, -, e⟩ := mw
        obtain ⟨-, -, c', -, e'⟩ := mp
        rw [e, e', real_inner_smul_left, real_inner_smul_right, h2]; ring
      obtain ⟨r, hr⟩ := parallel hm.1 (fun r e => pm (by
        by_contra _
        exact h.p_mark.1.2 (by obtain ⟨k, kk, -, c, hc, i⟩ := hm.vec; exact isKRay_iff.2 ⟨h.p_mark.1.1, k, kk, r * c, by rw [e, i, smul_smul]⟩)))
        hu.ne (sw qm) (sw h.base'.uv) (sw um') wp
      exact uq (by rw [hr, real_inner_smul_right, hu.orth, mul_zero])
    · -- `p'` would be `u`
      have rm := mr.back h1
      have wr : ⟪u', p'⟫_ℝ = 0 := by
        obtain ⟨-, -, c, -, e⟩ := mw
        obtain ⟨-, -, c', -, e'⟩ := mr
        rw [e, e', real_inner_smul_left, real_inner_smul_right, h2]; ring
      obtain ⟨r, hr⟩ := eu p' wr rm
      have r0 : r ≠ 0 := by rintro rfl; exact hp.ne (by rw [hr, zero_smul])
      have := hp.orth
      rw [hr, real_inner_smul_right] at this
      exact up (sw ((mul_eq_zero.1 this).resolve_left r0))
  · rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [quad_third hG h.x_unknown.1 h.base h.u_mark.1 h.v_mark.1 lu lv, lu.quad, lv.quad,
      quad_third hG h.y_unknown.1 h.base' h.p_mark.1 h.q_mark.1 lp lq, lp.quad, lq.quad, lu'.quad, lp'.quad]

/-- **Two bases: all rays together, with the two mates, have degree at most four over `K`.** -/
theorem two_bases_degree {x u v y p q u' p' : E} (hG : GramIn K b) (h : TwoBases K b x u v y p q) (hu : Mate K b u u') (hp : Mate K b p p')
    (contact : ⟪u', p⟫_ℝ = 0 ∨ ⟪u', p'⟫_ℝ = 0) : DegreeAtMost K b 4 {x, u, v, y, p, q, u', p'} := (two_bases_root hG h hu hp contact).degree

/-! ### 072h, section 1 -/

theorem Group.pair {G : Set E} (h : Group K b G) {p p' : E} (hp : p ∈ G) (hp' : p' ∈ G) : p = p' ∨ ⟪p, p'⟫_ℝ = 0 := by
  rcases h.1 with ⟨a, rfl⟩ | ⟨a, c, o, rfl⟩
  · left; rw [hp, hp']
  · rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
    exacts [Or.inl rfl, Or.inr o, Or.inr (sw o), Or.inl rfl]

/-- **The three planes are different.** -/
theorem planes_differ {G : Fin 3 → Set E} (hG : GramIn K b) (h : ThreeGroups K b G) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {m m' : E} (hm : IsKRay K b m) (m0' : m' ≠ 0) (hi : ∀ p ∈ G i, ⟪m, p⟫_ℝ = 0) (hj : ∀ p ∈ G j, ⟪m', p⟫_ℝ = 0) : Differ m m' := by
  intro r hr
  have un : ∀ i, ∀ p ∈ G i, Unknown K b p := fun i p hp => by obtain ⟨-, n, -, h⟩ := h.group i; exact (h p hp).1
  obtain ⟨p, hp, q, hq, pq⟩ := h.contact i j ij
  obtain ⟨p', hp', s, hs, ps⟩ := h.contact i k ik
  obtain ⟨q', hq', s', hs', qs⟩ := h.contact j k jk
  have r0 : r ≠ 0 := by rintro rfl; exact m0' (by rw [hr, zero_smul])
  have hj' : ∀ p ∈ G j, ⟪m, p⟫_ℝ = 0 := fun p hp => by
    have := hj p hp; rw [hr, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left r0
  have pu := un i p hp; have qu := un j q hq
  -- no other ray in either group
  have e1 : p = p' := ((h.group i).pair hp hp').resolve_right fun o => by
    obtain ⟨r, hr⟩ := parallel hm.1 (differ_of_orth pu.1 (hi p hp)) (un i p' hp').1 (sw (hj' q hq)) (sw pq) (sw (hi p' hp')) (sw o)
    exact h.distinct i j ij p' hp' q hq r hr
  have e2 : q = q' := ((h.group j).pair hq hq').resolve_right fun o => by
    obtain ⟨r, hr⟩ := parallel hm.1 (differ_of_orth qu.1 (hj' q hq)) (un i p hp).1 (sw (hj' q' hq')) (sw o) (sw (hi p hp)) pq
    exact h.distinct i j ij p hp q' hq' r hr
  subst e1 e2
  rcases (h.group k).pair hs hs' with e | o
  · subst e
    obtain ⟨k', kk, -, c, hc, e⟩ := hm.vec
    obtain ⟨r, hr⟩ := parallel pu.1 (differ_of_orth qu.1 pq) hm.1 (sw ps) (sw qs) (hi p hp) (hj' q hq)
    exact not_kray (un k s hs).1 (un k s hs).2 kk (r * c) (by rw [hr, e, smul_smul])
  · exact no_square pu.1 qu.1 (h.distinct i k ik p hp s' hs') (h.distinct j k jk q hq s hs) (sw pq) qs (sw ps) o

/-- Two contacting rays outside `K`: the normals of their planes are not at a right angle. -/
theorem normals_not_orth {p q m m' : E} (hp : Unknown K b p) (hq : Unknown K b q) (hm : IsKRay K b m) (hm' : IsKRay K b m') (h : ⟪m, p⟫_ℝ = 0)
    (h' : ⟪m', q⟫_ℝ = 0) (o : ⟪p, q⟫_ℝ = 0) : ⟪m, m'⟫_ℝ ≠ 0 := by
  intro mm
  obtain ⟨k, kk, -, c, hc, e⟩ := hm.vec
  obtain ⟨k', kk', -, c', hc', e'⟩ := hm'.vec
  have D : Differ p m' := fun r hr => by
    have r0 : r ≠ 0 := by rintro rfl; exact hm'.1 (by rw [hr, zero_smul])
    exact not_kray hp.1 hp.2 kk' (r⁻¹ * c') (by rw [mul_smul, ← e', hr, smul_smul, inv_mul_cancel₀ r0, one_smul])
  obtain ⟨r, hr⟩ := parallel hp.1 D hm.1 (sw o) (sw h') h mm
  exact not_kray hq.1 hq.2 kk (r * c) (by rw [hr, e, smul_smul])

theorem three_groups_root {G : Fin 3 → Set E} (hG : GramIn K b) (h : ThreeGroups K b G) : OneRoot K b 2 (⋃ i, G i) := by
  have ex := fun i => (h.group i).2
  choose m hm hall using ex
  have un : ∀ i, ∀ p ∈ G i, Unknown K b p := fun i p hp => (hall i p hp).1
  have pl : ∀ i, ∀ p ∈ G i, ⟪m i, p⟫_ℝ = 0 := fun i p hp => (hall i p hp).2
  have mk : ∀ i, ∀ p ∈ G i, Mark K b p := fun i p hp => mark_of_normal hG (un i p hp) (hm i) (pl i p hp)
  obtain ⟨p, hp, q, hq, pq⟩ := h.contact 0 1 (by decide)
  obtain ⟨q', hq', r, hr, qr⟩ := h.contact 1 2 (by decide)
  obtain ⟨r', hr', p', hp', rp⟩ := h.contact 2 0 (by decide)
  obtain ⟨t, ht, a, d, hpar⟩ := exists_par hG (un 0 p hp).1 (un 0 p hp).2 (mk 0 p hp).2
  have grp : ∀ i, ∀ p ∈ G i, LinAt K b t p → ∀ p' ∈ G i, LinAt K b t p' := fun i p hp l p' hp' => by
    rcases (h.group i).pair hp hp' with e | o
    exacts [e ▸ l, mark_step hG l (un i p hp) (mk i p' hp') o]
  have l0 := grp 0 p hp ⟨a, d, hpar⟩
  have l1 := grp 1 q hq (mark_step hG (l0 p hp) (un 0 p hp) (mk 1 q hq) pq)
  have l2 := grp 2 r hr (mark_step hG (l1 q' hq') (un 1 q' hq') (mk 2 r hr) qr)
  refine oneRoot (p := p) (Set.mem_iUnion.2 ⟨0, hp⟩) (un 0 p hp) ht ?_ (l0 p hp) ?_
  · by_contra hn
    obtain ⟨P, mp⟩ := moves (l0 p hp) (un 0 p hp)
    obtain ⟨P', mp'⟩ := moves (l0 p' hp') (un 0 p' hp')
    obtain ⟨Q, mq⟩ := moves (l1 q hq) (un 1 q hq)
    obtain ⟨Q', mq'⟩ := moves (l1 q' hq') (un 1 q' hq')
    obtain ⟨R, mr⟩ := moves (l2 r hr) (un 2 r hr)
    obtain ⟨R', mr'⟩ := moves (l2 r' hr') (un 2 r' hr')
    have or := fun {p q : E} {f g : ℝ → ℝ → E} => Moves.orth hG hn le_rfl (p := p) (q := q) (f := f) (g := g)
    have no := fun {p m : E} {f : ℝ → ℝ → E} => Moves.normal hG hn le_rfl (p := p) (m := m) (f := f)
    have n01 := normals_not_orth (un 0 p hp) (un 1 q hq) (hm 0) (hm 1) (pl 0 p hp) (pl 1 q hq) pq
    have n12 := normals_not_orth (un 1 q' hq') (un 2 r hr) (hm 1) (hm 2) (pl 1 q' hq') (pl 2 r hr) qr
    have n20 := normals_not_orth (un 2 r' hr') (un 0 p' hp') (hm 2) (hm 0) (pl 2 r' hr') (pl 0 p' hp') rp
    have d01 : Differ (m 0) (m 1) := planes_differ hG h (k := 2) (by decide) (by decide) (by decide) (hm 0) (hm 1).1 (pl 0) (pl 1)
    have d12 : Differ (m 1) (m 2) := planes_differ hG h (k := 0) (by decide) (by decide) (by decide) (hm 1) (hm 2).1 (pl 1) (pl 2)
    have d20 : Differ (m 2) (m 0) := planes_differ hG h (k := 1) (by decide) (by decide) (by decide) (hm 2) (hm 0).1 (pl 2) (pl 0)
    rcases (h.group 0).pair hp' hp with e0 | o0 <;> rcases (h.group 1).pair hq hq' with e1 | o1 <;> rcases (h.group 2).pair hr hr' with e2 | o2
    · -- no change: three rays at right angles
      subst e0 e1 e2
      exact no_linear_base mp.2.1 mq.2.1 mr.2.1 (or mp mq pq) (or mp mr (sw rp)) (or mq mr qr)
    · -- one change: a four-cycle
      subst e0 e1
      exact no_square (un 1 q hq).1 (un 0 p' hp').1 (h.distinct 1 2 (by decide) q hq r' hr') (h.distinct 0 2 (by decide) p' hp' r hr) pq (sw rp) (sw qr) o2
    · subst e0 e2
      exact no_square (un 0 p' hp').1 (un 2 r hr).1 (h.distinct 0 1 (by decide) p' hp' q' hq') (h.distinct 2 1 (by decide) r hr q hq) rp (sw qr) (sw pq) o1
    · -- two changes
      subst e0
      exact no_pentagon n01 n12 n20 d01 mp.2.1 mq.2.1 mq'.2.1 mr.2.1 mr'.2.1 (no mp (hm 0) (pl 0 _ hp)) (no mq (hm 1) (pl 1 _ hq)) (no mq' (hm 1) (pl 1 _ hq'))
        (no mr (hm 2) (pl 2 _ hr)) (no mr' (hm 2) (pl 2 _ hr')) (or mp mq pq) (or mq mq' o1) (or mq' mr qr) (or mr mr' o2) (or mr' mp rp)
    · subst e1 e2
      exact no_square (un 2 r hr).1 (un 1 q hq).1 (h.distinct 2 0 (by decide) r hr p hp) (h.distinct 1 0 (by decide) q hq p' hp') qr (sw pq) (sw rp) o0
    · subst e1
      exact no_pentagon n12 n20 n01 d12 mq.2.1 mr.2.1 mr'.2.1 mp'.2.1 mp.2.1 (no mq (hm 1) (pl 1 _ hq)) (no mr (hm 2) (pl 2 _ hr)) (no mr' (hm 2) (pl 2 _ hr'))
        (no mp' (hm 0) (pl 0 _ hp')) (no mp (hm 0) (pl 0 _ hp)) (or mq mr qr) (or mr mr' o2) (or mr' mp' rp) (or mp' mp o0) (or mp mq pq)
    · subst e2
      exact no_pentagon n20 n01 n12 d20 mr.2.1 mp'.2.1 mp.2.1 mq.2.1 mq'.2.1 (no mr (hm 2) (pl 2 _ hr)) (no mp' (hm 0) (pl 0 _ hp')) (no mp (hm 0) (pl 0 _ hp))
        (no mq (hm 1) (pl 1 _ hq)) (no mq' (hm 1) (pl 1 _ hq')) (or mr mp' rp) (or mp' mp o0) (or mp mq pq) (or mq mq' o1) (or mq' mr qr)
    · exact no_hexagon n01 n12 n20 d01 mp.2.1 mq.2.1 mq'.2.1 mr.2.1 mr'.2.1 mp'.2.1 (no mp (hm 0) (pl 0 _ hp)) (no mp' (hm 0) (pl 0 _ hp'))
        (no mq (hm 1) (pl 1 _ hq)) (no mq' (hm 1) (pl 1 _ hq')) (no mr (hm 2) (pl 2 _ hr)) (no mr' (hm 2) (pl 2 _ hr')) (or mp mq pq) (or mq mq' o1)
        (or mq' mr qr) (or mr mr' o2) (or mr' mp' rp) (or mp' mp o0)
  · intro w hw
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
    fin_cases i
    exacts [(l0 w hi).quad, (l1 w hi).quad, (l2 w hi).quad]

/-- **Three groups: all rays together have degree at most two over `K`.** -/
theorem three_groups_degree {G : Fin 3 → Set E} (hG : GramIn K b) (h : ThreeGroups K b G) : DegreeAtMost K b 2 (⋃ i, G i) :=
  (three_groups_root hG h).degree

end LinkedWings
