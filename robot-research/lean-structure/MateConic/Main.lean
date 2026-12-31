import MateConic.Conic

/-!
# The conic traced by the perpendicular mates: main theorems (math-model 072k)

No Kochen-Specker hypothesis, and the rays are not assumed to be distinct.  `K` is any subfield of the real numbers, `b` any basis with inner products
in `K`.

* `same_base_degree` (section 1): the six rays `x,u,v,z,u',z'` together have degree at most three;
* `other_base_degree` (section 2): the eight rays `x,u,v,y,p,q,u',v'` together have degree at most four.

The versions `..._root` say in addition that the common field is `K(t)` for one number `t` outside `K`.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes LinkedWings

namespace MateConic

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {n : ℕ} {t : ℝ}

/-- `x` is no `K`-ray, so no `K`-ray is at right angles to both of two different rays that are at right angles to `x`. -/
theorem planes_apart {x u v m : E} (hx : Unknown K b x) (hm : IsKRay K b m) (u0 : u ≠ 0) (uv : Differ u v) (xu : ⟪x, u⟫_ℝ = 0) (xv : ⟪x, v⟫_ℝ = 0)
    (mu : ⟪m, u⟫_ℝ = 0) (mv : ⟪m, v⟫_ℝ = 0) : False := by
  obtain ⟨r, hr⟩ := parallel u0 uv hm.1 xu xv mu mv
  obtain ⟨k, kk, -, c, hc, e⟩ := hm.vec
  exact not_kray hx.1 hx.2 kk (r * c) (by rw [hr, e, smul_smul])

/-! ### Section 1 -/

theorem same_base_root {x u v z u' z' : E} (hG : GramIn K b) (h : SameBase K b x u v z u' z') : OneRoot K b 3 {x, u, v, z, u', z'} := by
  have hu' := h.u_mate.mark hG h.u_mark.1
  have hz' := h.z_mate.mark hG h.z_mark.1
  obtain ⟨t, ht, a, d, hp⟩ := exists_par hG h.u_mark.1.1 h.u_mark.1.2 h.u_mark.2
  have lu : LinAt K b t u := ⟨a, d, hp⟩
  have lv := mark_step hG lu h.u_mark.1 h.v_mark h.base.uv
  have lu' := mark_step hG lu h.u_mark.1 hu' h.u_mate.orth
  have lz' := mark_step hG lu' hu'.1 hz' h.contact
  have lz := mark_step hG lz' hz'.1 h.z_mark (sw h.z_mate.orth)
  refine oneRoot (p := u) (by simp) h.u_mark.1 ht ?_ lu ?_
  · by_contra hn
    obtain ⟨U, mu⟩ := moves lu h.u_mark.1
    obtain ⟨V, mv⟩ := moves lv h.v_mark.1
    obtain ⟨Z, mz⟩ := moves lz h.z_mark.1
    obtain ⟨W, mw⟩ := moves lu' hu'.1
    obtain ⟨Z', mz'⟩ := moves lz' hz'.1
    have or := fun {p q : E} {f g : ℝ → ℝ → E} => Moves.orth hG hn (by norm_num) (p := p) (q := q) (f := f) (g := g)
    have no := fun {p m : E} {f : ℝ → ℝ → E} => Moves.normal hG hn (by norm_num) (p := p) (m := m) (f := f)
    obtain ⟨m, hm, um, um'⟩ := h.u_mate.plane
    obtain ⟨g, hg, zg, zg'⟩ := h.z_mate.plane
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
    -- `z` in the plane of `u` is impossible
    have zm : ⟪m, z⟫_ℝ ≠ 0 := fun o => by
      by_cases D : Differ u z
      · exact planes_apart h.x_unknown hm h.u_mark.1.1 D h.base.xu h.xz um o
      · -- `z = u`: then the mates are the same ray, and not at a right angle
        obtain ⟨r, hr⟩ : ∃ r : ℝ, z = r • u := by by_contra hc; push Not at hc; exact D hc
        have r0 : r ≠ 0 := by rintro rfl; exact h.z_mark.1.1 (by rw [hr, zero_smul])
        obtain ⟨c, hc⟩ := same_normal hG h.z_mark.1 hg hm zg o
        have uz' : ⟪u, z'⟫_ℝ = 0 := by
          have := h.z_mate.orth; rw [hr, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left r0
        obtain ⟨k, hk⟩ := parallel hm.1 (differ_of_orth h.u_mark.1.1 um) h.u_mate.ne (u := z') (by rw [hc, real_inner_smul_right, sw zg', mul_zero])
          (sw uz') (sw um') (sw h.u_mate.orth)
        exact h.z_mate.ne (inner_self_eq_zero (𝕜 := ℝ).1 (by nth_rw 1 [hk]; rw [real_inner_smul_left, h.contact, mul_zero]))
    rcases same_base_core mu.2.1 mv.2.1 mz.2.1 mz'.2.1 mw.2.1 hm.1 (no mu hm um) (no mw hm um') (or mu mw h.u_mate.orth) UV UVZ (or mw mz' h.contact)
      (or mz mz' h.z_mate.orth) with h1 | h1 | h1
    · exact planes_apart h.x_unknown hm h.u_mark.1.1 (differ_of_orth h.v_mark.1.1 h.base.uv) h.base.xu h.base.xv um (mv.back h1)
    · exact zm (mz.back h1)
    · obtain ⟨c, hc⟩ := same_normal hG hz'.1 hg hm zg' (mz'.back h1)
      exact zm (by rw [hc, real_inner_smul_left, zg, mul_zero])
  · rintro w (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [quad_third hG h.x_unknown.1 h.base h.u_mark.1 h.v_mark.1 lu lv, lu.quad, lv.quad, lz.quad, lu'.quad, lz'.quad]

/-- **Two mates at the same base: all six rays together have degree at most three over `K`.** -/
theorem same_base_degree {x u v z u' z' : E} (hG : GramIn K b) (h : SameBase K b x u v z u' z') : DegreeAtMost K b 3 {x, u, v, z, u', z'} :=
  (same_base_root hG h).degree

/-! ### Section 2 -/

/-- **The conic of a base** (072f, (1)): `p` at a right angle to `c` and `q` at a right angle to `d`. -/
theorem base_conic {y p q c d : E} (hy : Unknown K b y) (h : Base y p q) (p0 : p ≠ 0) (q0 : q ≠ 0) (hc : IsKRay K b c) (hd : IsKRay K b d)
    (cp : ⟪c, p⟫_ℝ = 0) (dq : ⟪d, q⟫_ℝ = 0) : ⟪c, y⟫_ℝ * ⟪d, y⟫_ℝ = ⟪c, d⟫_ℝ * ⟪y, y⟫_ℝ := by
  have D : ∀ {c}, IsKRay K b c → Differ y c := fun {c} hc r e => by
    have r0 : r ≠ 0 := by rintro rfl; exact hc.1 (by rw [e, zero_smul])
    obtain ⟨k, kk, -, m, hm, i⟩ := hc.vec
    exact not_kray hy.1 hy.2 kk (r⁻¹ * m) (by rw [mul_smul, ← i, e, smul_smul, inv_mul_cancel₀ r0, one_smul])
  obtain ⟨r, hr⟩ := parallel hy.1 (D hc) p0 (cr_left y c) (cr_right y c) (sw h.xu) (sw cp)
  obtain ⟨r', hr'⟩ := parallel hy.1 (D hd) q0 (cr_left y d) (cr_right y d) (sw h.xv) (sw dq)
  have := binet y c y d
  rw [hr, hr', real_inner_smul_left, real_inner_smul_right, h.uv] at this
  rw [real_inner_comm y d]; linarith

theorem cr_smul_left (p q : E) (c : ℝ) : cr (c • p) q = c • cr p q := by
  apply ext3 <;> simp only [PiLp.smul_apply, smul_eq_mul, cr0, cr1, cr2] <;> ring

/-- The cross product is a multiple of the normal over `K`. -/
theorem cr_nor {d : Fin 3 → E} (hd : ∀ i j, ⟪d i, b j⟫_ℝ = if i = j then 1 else 0) {p q : E} (p0 : p ≠ 0) : ∃ r : ℝ, cr p q = r • nor b d p q := by
  by_cases D : Differ p q
  · obtain ⟨r, -, h⟩ := eq_nor hd p0 D (cr_ne p0 D) (cr_left _ _) (cr_right _ _)
    exact ⟨r, h⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, q = r • p := by by_contra hc; push Not at hc; exact D hc
    refine ⟨0, ?_⟩
    rw [hr, cr_smul, zero_smul]
    apply ext3 <;> simp [cr0, cr1, cr2] <;> right <;> ring

/-- `(d·Y) c - (c·d) Y` is quadratic over `K` with `Y`. -/
theorem quad_dual {c d : E} (hG : GramIn K b) (kc : KVec K b c) (kd : KVec K b d) {f : ℝ → ℝ → E} (hf : Quad K b f) :
    Quad K b fun s t => ⟪d, f s t⟫_ℝ • c - ⟪c, d⟫_ℝ • f s t := by
  obtain ⟨a, e, g, ka, ke, kg, hf⟩ := hf
  have q := fun {a : E} (ka : KVec K b a) => (kc.smul (kd.inner hG ka)).sub (ka.smul (kc.inner hG kd))
  refine ⟨_, _, _, q ka, q ke, q kg, fun s t => ?_⟩
  dsimp only
  rw [hf]; simp only [inner_add_right, real_inner_smul_right]; module

theorem other_base_root {x u v y p q u' v' : E} (hG : GramIn K b) (h : OtherBase K b x u v y p q u' v') :
    OneRoot K b 4 {x, u, v, y, p, q, u', v'} := by
  have hu' := h.u_mate.mark hG h.u_mark.1
  have hv' := h.v_mate.mark hG h.v_mark.1
  obtain ⟨t, ht, a, d, hpar⟩ := exists_par hG h.u_mark.1.1 h.u_mark.1.2 h.u_mark.2
  have lu : LinAt K b t u := ⟨a, d, hpar⟩
  have lv := mark_step hG lu h.u_mark.1 h.v_mark h.base.uv
  have lu' := mark_step hG lu h.u_mark.1 hu' h.u_mate.orth
  have lv' := mark_step hG lv h.v_mark.1 hv' h.v_mate.orth
  obtain ⟨m, hm, um, um'⟩ := h.u_mate.plane
  obtain ⟨g, hg, vg, vg'⟩ := h.v_mate.plane
  -- the planes of `u` and `v`: different, not at a right angle
  have mg : Differ m g := fun r e => by
    have r0 : r ≠ 0 := by rintro rfl; exact hg.1 (by rw [e, zero_smul])
    refine planes_apart h.x_unknown hm h.u_mark.1.1 (differ_of_orth h.v_mark.1.1 h.base.uv) h.base.xu h.base.xv um ?_
    have := vg; rw [e, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left r0
  have mg0 := normals_not_orth h.u_mark.1 h.v_mark.1 hm hg um vg h.base.uv
  -- the two mates are different, so they determine `y`
  have D : Differ u' v' := fun r e => by
    have r0 : r ≠ 0 := by rintro rfl; exact h.v_mate.ne (by rw [e, zero_smul])
    refine hu'.1.2 (kray_of_two hG hu'.1.1 hm hg mg (sw um') (sw ?_))
    have := vg'; rw [e, real_inner_smul_right] at this; exact (mul_eq_zero.1 this).resolve_left r0
  obtain ⟨d, kd, hd⟩ := exists_dual hG
  obtain ⟨W, mw⟩ := moves lu' hu'.1
  obtain ⟨V', mv'⟩ := moves lv' hv'.1
  have yn : ∃ r : ℝ, r ≠ 0 ∧ y = r • nor b d (W 1 t) (V' 1 t) := by
    obtain ⟨-, -, c, hc, e⟩ := mw
    obtain ⟨-, -, c', hc', e'⟩ := mv'
    obtain ⟨r, r0, hr⟩ := eq_nor hd hu'.1.1 D h.y_unknown.1 h.yu h.yv
    exact ⟨r * (c * c'), mul_ne_zero r0 (mul_ne_zero hc hc'), by rw [hr, e, e', nor_smul, smul_smul]⟩
  have qY := mw.1.nor kd mv'.1
  have qy : QuadAt K b t y := ⟨_, qY, yn⟩
  have qp := qy.step hG h.y_unknown.1 h.p_mark.1.1 h.y_unknown.2 h.p_mark.2 h.base'.xu
  have qq := qy.step hG h.y_unknown.1 h.q_mark.1.1 h.y_unknown.2 h.q_mark.2 h.base'.xv
  refine oneRoot (p := u) (by simp) h.u_mark.1 ht ?_ lu ?_
  · by_contra hn
    obtain ⟨U, mu⟩ := moves lu h.u_mark.1
    obtain ⟨V, mv⟩ := moves lv h.v_mark.1
    have or := fun {p q : E} {f g : ℝ → ℝ → E} => Moves.orth hG hn (by norm_num) (p := p) (q := q) (f := f) (g := g)
    have no := fun {p m : E} {f : ℝ → ℝ → E} => Moves.normal hG hn (by norm_num) (p := p) (m := m) (f := f)
    obtain ⟨c, hc, pc⟩ := h.p_mark.normal hG
    obtain ⟨e, he, qe⟩ := h.q_mark.normal hG
    have ce := normals_not_orth h.p_mark.1 h.q_mark.1 hc he pc qe h.base'.uv
    -- the relation of the base `y,p,q`, for all parameters
    have rel : ∀ s t, ⟪c, nor b d (W s t) (V' s t)⟫_ℝ * ⟪e, nor b d (W s t) (V' s t)⟫_ℝ =
        ⟪c, e⟫_ℝ * ⟪nor b d (W s t) (V' s t), nor b d (W s t) (V' s t)⟫_ℝ := fun s t' => by
      obtain ⟨k, kk, -, r, hr, i⟩ := hc.vec
      obtain ⟨k', kk', -, r', hr', i'⟩ := he.vec
      have at_t := base_conic h.y_unknown h.base' h.p_mark.1.1 h.q_mark.1.1 hc he pc qe
      obtain ⟨l, l0, hl⟩ := yn
      rw [hl, i, i'] at at_t
      simp only [real_inner_smul_left, real_inner_smul_right] at at_t
      have := quad_quad hG hn le_rfl qY (quad_dual hG kk kk' qY) (by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm k]
        refine (mul_eq_zero.1 (?_ : (r * r' * l ^ 2) * _ = 0)).resolve_left (mul_ne_zero (mul_ne_zero hr hr') (pow_ne_zero 2 l0))
        linear_combination at_t) s t'
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm k] at this
      rw [i, i']; simp only [real_inner_smul_left, real_inner_smul_right]; linear_combination r * r' * this
    refine conics_differ mg0 mg ce fun w w0 mw0 => ?_
    -- the parameter at which `u` is `w`
    obtain ⟨s, t', hst, i⟩ := onto mu.2.1 hm.1 (no mu hm um) mw0 w0
    have mwD : Differ m w := differ_of_orth w0 mw0
    have gwD : Differ g w := (show Differ w g from fun k e => mg0 (by rw [e, real_inner_smul_right, mw0, mul_zero])).symm w0
    obtain ⟨c1, e1⟩ := eq_cr hm.1 mwD (no mw hm um' s t') (by have := or mu mw h.u_mate.orth s t'; rwa [i] at this)
    obtain ⟨c2, e2⟩ := eq_cr hg.1 gwD (no mv hg vg s t') (by have := or mu mv h.base.uv s t'; rwa [i] at this)
    obtain ⟨c3, e3⟩ := eq_cr hg.1 (differ_of_orth (mv.2.1.ne hst) (no mv hg vg s t')) (no mv' hg vg' s t') (or mv mv' h.v_mate.orth s t')
    have c10 : c1 ≠ 0 := by rintro rfl; exact mw.2.1.ne hst (by rw [e1, zero_smul])
    have c20 : c2 ≠ 0 := by rintro rfl; exact mv.2.1.ne hst (by rw [e2, zero_smul])
    have c30 : c3 ≠ 0 := by rintro rfl; exact mv'.2.1.ne hst (by rw [e3, zero_smul])
    obtain ⟨r, hr⟩ := cr_nor hd (q := V' s t') (mw.2.1.ne hst)
    have k0 : c1 * (c3 * c2) ≠ 0 := mul_ne_zero c10 (mul_ne_zero c30 c20)
    have E : (c1 * (c3 * c2)) • mateNormal m g w = r • nor b d (W s t') (V' s t') := by
      rw [← hr, e1, e3, e2]; simp only [cr_smul, cr_smul_left, mateNormal, smul_smul]; congr 1; ring
    have E' : mateNormal m g w = ((c1 * (c3 * c2))⁻¹ * r) • nor b d (W s t') (V' s t') := by
      rw [mul_smul, ← E, smul_smul, inv_mul_cancel₀ k0, one_smul]
    rw [E']; simp only [real_inner_smul_left, real_inner_smul_right]
    linear_combination ((c1 * (c3 * c2))⁻¹ * r) ^ 2 * rel s t'
  · rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [quad_third hG h.x_unknown.1 h.base h.u_mark.1 h.v_mark.1 lu lv, lu.quad, lv.quad, qy, qp, qq, lu'.quad, lv'.quad]

/-- **Two mates at the other base: all eight rays together have degree at most four over `K`.** -/
theorem other_base_degree {x u v y p q u' v' : E} (hG : GramIn K b) (h : OtherBase K b x u v y p q u' v') :
    DegreeAtMost K b 4 {x, u, v, y, p, q, u', v'} := (other_base_root hG h).degree

end MateConic
