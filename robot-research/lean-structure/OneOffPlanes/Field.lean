import OneOffPlanes.Forms

/-! # The field of one component (072d, sections 1 and 2)

`y` is any placement of the right angles of `x`: it may have more right angles than `x`, and only those of `x` are used, also for the
components. -/

open scoped InnerProductSpace
open TriangleRules LinearRelations

namespace OneOffPlanes

variable {V : Type} {x y : V → E} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {u : ℝ}

/-! ### Components -/

theorem component_mono {S T : Set V} (h : S ⊆ T) {v w : V} (hw : w ∈ component x T v) : w ∈ component x S v := by
  obtain ⟨h1, h2, hr⟩ := hw
  let φ : (orthGraph x).induce Tᶜ →g (orthGraph x).induce Sᶜ := ⟨fun a => ⟨a.1, fun ha => a.2 (h ha)⟩, fun h => h⟩
  exact ⟨fun ha => h1 (h ha), fun ha => h2 (h ha), hr.map φ⟩

theorem component_trans {S : Set V} {a c d : V} (h1 : c ∈ component x S a) (h2 : d ∈ component x S c) : d ∈ component x S a := by
  obtain ⟨p, q, r⟩ := h1
  obtain ⟨p', q', r'⟩ := h2
  exact ⟨p, q', r.trans r'⟩

theorem component_symm {S : Set V} {a c : V} (h : c ∈ component x S a) : a ∈ component x S c := by
  obtain ⟨p, q, r⟩ := h
  exact ⟨q, p, r.symm⟩

theorem component_adj {S : Set V} {a c d : V} (h1 : c ∈ component x S a) (hd : d ∉ S) (h : (orthGraph x).Adj c d) : d ∈ component x S a := by
  by_contra hn; exact hd (component_out h1 hn h)

/-- Induction along right angles in a component. -/
theorem component_induct {S : Set V} {v₀ : V} {Q : V → Prop} (h₀ : Q v₀)
    (step : ∀ p ∈ component x S v₀, ∀ q ∈ component x S v₀, (orthGraph x).Adj p q → Q p → Q q) : ∀ w ∈ component x S v₀, Q w := by
  rintro w ⟨h1, h2, hr⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  suffices H : ∀ w : (Sᶜ : Set V), Relation.ReflTransGen ((orthGraph x).induce Sᶜ).Adj ⟨v₀, h1⟩ w → Q w from H ⟨w, h2⟩ hr
  intro w hw
  have mem : ∀ w, Relation.ReflTransGen ((orthGraph x).induce Sᶜ).Adj ⟨v₀, h1⟩ w → w.1 ∈ component x S v₀ :=
    fun w hw => ⟨h1, w.2, SimpleGraph.reachable_iff_reflTransGen _ _ |>.2 hw⟩
  induction hw with
  | refl => exact h₀
  | @tail p q hp hpq ih => exact step p (mem p hp) q (mem q (hp.tail hpq)) hpq ih

/-! ### Formulas for the rays -/

/-- The ray `p` is given by a linear formula at the parameter `u`. -/
def LinAt (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (u : ℝ) (p : E) : Prop := ∃ a d, Par K b u p a d

/-- The ray `p` is given by a quadratic formula at the parameter `u`. -/
def QuadAt (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (u : ℝ) (p : E) : Prop :=
  ∃ f, Quad K b f ∧ ∃ c : ℝ, c ≠ 0 ∧ p = c • f 1 u

theorem LinAt.form {p : E} (h : LinAt K b u p) (p0 : p ≠ 0) (hp : ¬IsKRay K b p) :
    ∃ f, Lin K b f ∧ LinForm f ∧ ∃ c : ℝ, c ≠ 0 ∧ p = c • f 1 u := by
  obtain ⟨a, d, h⟩ := h
  obtain ⟨c, hc, e⟩ := h.eq
  exact ⟨fun s t => s • a + t • d, ⟨a, d, h.left, h.right, fun _ _ => rfl⟩, ⟨a, d, h.indep p0 hp, fun _ _ => rfl⟩, c, hc, by simpa using e⟩

/-- The rays of a component on `K`-planes have linear formulas with one parameter. -/
theorem lin_component (hG : GramIn K b) (y0 : ∀ v, y v ≠ 0) (orth : ∀ v w, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0) {S : Set V}
    (hS : ∀ v ∉ S, ¬IsKRay K b (y v)) {p : V} (hpl : ∀ w ∈ component x S p, OnKPlane K b (y w)) (h : LinAt K b u (y p)) :
    ∀ w ∈ component x S p, LinAt K b u (y w) := by
  refine component_induct h fun w hw w' hw' a h => ?_
  obtain ⟨a₀, d₀, h⟩ := h
  obtain ⟨a', d', h', -⟩ := h.step hG (y0 w) (y0 w') (hS w (component_sub hw)) (hS w' (component_sub hw')) (hpl w' hw') (orth w w' a)
  exact ⟨a', d', h'⟩

/-- One step to a ray on a `K`-plane. -/
theorem QuadAt.step (hG : GramIn K b) {p q : E} (h : QuadAt K b u p) (p0 : p ≠ 0) (q0 : q ≠ 0) (hp : ¬IsKRay K b p) (hq : OnKPlane K b q)
    (o : ⟪p, q⟫_ℝ = 0) : QuadAt K b u q := by
  obtain ⟨d, kd, hd⟩ := exists_dual hG
  obtain ⟨n, kn, n0, hn⟩ := exists_normal hG hq
  obtain ⟨f, hf, c, hc, e⟩ := h
  have np : ∀ r : ℝ, n ≠ r • p := fun r h => by
    have r0 : r ≠ 0 := by rintro rfl; exact n0 (by rw [h, zero_smul])
    exact not_kray p0 hp kn r⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul])
  obtain ⟨r, r0, hr⟩ := eq_nor hd p0 np q0 (by rw [real_inner_comm]; exact o) (by rw [real_inner_comm]; exact hn)
  refine ⟨_, hf.nor kd kn, r * c, mul_ne_zero r0 hc, ?_⟩
  have := nor_smul (b := b) (d := d) c 1 (f 1 u) n
  rw [one_smul, mul_one, ← e] at this
  rw [hr, this, smul_smul]

/-- The coordinate ratios of a ray with a quadratic formula lie in `K(u)`. -/
theorem QuadAt.ratio {p : E} (h : QuadAt K b u p) (i j : Fin 3) : b.repr p i / b.repr p j ∈ Subfield.closure ((K : Set ℝ) ∪ {u}) := by
  obtain ⟨f, ⟨a, e, d, ka, ke, kd, hf⟩, c, hc, rfl⟩ := h
  set F := Subfield.closure ((K : Set ℝ) ∪ {u}) with hF
  have kF : ∀ r ∈ K, r ∈ F := fun r hr => Subfield.subset_closure (Or.inl hr)
  have uF : u ∈ F := Subfield.subset_closure (Or.inr rfl)
  have m : ∀ i, b.repr (f 1 u) i ∈ F := fun i => by
    rw [hf]; simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact F.add_mem (F.add_mem (F.mul_mem (by simp) (kF _ (ka i))) (F.mul_mem (F.mul_mem F.one_mem uF) (kF _ (ke i))))
      (F.mul_mem (F.pow_mem uF 2) (kF _ (kd i)))
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc]; exact F.div_mem (m i) (m j)

theorem LinAt.quad {p : E} (h : LinAt K b u p) : QuadAt K b u p := by
  obtain ⟨a, d, ka, kd, c, hc, e⟩ := h
  exact ⟨fun s t => s ^ 2 • a + (s * t) • d + t ^ 2 • (0 : E), ⟨a, d, 0, ka, kd, fun i => by simp, fun _ _ => rfl⟩, c, hc, by simpa using e⟩

/-- The field of `C` is `K(u)`. -/
theorem partField_eq {C : Set V} {p : V} (hp : p ∈ C) (y0 : y p ≠ 0) (hk : ¬IsKRay K b (y p)) (hu : u ∉ K) (hl : LinAt K b u (y p))
    (hq : ∀ w ∈ C, QuadAt K b u (y w)) : partField K b y C = Subfield.closure ((K : Set ℝ) ∪ {u}) := by
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    rintro r (hr | ⟨w, hw, i, j, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hr)
    · exact (hq w hw).ratio i j
  · obtain ⟨a, d, hl⟩ := hl
    rw [← rayField_par hl y0 hk hu]
    refine Subfield.closure_mono ?_
    rintro r (hr | ⟨i, j, rfl⟩)
    exacts [Or.inl hr, Or.inr ⟨p, hp, i, j, rfl⟩]

/-! ### The theorem for one component -/

variable (hG : GramIn K b) (hx : ∀ v, x v ≠ 0) (nc : NoCollision x) (h3 : ∀ v, Third x v) (hy : RealEmbeddings.Assignment x y)
include hG nc hy

omit hG hy in
/-- A ray that is no `K`-ray has at most one neighbour that is a `K`-ray. -/
theorem one_kray (hG : GramIn K b) (hy : RealEmbeddings.Assignment x y) {w q q' : V} (hw : w ∉ kRays K b y) (hq : q ∈ kRays K b y)
    (hq' : q' ∈ kRays K b y) (a : (orthGraph x).Adj w q) (a' : (orthGraph x).Adj w q') : q = q' := by
  by_contra hne
  exact hw (kray_of_two hG (hy.ne_zero w) hq hq' (nc y hy q q' hne) (hy.orth w q a.1 a.2) (hy.orth w q' a'.1 a'.2))

include h3

/-- **All rays on `K`-planes** (049h, here for any placement `y`): the field of the component is `K(u)` with `u` of degree 2. -/
theorem component_all {v₀ : V} (h₀ : v₀ ∉ kRays K b y) (hpl : ∀ w ∈ component x (kRays K b y) v₀, OnKPlane K b (y w)) :
    ∃ u, u ∉ K ∧ RootOfDegree K 2 u ∧ partField K b y (component x (kRays K b y) v₀) = Subfield.closure ((K : Set ℝ) ∪ {u}) := by
  classical
  set S := kRays K b y
  set C := component x S v₀
  have orth : ∀ v w, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0 := fun v w a => hy.orth v w a.1 a.2
  have mem : v₀ ∈ C := component_self h₀
  obtain ⟨u, hu, a, d, hp⟩ := exists_par hG (hy.ne_zero v₀) h₀ (hpl v₀ mem)
  have L := lin_component hG hy.ne_zero orth (S := S) (fun v h => h) hpl ⟨a, d, hp⟩
  refine ⟨u, hu, ?_, partField_eq mem (hy.ne_zero _) h₀ hu (L v₀ mem) fun w hw => (L w hw).quad⟩
  by_contra hn
  have ex : ∀ w, ∃ f, w ∈ C → Lin K b f ∧ LinForm f ∧ ∃ c : ℝ, c ≠ 0 ∧ y w = c • f 1 u := fun w => by
    by_cases hw : w ∈ C
    · obtain ⟨f, h⟩ := (L w hw).form (hy.ne_zero w) (component_sub (S := S) hw)
      exact ⟨f, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose F hF using ex
  refine no_flex_all nc h3 hy (C := C) (F := F) ⟨fun w hw => (hF w hw).2.1.sweep, fun w hw w' hw' a s t => ?_, fun w hw q hq a s t => ?_⟩
    (fun w hw => (hF w hw).2.1) (fun w hw q hq q' hq' a a' =>
      one_kray nc hG hy (component_sub (S := S) hw) (component_out hw hq a) (component_out hw hq' a') a a') mem
  · obtain ⟨f1, -, c, hc, e⟩ := hF w hw
    obtain ⟨f1', -, c', hc', e'⟩ := hF w' hw'
    have o := orth w w' a
    rw [e, e', real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right hc, or_iff_right hc'] at o
    exact lin_lin hG hn le_rfl f1 f1' o s t
  · obtain ⟨f1, -, c, hc, e⟩ := hF w hw
    obtain ⟨k, kk, -, c', hc', e'⟩ := (show IsKRay K b (y q) from component_out (S := S) hw hq a).vec
    have o := orth w q a
    rw [e, e', real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right hc, or_iff_right hc'] at o
    rw [e', real_inner_smul_right, lin_const hG hn le_rfl f1 kk o, mul_zero]

include hx

/-- **One exception `v`**: the field of the component is `K(u)` with `u` of degree at most 4, and at most 3 if the component stays connected
without `v`. -/
theorem component_one {v : V} (hv : ¬OnKPlane K b (y v)) (hvk : v ∉ kRays K b y)
    (hpl : ∀ w ∈ component x (kRays K b y) v, w ≠ v → OnKPlane K b (y w)) :
    ∃ u, u ∉ K ∧ RootOfDegree K 4 u ∧ (ConnectedWithout x (kRays K b y) (component x (kRays K b y) v) v → RootOfDegree K 3 u) ∧
      partField K b y (component x (kRays K b y) v) = Subfield.closure ((K : Set ℝ) ∪ {u}) := by
  classical
  set S := kRays K b y
  set C := component x S v
  have orth : ∀ v w, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0 := fun v w a => hy.orth v w a.1 a.2
  have mem : v ∈ C := component_self hvk
  -- all neighbours of `v` are in `C`
  have vC : ∀ w, (orthGraph x).Adj v w → w ∈ C := fun w a => component_adj mem (fun hw =>
    hv ((onKPlane_iff hG _).2 ⟨y w, hw, by rw [real_inner_comm]; exact orth v w a⟩)) a
  obtain ⟨p, q, -, vp, vq, pq, -⟩ := h3 v
  have pC := vC p vp; have qC := vC q vq
  have pS := component_sub (S := S) pC; have qS := component_sub (S := S) qC
  have pT : p ∉ S ∪ {v} := fun h => h.elim pS fun h => vp.ne h.symm
  have qT : q ∉ S ∪ {v} := fun h => h.elim qS fun h => vq.ne h.symm
  set P := component x (S ∪ {v}) p
  have hPC : P ⊆ C := fun w hw => component_trans pC (component_mono Set.subset_union_left hw)
  have hpP : p ∈ P := component_self pT
  have hqP : q ∈ P := component_adj hpP qT pq
  have nP : ∀ w ∈ P, w ≠ v := fun w hw e => component_sub (S := S ∪ {v}) hw (Or.inr e)
  have hP : ∀ w ∈ P, ∀ w' ∈ C, w' ≠ v → (orthGraph x).Adj w w' → w' ∈ P := fun w hw w' hw' hne a =>
    component_adj hw (fun h => h.elim (component_sub (S := S) hw') hne) a
  -- the parameter
  obtain ⟨u, hu, a, d, hp⟩ := exists_par hG (hy.ne_zero p) pS (hpl p pC vp.ne')
  have L : ∀ w ∈ P, LinAt K b u (y w) := lin_component hG hy.ne_zero orth (S := S ∪ {v}) (fun v h hk => h (Or.inl hk))
    (fun w hw => hpl w (hPC hw) (nP w hw)) ⟨a, d, hp⟩
  have Qv : QuadAt K b u (y v) := by
    obtain ⟨d, kd, hd⟩ := exists_dual hG
    obtain ⟨f, lf, -, c, hc, e⟩ := (L p hpP).form (hy.ne_zero p) pS
    obtain ⟨g, lg, -, c', hc', e'⟩ := (L q hqP).form (hy.ne_zero q) qS
    obtain ⟨r, r0, hr⟩ := eq_nor hd (hy.ne_zero p) (nc y hy p q pq.ne) (hy.ne_zero v) (orth v p vp) (orth v q vq)
    exact ⟨_, lf.nor kd lg, r * (c * c'), mul_ne_zero r0 (mul_ne_zero hc hc'), by rw [hr, e, e', nor_smul, smul_smul]⟩
  have Q : ∀ w ∈ C, QuadAt K b u (y w) := component_induct Qv fun w hw w' hw' a h => by
    by_cases e : w' = v
    · rw [e]; exact Qv
    · exact h.step hG (hy.ne_zero w) (hy.ne_zero w') (component_sub (S := S) hw) (hpl w' hw' e) (orth w w' a)
  -- without an equation everything moves
  have core : ∀ n, 3 ≤ n → (4 ≤ n ∨ ConnectedWithout x S C v) → RootOfDegree K n u := by
    intro n n3 hor
    by_contra hn
    have ex : ∀ w, ∃ f, (w ∈ P → Lin K b f ∧ LinForm f) ∧ (w ∈ C → w ∉ P → Quad K b f ∧ Sweep f) ∧
        (w ∈ C → ∃ c : ℝ, c ≠ 0 ∧ y w = c • f 1 u) := fun w => by
      by_cases hw : w ∈ P
      · obtain ⟨f, h1, h2, h3⟩ := (L w hw).form (hy.ne_zero w) (component_sub (S := S) (hPC hw))
        exact ⟨f, fun _ => ⟨h1, h2⟩, fun _ h => absurd hw h, fun _ => h3⟩
      by_cases hw' : w ∈ C
      · obtain ⟨f, h1, c, hc, e⟩ := Q w hw'
        exact ⟨f, fun h => absurd h hw, fun _ _ => ⟨h1, h1.sweep (u := u) fun h => hy.ne_zero w (by rw [e, h, smul_zero])⟩, fun _ => ⟨c, hc, e⟩⟩
      · exact ⟨0, fun h => absurd h hw, fun h => absurd h hw', fun h => absurd h hw'⟩
    choose F hL hQ hE using ex
    refine no_flex_one hx nc h3 hy (C := C) (P := P) (F := F) ⟨fun w hw => ?_, fun w hw w' hw' a s t => ?_, fun w hw q hq a s t => ?_⟩ mem vC hPC hP
      (fun w hw => (hL w hw).2) (fun w hw q hq q' hq' a a' => one_kray nc hG hy (component_sub (S := S) (hPC hw))
        (component_out (hPC hw) hq a) (component_out (hPC hw) hq' a') a a') hpP hqP vp vq pq
    · by_cases h : w ∈ P
      exacts [(hL w h).2.sweep, (hQ w hw h).2]
    · obtain ⟨c, hc, e⟩ := hE w hw
      obtain ⟨c', hc', e'⟩ := hE w' hw'
      have o := orth w w' a
      rw [e, e', real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right hc, or_iff_right hc'] at o
      by_cases h : w ∈ P <;> by_cases h' : w' ∈ P
      · exact lin_lin hG hn (by omega) (hL w h).1 (hL w' h').1 o s t
      · exact lin_quad hG hn n3 (hL w h).1 (hQ w' hw' h').1 o s t
      · rw [real_inner_comm] at o ⊢; exact lin_quad hG hn n3 (hL w' h').1 (hQ w hw h).1 o s t
      · rcases hor with h4 | hcon
        · exact quad_quad hG hn h4 (hQ w hw h).1 (hQ w' hw' h').1 o s t
        · have e1 : w = v := by by_contra e1; exact h (hcon p pC w hw vp.ne' e1)
          have e2 : w' = v := by by_contra e2; exact h' (hcon p pC w' hw' vp.ne' e2)
          exact absurd (e1.trans e2.symm) a.ne
    · obtain ⟨c, hc, e⟩ := hE w hw
      obtain ⟨k, kk, -, c', hc', e'⟩ := (show IsKRay K b (y q) from component_out (S := S) hw hq a).vec
      have o := orth w q a
      rw [e, e', real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right hc, or_iff_right hc'] at o
      rw [e', real_inner_smul_right]
      by_cases h : w ∈ P
      · rw [lin_const hG hn (by omega) (hL w h).1 kk o, mul_zero]
      · rw [quad_const hG hn (by omega) (hQ w hw h).1 kk o, mul_zero]
  exact ⟨u, hu, core 4 (by norm_num) (Or.inl le_rfl), fun h => core 3 le_rfl (Or.inr h), partField_eq pC (hy.ne_zero p) pS hu (L p hpP) Q⟩

end OneOffPlanes
