import LinearRelations.KRay

/-! # One parameter for a whole component (049h, section 1)

The text follows projective isomorphisms along a spanning tree.  Here every ray of a component is written as
`a + u d` with vectors `a`, `d` over `K` and one number `u`, by induction along a walk. -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace LinearRelations

variable {V : Type} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {u : ℝ}

/-- `p` is a multiple of `a + u d`; `a` and `d` are vectors over `K`. -/
structure Par (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (u : ℝ) (p a d : E) : Prop where
  left : KVec K b a
  right : KVec K b d
  eq : ∃ c : ℝ, c ≠ 0 ∧ p = c • (a + u • d)

theorem Par.indep {p a d : E} (h : Par K b u p a d) (p0 : p ≠ 0) (hp : ¬IsKRay K b p) : Indep a d := by
  obtain ⟨ka, kd, c, hc, e⟩ := h
  intro s t hst
  by_cases hs : s = 0
  · refine ⟨hs, ?_⟩
    by_contra ht
    rw [hs, zero_smul, zero_add, smul_eq_zero, or_iff_right ht] at hst
    exact not_kray p0 hp ka c (by rw [e, hst]; simp)
  · exfalso
    have : a = -(s⁻¹ * t) • d := by
      have := congrArg (fun q => s⁻¹ • q) hst
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul, smul_zero] at this
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
    exact not_kray p0 hp kd (c * (u - s⁻¹ * t)) (by rw [e, this]; module)

/-- The first ray: `x = c (e + u f)`, and `u` is not in `K`. -/
theorem exists_par (hG : GramIn K b) {p : E} (p0 : p ≠ 0) (hp : ¬IsKRay K b p) (hpl : OnKPlane K b p) :
    ∃ u, u ∉ K ∧ ∃ a d, Par K b u p a d := by
  obtain ⟨n, kn, n0, hn⟩ := exists_normal hG hpl
  obtain ⟨e, f, ke, kf, ne, nf, hi⟩ := exists_plane hG kn n0
  obtain ⟨s, t, h⟩ := span_plane n0 ne nf hi hn
  have hs : s ≠ 0 := by
    rintro rfl; exact not_kray p0 hp kf t (by rw [h, zero_smul, zero_add])
  refine ⟨t / s, fun hu => ?_, e, f, ke, kf, s, hs, by rw [h, smul_add, smul_smul, mul_div_cancel₀ _ hs]⟩
  exact not_kray p0 hp (ke.add (kf.smul hu)) s (by rw [h, smul_add, smul_smul, mul_div_cancel₀ _ hs])

/-- The coefficients at 1 and `u` of an inner product with a vector over `K`. -/
theorem split_zero {α β : ℝ} (hu : u ∉ K) (hα : α ∈ K) (hβ : β ∈ K) (h : α + u * β = 0) : α = 0 ∧ β = 0 := by
  have hb : β = 0 := by
    by_contra hb
    exact hu (by rw [show u = -α / β by field_simp; linarith]; exact K.div_mem (K.neg_mem hα) hβ)
  exact ⟨by rw [hb, mul_zero, add_zero] at h; exact h, hb⟩

/-- A `K`-ray at a right angle to `a + u d` is at a right angle to `a` and to `d`. -/
theorem Par.split (hG : GramIn K b) (hu : u ∉ K) {p a d n : E} (h : Par K b u p a d) (hn : IsKRay K b n)
    (hpn : ⟪p, n⟫_ℝ = 0) : ⟪a, n⟫_ℝ = 0 ∧ ⟪d, n⟫_ℝ = 0 := by
  obtain ⟨ka, kd, c, hc, rfl⟩ := h
  obtain ⟨m, km, -, r, hr, rfl⟩ := hn.vec
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, mul_eq_zero, hc, hr, false_or] at hpn ⊢
  exact split_zero hu (ka.inner hG km) (kd.inner hG km) hpn

/-- The two rays are at a right angle for *every* value of the parameter if the three coefficients vanish. -/
theorem pair_expand (a d a' d' : E) (s t : ℝ) : ⟪s • a + t • d, s • a' + t • d'⟫_ℝ =
    s ^ 2 * ⟪a, a'⟫_ℝ + s * t * (⟪a, d'⟫_ℝ + ⟪d, a'⟫_ℝ) + t ^ 2 * ⟪d, d'⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]; ring

/-- **One step of the walk.**  The next ray has the same parameter.  Moreover, any `q'` in the plane of `q`, at a right angle
to `s a + t d`, is a multiple of `s a' + t d'`. -/
theorem Par.step (hG : GramIn K b) {p q a d : E} (h : Par K b u p a d) (p0 : p ≠ 0) (q0 : q ≠ 0) (hp : ¬IsKRay K b p)
    (hq : ¬IsKRay K b q) (hpl : OnKPlane K b q) (o : ⟪p, q⟫_ℝ = 0) :
    ∃ a' d', Par K b u q a' d' ∧ ∀ (q' : E) (s t : ℝ), (∀ n, IsKRay K b n → ⟪n, q⟫_ℝ = 0 → ⟪n, q'⟫_ℝ = 0) →
      ⟪s • a + t • d, q'⟫_ℝ = 0 → (s ≠ 0 ∨ t ≠ 0) → ∃ r : ℝ, q' = r • (s • a' + t • d') := by
  obtain ⟨n, kn, n0, hn⟩ := exists_normal hG hpl
  obtain ⟨e, f, ke, kf, ne, nf, hi⟩ := exists_plane hG kn n0
  have e0 : e ≠ 0 := by rintro rfl; exact one_ne_zero (hi 1 0 (by simp)).1
  have ef : ∀ r : ℝ, f ≠ r • e := fun r h => one_ne_zero (hi (-r) 1 (by rw [h]; module)).2
  obtain ⟨ka, kd, c, hc, hpe⟩ := h
  -- the turn
  let φ : E → E := fun z => ⟪f, z⟫_ℝ • e - ⟪e, z⟫_ℝ • f
  have lin : ∀ (s t : ℝ) (z w : E), φ (s • z + t • w) = s • φ z + t • φ w := fun s t z w => by
    simp only [φ, inner_add_right, real_inner_smul_right]; module
  have kφ : ∀ z, KVec K b z → KVec K b (φ z) := fun z kz =>
    (ke.smul (kf.inner hG kz)).sub (kf.smul (ke.inner hG kz))
  have oz : ∀ z, ⟪φ z, z⟫_ℝ = 0 := fun z => by
    simp only [φ, inner_sub_left, real_inner_smul_left]; ring
  have on : ∀ z, ⟪φ z, n⟫_ℝ = 0 := fun z => by
    rw [real_inner_comm]; simp only [φ, inner_sub_right, real_inner_smul_right, ne, nf]; ring
  have ker : ∀ z, φ z = 0 → ∃ r : ℝ, z = r • n := fun z hz => by
    obtain ⟨h1, h2⟩ := hi ⟪f, z⟫_ℝ (-⟪e, z⟫_ℝ) (by rw [neg_smul, ← sub_eq_add_neg]; exact hz)
    exact parallel e0 ef n0 (by rw [real_inner_comm]; linarith) (by rw [real_inner_comm]; exact h1) ne nf
  have zn : ∀ z, φ z ≠ 0 → ∀ r : ℝ, z ≠ r • n := fun z hz r h => hz (by
    simp only [φ, h, real_inner_smul_right, real_inner_comm n, ne, nf]; simp)
  have key : ∀ z q', φ z ≠ 0 → ⟪n, q'⟫_ℝ = 0 → ⟪z, q'⟫_ℝ = 0 → ∃ r : ℝ, q' = r • φ z := fun z q' hz h1 h2 =>
    parallel n0 (zn z hz) hz (by rw [real_inner_comm]; exact h1) (by rw [real_inner_comm]; exact h2) (on z) (oz z)
  have pn : φ p ≠ 0 := fun h => by
    obtain ⟨r, hr⟩ := ker p h
    exact not_kray p0 hp kn r hr
  obtain ⟨r, hr⟩ := key p q pn hn o
  have r0 : r ≠ 0 := by rintro rfl; exact q0 (by rw [hr, zero_smul])
  have par : Par K b u q (φ a) (φ d) := ⟨kφ a ka, kφ d kd, r * c, mul_ne_zero r0 hc, by
    rw [hr, hpe, show c • (a + u • d) = c • a + (c * u) • d by module, lin]; module⟩
  refine ⟨φ a, φ d, par, fun q' s t hq' o' hst => ?_⟩
  have := key (s • a + t • d) q' (fun h => by
    rw [lin] at h
    obtain ⟨h1, h2⟩ := par.indep q0 hq _ _ h
    exact hst.elim (fun h => h h1) fun h => h h2)
    (hq' n (isKRay_iff.2 ⟨n0, n, kn, 1, (one_smul _ _).symm⟩) hn) o'
  rwa [lin] at this

/-- **The whole component has one parameter.** -/
theorem component_par (hG : GramIn K b) {x : V → E} (hx : ∀ v, x v ≠ 0) {S : Set V} (hS : ∀ v ∉ S, ¬IsKRay K b (x v))
    {v₀ : V} (hpl : ∀ v ∈ component x S v₀, OnKPlane K b (x v)) {a₀ d₀ : E} (h₀ : Par K b u (x v₀) a₀ d₀) :
    ∀ v ∈ component x S v₀, ∃ a d, Par K b u (x v) a d ∧
      ∀ (y : V → E) (s t : ℝ), (∀ v, y v ≠ 0) →
        (∀ v ∈ component x S v₀, ∀ n, IsKRay K b n → ⟪n, x v⟫_ℝ = 0 → ⟪n, y v⟫_ℝ = 0) →
        (∀ v ∈ component x S v₀, ∀ w ∈ component x S v₀, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0) →
        (∃ r : ℝ, y v₀ = r • (s • a₀ + t • d₀)) → ∃ r : ℝ, y v = r • (s • a + t • d) := by
  rintro v ⟨h1, h2, hr⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have mem : ∀ w, Relation.ReflTransGen ((orthGraph x).induce Sᶜ).Adj ⟨v₀, h1⟩ w → w.1 ∈ component x S v₀ :=
    fun w hw => ⟨h1, w.2, SimpleGraph.reachable_iff_reflTransGen _ _ |>.2 hw⟩
  suffices H : ∀ w : (Sᶜ : Set V), Relation.ReflTransGen ((orthGraph x).induce Sᶜ).Adj ⟨v₀, h1⟩ w → ∃ a d, Par K b u (x w) a d ∧
      ∀ (y : V → E) (s t : ℝ), (∀ v, y v ≠ 0) →
        (∀ v ∈ component x S v₀, ∀ n, IsKRay K b n → ⟪n, x v⟫_ℝ = 0 → ⟪n, y v⟫_ℝ = 0) →
        (∀ v ∈ component x S v₀, ∀ w ∈ component x S v₀, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0) →
        (∃ r : ℝ, y v₀ = r • (s • a₀ + t • d₀)) → ∃ r : ℝ, y w = r • (s • a + t • d) from H ⟨v, h2⟩ hr
  intro w hw
  induction hw with
  | refl => exact ⟨a₀, d₀, h₀, fun y s t _ _ _ h => h⟩
  | @tail p q hp hpq ih =>
    obtain ⟨a, d, hpar, ih⟩ := ih
    have adj : (orthGraph x).Adj p.1 q.1 := hpq
    have mp := mem p hp
    have mq := mem q (hp.tail hpq)
    obtain ⟨a', d', h', H⟩ := hpar.step hG (hx _) (hx _) (hS _ p.2) (hS _ q.2) (hpl _ mq) adj.2
    refine ⟨a', d', h', fun y s t y0 hy hyo hv => ?_⟩
    obtain ⟨r, hr⟩ := ih y s t y0 hy hyo hv
    have r0 : r ≠ 0 := by rintro rfl; exact y0 _ (by rw [hr, zero_smul])
    refine H (y q.1) s t (hy _ mq) ?_ ?_
    · have := hyo _ mp _ mq adj
      rw [hr, real_inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left r0
    · by_contra hcon
      push Not at hcon
      exact y0 _ (by rw [hr, hcon.1, hcon.2]; simp)

/-- `K(a + u d) = K(u)` for independent `a`, `d` over `K`. -/
theorem rayField_par {p a d : E} (h : Par K b u p a d) (p0 : p ≠ 0) (hp : ¬IsKRay K b p) (hu : u ∉ K) :
    rayField K b p = Subfield.closure ((K : Set ℝ) ∪ {u}) := by
  have hi := h.indep p0 hp
  obtain ⟨ka, kd, c, hc, rfl⟩ := h
  have co : ∀ i, b.repr (c • (a + u • d)) i = c * (b.repr a i + u * b.repr d i) := fun i => by simp [mul_add]
  have rat : ∀ i j, b.repr (c • (a + u • d)) i / b.repr (c • (a + u • d)) j =
      (b.repr a i + u * b.repr d i) / (b.repr a j + u * b.repr d j) := fun i j => by
    rw [co, co, mul_div_mul_left _ _ hc]
  apply le_antisymm
  · refine Subfield.closure_le.2 ?_
    set F := Subfield.closure ((K : Set ℝ) ∪ {u}) with hF
    have kF : ∀ r ∈ K, r ∈ F := fun r hr => Subfield.subset_closure (Or.inl hr)
    have uF : u ∈ F := Subfield.subset_closure (Or.inr rfl)
    rintro r (hr | ⟨i, j, rfl⟩)
    · exact kF r hr
    · rw [rat]
      exact F.div_mem (F.add_mem (kF _ (ka i)) (F.mul_mem uF (kF _ (kd i))))
        (F.add_mem (kF _ (ka j)) (F.mul_mem uF (kF _ (kd j))))
  · refine Subfield.closure_le.2 ?_
    set F := rayField K b (c • (a + u • d)) with hF
    have kF : ∀ r ∈ K, r ∈ F := fun r hr => Subfield.subset_closure (Or.inl hr)
    rintro r (hr | hr)
    · exact kF r hr
    rw [Set.mem_singleton_iff.1 hr]
    -- a minor that is not 0
    obtain ⟨i, j, hij⟩ : ∃ i j, b.repr a i * b.repr d j - b.repr a j * b.repr d i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have dd : ∃ j, b.repr d j ≠ 0 := by
        by_contra h0
        push Not at h0
        have : d = 0 := b.repr.map_eq_zero_iff.1 (Finsupp.ext h0)
        exact one_ne_zero (hi 0 1 (by rw [this]; simp)).2
      obtain ⟨j, hj⟩ := dd
      refine hj (hi (b.repr d j) (-b.repr a j) ?_).1
      apply b.repr.injective
      ext i
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply]
      linarith [hcon i j]
    have dj : b.repr a j + u * b.repr d j ≠ 0 := fun h => by
      obtain ⟨h1, h2⟩ := split_zero hu (ka j) (kd j) h
      exact hij (by rw [h1, h2]; ring)
    set q := (b.repr a i + u * b.repr d i) / (b.repr a j + u * b.repr d j) with hq
    have qF : q ∈ F := by rw [hq, ← rat]; exact Subfield.subset_closure (Or.inr ⟨i, j, rfl⟩)
    have e : u * (b.repr d i - q * b.repr d j) = q * b.repr a j - b.repr a i := by
      have : q * (b.repr a j + u * b.repr d j) = b.repr a i + u * b.repr d i := div_mul_cancel₀ _ dj
      linarith
    have den : b.repr d i - q * b.repr d j ≠ 0 := fun h => by
      rw [h, mul_zero] at e
      exact hij (by rw [show b.repr d i = q * b.repr d j by linarith, show b.repr a i = q * b.repr a j by linarith]; ring)
    show u ∈ F
    rw [show u = (q * b.repr a j - b.repr a i) / (b.repr d i - q * b.repr d j) by rw [← e]; field_simp]
    exact F.div_mem (F.sub_mem (F.mul_mem qF (kF _ (ka j))) (kF _ (ka i)))
      (F.sub_mem (kF _ (kd i)) (F.mul_mem qF (kF _ (kd j))))

/-- `K(u) = K(√D)` for a root `u ∉ K` of a quadratic equation over `K`. -/
theorem quadratic_field {α β γ : ℝ} (hα : α ∈ K) (hβ : β ∈ K) (hγ : γ ∈ K) (h0 : ¬(α = 0 ∧ β = 0 ∧ γ = 0))
    (hu : u ∉ K) (h : α + β * u + γ * u ^ 2 = 0) : ∃ D ∈ K, 0 < D ∧ √D ∉ K ∧
      Subfield.closure ((K : Set ℝ) ∪ {u}) = rootsField K {D} := by
  have g0 : γ ≠ 0 := by
    intro hg
    obtain ⟨h1, h2⟩ := split_zero hu hα hβ (by rw [hg] at h; linarith)
    exact h0 ⟨h1, h2, hg⟩
  have two : (2 : ℝ) ∈ K := by simp
  have four : (4 : ℝ) ∈ K := by exact_mod_cast natCast_mem K 4
  have sq : β ^ 2 - 4 * α * γ = (2 * γ * u + β) ^ 2 := by linear_combination (-4 * γ) * h
  have dK : β ^ 2 - 4 * α * γ ∈ K := K.sub_mem (K.pow_mem hβ 2) (K.mul_mem (K.mul_mem four hα) hγ)
  have cases : ∀ F : Subfield ℝ, K ≤ F → (√(β ^ 2 - 4 * α * γ) ∈ F ↔ u ∈ F) := fun F hF => by
    rw [sq, Real.sqrt_sq_eq_abs]
    have a1 : |2 * γ * u + β| ∈ F ↔ 2 * γ * u + β ∈ F := by
      rcases abs_choice (2 * γ * u + β) with e | e <;> rw [e]
      exact neg_mem_iff
    rw [a1]
    constructor
    · intro hm
      rw [show u = (2 * γ * u + β - β) / (2 * γ) by field_simp; ring]
      exact F.div_mem (F.sub_mem hm (hF hβ)) (F.mul_mem (hF two) (hF hγ))
    · exact fun hm => F.add_mem (F.mul_mem (F.mul_mem (hF two) (hF hγ)) hm) (hF hβ)
  have nK : √(β ^ 2 - 4 * α * γ) ∉ K := fun hm => hu ((cases K le_rfl).1 hm)
  refine ⟨_, dK, ?_, nK, ?_⟩
  · have nn : 0 ≤ β ^ 2 - 4 * α * γ := by rw [sq]; positivity
    refine lt_of_le_of_ne nn fun e => nK ?_
    rw [← e, Real.sqrt_zero]; exact K.zero_mem
  · rw [rootsField, Set.image_singleton]
    have le1 : ∀ s : Set ℝ, K ≤ Subfield.closure ((K : Set ℝ) ∪ s) := fun s r hr => Subfield.subset_closure (Or.inl hr)
    apply le_antisymm <;> refine Subfield.closure_le.2 (Set.union_subset (le1 _) (Set.singleton_subset_iff.2 ?_))
    · exact (cases _ (le1 _)).1 (Subfield.subset_closure (Or.inr rfl))
    · exact (cases _ (le1 _)).2 (Subfield.subset_closure (Or.inr rfl))

end LinearRelations
