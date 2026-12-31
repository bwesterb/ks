import LinkedWings.Main
import LinearRelations.Examples

/-!
# Controls

Over `K = ℚ` with the standard frame:

* `three_groups_occur`, `one_basis_occurs`, `two_bases_occur`: the hypotheses of the three theorems can be met (all rays in `ℚ(√2)³`);
* `three_groups_needs_distinct`: without "all rays are distinct" the statement on three groups is false for every degree;
* `outgoing_projection`, `incoming_not_projection`: which ray is projected in the proof of 072h (the text names the wrong one);
* `one_basis_needs_another`: without "`z` is another neighbour than `v`" the statement on one basis is false for every degree.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes

namespace LinkedWings.Examples

/-- The standard frame. -/
noncomputable abbrev F : Module.Basis (Fin 3) ℝ E := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem F_repr (p : E) (i : Fin 3) : F.repr p i = p i := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

theorem gram : GramIn ⊥ F := gramIn_orthonormal ⊥ _

theorem rat_mem (q : ℚ) : (q : ℝ) ∈ (⊥ : Subfield ℝ) := by simp

theorem mem_rat {r : ℝ} (h : r ∈ (⊥ : Subfield ℝ)) : ∃ q : ℚ, (q : ℝ) = r := by
  have : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange := bot_le
  exact this h

/-- The ratio of two coordinates of a rational ray is rational. -/
theorem ratio {p : E} (h : IsKRay ⊥ F p) {i j : Fin 3} (hj : p j ≠ 0) : ∃ q : ℚ, p i = q * p j := by
  obtain ⟨-, r, hr, h⟩ := h
  have hi := h i; have hj' := h j
  rw [F_repr] at hi hj'
  obtain ⟨q, hq⟩ := mem_rat (Subfield.div_mem _ hi hj')
  exact ⟨q, by rw [hq]; field_simp⟩

/-- A ray in a rational plane. -/
theorem plane {p : E} (n : Fin 3 → ℚ) (n0 : n ≠ 0) (h : (n 0 : ℝ) * p 0 + n 1 * p 1 + n 2 * p 2 = 0) : OnKPlane ⊥ F p :=
  ⟨fun i => n i, fun i => rat_mem _, fun e => n0 (funext fun i => by have := congrFun e i; simpa using this), by
    simp only [Fin.sum_univ_three, F_repr]; exact h⟩

/-! ### The hypotheses can be met -/

/-- `(a₀ + b₀√2, a₁ + b₁√2, a₂ + b₂√2)`. -/
noncomputable def w (a c : Fin 3 → ℚ) : E := !₂[a 0 + c 0 * √2, a 1 + c 1 * √2, a 2 + c 2 * √2]

theorem w_apply (a c : Fin 3 → ℚ) (i : Fin 3) : w a c i = a i + c i * √2 := by fin_cases i <;> simp [w]

theorem two_zero {a c : ℚ} (h : (a : ℝ) + c * √2 = 0) : a = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    by_contra hc
    refine irrational_sqrt_two ⟨-a / c, ?_⟩
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    push_cast; field_simp; linarith
  subst hc
  exact ⟨by simpa using h, rfl⟩

theorem w_unknown {a c : Fin 3 → ℚ} (i j : Fin 3) (h : a i * c j ≠ a j * c i) : Unknown ⊥ F (w a c) := by
  have hj : w a c j ≠ 0 := fun e => by
    rw [w_apply] at e; obtain ⟨h1, h2⟩ := two_zero e; exact h (by rw [h1, h2]; ring)
  refine ⟨fun e => hj (by rw [e]; rfl), fun hk => ?_⟩
  obtain ⟨q, hq⟩ := ratio hk (i := i) hj
  rw [w_apply, w_apply] at hq
  obtain ⟨h1, h2⟩ := two_zero (a := a i - q * a j) (c := c i - q * c j) (by push_cast; linarith)
  exact h (by linear_combination c j * h1 - a j * h2)

/-- Every ray of `ℚ(√2)³` outside `ℚ` is a mark. -/
theorem w_mark {a c : Fin 3 → ℚ} (i j : Fin 3) (h : a i * c j ≠ a j * c i) : Mark ⊥ F (w a c) := by
  refine ⟨w_unknown i j h, plane ![a 1 * c 2 - a 2 * c 1, a 2 * c 0 - a 0 * c 2, a 0 * c 1 - a 1 * c 0] (fun e => h ?_) ?_⟩
  · have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · simp only [w_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

theorem w_orth {a c a' c' : Fin 3 → ℚ} (h1 : a 0 * a' 0 + a 1 * a' 1 + a 2 * a' 2 + 2 * (c 0 * c' 0 + c 1 * c' 1 + c 2 * c' 2) = 0)
    (h2 : a 0 * c' 0 + a 1 * c' 1 + a 2 * c' 2 + (c 0 * a' 0 + c 1 * a' 1 + c 2 * a' 2) = 0) : ⟪w a c, w a' c'⟫_ℝ = 0 := by
  have s : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h1 := congrArg (fun q : ℚ => (q : ℝ)) h1; have h2 := congrArg (fun q : ℚ => (q : ℝ)) h2
  push_cast at h1 h2
  rw [dot]; simp only [w_apply]
  linear_combination h1 + √2 * h2 + (c 0 * c' 0 + c 1 * c' 1 + c 2 * c' 2 : ℝ) * s

/-- Different rays: one coordinate of the cross product is not 0. -/
theorem w_differ {a c a' c' : Fin 3 → ℚ} (i j : Fin 3) (h : ¬(a i * a' j + 2 * (c i * c' j) = a j * a' i + 2 * (c j * c' i) ∧
    a i * c' j + c i * a' j = a j * c' i + c j * a' i)) : Differ (w a c) (w a' c') := fun r e => by
  have s : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have ei := congrArg (fun p : E => p i) e; have ej := congrArg (fun p : E => p j) e
  simp only [PiLp.smul_apply, smul_eq_mul, w_apply] at ei ej
  obtain ⟨h1, h2⟩ := two_zero (a := a i * a' j + 2 * (c i * c' j) - (a j * a' i + 2 * (c j * c' i)))
    (c := a i * c' j + c i * a' j - (a j * c' i + c j * a' i)) (by
      push_cast
      linear_combination (a i + c i * √2 : ℝ) * ej - (a j + c j * √2 : ℝ) * ei - (c i * c' j - c j * c' i : ℝ) * s)
  exact h ⟨by linarith, by linarith⟩

theorem rat_ray (n : Fin 3 → ℚ) (n0 : n ≠ 0) : IsKRay ⊥ F (w n 0) := by
  refine ⟨fun e => n0 (funext fun i => ?_), 1, one_ne_zero, fun i => ?_⟩
  · have := congrArg (fun p : E => p i) e
    simpa [w_apply] using this
  · rw [F_repr, w_apply]; simpa using rat_mem (n i)

/-- Three groups of one ray each: the base `(√2,1,1)`, `(1,-√2,0)`, `(√2,1,-3)`. -/
theorem three_groups_occur : ∃ G : Fin 3 → Set E, ThreeGroups ⊥ F G := by
  let y : Fin 3 → E := ![w ![0, 1, 1] ![1, 0, 0], w ![1, 0, 0] ![0, -1, 0], w ![0, 1, -3] ![1, 0, 0]]
  have mk : ∀ i, Mark ⊥ F (y i) := by
    intro i
    fin_cases i
    exacts [w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num)]
  have o01 : ⟪y 0, y 1⟫_ℝ = 0 := w_orth (by norm_num) (by norm_num)
  have o02 : ⟪y 0, y 2⟫_ℝ = 0 := w_orth (by norm_num) (by norm_num)
  have o12 : ⟪y 1, y 2⟫_ℝ = 0 := w_orth (by norm_num) (by norm_num)
  have o : ∀ i j, i ≠ j → ⟪y i, y j⟫_ℝ = 0 := by
    intro i j h
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, o01, o02, sw o01, absurd rfl h, o12, sw o02, sw o12, absurd rfl h]
  refine ⟨fun i => {y i}, fun i => ⟨Or.inl ⟨_, rfl⟩, ?_⟩, ?_, fun i j h => ⟨_, rfl, _, rfl, o i j h⟩⟩
  · obtain ⟨n, hn, h⟩ := (mk i).normal gram
    exact ⟨n, hn, by rintro p rfl; exact ⟨(mk i).1, h⟩⟩
  · rintro i j h p rfl q rfl
    exact differ_of_orth (mk j).1.1 (o i j h)

/-- `u = (√2,-1,1)`, `p = (1,√2,0)`, `q = (-√2,1,0)`, `z = (1,√2,1)`, `x = u × z`, `v = x × u`. -/
theorem one_basis_occurs : ∃ x u v z p q : E, OneBasis ⊥ F x u v z p q := by
  refine ⟨w ![-1, 1, 3] ![-1, -1, 0], w ![0, -1, 1] ![1, 0, 0], w ![4, 1, 3] ![-1, 4, 0], w ![1, 0, 1] ![0, 1, 0], w ![1, 0, 0] ![0, 1, 0],
    w ![0, 1, 0] ![-1, 0, 0], w_unknown 0 1 (by norm_num), w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num),
    w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num), ⟨w_orth ?_ ?_, w_orth ?_ ?_, w_orth ?_ ?_⟩, w_orth ?_ ?_, w_differ 0 2 (by norm_num),
    w_orth ?_ ?_, w_orth ?_ ?_, w_orth ?_ ?_, w ![0, 0, 1] 0, rat_ray _ (fun h => by simpa using congrFun h 2), w_orth ?_ ?_, w_orth ?_ ?_⟩ <;>
  simp <;> norm_num

/-- First contact: `u = (√2,-1,0)`, `u' = (1,√2,0)`, `p = (√2,-1,1)`, `p' = (2,√2,-√2)`, `x = (1,√2,1)`, `v = x × u`, `y = x × p`, `q = y × p`. -/
theorem two_bases_occur : ∃ x u v y p q u' p' : E, TwoBases ⊥ F x u v y p q ∧ Mate ⊥ F u u' ∧ Mate ⊥ F p p' ∧ ⟪u', p⟫_ℝ = 0 := by
  refine ⟨w ![1, 0, 1] ![0, 1, 0], w ![0, -1, 0] ![1, 0, 0], w ![1, 0, -3] ![0, 1, 0], w ![1, -1, -3] ![1, 1, 0], w ![0, -1, 1] ![1, 0, 0],
    w ![-4, -1, -3] ![1, -4, 0], w ![1, 0, 0] ![0, 1, 0], w ![2, 0, 0] ![0, 1, -1],
    ⟨w_unknown 0 1 (by norm_num), w_unknown 0 1 (by norm_num), w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num), w_mark 0 1 (by norm_num),
      w_mark 0 1 (by norm_num), ⟨w_orth ?_ ?_, w_orth ?_ ?_, w_orth ?_ ?_⟩, ⟨w_orth ?_ ?_, w_orth ?_ ?_, w_orth ?_ ?_⟩, w_orth ?_ ?_, ?_⟩,
    ⟨(w_unknown 0 1 (by norm_num)).1, w_orth ?_ ?_, w ![0, 0, 1] 0, rat_ray _ (fun h => by simpa using congrFun h 2), w_orth ?_ ?_, w_orth ?_ ?_⟩,
    ⟨(w_unknown 0 1 (by norm_num)).1, w_orth ?_ ?_, w ![0, 1, 1] 0, rat_ray _ (fun h => by simpa using congrFun h 2), w_orth ?_ ?_, w_orth ?_ ?_⟩,
    w_orth ?_ ?_⟩
  case refine_15 =>
    rintro a (rfl | rfl | rfl) c (rfl | rfl | rfl)
    all_goals first
      | exact w_differ 0 2 (by norm_num)
      | exact w_differ 0 1 (by norm_num)
      | exact w_differ 1 2 (by norm_num)
  all_goals simp <;> norm_num

/-! ### Hypotheses that are needed -/

/-- A transcendental number. -/
theorem exists_transcendental : ∃ t : ℝ, ¬IsAlgebraic ℚ t := by
  obtain ⟨t, -, ht⟩ := RealEmbeddings.Examples.exists_t
  exact ⟨t, fun h => ht (by
    have h1 : IsAlgebraic ℚ (1 : ℝ) := isAlgebraic_one
    have := (h1.add (h.pow 2)).inv
    rwa [← one_div] at this)⟩

/-- A ratio of coordinates that is transcendental: the degree is infinite. -/
theorem no_degree {t : ℝ} (ht : ¬IsAlgebraic ℚ t) {C : Set E} {p : E} (hp : p ∈ C) {i j : Fin 3} (h : p i / p j = t) (n : ℕ) :
    ¬DegreeAtMost ⊥ F n C := by
  rintro ⟨h0, -⟩
  have le : (⊥ : Subfield ℝ) ≤ partField ⊥ F id C := bot_le
  rw [Subfield.relfinrank_eq_finrank_of_le le] at h0
  have : FiniteDimensional (⊥ : Subfield ℝ) (Subfield.extendScalars le) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h0)
  have mt : t ∈ Subfield.extendScalars le := Subfield.subset_closure (Or.inr ⟨p, hp, i, j, by rw [id, F_repr, F_repr, h]⟩)
  have a1 : IsAlgebraic (⊥ : Subfield ℝ) (⟨t, mt⟩ : Subfield.extendScalars le) := Algebra.IsAlgebraic.isAlgebraic _
  have a2 : IsAlgebraic (⊥ : Subfield ℝ) t := a1.algebraMap (A := ℝ)
  obtain ⟨p, p0, hp⟩ := a2
  let A : Subfield ℝ := (algebraicClosure ℚ ℝ).toSubfield
  let φ : (⊥ : Subfield ℝ) →+* algebraicClosure ℚ ℝ := Subfield.inclusion (bot_le : (⊥ : Subfield ℝ) ≤ A)
  have h1 : IsAlgebraic (algebraicClosure ℚ ℝ) t := by
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 p0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp
  exact ht (h1.restrictScalars ℚ)

theorem t_unknown {t : ℝ} (ht : ¬IsAlgebraic ℚ t) {p : E} (i j : Fin 3) (hj : p j ≠ 0) (h : p i / p j = t ∨ p i / p j = -t) : Unknown ⊥ F p := by
  refine ⟨fun e => hj (by rw [e]; rfl), fun hk => ht ?_⟩
  obtain ⟨q, hq⟩ := ratio hk (i := i) hj
  have : p i / p j = q := by rw [hq]; field_simp
  rcases h with h | h
  · rw [← h, this]; exact isAlgebraic_algebraMap q
  · rw [show t = ((-q : ℚ) : ℝ) by push_cast; linarith]; exact isAlgebraic_algebraMap (-q)

/-- **Without "all rays are distinct" three groups give no bound.**  Twice the pair `(1,t,0)`, `(-t,1,0)`, and `(-t,1,1)`. -/
theorem three_groups_needs_distinct : ∃ G : Fin 3 → Set E, (∀ i, Group ⊥ F (G i)) ∧ (∀ i j, i ≠ j → ∃ p ∈ G i, ∃ q ∈ G j, ⟪p, q⟫_ℝ = 0) ∧
    ∀ n, ¬DegreeAtMost ⊥ F n (⋃ i, G i) := by
  obtain ⟨t, ht⟩ := exists_transcendental
  set p : E := !₂[1, t, 0] with hp
  set q : E := !₂[-t, 1, 0] with hq
  set r : E := !₂[-t, 1, 1] with hr
  have pq : ⟪p, q⟫_ℝ = 0 := by rw [dot]; simp [hp, hq]
  have pr : ⟪p, r⟫_ℝ = 0 := by rw [dot]; simp [hp, hr]
  have up : Unknown ⊥ F p := t_unknown ht 1 0 (by simp [hp]) (Or.inl (by simp [hp]))
  have uq : Unknown ⊥ F q := t_unknown ht 0 1 (by simp [hq]) (Or.inr (by simp [hq]))
  have ur : Unknown ⊥ F r := t_unknown ht 0 1 (by simp [hr]) (Or.inr (by simp [hr]))
  have g1 : Group ⊥ F {p, q} := ⟨Or.inr ⟨p, q, pq, rfl⟩, w ![0, 0, 1] 0, rat_ray _ (fun h => by simpa using congrFun h 2), by
    rintro a (rfl | rfl)
    · exact ⟨up, by rw [dot]; simp [w, hp]⟩
    · exact ⟨uq, by rw [dot]; simp [w, hq]⟩⟩
  have g2 : Group ⊥ F {r} := ⟨Or.inl ⟨r, rfl⟩, w ![0, 1, -1] 0, rat_ray _ (fun h => by simpa using congrFun h 1), by
    rintro a rfl; exact ⟨ur, by rw [dot]; simp [w, hr]⟩⟩
  refine ⟨![{p, q}, {p, q}, {r}], fun i => ?_, fun i j h => ?_, fun n => no_degree ht (p := p) (i := 1) (j := 0) ?_ (by simp [hp]) n⟩
  · fin_cases i
    exacts [g1, g1, g2]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl h, ⟨p, by simp, q, by simp, pq⟩, ⟨p, by simp, r, by simp, pr⟩, ⟨p, by simp, q, by simp, pq⟩, absurd rfl h,
      ⟨p, by simp, r, by simp, pr⟩, ⟨r, by simp, p, by simp, sw pr⟩, ⟨r, by simp, p, by simp, sw pr⟩, absurd rfl h]
  · exact Set.mem_iUnion.2 ⟨0, by simp⟩

/-- **Without "`z` is another neighbour" one basis gives no bound.**  `z = v = p = (1,t,0)`, `q = (-t,1,0)`, `u = (-t,1,1)`, `x = u × v`; all other
hypotheses of `OneBasis` hold. -/
theorem one_basis_needs_another : ∃ x u v z p q : E, Unknown ⊥ F x ∧ Mark ⊥ F u ∧ Mark ⊥ F v ∧ Mark ⊥ F z ∧ Mark ⊥ F p ∧ Mark ⊥ F q ∧ Base x u v ∧
    ⟪x, z⟫_ℝ = 0 ∧ ⟪u, p⟫_ℝ = 0 ∧ ⟪p, q⟫_ℝ = 0 ∧ ⟪q, z⟫_ℝ = 0 ∧ CommonPlane ⊥ F p q ∧ ∀ n, ¬DegreeAtMost ⊥ F n {x, u, v, z, p, q} := by
  obtain ⟨t, ht⟩ := exists_transcendental
  set p : E := !₂[1, t, 0] with hp
  set q : E := !₂[-t, 1, 0] with hq
  set u : E := !₂[-t, 1, 1] with hu
  set x : E := !₂[-t, 1, -(t ^ 2 + 1)] with hx
  have mp : Mark ⊥ F p := ⟨t_unknown ht 1 0 (by simp [hp]) (Or.inl (by simp [hp])), plane ![0, 0, 1] (fun h => by simpa using congrFun h 2)
    (by simp [hp])⟩
  have mq : Mark ⊥ F q := ⟨t_unknown ht 0 1 (by simp [hq]) (Or.inr (by simp [hq])), plane ![0, 0, 1] (fun h => by simpa using congrFun h 2)
    (by simp [hq])⟩
  have mu : Mark ⊥ F u := ⟨t_unknown ht 0 1 (by simp [hu]) (Or.inr (by simp [hu])), plane ![0, 1, -1] (fun h => by simpa using congrFun h 1)
    (by simp [hu])⟩
  have ux : Unknown ⊥ F x := t_unknown ht 0 1 (by simp [hx]) (Or.inr (by simp [hx]))
  refine ⟨x, u, p, p, p, q, ux, mu, mp, mp, mp, mq, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨w ![0, 0, 1] 0, rat_ray _ (fun h => by simpa using congrFun h 2), ?_, ?_⟩,
    fun n => no_degree ht (p := p) (i := 1) (j := 0) (by simp) (by simp [hp]) n⟩ <;> rw [dot] <;> simp [w, hp, hq, hu, hx] <;> ring

/-! ### The projections in 072h, section 1

A ray `b` leaves one group and meets the ray `a'` of the next plane, with normal `n`; the slot changes there, so the ray that leaves is at a right
angle to `a'`. -/

/-- The ray that leaves the next group is the orthogonal projection of the ray that leaves the present one. -/
theorem outgoing_projection {n b a' : E} (h1 : ⟪b, a'⟫_ℝ = 0) (h2 : ⟪n, a'⟫_ℝ = 0) : ⟪b - (⟪n, b⟫_ℝ / ⟪n, n⟫_ℝ) • n, a'⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, h1, h2]; ring

/-- For the rays that enter this is false: `a = (1,1,0)` with mate `b = (1,-1,0)`, `n = (1,0,1)`, `a' = (1,1,-1)`. -/
theorem incoming_not_projection : ∃ a b n a' : E, ⟪a, b⟫_ℝ = 0 ∧ ⟪b, a'⟫_ℝ = 0 ∧ ⟪n, a'⟫_ℝ = 0 ∧ ⟪n, a⟫_ℝ ≠ 0 ∧ ⟪n, b⟫_ℝ ≠ 0 ∧ a' ≠ 0 ∧
    Differ a' (a - (⟪n, a⟫_ℝ / ⟪n, n⟫_ℝ) • n) := by
  refine ⟨!₂[1, 1, 0], !₂[1, -1, 0], !₂[1, 0, 1], !₂[1, 1, -1], ?_, ?_, ?_, ?_, ?_, fun h => ?_, fun r h => ?_⟩
  · rw [dot]; simp
  · rw [dot]; simp
  · rw [dot]; simp
  · rw [dot]; simp
  · rw [dot]; simp
  · simpa using congrArg (fun p : E => p 0) h
  · have h0 := congrArg (fun p : E => p 0) h
    have h1 := congrArg (fun p : E => p 1) h
    simp [dot] at h0 h1
    rw [← h1] at h0; norm_num at h0

end LinkedWings.Examples
