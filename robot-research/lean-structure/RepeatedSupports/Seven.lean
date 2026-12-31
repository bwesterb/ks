import RepeatedSupports.Conics

/-! # Seven outsiders: at most four placements, each of degree at most four (049zk, sections 2 and 3) -/

open scoped InnerProductSpace IntermediateField
open TriangleRules ThreeSquares LinearRelations FourAngles TwoBaseMatrix Polynomial Module

namespace RepeatedSupports

variable {K : Subfield ℝ} {b : Basis (Fin 3) ℝ E} {p q r s t : E} {y y' : Fin 7 → E}

/-! ### Common perpendiculars -/

/-- Two vectors at a right angle are different rays. -/
theorem diff_of_orth {a c : E} (c0 : c ≠ 0) (h : ⟪a, c⟫_ℝ = 0) : Different a c := fun k e => by
  have : ⟪c, c⟫_ℝ = 0 := by nth_rewrite 1 [e]; rw [real_inner_smul_left, h, mul_zero]
  exact c0 (inner_self_eq_zero.1 this)

/-- A common perpendicular of two rays is determined. -/
theorem determined {a c c' u u' : E} (a0 : a ≠ 0) (d : Different a c) (u0 : u ≠ 0) (c0' : c' ≠ 0) (h1 : ⟪u, a⟫_ℝ = 0) (h2 : ⟪u, c⟫_ℝ = 0)
    (h1' : ⟪u', a⟫_ℝ = 0) (h2' : ⟪u', c'⟫_ℝ = 0) (e : ∃ k : ℝ, c' = k • c) : ∃ k : ℝ, u' = k • u := by
  obtain ⟨k, rfl⟩ := e
  have k0 : k ≠ 0 := by rintro rfl; simp at c0'
  rw [real_inner_smul_right] at h2'
  exact parallel a0 d u0 h1' ((mul_eq_zero.1 h2').resolve_left k0) h1 h2

/-- `p`, `u`, `v`, `q` cannot form a ring of four right angles. -/
theorem no_ring {u v : E} (q0 : q ≠ 0) (u0 : u ≠ 0) (v0 : v ≠ 0) (h1 : Different p v) (h2 : Different q u) (pu : ⟪u, p⟫_ℝ = 0) (qv : ⟪v, q⟫_ℝ = 0)
    (uv : ⟪u, v⟫_ℝ = 0) (p0 : p ≠ 0) : ⟪p, q⟫_ℝ ≠ 0 := fun pq => by
  obtain ⟨k, hk⟩ := parallel p0 h1 q0 pu uv (sw pq) (sw qv)
  exact h2 k hk

/-! ### Case A -/

/-- The conic of the triangle, as a bilinear form. -/
noncomputable def triForm (r t : E) : Form := LinearMap.mk₂ ℝ (fun x y => (⟪r, x⟫_ℝ * ⟪t, y⟫_ℝ + ⟪r, y⟫_ℝ * ⟪t, x⟫_ℝ) - 2 * ⟪r, t⟫_ℝ * ⟪x, y⟫_ℝ)
  (fun x x' y => by simp only [inner_add_left, inner_add_right]; ring) (fun c x y => by simp only [real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring)
  (fun x y y' => by simp only [inner_add_left, inner_add_right]; ring) (fun c x y => by simp only [real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring)

/-- The form `(P_p x) · (P_q y)`, symmetrised, times `2 |p|² |q|²`. -/
noncomputable def projForm (p q : E) : Form := LinearMap.mk₂ ℝ (fun x y => 2 * (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ) * ⟪x, y⟫_ℝ - 2 * ⟪q, q⟫_ℝ * (⟪p, x⟫_ℝ * ⟪p, y⟫_ℝ)
    - 2 * ⟪p, p⟫_ℝ * (⟪q, x⟫_ℝ * ⟪q, y⟫_ℝ) + ⟪p, q⟫_ℝ * (⟪p, x⟫_ℝ * ⟪q, y⟫_ℝ + ⟪p, y⟫_ℝ * ⟪q, x⟫_ℝ))
  (fun x x' y => by simp only [inner_add_left, inner_add_right]; ring) (fun c x y => by simp only [real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring)
  (fun x y y' => by simp only [inner_add_left, inner_add_right]; ring) (fun c x y => by simp only [real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring)

theorem triForm_apply (x y : E) : triForm r t x y = (⟪r, x⟫_ℝ * ⟪t, y⟫_ℝ + ⟪r, y⟫_ℝ * ⟪t, x⟫_ℝ) - 2 * ⟪r, t⟫_ℝ * ⟪x, y⟫_ℝ := rfl
theorem projForm_apply (x y : E) : projForm p q x y = 2 * (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ) * ⟪x, y⟫_ℝ - 2 * ⟪q, q⟫_ℝ * (⟪p, x⟫_ℝ * ⟪p, y⟫_ℝ)
    - 2 * ⟪p, p⟫_ℝ * (⟪q, x⟫_ℝ * ⟪q, y⟫_ℝ) + ⟪p, q⟫_ℝ * (⟪p, x⟫_ℝ * ⟪q, y⟫_ℝ + ⟪p, y⟫_ℝ * ⟪q, x⟫_ℝ) := rfl

theorem triForm_symm (x y : E) : triForm r t x y = triForm r t y x := by rw [triForm_apply, triForm_apply, real_inner_comm x y]; ring
theorem projForm_symm (x y : E) : projForm p q x y = projForm p q y x := by rw [projForm_apply, projForm_apply, real_inner_comm x y]; ring

/-- The conic of a triangle is nonsingular. -/
theorem triForm_nd (r0 : r ≠ 0) (d : Different r t) (rt : ⟪r, t⟫_ℝ ≠ 0) (x : E) (h : ∀ y, triForm r t x y = 0) : x = 0 := by
  have g := gram_pos r0 d
  have h1 := h r; have h2 := h t; have h3 := h x
  rw [triForm_apply] at h1 h2 h3
  rw [real_inner_comm r t, real_inner_comm r x] at h1
  rw [real_inner_comm t x] at h2
  have e1 : ⟪r, x⟫_ℝ * (⟪r, r⟫_ℝ * ⟪t, t⟫_ℝ - ⟪r, t⟫_ℝ ^ 2) = 0 := by linear_combination ⟪r, r⟫_ℝ * h2 + ⟪r, t⟫_ℝ * h1
  have e1 := (mul_eq_zero.1 e1).resolve_right g.ne'
  rw [e1] at h3
  have : ⟪r, t⟫_ℝ * ⟪x, x⟫_ℝ = 0 := by linarith
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left rt)

theorem trace_inner (a c : E) : ∑ i : Fin 3, ⟪a, EuclideanSpace.single i (1 : ℝ)⟫_ℝ * ⟪c, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = ⟪a, c⟫_ℝ := by
  simp only [inner_eq]; simp [Fin.sum_univ_three]

/-- **The two forms are not proportional.**  (Half the trace is an eigenvalue of the first form, with the common normal of `r, t`; it is no
eigenvalue of the second.) -/
theorem not_proportional (p0 : p ≠ 0) (q0 : q ≠ 0) (d : Different p q) (r0 : r ≠ 0) (d' : Different r t) :
    ¬∃ l : ℝ, ∀ x y, projForm p q x y = l * triForm r t x y := by
  rintro ⟨l, h⟩
  have g := gram_pos p0 d
  have P := real_inner_self_pos.2 p0; have Q := real_inner_self_pos.2 q0
  -- the traces
  have tr : 2 * (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ) + 2 * ⟪p, q⟫_ℝ ^ 2 = -(4 * l * ⟪r, t⟫_ℝ) := by
    have k : ∑ i : Fin 3, projForm p q (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        ∑ i : Fin 3, l * triForm r t (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := Finset.sum_congr rfl fun i _ => h _ _
    have t1 := trace_inner p p; have t2 := trace_inner q q; have t3 := trace_inner p q; have t4 := trace_inner r t
    have one : ∀ i : Fin 3, ⟪(EuclideanSpace.single i (1 : ℝ) : E), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := fun i => by simp
    simp only [projForm_apply, triForm_apply, Fin.sum_univ_three, one] at k t1 t2 t3 t4
    linear_combination k + 2 * ⟪q, q⟫_ℝ * t1 + 2 * ⟪p, p⟫_ℝ * t2 - 2 * ⟪p, q⟫_ℝ * t3 + 2 * l * t4
  -- the common normal
  set n := cr r t with hn
  have n0 : n ≠ 0 := cr_ne r0 d'
  have hr : ⟪r, n⟫_ℝ = 0 := sw (cr_l r t)
  have ht : ⟪t, n⟫_ℝ = 0 := sw (cr_r r t)
  have ev : ∀ y, projForm p q n y = (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ + ⟪p, q⟫_ℝ ^ 2) * ⟪n, y⟫_ℝ := fun y => by
    rw [h, triForm_apply, hr, ht]; linear_combination (-⟪n, y⟫_ℝ / 2) * tr
  have h1 := ev p; have h2 := ev q; have h3 := ev n
  rw [projForm_apply] at h1 h2 h3
  rw [real_inner_comm p n, real_inner_comm p q] at h1
  rw [real_inner_comm q n] at h2
  have e1 : ⟪p, p⟫_ℝ * (⟪p, q⟫_ℝ * ⟪q, n⟫_ℝ + ⟪q, q⟫_ℝ * ⟪p, n⟫_ℝ) = 0 := by linear_combination -h1
  have e2 : ⟪q, q⟫_ℝ * (⟪p, q⟫_ℝ * ⟪p, n⟫_ℝ + ⟪p, p⟫_ℝ * ⟪q, n⟫_ℝ) = 0 := by linear_combination -h2
  have e1 := (mul_eq_zero.1 e1).resolve_left P.ne'
  have e2 := (mul_eq_zero.1 e2).resolve_left Q.ne'
  have pn : ⟪p, n⟫_ℝ * (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2) = 0 := by linear_combination ⟪p, p⟫_ℝ * e1 - ⟪p, q⟫_ℝ * e2
  have pn := (mul_eq_zero.1 pn).resolve_right g.ne'
  rw [pn, mul_zero, zero_add] at e2
  have qn := (mul_eq_zero.1 e2).resolve_left P.ne'
  rw [pn, qn] at h3
  have : ⟪n, n⟫_ℝ * (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2) = 0 := by linear_combination h3
  exact mul_ne_zero (inner_self_ne_zero.2 n0) g.ne' this

/-- The projection of `z` along `p`, times `|p|²`. -/
noncomputable def prj (p z : E) : E := ⟪p, p⟫_ℝ • z - ⟪p, z⟫_ℝ • p

theorem prj_p (p z : E) : ⟪prj p z, p⟫_ℝ = 0 := by rw [prj, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm p z]; ring

/-- The third vertex of the chain `p - v - w`, `v ⟂ z`: it is the projection of `z`. -/
theorem prj_line {v w z : E} (p0 : p ≠ 0) (v0 : v ≠ 0) (d : Different p z) (h1 : ⟪v, p⟫_ℝ = 0) (h2 : ⟪v, z⟫_ℝ = 0) (h3 : ⟪w, p⟫_ℝ = 0)
    (h4 : ⟪v, w⟫_ℝ = 0) : ∃ k : ℝ, w = k • prj p z := by
  have n0 : prj p z ≠ 0 := fun h => d (⟪p, z⟫_ℝ / ⟪p, p⟫_ℝ) (by
    have P := (real_inner_self_pos.2 p0).ne'
    have := sub_eq_zero.1 h
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ P, one_smul])
  exact parallel p0 (diff_of_orth v0 (sw h1)) n0 h3 (sw h4) (prj_p p z) (by
    rw [prj, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sw h2, sw h1]; ring)

theorem caseA_eqs (p0 : p ≠ 0) (q0 : q ≠ 0) (h : CaseA p q r t y) : triForm r t (y 6) (y 6) = 0 ∧ projForm p q (y 6) (y 6) = 0 := by
  constructor
  · have c := con_of_base (p := r) (q := t) (f := ![y 6, y 2, y 3]) (all_fin (P := fun a => a ≠ 0) (h.ne 6) (h.ne 2) (h.ne 3))
      (orth_fin (sw h.e26) (sw h.e36) h.e23) (sw h.r2) (sw h.t3)
    rw [con] at c
    simp only [Matrix.cons_val_zero] at c
    rw [triForm_apply]; linear_combination 2 * c
  · obtain ⟨k, hk⟩ := prj_line p0 (h.ne 0) (h.away 6).1 h.p0 h.e06 h.p5 h.e05
    obtain ⟨m, hm⟩ := prj_line q0 (h.ne 1) (h.away 6).2.1 h.q1 h.e16 h.q4 h.e14
    have k0 : k ≠ 0 := by rintro rfl; exact h.ne 5 (by rw [hk, zero_smul])
    have m0 : m ≠ 0 := by rintro rfl; exact h.ne 4 (by rw [hm, zero_smul])
    have e := h.e45
    rw [hk, hm, real_inner_smul_left, real_inner_smul_right] at e
    have e := (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left m0)).resolve_left k0
    simp only [prj, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p q, real_inner_comm p (y 6)] at e
    rw [projForm_apply]; linear_combination 2 * e

/-- Every position is determined by the vertex 6. -/
theorem caseA_determined (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (t0 : t ≠ 0) (h : CaseA p q r t y) (h' : CaseA p q r t y')
    (e : ∃ k : ℝ, y' 6 = k • y 6) : SameLabelled y y' := by
  have e0 := determined p0 (h.away 6).1 (h.ne 0) (h'.ne 6) h.p0 h.e06 h'.p0 h'.e06 e
  have e1 := determined q0 (h.away 6).2.1 (h.ne 1) (h'.ne 6) h.q1 h.e16 h'.q1 h'.e16 e
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact determined r0 (h.away 6).2.2.1 (h.ne 2) (h'.ne 6) h.r2 h.e26 h'.r2 h'.e26 e
  · exact determined t0 (h.away 6).2.2.2 (h.ne 3) (h'.ne 6) h.t3 h.e36 h'.t3 h'.e36 e
  · exact determined q0 (h.away 1).2.1 (h.ne 4) (h'.ne 1) h.q4 (sw h.e14) h'.q4 (sw h'.e14) e1
  · exact determined p0 (h.away 0).1 (h.ne 5) (h'.ne 0) h.p5 (sw h.e05) h'.p5 (sw h'.e05) e0
  · exact e

/-- The supports of case A are not at right angles. -/
theorem caseA_labels (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (t0 : t ≠ 0) (h : CaseA p q r t y) : ⟪p, q⟫_ℝ ≠ 0 ∧ ⟪r, t⟫_ℝ ≠ 0 :=
  ⟨no_ring q0 (h.ne 5) (h.ne 4) (h.away 4).1 (h.away 5).2.1 h.p5 h.q4 (sw h.e45) p0,
    no_ring t0 (h.ne 2) (h.ne 3) (h.away 3).2.2.1 (h.away 2).2.2.2 h.r2 h.t3 h.e23 r0⟩

/-- **Case A: at most four placements.**  Among any five some two agree label by label. -/
theorem caseA_count (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (t0 : t ≠ 0) (pq : Different p q) (rt : Different r t) {y : Fin 5 → Fin 7 → E}
    (h : ∀ n, CaseA p q r t (y n)) : ∃ m n, m ≠ n ∧ SameLabelled (y m) (y n) := by
  by_contra hn
  push Not at hn
  refine not_proportional p0 q0 pq r0 rt (five_points triForm_symm projForm_symm (triForm_nd r0 rt (caseA_labels p0 q0 r0 t0 (h 0)).2)
    (v := fun n => y n 6) (fun n => (h n).ne 6) (fun i j hij k e => hn i j hij (caseA_determined p0 q0 r0 t0 (h i) (h j) ⟨k, e⟩))
    (fun n => (caseA_eqs p0 q0 (h n)).1) fun n => (caseA_eqs p0 q0 (h n)).2)

theorem ray_up {L : IntermediateField K ℝ} {v : E} (h : IsKRay K b v) : IsKRay L.toSubfield b v := ray_mono (le_field L) h

/-- **Case A: every placement has degree at most four**, all seven rays over one field. -/
theorem caseA_degree (hG : GramIn K b) (hp : IsKRay K b p) (hq : IsKRay K b q) (hr : IsKRay K b r) (ht : IsKRay K b t) (pq : Different p q)
    (rt : Different r t) (h : CaseA p q r t y) : DegreeAtMost K b 4 y := by
  obtain ⟨p', kp, p0', c, c0, ep⟩ := hp.vec
  obtain ⟨q', kq, q0', d, d0, eq⟩ := hq.vec
  obtain ⟨r', kr, r0', e, e0, er⟩ := hr.vec
  obtain ⟨t', kt, t0', f, f0, et⟩ := ht.vec
  obtain ⟨e1, e2⟩ := caseA_eqs hp.1 hq.1 h
  have rt0 := (caseA_labels hp.1 hq.1 hr.1 ht.1 h).2
  -- the same forms with vectors over `K`
  have E1 : triForm r' t' (y 6) (y 6) = 0 := by
    rw [er, et, triForm_apply] at e1
    simp only [real_inner_smul_left, real_inner_smul_right] at e1
    refine (mul_eq_zero.1 (?_ : (e * f) * _ = 0)).resolve_left (mul_ne_zero e0 f0)
    rw [triForm_apply]; linear_combination e1
  have E2 : projForm p' q' (y 6) (y 6) = 0 := by
    rw [ep, eq, projForm_apply] at e2
    simp only [real_inner_smul_left, real_inner_smul_right] at e2
    refine (mul_eq_zero.1 (?_ : (c * d) ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 (mul_ne_zero c0 d0))
    rw [projForm_apply]; linear_combination e2
  rw [ep, eq] at pq; rw [er, et] at rt
  rw [er, et, real_inner_smul_left, real_inner_smul_right] at rt0
  have pq' := pq.of_smul c0; have rt' := rt.of_smul e0
  have rt0' : ⟪r', t'⟫_ℝ ≠ 0 := fun h => rt0 (by rw [h]; simp)
  have two := two_mem K
  have B : ∀ i, KVec K b (b i) := basis_vec
  obtain ⟨L, f1, d1, ray⟩ := conic_degree (K := K) (b := b) triForm_symm projForm_symm (triForm_nd r0' rt' rt0')
    (fun i j => by
      rw [triForm_apply]
      exact K.sub_mem (K.add_mem (K.mul_mem (kr.inner hG (B i)) (kt.inner hG (B j))) (K.mul_mem (kr.inner hG (B j)) (kt.inner hG (B i))))
        (K.mul_mem (K.mul_mem two (kr.inner hG kt)) (hG i j)))
    (fun i j => by
      rw [projForm_apply]
      exact K.add_mem (K.sub_mem (K.sub_mem (K.mul_mem (K.mul_mem two (K.mul_mem (kp.inner hG kp) (kq.inner hG kq))) (hG i j))
        (K.mul_mem (K.mul_mem two (kq.inner hG kq)) (K.mul_mem (kp.inner hG (B i)) (kp.inner hG (B j)))))
        (K.mul_mem (K.mul_mem two (kp.inner hG kp)) (K.mul_mem (kq.inner hG (B i)) (kq.inner hG (B j)))))
        (K.mul_mem (kp.inner hG kq) (K.add_mem (K.mul_mem (kp.inner hG (B i)) (kq.inner hG (B j))) (K.mul_mem (kp.inner hG (B j)) (kq.inner hG (B i))))))
    (not_proportional p0' q0' pq' r0' rt') (h.ne 6) E1 E2
  have G := gram_mono (le_field L) hG
  have R0 := kray_of_two G (h.ne 0) (ray_up hp) ray (h.away 6).1 h.p0 h.e06
  have R1 := kray_of_two G (h.ne 1) (ray_up hq) ray (h.away 6).2.1 h.q1 h.e16
  refine ⟨L, f1, d1, fun i => ?_⟩
  fin_cases i
  · exact R0
  · exact R1
  · exact kray_of_two G (h.ne 2) (ray_up hr) ray (h.away 6).2.2.1 h.r2 h.e26
  · exact kray_of_two G (h.ne 3) (ray_up ht) ray (h.away 6).2.2.2 h.t3 h.e36
  · exact kray_of_two G (h.ne 4) (ray_up hq) R1 (h.away 1).2.1 h.q4 (sw h.e14)
  · exact kray_of_two G (h.ne 5) (ray_up hp) R0 (h.away 0).1 h.p5 (sw h.e05)
  · exact ray

/-! ### Case B -/

/-- `(z·z) p - (p·z) z`. -/
noncomputable def usq (p z : E) : E := ⟪z, z⟫_ℝ • p - ⟪p, z⟫_ℝ • z

/-- The binary quartic of case B. -/
noncomputable def quart (p q r z : E) : ℝ := ⟪r, r⟫_ℝ * ⟪usq p z, usq q z⟫_ℝ - ⟪usq p z, r⟫_ℝ * ⟪usq q z, r⟫_ℝ

/-- The quartic in inner products. -/
def quartic (R pq pr qr z p q r : ℝ) : ℝ := R * (z * (z * pq - p * q)) - (z * pr - p * r) * (z * qr - q * r)

theorem quart_eq (z : E) : quart p q r z = quartic ⟪r, r⟫_ℝ ⟪p, q⟫_ℝ ⟪p, r⟫_ℝ ⟪q, r⟫_ℝ ⟪z, z⟫_ℝ ⟪p, z⟫_ℝ ⟪q, z⟫_ℝ ⟪r, z⟫_ℝ := by
  simp only [quart, quartic, usq, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm q z, real_inner_comm r z]
  ring

/-- **The substitution `e + i f`, in real form**: at a point where `z·z = 0` the quartic is `-(p·z)(q·z)(r·z)²`; so a quartic that vanishes for
all real `z = e + T f`, `e, f` orthonormal, has a linear form with both coefficients zero. -/
theorem quartic_zero {R pq pr qr p₁ p₂ q₁ q₂ r₁ r₂ : ℝ}
    (h : ∀ T : ℝ, quartic R pq pr qr (1 + T ^ 2) (p₁ + p₂ * T) (q₁ + q₂ * T) (r₁ + r₂ * T) = 0) :
    (p₁ ^ 2 + p₂ ^ 2) * (q₁ ^ 2 + q₂ ^ 2) * (r₁ ^ 2 + r₂ ^ 2) ^ 2 = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h (-1); have h3 := h 2; have h4 := h (-2)
  simp only [quartic] at h0 h1 h2 h3 h4
  -- real and imaginary part of `(p₁ + i p₂)(q₁ + i q₂)(r₁ + i r₂)²`
  set re := (p₁ * q₁ - p₂ * q₂) * (r₁ ^ 2 - r₂ ^ 2) - (p₁ * q₂ + p₂ * q₁) * (2 * r₁ * r₂) with hre
  set im := (p₁ * q₁ - p₂ * q₂) * (2 * r₁ * r₂) + (p₁ * q₂ + p₂ * q₁) * (r₁ ^ 2 - r₂ ^ 2) with him
  have z1 : re = 0 := by
    rw [hre]; linear_combination (-5 / 2 : ℝ) * h0 + (5 / 6 : ℝ) * h1 + (5 / 6 : ℝ) * h2 - (1 / 12 : ℝ) * h3 - (1 / 12 : ℝ) * h4
  have z2 : im = 0 := by
    rw [him]; linear_combination (-5 / 6 : ℝ) * h1 + (5 / 6 : ℝ) * h2 + (1 / 6 : ℝ) * h3 - (1 / 6 : ℝ) * h4
  have : (p₁ ^ 2 + p₂ ^ 2) * (q₁ ^ 2 + q₂ ^ 2) * (r₁ ^ 2 + r₂ ^ 2) ^ 2 = re ^ 2 + im ^ 2 := by rw [hre, him]; ring
  rw [this, z1, z2]; ring

/-- An orthonormal pair in the plane of `s`. -/
theorem ortho_pair (s0 : s ≠ 0) : ∃ e f : E, ⟪e, e⟫_ℝ = 1 ∧ ⟪f, f⟫_ℝ = 1 ∧ ⟪e, f⟫_ℝ = 0 ∧ ⟪s, e⟫_ℝ = 0 ∧ ⟪s, f⟫_ℝ = 0 ∧
    ∀ a : E, ⟪a, e⟫_ℝ = 0 → ⟪a, f⟫_ℝ = 0 → ∃ k : ℝ, a = k • s := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hG : GramIn ⊤ B := fun _ _ => trivial
  obtain ⟨e, f, -, -, se, sf, i⟩ := exists_plane hG (fun _ => trivial : KVec ⊤ B s) s0
  have e0 : e ≠ 0 := by rintro rfl; exact one_ne_zero (i 1 0 (by simp)).1
  have f0 : cr s e ≠ 0 := cr_ne s0 (diff_of_orth e0 se)
  have o : ⟪nz e, nz (cr s e)⟫_ℝ = 0 := inner_nz_zero (sw (cr_r s e))
  have n1 : nz e ≠ 0 := unit_ne (norm_nz e0)
  have n2 : nz (cr s e) ≠ 0 := unit_ne (norm_nz f0)
  refine ⟨nz e, nz (cr s e), inner_self_one (norm_nz e0), inner_self_one (norm_nz f0), o, perp_nz se, perp_nz (sw (cr_l s e)), fun a h1 h2 => ?_⟩
  exact parallel n1 (diff_of_orth n2 o) s0 h1 h2 (perp_nz se) (perp_nz (sw (cr_l s e)))

/-- **The quartic is not identically zero on the plane of `s`.** -/
theorem quart_ne (s0 : s ≠ 0) (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (sp : Different s p) (sq' : Different s q) (sr : Different s r) :
    ∃ z, ⟪s, z⟫_ℝ = 0 ∧ quart p q r z ≠ 0 := by
  obtain ⟨e, f, ee, ff, ef, se, sf, par⟩ := ortho_pair s0
  by_contra hn
  push Not at hn
  have key := quartic_zero (R := ⟪r, r⟫_ℝ) (pq := ⟪p, q⟫_ℝ) (pr := ⟪p, r⟫_ℝ) (qr := ⟪q, r⟫_ℝ) (p₁ := ⟪p, e⟫_ℝ) (p₂ := ⟪p, f⟫_ℝ) (q₁ := ⟪q, e⟫_ℝ)
    (q₂ := ⟪q, f⟫_ℝ) (r₁ := ⟪r, e⟫_ℝ) (r₂ := ⟪r, f⟫_ℝ) fun T => by
      have := hn (e + T • f) (by rw [inner_add_right, real_inner_smul_right, se, sf]; ring)
      rw [quart_eq] at this
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ee, ff, ef, sw ef] at this
      rw [← this]; congr 1 <;> ring
  have sm : ∀ {a : E}, Different s a → ⟪a, e⟫_ℝ ^ 2 + ⟪a, f⟫_ℝ ^ 2 ≠ 0 := fun {a} d h => by
    have h1 : ⟪a, e⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪a, e⟫_ℝ, sq_nonneg ⟪a, f⟫_ℝ]
    have h2 : ⟪a, f⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪a, e⟫_ℝ, sq_nonneg ⟪a, f⟫_ℝ]
    obtain ⟨k, hk⟩ := par a h1 h2
    exact d k hk
  exact mul_ne_zero (mul_ne_zero (sm sp) (sm sq')) (pow_ne_zero 2 (sm sr)) key

/-- The equation of a placement. -/
theorem caseB_eq (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (h : CaseB p q r s y) : quart p q r (y 6) = 0 := by
  have z0 := h.ne 6
  have ln : ∀ {p v w : E}, p ≠ 0 → v ≠ 0 → Different p (y 6) → ⟪v, p⟫_ℝ = 0 → ⟪v, y 6⟫_ℝ = 0 → ⟪w, y 6⟫_ℝ = 0 → ⟪v, w⟫_ℝ = 0 → w ≠ 0 →
      ∃ k : ℝ, k ≠ 0 ∧ usq p (y 6) = k • w := fun {p v w} p0 v0 d h1 h2 h3 h4 w0 => by
    obtain ⟨k, hk⟩ := parallel z0 (diff_of_orth v0 (sw h2)) w0 (u := usq p (y 6))
      (by rw [usq, inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring)
      (by rw [usq, inner_sub_left, real_inner_smul_left, real_inner_smul_left, sw h1, sw h2]; ring) h3 (sw h4)
    refine ⟨k, ?_, hk⟩
    rintro rfl
    rw [zero_smul, usq] at hk
    have Z := (real_inner_self_pos.2 z0).ne'
    refine (d.symm' p0) (⟪p, y 6⟫_ℝ / ⟪y 6, y 6⟫_ℝ) ?_
    rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 hk, smul_smul, inv_mul_cancel₀ Z, one_smul]
  obtain ⟨k, k0, hu⟩ := ln p0 (h.ne 0) (h.away 6).1 h.p0 h.e06 h.e56 h.e05 (h.ne 5)
  obtain ⟨m, m0, hv⟩ := ln q0 (h.ne 1) (h.away 6).2.1 h.q1 h.e16 h.e46 h.e14 (h.ne 4)
  have c2 := cr_ne r0 (h.away 5).2.2.1
  have c3 := cr_ne r0 (h.away 4).2.2.1
  obtain ⟨a, ha⟩ := parallel r0 (h.away 5).2.2.1 (h.ne 2) (cr_l r (y 5)) (cr_r r (y 5)) h.r2 h.e25
  obtain ⟨c, hc⟩ := parallel r0 (h.away 4).2.2.1 (h.ne 3) (cr_l r (y 4)) (cr_r r (y 4)) h.r3 h.e34
  have e : ⟪cr r (y 5), cr r (y 4)⟫_ℝ = 0 := by rw [ha, hc, real_inner_smul_left, real_inner_smul_right, h.e23]; ring
  rw [inner_cr_cr] at e
  rw [quart, hu, hv]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm r (y 4)]
  linear_combination (k * m) * e

theorem caseB_determined (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (h : CaseB p q r s y) (h' : CaseB p q r s y')
    (e : ∃ k : ℝ, y' 6 = k • y 6) : SameLabelled y y' := by
  have two : ∀ {a a' c c' u u' : E}, a ≠ 0 → Different a c → u ≠ 0 → a' ≠ 0 → c' ≠ 0 → ⟪u, a⟫_ℝ = 0 → ⟪u, c⟫_ℝ = 0 → ⟪u', a'⟫_ℝ = 0 →
      ⟪u', c'⟫_ℝ = 0 → (∃ k : ℝ, a' = k • a) → (∃ k : ℝ, c' = k • c) → ∃ k : ℝ, u' = k • u :=
    fun {a a' c c' u u'} a0 d u0 a0' c0' h1 h2 h3 h4 ⟨k, hk⟩ e => by
      have k0 : k ≠ 0 := by rintro rfl; exact a0' (by rw [hk, zero_smul])
      rw [hk, real_inner_smul_right] at h3
      exact determined a0 d u0 c0' h1 h2 ((mul_eq_zero.1 h3).resolve_left k0) h4 e
  have e0 := determined p0 (h.away 6).1 (h.ne 0) (h'.ne 6) h.p0 h.e06 h'.p0 h'.e06 e
  have e1 := determined q0 (h.away 6).2.1 (h.ne 1) (h'.ne 6) h.q1 h.e16 h'.q1 h'.e16 e
  have e5 := two (h.ne 0) (diff_of_orth (h.ne 6) h.e06) (h.ne 5) (h'.ne 0) (h'.ne 6) (sw h.e05) h.e56 (sw h'.e05) h'.e56 e0 e
  have e4 := two (h.ne 1) (diff_of_orth (h.ne 6) h.e16) (h.ne 4) (h'.ne 1) (h'.ne 6) (sw h.e14) h.e46 (sw h'.e14) h'.e46 e1 e
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact determined r0 (h.away 5).2.2.1 (h.ne 2) (h'.ne 5) h.r2 h.e25 h'.r2 h'.e25 e5
  · exact determined r0 (h.away 4).2.2.1 (h.ne 3) (h'.ne 4) h.r3 h.e34 h'.r3 h'.e34 e4
  · exact e4
  · exact e5
  · exact e

/-- The quartic along `u e + f`, as a polynomial over a field. -/
theorem quart_poly (hG : GramIn K b) (kp : KVec K b p) (kq : KVec K b q) (kr : KVec K b r) {e f : E} (ke : KVec K b e) (kf : KVec K b f) :
    ∃ P : K[X], P.natDegree ≤ 4 ∧ ∀ T : ℝ, aeval T P = quart p q r (T • e + f) := by
  obtain ⟨R, hR⟩ : ∃ c : K, (c : ℝ) = ⟪r, r⟫_ℝ := ⟨⟨_, kr.inner hG kr⟩, rfl⟩
  obtain ⟨pq, hpq⟩ : ∃ c : K, (c : ℝ) = ⟪p, q⟫_ℝ := ⟨⟨_, kp.inner hG kq⟩, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ c : K, (c : ℝ) = ⟪p, r⟫_ℝ := ⟨⟨_, kp.inner hG kr⟩, rfl⟩
  obtain ⟨qr, hqr⟩ : ∃ c : K, (c : ℝ) = ⟪q, r⟫_ℝ := ⟨⟨_, kq.inner hG kr⟩, rfl⟩
  obtain ⟨ee, hee⟩ : ∃ c : K, (c : ℝ) = ⟪e, e⟫_ℝ := ⟨⟨_, ke.inner hG ke⟩, rfl⟩
  obtain ⟨ef, hef⟩ : ∃ c : K, (c : ℝ) = ⟪e, f⟫_ℝ := ⟨⟨_, ke.inner hG kf⟩, rfl⟩
  obtain ⟨ff, hff⟩ : ∃ c : K, (c : ℝ) = ⟪f, f⟫_ℝ := ⟨⟨_, kf.inner hG kf⟩, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ c : K, (c : ℝ) = ⟪p, e⟫_ℝ := ⟨⟨_, kp.inner hG ke⟩, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ c : K, (c : ℝ) = ⟪p, f⟫_ℝ := ⟨⟨_, kp.inner hG kf⟩, rfl⟩
  obtain ⟨q₁, hq₁⟩ : ∃ c : K, (c : ℝ) = ⟪q, e⟫_ℝ := ⟨⟨_, kq.inner hG ke⟩, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ c : K, (c : ℝ) = ⟪q, f⟫_ℝ := ⟨⟨_, kq.inner hG kf⟩, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ c : K, (c : ℝ) = ⟪r, e⟫_ℝ := ⟨⟨_, kr.inner hG ke⟩, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ c : K, (c : ℝ) = ⟪r, f⟫_ℝ := ⟨⟨_, kr.inner hG kf⟩, rfl⟩
  let Z : K[X] := C ee * X ^ 2 + C (2 * ef) * X + C ff
  let P : K[X] := C p₁ * X + C p₂
  let Q : K[X] := C q₁ * X + C q₂
  let S : K[X] := C r₁ * X + C r₂
  refine ⟨C R * (Z * (Z * C pq - P * Q)) - (Z * C pr - P * S) * (Z * C qr - Q * S), by simp only [Z, P, Q, S]; compute_degree, fun T => ?_⟩
  rw [quart_eq]
  have zz : ⟪T • e + f, T • e + f⟫_ℝ = ee * T ^ 2 + 2 * ef * T + ff := by
    rw [hee, hef, hff]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e f]; ring
  have li : ∀ a : E, ⟪a, T • e + f⟫_ℝ = ⟪a, e⟫_ℝ * T + ⟪a, f⟫_ℝ := fun a => by rw [inner_add_right, real_inner_smul_right]; ring
  rw [zz, li, li, li, ← hR, ← hpq, ← hpr, ← hqr, ← hp₁, ← hp₂, ← hq₁, ← hq₂, ← hr₁, ← hr₂]
  simp only [Z, P, Q, S, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, quartic]; rfl

theorem quart_smul (c : ℝ) (z : E) : quart p q r (c • z) = c ^ 4 * quart p q r z := by
  rw [quart_eq, quart_eq]; simp only [quartic, real_inner_smul_left, real_inner_smul_right]; ring

/-- The polynomial is not zero, if the quartic is not zero on the plane. -/
theorem poly_ne {P : K[X]} {e f z : E} (hP : ∀ T : ℝ, aeval T P = quart p q r (T • e + f)) {a c : ℝ} (hz : z = a • e + c • f) (h : quart p q r z ≠ 0) :
    P ≠ 0 := by
  rintro rfl
  have h0 : ∀ T : ℝ, quart p q r (T • e + f) = 0 := fun T => by rw [← hP, map_zero]
  have cont : Continuous fun c : ℝ => quart p q r (a • e + c • f) := by
    simp only [quart_eq, quartic]; fun_prop
  have eq : (fun c : ℝ => quart p q r (a • e + c • f)) = fun _ => 0 := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) cont continuous_const fun c hc => ?_
    have c0 : c ≠ 0 := hc
    show quart p q r (a • e + c • f) = 0
    rw [show a • e + c • f = c • ((a / c) • e + f) by rw [smul_add, smul_smul, mul_div_cancel₀ _ c0], quart_smul, h0, mul_zero]
  exact h (by rw [hz]; exact congrFun eq c)

/-- **Case B: at most four placements.** -/
theorem caseB_count (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (s0 : s ≠ 0) (sp : Different s p) (sq' : Different s q) (sr : Different s r)
    {y : Fin 5 → Fin 7 → E} (h : ∀ n, CaseB p q r s (y n)) : ∃ m n, m ≠ n ∧ SameLabelled (y m) (y n) := by
  by_contra hn
  push Not at hn
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hG : GramIn ⊤ B := fun _ _ => trivial
  have kv : ∀ v : E, KVec ⊤ B v := fun v i => trivial
  -- an axis where the quartic does not vanish
  obtain ⟨e, se, he⟩ := quart_ne s0 p0 q0 r0 sp sq' sr
  have e0 : e ≠ 0 := by rintro rfl; exact he (by rw [quart_eq]; simp [quartic])
  have f0 : cr s e ≠ 0 := cr_ne s0 (diff_of_orth e0 se)
  have sf : ⟪s, cr s e⟫_ℝ = 0 := sw (cr_l s e)
  have ind : Indep e (cr s e) := fun a c hac => indep e0 (diff_of_orth f0 (sw (cr_r s e))) hac
  obtain ⟨P, P4, hP⟩ := quart_poly hG (kv p) (kv q) (kv r) (kv e) (kv (cr s e))
  have P0 := poly_ne hP (z := e) (a := 1) (c := 0) (by simp) he
  have co : ∀ n, ∃ T c : ℝ, c ≠ 0 ∧ y n 6 = c • (T • e + cr s e) := fun n => by
    obtain ⟨a, c, hac⟩ := span_plane s0 se sf ind (sw (h n).s6)
    have c0 : c ≠ 0 := by
      rintro rfl
      have a0 : a ≠ 0 := by rintro rfl; exact (h n).ne 6 (by rw [hac]; simp)
      have := caseB_eq p0 q0 r0 (h n)
      rw [hac, zero_smul, add_zero, quart_smul] at this
      exact mul_ne_zero (pow_ne_zero 4 a0) he this
    exact ⟨a / c, c, c0, by rw [hac, smul_add, smul_smul, mul_div_cancel₀ _ c0]⟩
  choose T c c0 hT using co
  have inj : Function.Injective T := fun i j hij => by
    by_contra ne
    refine hn i j ne (caseB_determined p0 q0 r0 (h i) (h j) ⟨c j * (c i)⁻¹, ?_⟩)
    rw [hT j, hT i, ← hij, smul_smul, mul_assoc, inv_mul_cancel₀ (c0 i), mul_one]
  have z : ∀ n, (P.map (algebraMap _ ℝ)).eval (T n) = 0 := fun n => by
    rw [eval_map_algebraMap, hP]
    have := caseB_eq p0 q0 r0 (h n)
    rw [hT, quart_smul] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 4 (c0 n))
  have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P.map (algebraMap _ ℝ)) inj z (by
    rw [natDegree_map, Fintype.card_fin]; omega)
  exact (Polynomial.map_ne_zero_iff (algebraMap (⊤ : Subfield ℝ) ℝ).injective).2 P0 this

/-- **Case B: every placement has degree at most four**, all seven rays over one field. -/
theorem caseB_degree (hG : GramIn K b) (hp : IsKRay K b p) (hq : IsKRay K b q) (hr : IsKRay K b r) (hs : IsKRay K b s) (sp : Different s p)
    (sq' : Different s q) (sr : Different s r) (h : CaseB p q r s y) : DegreeAtMost K b 4 y := by
  obtain ⟨p', kp, p0', c₁, c1, ep⟩ := hp.vec
  obtain ⟨q', kq, q0', c₂, c2, eq⟩ := hq.vec
  obtain ⟨r', kr, r0', c₃, c3, er⟩ := hr.vec
  obtain ⟨s', ks, s0', c₄, c4, es⟩ := hs.vec
  have E := caseB_eq hp.1 hq.1 hr.1 h
  have E' : quart p' q' r' (y 6) = 0 := by
    rw [quart_eq, ep, eq, er] at E
    simp only [quartic, real_inner_smul_left, real_inner_smul_right] at E
    refine (mul_eq_zero.1 (?_ : (c₁ * c₂ * c₃ ^ 2) * _ = 0)).resolve_left (mul_ne_zero (mul_ne_zero c1 c2) (pow_ne_zero 2 c3))
    rw [quart_eq]; simp only [quartic]; linear_combination E
  rw [es, ep] at sp; rw [es, eq] at sq'; rw [es, er] at sr
  have sz : ⟪s', y 6⟫_ℝ = 0 := by
    have := sw h.s6; rw [es, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left c4
  obtain ⟨e, f, ke, kf, se, sf, ind⟩ := exists_plane hG ks s0'
  obtain ⟨z, sz', hz⟩ := quart_ne s0' p0' q0' r0' (sp.of_smul c4) (sq'.of_smul c4) (sr.of_smul c4)
  obtain ⟨a, c, hac⟩ := span_plane s0' se sf ind sz'
  obtain ⟨P, P4, hP⟩ := quart_poly hG kp kq kr ke kf
  have P0 := poly_ne hP hac hz
  obtain ⟨L, f1, d1, ray⟩ : ∃ L : IntermediateField K ℝ, FiniteDimensional K L ∧ finrank K L ≤ 4 ∧ IsKRay L.toSubfield b (y 6) := by
    obtain ⟨a, c, hac⟩ := span_plane s0' se sf ind sz
    by_cases hc : c = 0
    · obtain ⟨f1, d1⟩ := degree_adjoin P0 P4 (x := 0) |> fun H => by
        exact degree_adjoin (F := K) (P := X) X_ne_zero (n := 4) (by rw [natDegree_X]; norm_num) (x := 0) (by simp)
      exact ⟨_, f1, d1, isKRay_iff.2 ⟨h.ne 6, e, vec_mono (le_field _) ke, a, by rw [hac, hc]; simp⟩⟩
    · have hy : y 6 = c • ((a / c) • e + f) := by rw [hac, smul_add, smul_smul, mul_div_cancel₀ _ hc]
      obtain ⟨f1, d1⟩ := degree_adjoin P0 P4 (x := a / c) (by
        rw [hP]; rw [hy, quart_smul] at E'; exact (mul_eq_zero.1 E').resolve_left (pow_ne_zero 4 hc))
      exact ⟨_, f1, d1, isKRay_iff.2 ⟨h.ne 6, _, ((vec_mono (le_field _) ke).smul (IntermediateField.mem_adjoin_simple_self K (a / c))).add
        (vec_mono (le_field _) kf), c, hy⟩⟩
  have G := gram_mono (le_field L) hG
  have R0 := kray_of_two G (h.ne 0) (ray_up hp) ray (h.away 6).1 h.p0 h.e06
  have R1 := kray_of_two G (h.ne 1) (ray_up hq) ray (h.away 6).2.1 h.q1 h.e16
  have R5 := kray_of_two G (h.ne 5) R0 ray (diff_of_orth (h.ne 6) h.e06) (sw h.e05) h.e56
  have R4 := kray_of_two G (h.ne 4) R1 ray (diff_of_orth (h.ne 6) h.e16) (sw h.e14) h.e46
  refine ⟨L, f1, d1, fun i => ?_⟩
  fin_cases i
  · exact R0
  · exact R1
  · exact kray_of_two G (h.ne 2) (ray_up hr) R5 (h.away 5).2.2.1 h.r2 h.e25
  · exact kray_of_two G (h.ne 3) (ray_up hr) R4 (h.away 4).2.2.1 h.r3 h.e34
  · exact R4
  · exact R5
  · exact ray

end RepeatedSupports
