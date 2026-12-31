import LinearRelations.Walk

/-! # Without a quadratic equation a component moves, and two rays collide (049h, section 2) -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace LinearRelations

variable {V : Type} {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {u : ℝ} {x : V → E}

/-- The determinant of three vectors at right angles, none of them 0, is not 0. -/
theorem det_ne {p q r : E} (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (pq : ⟪p, q⟫_ℝ = 0) (pr : ⟪p, r⟫_ℝ = 0)
    (qr : ⟪q, r⟫_ℝ = 0) : RealEmbeddings.det3 p q r ≠ 0 := by
  have h := RealEmbeddings.det3_sq (n := p) (p := q) (r := r) (by rw [real_inner_comm]; exact pq)
    (by rw [real_inner_comm]; exact pr) q0 r0
  have c0 : CosineField.cosSq q r = 0 := by unfold CosineField.cosSq; rw [qr]; simp
  rw [c0, sub_zero, mul_one] at h
  intro h0
  rw [h0] at h
  have := norm_ne_zero_iff.2 p0; have := norm_ne_zero_iff.2 q0; have := norm_ne_zero_iff.2 r0
  have : 0 < ‖p‖ ^ 2 * ‖q‖ ^ 2 * ‖r‖ ^ 2 := by positivity
  rw [← h] at this; norm_num at this

/-- **The cubic determinant.**  Three vectors that depend linearly on `(s,t)` cannot be nonzero and pairwise at right angles
for all `(s,t) ≠ (0,0)`. -/
theorem no_moving_base (a d a' d' a'' d'' : E)
    (h0 : ∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) → s • a + t • d ≠ 0 ∧ s • a' + t • d' ≠ 0 ∧ s • a'' + t • d'' ≠ 0)
    (h1 : ∀ s t : ℝ, ⟪s • a + t • d, s • a' + t • d'⟫_ℝ = 0) (h2 : ∀ s t : ℝ, ⟪s • a + t • d, s • a'' + t • d''⟫_ℝ = 0)
    (h3 : ∀ s t : ℝ, ⟪s • a' + t • d', s • a'' + t • d''⟫_ℝ = 0) : False := by
  let f : ℝ → ℝ := fun θ => RealEmbeddings.det3 (Real.cos θ • a + Real.sin θ • d) (Real.cos θ • a' + Real.sin θ • d')
    (Real.cos θ • a'' + Real.sin θ • d'')
  have ne : ∀ θ, f θ ≠ 0 := fun θ => by
    have : Real.cos θ ≠ 0 ∨ Real.sin θ ≠ 0 := by
      by_contra h
      push Not at h
      have := Real.sin_sq_add_cos_sq θ
      rw [h.1, h.2] at this; norm_num at this
    obtain ⟨p, q, r⟩ := h0 _ _ this
    exact det_ne p q r (h1 _ _) (h2 _ _) (h3 _ _)
  have cont : Continuous f := by
    simp only [f, RealEmbeddings.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop
  have opp : f Real.pi = -f 0 := by
    simp only [f, RealEmbeddings.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.cos_pi, Real.sin_pi, Real.cos_zero,
      Real.sin_zero]
    ring
  rcases lt_or_gt_of_ne (ne 0) with h | h
  · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc Real.pi_pos.le cont.continuousOn (show (0 : ℝ) ∈ Set.Icc (f 0) (f Real.pi) from
      ⟨h.le, by rw [opp]; linarith⟩)
    exact ne θ hθ
  · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' Real.pi_pos.le cont.continuousOn (show (0 : ℝ) ∈ Set.Icc (f Real.pi) (f 0) from
      ⟨by rw [opp]; linarith, h.le⟩)
    exact ne θ hθ

/-- What the proof uses of each ray: it lies in a base and has a third neighbour. -/
def Third (x : V → E) (v : V) : Prop :=
  ∃ p q w, (orthGraph x).Adj v p ∧ (orthGraph x).Adj v q ∧ (orthGraph x).Adj p q ∧ (orthGraph x).Adj v w ∧ w ≠ p ∧ w ≠ q

/-- **A component cannot move freely.**  If all right angles inside `C` hold for every value of the parameter, some two
labels fall together. -/
theorem no_flex (hG : GramIn K b) (hx : ∀ v, x v ≠ 0) (nc : NoCollision x) (hu : u ∉ K) {C : Set V} {A D : V → E}
    (hC : ∀ v ∈ C, ¬IsKRay K b (x v) ∧ Par K b u (x v) (A v) (D v))
    (out : ∀ v ∈ C, ∀ w ∉ C, (orthGraph x).Adj v w → IsKRay K b (x w)) (hne : ∃ v ∈ C, Third x v)
    (edge : ∀ v ∈ C, ∀ w ∈ C, (orthGraph x).Adj v w → ∀ s t : ℝ, ⟪s • A v + t • D v, s • A w + t • D w⟫_ℝ = 0) : False := by
  classical
  have dist : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v := nc x ⟨hx, fun _ _ _ h => h⟩
  let y : ℝ → ℝ → V → E := fun s t v => if v ∈ C then s • A v + t • D v else x v
  have yin : ∀ s t, ∀ v ∈ C, y s t v = s • A v + t • D v := fun s t v h => ite_eq_left h
  have yout : ∀ s t, ∀ v ∉ C, y s t v = x v := fun s t v h => ite_eq_right h
  have cross : ∀ s t, ∀ v ∈ C, ∀ w ∉ C, (orthGraph x).Adj v w → ⟪s • A v + t • D v, x w⟫_ℝ = 0 := fun s t v hv w hw h => by
    obtain ⟨h1, h2⟩ := (hC v hv).2.split hG hu (out v hv w hw h) h.2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]; ring
  have ind : ∀ v ∈ C, Indep (A v) (D v) := fun v hv => (hC v hv).2.indep (hx v) (hC v hv).1
  have ne0 : ∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) → ∀ v ∈ C, s • A v + t • D v ≠ 0 := fun s t hst v hv h => by
    obtain ⟨h1, h2⟩ := ind v hv s t h
    exact hst.elim (fun g => g h1) fun g => g h2
  have asg : ∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) → RealEmbeddings.Assignment x (y s t) := fun s t hst => ⟨fun v => by
      by_cases hv : v ∈ C
      · rw [yin _ _ v hv]; exact ne0 s t hst v hv
      · rw [yout _ _ v hv]; exact hx v,
    fun v w hvw o => by
      by_cases hv : v ∈ C <;> by_cases hw : w ∈ C
      · rw [yin _ _ v hv, yin _ _ w hw]; exact edge v hv w hw ⟨hvw, o⟩ s t
      · rw [yin _ _ v hv, yout _ _ w hw]; exact cross s t v hv w hw ⟨hvw, o⟩
      · rw [yout _ _ v hv, yin _ _ w hw, real_inner_comm]
        exact cross s t w hw v hv ⟨hvw.symm, by rw [real_inner_comm]; exact o⟩
      · rw [yout _ _ v hv, yout _ _ w hw]; exact o⟩
  -- a ray of `C` has at most one neighbour outside `C`
  have one : ∀ v ∈ C, ∀ w ∉ C, ∀ w' ∉ C, (orthGraph x).Adj v w → (orthGraph x).Adj v w' → w = w' := by
    intro v hv w hw w' hw' h h'
    by_contra hne
    exact (hC v hv).1 (kray_of_two hG (hx v) (out v hv w hw h) (out v hv w' hw' h') (dist w w' hne) h.2 h'.2)
  -- the case of a base with exactly one ray `q` outside `C`
  have main : ∀ v ∈ C, ∀ p ∈ C, ∀ q ∉ C, ∀ w, (orthGraph x).Adj v p → (orthGraph x).Adj v q → (orthGraph x).Adj p q →
      (orthGraph x).Adj v w → w ≠ p → w ≠ q → False := by
    intro v hv p hp q hq w vp vq pq vw wp wq
    have hw : w ∈ C := by
      by_contra hw; exact wq (one v hv w hw q hq vw vq)
    obtain ⟨s, t, hst, h0⟩ : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ⟪s • A w + t • D w, x q⟫_ℝ = 0 := by
      by_cases h : ⟪A w, x q⟫_ℝ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simpa using h⟩
      · refine ⟨-⟪D w, x q⟫_ℝ, ⟪A w, x q⟫_ℝ, Or.inr h, ?_⟩
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    have v0 := ne0 s t hst v hv
    have hpar : ∀ r : ℝ, x q ≠ r • (s • A v + t • D v) := fun r h => by
      have h1 := cross s t v hv q hq vq
      have : ⟪x q, x q⟫_ℝ = 0 := by nth_rw 1 [h]; rw [real_inner_smul_left, h1, mul_zero]
      exact hx q (inner_self_eq_zero.1 this)
    obtain ⟨r, hr⟩ := parallel v0 hpar (ne0 s t hst p hp) (by rw [real_inner_comm]; exact edge v hv w hw vw s t) h0
      (by rw [real_inner_comm]; exact edge v hv p hp vp s t) (cross s t p hp q hq pq)
    exact nc _ (asg s t hst) p w wp.symm r (by rw [yin _ _ w hw, yin _ _ p hp]; exact hr)
  obtain ⟨v, hv, p, q, w, vp, vq, pq, vw, wp, wq⟩ := hne
  by_cases hp : p ∈ C <;> by_cases hq : q ∈ C
  · exact no_moving_base (A v) (D v) (A p) (D p) (A q) (D q)
      (fun s t hst => ⟨ne0 s t hst v hv, ne0 s t hst p hp, ne0 s t hst q hq⟩) (edge v hv p hp vp) (edge v hv q hq vq)
      (edge p hp q hq pq)
  · exact main v hv p hp q hq w vp vq pq vw wp wq
  · exact main v hv q hq p hp w vq vp pq.symm vw wq wp
  · exact pq.ne (one v hv p hp q hq vp vq)

/-- A neighbour outside the component is in `S`. -/
theorem component_out {S : Set V} {v₀ v w : V} (hv : v ∈ component x S v₀) (hw : w ∉ component x S v₀)
    (h : (orthGraph x).Adj v w) : w ∈ S := by
  by_contra hs
  obtain ⟨h1, h2, hr⟩ := hv
  exact hw ⟨h1, hs, hr.trans (SimpleGraph.Adj.reachable (show ((orthGraph x).induce Sᶜ).Adj ⟨v, h2⟩ ⟨w, hs⟩ from h))⟩

theorem component_self {S : Set V} {v : V} (hv : v ∉ S) : v ∈ component x S v := ⟨hv, hv, SimpleGraph.Reachable.refl _⟩

theorem component_sub {S : Set V} {v w : V} (hw : w ∈ component x S v) : w ∉ S := hw.2.1

/-- What the two sections give for one component: parameters, and an equation that is not trivial. -/
theorem component_equation (hG : GramIn K b) (hx : ∀ v, x v ≠ 0) (nc : NoCollision x) {v₀ : V} (h₀ : v₀ ∉ kRays K b x)
    (h3 : Third x v₀) (hpl : ∀ v ∈ component x (kRays K b x) v₀, OnKPlane K b (x v)) :
    ∃ u ∉ K, ∃ A D : V → E, (∀ v ∈ component x (kRays K b x) v₀, Par K b u (x v) (A v) (D v) ∧
      ∀ (y : V → E) (s t : ℝ), (∀ v, y v ≠ 0) →
        (∀ v ∈ component x (kRays K b x) v₀, ∀ n, IsKRay K b n → ⟪n, x v⟫_ℝ = 0 → ⟪n, y v⟫_ℝ = 0) →
        (∀ v ∈ component x (kRays K b x) v₀, ∀ w ∈ component x (kRays K b x) v₀, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0) →
        (∃ r : ℝ, y v₀ = r • (s • A v₀ + t • D v₀)) → ∃ r : ℝ, y v = r • (s • A v + t • D v)) ∧
      ∃ v ∈ component x (kRays K b x) v₀, ∃ w ∈ component x (kRays K b x) v₀, (orthGraph x).Adj v w ∧
        ¬(⟪A v, A w⟫_ℝ = 0 ∧ ⟪A v, D w⟫_ℝ + ⟪D v, A w⟫_ℝ = 0 ∧ ⟪D v, D w⟫_ℝ = 0) := by
  classical
  have mem := component_self (x := x) h₀
  obtain ⟨u, hu, a₀, d₀, hp⟩ := exists_par hG (hx v₀) h₀ (hpl _ mem)
  have H := component_par hG hx (S := kRays K b x) (fun v h => h) hpl hp
  -- keep `a₀`, `d₀` at `v₀`
  have H' : ∀ v, ∃ a d, v ∈ component x (kRays K b x) v₀ → Par K b u (x v) a d ∧ (v = v₀ → a = a₀ ∧ d = d₀) ∧
      ∀ (y : V → E) (s t : ℝ), (∀ v, y v ≠ 0) →
        (∀ v ∈ component x (kRays K b x) v₀, ∀ n, IsKRay K b n → ⟪n, x v⟫_ℝ = 0 → ⟪n, y v⟫_ℝ = 0) →
        (∀ v ∈ component x (kRays K b x) v₀, ∀ w ∈ component x (kRays K b x) v₀, (orthGraph x).Adj v w → ⟪y v, y w⟫_ℝ = 0) →
        (∃ r : ℝ, y v₀ = r • (s • a₀ + t • d₀)) → ∃ r : ℝ, y v = r • (s • a + t • d) := by
    intro v
    by_cases hv : v ∈ component x (kRays K b x) v₀
    · by_cases e : v = v₀
      · subst e; exact ⟨a₀, d₀, fun _ => ⟨hp, fun _ => ⟨rfl, rfl⟩, fun y s t _ _ _ h => h⟩⟩
      · obtain ⟨a, d, h1, h2⟩ := H v hv
        exact ⟨a, d, fun _ => ⟨h1, fun h => absurd h e, h2⟩⟩
    · exact ⟨0, 0, fun h => absurd h hv⟩
  choose A D hAD using H'
  obtain ⟨hA, hD⟩ := (hAD v₀ mem).2.1 rfl
  refine ⟨u, hu, A, D, fun v hv => ⟨(hAD v hv).1, ?_⟩, ?_⟩
  · rw [hA, hD]; exact (hAD v hv).2.2
  · by_contra hcon
    push Not at hcon
    refine no_flex hG hx nc hu (C := component x (kRays K b x) v₀) (A := A) (D := D)
      (fun v hv => ⟨component_sub (S := kRays K b x) hv, (hAD v hv).1⟩) (fun v hv w hw h => component_out (S := kRays K b x) hv hw h) ⟨v₀, mem, h3⟩ ?_
    intro v hv w hw h s t
    by_contra hne
    refine hne ?_
    have := hcon v hv w hw h
    obtain ⟨h1, h2, h3⟩ : ⟪A v, A w⟫_ℝ = 0 ∧ ⟪A v, D w⟫_ℝ + ⟪D v, A w⟫_ℝ = 0 ∧ ⟪D v, D w⟫_ℝ = 0 := by tauto
    rw [pair_expand, h1, h2, h3]; ring

/-- The equation of an edge at the given placement. -/
theorem edge_equation {p q a d a' d' : E} (h : Par K b u p a d) (h' : Par K b u q a' d') (o : ⟪p, q⟫_ℝ = 0) :
    ⟪a, a'⟫_ℝ + (⟪a, d'⟫_ℝ + ⟪d, a'⟫_ℝ) * u + ⟪d, d'⟫_ℝ * u ^ 2 = 0 := by
  obtain ⟨-, -, c, hc, rfl⟩ := h
  obtain ⟨-, -, c', hc', rfl⟩ := h'
  rw [real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right hc, or_iff_right hc'] at o
  have := pair_expand a d a' d' 1 u
  rw [one_smul, one_smul, o] at this
  linarith

/-- **Theorem of 049h for one component.**  Every ray of the component has the projective field `K(√D)`, one `D` for the whole
component. -/
theorem component_quadratic (hG : GramIn K b) (hx : ∀ v, x v ≠ 0) (nc : NoCollision x) {v₀ : V} (h₀ : v₀ ∉ kRays K b x)
    (h3 : Third x v₀) (hpl : ∀ v ∈ component x (kRays K b x) v₀, OnKPlane K b (x v)) :
    ∃ D ∈ K, 0 < D ∧ √D ∉ K ∧ ∀ v ∈ component x (kRays K b x) v₀, rayField K b (x v) = rootsField K {D} := by
  obtain ⟨u, hu, A, D, hp, v, hv, w, hw, hvw, hn⟩ := component_equation hG hx nc h₀ h3 hpl
  obtain ⟨pv, -⟩ := hp v hv
  obtain ⟨pw, -⟩ := hp w hw
  obtain ⟨d, dK, d0, dn, hd⟩ := quadratic_field (pv.left.inner hG pw.left)
    (K.add_mem (pv.left.inner hG pw.right) (pv.right.inner hG pw.left)) (pv.right.inner hG pw.right) hn hu
    (edge_equation pv pw hvw.2)
  exact ⟨d, dK, d0, dn, fun v hv => by rw [← hd]; exact rayField_par (hp v hv).1 (hx v) (component_sub (S := kRays K b x) hv) hu⟩

end LinearRelations
