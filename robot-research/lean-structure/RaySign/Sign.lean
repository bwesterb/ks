import RaySign.Statement
import LinearRelations.Global

/-! # A continuous sign choice (072e, section 1) -/

open scoped InnerProductSpace
open TriangleRules LinearRelations

namespace RaySign

variable {V : Type} {b : Module.Basis (Fin 3) ℝ E} {x y z w p q r s : E}

/-! ### The determinant -/

theorem det_ne (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : ⟪x, y⟫_ℝ = 0) (xz : ⟪x, z⟫_ℝ = 0) (yz : ∀ c : ℝ, z ≠ c • y) : b.det ![x, y, z] ≠ 0 := by
  have li : LinearIndependent ℝ ![x, y, z] := by
    rw [Fintype.linearIndependent_iff]
    intro g h
    rw [Fin.sum_univ_three] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have h0 : g 0 = 0 := by
      have := congrArg (fun v => ⟪x, v⟫_ℝ) h
      simp only [inner_add_right, real_inner_smul_right, xy, xz, inner_zero_right, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (inner_self_ne_zero.2 x0)
    rw [h0, zero_smul, zero_add] at h
    have h2 : g 2 = 0 := by
      by_contra h2
      refine yz (-(g 2)⁻¹ * g 1) ?_
      have : g 2 • z = -(g 1 • y) := eq_neg_of_add_eq_zero_right h
      rw [mul_smul, neg_smul, ← smul_neg, ← this, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [h2, zero_smul, add_zero] at h
    have h1 : g 1 = 0 := (smul_eq_zero.1 h).resolve_right y0
    intro i; fin_cases i <;> assumption
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  exact ((b.is_basis_iff_det).1 ⟨li, sp⟩).ne_zero

theorem det_smul (c d e : ℝ) (x y z : E) : b.det ![c • x, d • y, e • z] = c * d * e * b.det ![x, y, z] := by
  simp only [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  simp; ring

theorem det_continuous : Continuous fun q : E × E × E => b.det ![q.1, q.2.1, q.2.2] := by
  have h : ∀ i, Continuous fun p : E => b.repr p i := fun i =>
    (LinearMap.continuous_of_finiteDimensional ((Finsupp.lapply i).comp b.repr.toLinearMap))
  have h1 := fun i => (h i).comp (continuous_fst (X := E) (Y := E × E))
  have h2 := fun i => (h i).comp ((continuous_fst (X := E) (Y := E)).comp (continuous_snd (X := E) (Y := E × E)))
  have h3 := fun i => (h i).comp ((continuous_snd (X := E) (Y := E)).comp (continuous_snd (X := E) (Y := E × E)))
  simp only [Function.comp_def] at h1 h2 h3
  simp only [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have a := h1 0; have a' := h1 1; have a'' := h1 2
  have c := h2 0; have c' := h2 1; have c'' := h2 2
  have d := h3 0; have d' := h3 1; have d'' := h3 2
  fun_prop

/-! ### The form `H` -/

/-- **`H` is not 0** when the three neighbours are different rays at right angles to `x`. -/
theorem signForm_ne (h : ThreeNeighbours x y z w) : signForm b x y z w ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (det_ne h.p0 h.q0 h.pq h.pr h.qr) (det_ne h.p0 h.r0 h.pr h.ps h.rs)) (det_ne h.p0 h.s0 h.ps h.pq h.sq))
    (by have := norm_ne_zero_iff.2 h.q0; have := norm_ne_zero_iff.2 h.r0; have := norm_ne_zero_iff.2 h.s0; positivity)

/-- **`H` is homogeneous of degree three in `x` and does not depend on the scales, or the signs, of the neighbours.** -/
theorem signForm_smul (c : ℝ) {d e f : ℝ} (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (x y z w : E) :
    signForm b (c • x) (d • y) (e • z) (f • w) = c ^ 3 * signForm b x y z w := by
  unfold signForm
  rw [det_smul, det_smul, det_smul]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [show c * d * e * b.det ![x, y, z] * (c * e * f * b.det ![x, z, w]) * (c * f * d * b.det ![x, w, y]) =
    (d ^ 2 * e ^ 2 * f ^ 2) * (c ^ 3 * (b.det ![x, y, z] * b.det ![x, z, w] * b.det ![x, w, y])) by ring,
    show d ^ 2 * ‖y‖ ^ 2 * (e ^ 2 * ‖z‖ ^ 2) * (f ^ 2 * ‖w‖ ^ 2) = (d ^ 2 * e ^ 2 * f ^ 2) * (‖y‖ ^ 2 * ‖z‖ ^ 2 * ‖w‖ ^ 2) by ring,
    mul_div_mul_left _ _ (by positivity), mul_div_assoc]

/-- The configurations of four rays. -/
def fans : Set (E × E × E × E) := {q | ThreeNeighbours q.1 q.2.1 q.2.2.1 q.2.2.2}

theorem signForm_continuousOn : ContinuousOn (fun q : E × E × E × E => signForm b q.1 q.2.1 q.2.2.1 q.2.2.2) fans := by
  have D := det_continuous (b := b)
  unfold signForm
  refine ContinuousOn.div (Continuous.continuousOn ?_) (by fun_prop) fun q h => ?_
  · have h1 := D.comp (show Continuous fun q : E × E × E × E => (q.1, q.2.1, q.2.2.1) by fun_prop)
    have h2 := D.comp (show Continuous fun q : E × E × E × E => (q.1, q.2.2.1, q.2.2.2) by fun_prop)
    have h3 := D.comp (show Continuous fun q : E × E × E × E => (q.1, q.2.2.2, q.2.1) by fun_prop)
    exact (h1.mul h2).mul h3
  · have := norm_ne_zero_iff.2 h.q0; have := norm_ne_zero_iff.2 h.r0; have := norm_ne_zero_iff.2 h.s0; positivity

/-! ### The choice -/

theorem ThreeNeighbours.smul (h : ThreeNeighbours x y z w) {c d e f : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    ThreeNeighbours (c • x) (d • y) (e • z) (f • w) := by
  have ap : ∀ {p q : E} {d e : ℝ}, e ≠ 0 → (∀ c : ℝ, q ≠ c • p) → ∀ c : ℝ, e • q ≠ c • d • p := fun {p q d e} he h c hh =>
    h (e⁻¹ * (c * d)) (by rw [mul_smul, mul_smul, ← hh, smul_smul, inv_mul_cancel₀ he, one_smul])
  refine ⟨smul_ne_zero hc h.p0, smul_ne_zero hd h.q0, smul_ne_zero he h.r0, smul_ne_zero hf h.s0, ?_, ?_, ?_, ap he h.qr, ap hf h.rs, ap hd h.sq⟩ <;>
    simp [real_inner_smul_left, real_inner_smul_right, h.pq, h.pr, h.ps]

/-- **The unit representative with `H > 0`**: it is a unit vector on the line of `x` with `H > 0`. -/
theorem orient_spec (h : ThreeNeighbours x y z w) : ‖orient b x y z w‖ = 1 ∧ (∃ c : ℝ, c ≠ 0 ∧ orient b x y z w = c • x) ∧
    0 < signForm b (orient b x y z w) y z w := by
  have n := norm_ne_zero_iff.2 h.p0
  have H := signForm_ne (b := b) h
  have e : signForm b (orient b x y z w) y z w = ((SignType.sign (signForm b x y z w) : ℝ) * ‖x‖⁻¹) ^ 3 * signForm b x y z w := by
    have := signForm_smul (b := b) ((SignType.sign (signForm b x y z w) : ℝ) * ‖x‖⁻¹) one_ne_zero one_ne_zero one_ne_zero x y z w
    simp only [one_smul] at this
    rw [← this, orient]
  have np : 0 < ‖x‖⁻¹ := by positivity
  rcases lt_or_gt_of_ne H with H | H
  · rw [e, orient]
    simp only [sign_neg H, SignType.coe_neg_one]
    refine ⟨?_, ⟨_, by simpa using h.p0, rfl⟩, ?_⟩
    · rw [norm_smul]; simp [n]
    · have : 0 < ‖x‖⁻¹ ^ 3 := by positivity
      nlinarith
  · rw [e, orient]
    simp only [sign_pos H, SignType.coe_one, one_mul]
    refine ⟨?_, ⟨_, by simpa using h.p0, rfl⟩, by positivity⟩
    rw [norm_smul]; simp [n]

/-- **Exactly one** unit vector on the line of `x` has `H > 0`. -/
theorem orient_unique (h : ThreeNeighbours x y z w) {p : E} (hp : ‖p‖ = 1) {c : ℝ} (hc : p = c • x) (H : 0 < signForm b p y z w) :
    p = orient b x y z w := by
  obtain ⟨n, ⟨d, d0, hd⟩, H'⟩ := orient_spec (b := b) h
  have hp' : p = (c / d) • orient b x y z w := by rw [hd, hc, smul_smul, div_mul_cancel₀ _ d0]
  have e := signForm_smul (b := b) (c / d) one_ne_zero one_ne_zero one_ne_zero (orient b x y z w) y z w
  simp only [one_smul] at e
  rw [hp', e] at H
  have pos : 0 < c / d := by
    have : 0 < (c / d) ^ 3 := pos_of_mul_pos_left H H'.le
    exact (Odd.pow_pos_iff (by decide)).1 this
  have : |c / d| = 1 := by
    have := congrArg norm hp'
    rw [hp, norm_smul, n, mul_one] at this
    exact this.symm
  rw [abs_of_pos pos] at this
  rw [hp', this, one_smul]

/-- The choice **depends only on the four rays**, not on the vectors: no orientation is needed. -/
theorem orient_smul (h : ThreeNeighbours x y z w) {c d e f : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    orient b (c • x) (d • y) (e • z) (f • w) = orient b x y z w := by
  obtain ⟨n, ⟨k, -, hk⟩, H⟩ := orient_spec (b := b) (h.smul hc hd he hf)
  refine orient_unique (c := k * c) h n (by rw [mul_smul, hk]) ?_
  have e := signForm_smul (b := b) 1 hd he hf (orient b (c • x) (d • y) (e • z) (f • w)) y z w
  rw [one_smul, one_pow, one_mul] at e
  rwa [← e]

/-- **The choice is continuous** in the four labelled rays. -/
theorem orient_continuousOn : ContinuousOn (fun q : E × E × E × E => orient b q.1 q.2.1 q.2.2.1 q.2.2.2) fans := by
  have hs := signForm_continuousOn (b := b)
  have h1 : ContinuousOn (fun q : E × E × E × E => signForm b q.1 q.2.1 q.2.2.1 q.2.2.2 / |signForm b q.1 q.2.1 q.2.2.1 q.2.2.2|) fans :=
    hs.div hs.abs fun q h => abs_ne_zero.2 (signForm_ne h)
  have h2 : ContinuousOn (fun q : E × E × E × E => ‖q.1‖⁻¹) fans := ContinuousOn.inv₀ (by fun_prop) fun q h => norm_ne_zero_iff.2 h.p0
  refine ((h1.mul h2).smul continuousOn_fst).congr fun q h => ?_
  have H := signForm_ne (b := b) h
  simp only [orient, Pi.mul_apply]
  congr 2
  rcases lt_or_gt_of_ne H with H | H
  · show _ = signForm b q.1 q.2.1 q.2.2.1 q.2.2.2 / |signForm b q.1 q.2.1 q.2.2.1 q.2.2.2|
    rw [sign_neg H, abs_of_neg H, div_neg, div_self H.ne]; rfl
  · show _ = signForm b q.1 q.2.1 q.2.2.1 q.2.2.2 / |signForm b q.1 q.2.1 q.2.2.1 q.2.2.2|
    rw [sign_pos H, abs_of_pos H, div_self H.ne']; rfl

/-! ### No reversal -/

theorem signForm_along (b : Module.Basis (Fin 3) ℝ E) {J : Set ℝ} {p q r s : ℝ → E} (cp : ContinuousOn p J) (cq : ContinuousOn q J)
    (cr : ContinuousOn r J) (cs : ContinuousOn s J) (h : ∀ t ∈ J, ThreeNeighbours (p t) (q t) (r t) (s t)) :
    ContinuousOn (fun t => signForm b (p t) (q t) (r t) (s t)) J := by
  have cf : ContinuousOn (fun t => (p t, q t, r t, s t)) J := cp.prodMk (cq.prodMk (cr.prodMk cs))
  have mt : Set.MapsTo (fun t => (p t, q t, r t, s t)) J fans := fun t ht => h t ht
  have h1 := signForm_continuousOn (b := b)
  generalize signForm b = F at h1
  exact h1.comp cf mt

theorem pos_factor {J : Set ℝ} (hJ : IsPreconnected J) {g : ℝ → ℝ} (cg : ContinuousOn g J) (ne : ∀ t ∈ J, g t ≠ 0) {t₀ t₁ : ℝ} (h0 : t₀ ∈ J)
    (h1 : t₁ ∈ J) {c : ℝ} (key : g t₁ = c ^ 3 * g t₀) : 0 < c := by
  have pc : IsPreconnected (g '' J) := hJ.image g cg
  have same : 0 < g t₁ * g t₀ := by
    by_contra hc
    have : (0 : ℝ) ∈ g '' J := by
      rcases lt_or_gt_of_ne (ne _ h0) with a | a <;> rcases lt_or_gt_of_ne (ne _ h1) with a' | a'
      · exact absurd (mul_pos_of_neg_of_neg a' a) hc
      · exact pc.Icc_subset ⟨t₀, h0, rfl⟩ ⟨t₁, h1, rfl⟩ ⟨a.le, a'.le⟩
      · exact pc.Icc_subset ⟨t₁, h1, rfl⟩ ⟨t₀, h0, rfl⟩ ⟨a'.le, a.le⟩
      · exact absurd (mul_pos a' a) hc
    obtain ⟨t, ht, e⟩ := this
    exact ne t ht e
  rw [key, mul_assoc] at same
  have : 0 < c ^ 3 := pos_of_mul_pos_left same (mul_self_nonneg _)
  exact (Odd.pow_pos_iff (by decide)).1 this

/-- **No reversal along a closed path of rays.**  Four nonzero vectors move continuously during the times `J`; at all times the last three lie on
different lines at right angles to the first.  If at two times the four *rays* are the same (the vectors may have been reversed), the first vector has
returned with a **positive** factor. -/
theorem no_reversal {J : Set ℝ} (hJ : IsPreconnected J) {p q r s : ℝ → E} (cp : ContinuousOn p J) (cq : ContinuousOn q J) (cr : ContinuousOn r J)
    (cs : ContinuousOn s J) (h : ∀ t ∈ J, ThreeNeighbours (p t) (q t) (r t) (s t)) {t₀ t₁ : ℝ} (h0 : t₀ ∈ J) (h1 : t₁ ∈ J) {c d e f : ℝ}
    (ep : p t₁ = c • p t₀) (eq : q t₁ = d • q t₀) (er : r t₁ = e • r t₀) (es : s t₁ = f • s t₀) : 0 < c := by
  have cg := signForm_along (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis cp cq cr cs h
  have H := h t₁ h1
  have z : ∀ {k : ℝ} {v v' : E}, v' ≠ 0 → v' = k • v → k ≠ 0 := fun hv e hk => hv (by rw [e, hk, zero_smul])
  have key : signForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (p t₁) (q t₁) (r t₁) (s t₁) =
      c ^ 3 * signForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (p t₀) (q t₀) (r t₀) (s t₀) := by
    rw [ep, eq, er, es, signForm_smul c (z H.q0 eq) (z H.r0 er) (z H.s0 es)]
  have ne : ∀ t ∈ J, signForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (p t) (q t) (r t) (s t) ≠ 0 := fun t ht => signForm_ne (h t ht)
  exact pos_factor (g := fun t => signForm (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (p t) (q t) (r t) (s t)) hJ cg ne h0 h1 key

/-! ### Every ray of a critical system -/

/-- A label with a base and a third neighbour has three neighbours. -/
theorem neighbours_of_third {x : V → E} {v : V} (h : Third x v) : ∃ p q w : V, (orthGraph x).Adj v p ∧ (orthGraph x).Adj v q ∧
    (orthGraph x).Adj v w ∧ p ≠ q ∧ q ≠ w ∧ w ≠ p := by
  obtain ⟨p, q, w, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨p, q, w, h1, h2, h4, h3.ne, h6.symm, h5⟩

/-- Three neighbours in the system stay three different rays in every placement without collision. -/
theorem threeNeighbours_of {x y : V → E} (hy : RealEmbeddings.Assignment x y) (nc : ∀ v w, v ≠ w → ∀ r : ℝ, y w ≠ r • y v) {v p q w : V}
    (hp : (orthGraph x).Adj v p) (hq : (orthGraph x).Adj v q) (hw : (orthGraph x).Adj v w) (pq : p ≠ q) (qw : q ≠ w) (wp : w ≠ p) :
    ThreeNeighbours (y v) (y p) (y q) (y w) :=
  ⟨hy.ne_zero v, hy.ne_zero p, hy.ne_zero q, hy.ne_zero w, hy.orth v p hp.1 hp.2, hy.orth v q hq.1 hq.2, hy.orth v w hw.1 hw.2,
    nc p q pq, nc q w qw, nc w p wp⟩

/-- **Every ray-critical system** (in particular a smallest one): along a closed path of placements without collision no ray is reversed. -/
theorem motion_no_reversal [Fintype V] {x : V → E} (hx : OneCut.RayCritical x) {J : Set ℝ} (hJ : IsPreconnected J) {y : ℝ → V → E}
    (hy : OneOffPlanes.Motion x J y) (nc : ∀ t ∈ J, ∀ v w, v ≠ w → ∀ r : ℝ, y t w ≠ r • y t v) {t₀ t₁ : ℝ} (h0 : t₀ ∈ J) (h1 : t₁ ∈ J) {c : V → ℝ}
    (e : ∀ v, y t₁ v = c v • y t₀ v) (v : V) : 0 < c v := by
  obtain ⟨p, q, w, h2, h3, h4, h5, h6, h7⟩ := neighbours_of_third (third_of_critical hx v)
  exact no_reversal hJ (hy.cont v) (hy.cont p) (hy.cont q) (hy.cont w)
    (fun t ht => threeNeighbours_of (hy.placed t ht) (nc t ht) h2 h3 h4 h5 h6 h7) h0 h1 (e v) (e p) (e q) (e w)

/-- In a smallest system no collision has to be excluded: it cannot happen. -/
theorem smallest_no_reversal [Fintype V] {x : V → E} (hx : IsSmallestKS x) {J : Set ℝ} (hJ : IsPreconnected J) {y : ℝ → V → E}
    (hy : OneOffPlanes.Motion x J y) {t₀ t₁ : ℝ} (h0 : t₀ ∈ J) (h1 : t₁ ∈ J) {c : V → ℝ} (e : ∀ v, y t₁ v = c v • y t₀ v) (v : V) : 0 < c v :=
  motion_no_reversal (OneCut.rayCritical_of_smallest hx) hJ hy (fun t ht => noCollision_of_smallest hx _ (hy.placed t ht)) h0 h1 e v

end RaySign
