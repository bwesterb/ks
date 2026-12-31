import FourAngles.Quartic
import FourAngles.Angle

/-! # Isolated and other placements over a field (057zzr, section 3) -/

open scoped InnerProductSpace Topology
open TriangleRules ThreeSquares LinearRelations Polynomial Filter

namespace FourAngles

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {p q s t : E} {F G F' G' : Fin 3 → E}

/-! ### Scaling `p, q, s, t` -/

theorem placement_scale {a₁ a₂ a₃ a₄ : ℝ} (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (h3 : a₃ ≠ 0) (h4 : a₄ ≠ 0) :
    Placement (a₁ • p) (a₂ • q) (a₃ • s) (a₄ • t) F G ↔ Placement p q s t F G := by
  constructor <;> rintro ⟨B, u1, u2⟩
  · refine ⟨?_, u1, u2⟩
    have := B.scale a₁⁻¹ a₂⁻¹ a₃⁻¹ a₄⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, inv_mul_cancel₀ h3, inv_mul_cancel₀ h4, one_smul] using this
  · exact ⟨B.scale a₁ a₂ a₃ a₄, u1, u2⟩

theorem Different.of_smul {x y : E} {a c : ℝ} (a0 : a ≠ 0) (h : Different (a • x) (c • y)) : Different x y := fun r e =>
  h (c * r * a⁻¹) (by rw [e, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ a0, mul_one])

theorem Different.of_smul' {x y : E} {a : ℝ} (a0 : a ≠ 0) (h : Different (a • x) y) : Different x y := fun r e =>
  h (r * a⁻¹) (by rw [e, smul_smul, mul_assoc, inv_mul_cancel₀ a0, mul_one])

/-- `K`-rays may be replaced by vectors over `K`. -/
theorem reduce (hp : IsKRay K b p) (hq : IsKRay K b q) (hs : IsKRay K b s) (ht : IsKRay K b t) (h : Clean p q s t) :
    ∃ p' q' s' t', KVec K b p' ∧ KVec K b q' ∧ KVec K b s' ∧ KVec K b t' ∧ Clean p' q' s' t' ∧
      Placement p q s t = Placement p' q' s' t' ∧ (∃ r : ℝ, p' = r • p) ∧ ∃ r : ℝ, q' = r • q := by
  obtain ⟨p', kp, -, a, a0, rfl⟩ := hp.vec
  obtain ⟨q', kq, -, c, c0, rfl⟩ := hq.vec
  obtain ⟨s', ks, -, d, d0, rfl⟩ := hs.vec
  obtain ⟨t', kt, -, e, e0, rfl⟩ := ht.vec
  have E : Placement (a • p') (c • q') (d • s') (e • t') = Placement p' q' s' t' :=
    funext fun F => funext fun G => propext (placement_scale a0 c0 d0 e0)
  refine ⟨p', q', s', t', kp, kq, ks, kt, ⟨fun h0 => h.pq ?_, fun h0 => h.st ?_, h.pq'.of_smul a0, h.st'.of_smul d0, fun F G P => ?_⟩, E,
    ⟨a⁻¹, by rw [smul_smul, inv_mul_cancel₀ a0, one_smul]⟩, ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩⟩
  · rw [real_inner_smul_left, real_inner_smul_right, h0]; simp
  · rw [real_inner_smul_left, real_inner_smul_right, h0]; simp
  · obtain ⟨h1, h2, h3, h4⟩ := h.no_meet F G (by rw [E]; exact P)
    exact ⟨h1.of_smul' a0, h2.of_smul' c0, h3.of_smul' d0, h4.of_smul' e0⟩

/-! ### Fields of the six rays -/

theorem F_rays (hG : GramIn K b) (h : Clean p q s t) (P : Placement p q s t F G) (hp : IsKRay K b p) (hq : IsKRay K b q)
    (h0 : IsKRay K b (F 0)) : ∀ i, IsKRay K b (F i) := by
  have B := P.bases
  obtain ⟨h1, h2, -, -⟩ := h.no_meet F G P
  intro i; fin_cases i
  · exact h0
  · exact kray_of_two hG (B.f_ne 1) hp h0 h1 (sw B.pu) (B.f_orth 1 0 (by decide))
  · exact kray_of_two hG (B.f_ne 2) hq h0 h2 (sw B.qv) (B.f_orth 2 0 (by decide))

theorem G_rays (hG : GramIn K b) (h : Clean p q s t) (P : Placement p q s t F G) (hs : IsKRay K b s) (ht : IsKRay K b t)
    (h0 : IsKRay K b (G 0)) : ∀ i, IsKRay K b (G i) := by
  have B := P.bases
  obtain ⟨-, -, h1, h2⟩ := h.no_meet F G P
  intro i; fin_cases i
  · exact h0
  · exact kray_of_two hG (B.g_ne 1) hs h0 h1 (sw B.sw) (B.g_orth 1 0 (by decide))
  · exact kray_of_two hG (B.g_ne 2) ht h0 h2 (sw B.tz) (B.g_orth 2 0 (by decide))

theorem gram_mono {L : Subfield ℝ} (h : K ≤ L) (hG : GramIn K b) : GramIn L b := fun i j => h (hG i j)

/-- The second base from the first: over `L(√D)`, over `L` if the second conic touches the plane. -/
theorem G_field (hG : GramIn K b) (h : Clean p q s t) (P : Placement p q s t F G) (hs : KVec K b s) (ht : KVec K b t)
    (h0 : IsKRay K b (F 0)) : ∃ D ∈ K, 0 ≤ D ∧ (dual s t (F 0) = 0 → D = 0) ∧ ∀ i, IsKRay (rootsField K {D}) b (G i) := by
  obtain ⟨-, -, s0, t0⟩ := h.ne
  have B := P.bases
  obtain ⟨-, cy, -⟩ := P.data h
  obtain ⟨x, kx, x0, r, r0, e⟩ := h0.vec
  obtain ⟨D, D1, D2, D3, D4⟩ := second_ray hG hs ht h.st kx x0 (B.g_ne 0) (by
    have := B.xy; rw [e, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left r0) cy
  refine ⟨D, D1, D2, fun hd => D3 ?_, ?_⟩
  · rw [e, dual_smul] at hd; exact (mul_eq_zero.1 hd).resolve_left (pow_ne_zero 2 r0)
  · have le : K ≤ rootsField K {D} := fun r hr => mem_roots hr
    exact G_rays (gram_mono le hG) h P (ray_mono le (hs.ray s0)) (ray_mono le (ht.ray t0)) D4

/-! ### The two cases -/

section
variable {k : ℝ} {d : K[X]} {r₀ T₀ : ℝ}

/-- First case: `d` takes negative values arbitrarily near the parameter. -/
theorem case_moving (hG : GramIn K b) (h : Clean p q s t) (hp : KVec K b p) (hq : KVec K b q) (hs : KVec K b s) (ht : KVec K b t)
    (hk : KVec K b (k • cr p q)) (hd : ∀ T : ℝ, aeval T d = dual s t (par p q k T)) (k0 : k ≠ 0)
    (P : Placement p q s t F G) (r0 : r₀ ≠ 0) (e : F 0 = r₀ • par p q k T₀) (hf : ∃ᶠ T in 𝓝 T₀, aeval T d < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ F' G', Placement p q s t F' G' ∧ Near ε F G F' G' ∧ F' ≠ F ∧ (∀ i, IsKRay K b (F' i)) ∧
      (∃ D ∈ K, 0 ≤ D ∧ ∀ i, IsKRay (rootsField K {D}) b (G' i)) ∧
      ∃ T r : ℝ, r ≠ 0 ∧ F' 0 = r • par p q k T ∧ aeval T d < 0 := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have N := nearby h P r0 e hε
  obtain ⟨T₁, h1, h2⟩ := (hf.and_eventually N.eventually_nhds).exists
  have cd : Continuous fun T : ℝ => aeval T d := d.continuous_aeval
  have h3 : ∀ᶠ T in 𝓝 T₁, aeval T d < 0 := cd.continuousAt.eventually_lt continuousAt_const h1
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
  obtain ⟨T, hT, hT', hT0⟩ : ∃ T : ℝ, T ∈ K ∧ dist T T₁ < η ∧ T ≠ T₀ := by
    obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show T₁ < T₁ + η by linarith)
    obtain ⟨c, c1, c2⟩ := exists_rat_btwn (show T₁ < (a : ℝ) from a1)
    have m : ∀ a : ℚ, (a : ℝ) ∈ K := fun a => SubfieldClass.ratCast_mem K a
    by_cases ha : (a : ℝ) = T₀
    · exact ⟨c, m c, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith, fun h => by rw [h, ← ha] at c2; exact lt_irrefl _ c2⟩
    · exact ⟨a, m a, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith, ha⟩
  obtain ⟨g1, g2⟩ := hη hT'
  obtain ⟨F', G', P', N', r, r1, e'⟩ := g1 (by rw [← hd]; exact g2.le)
  have ray : IsKRay K b (F' 0) := by
    rw [e']; exact ray_smul ((par_vec hG hp hq p0 h.pq' hk hT).ray (par_ne p0 h.pq' T)) r1
  obtain ⟨D, D1, D2, -, D4⟩ := G_field hG h P' hs ht ray
  refine ⟨F', G', P', N', fun hF => hT0 ?_, F_rays hG h P' (hp.ray p0) (hq.ray q0) ray, ⟨D, D1, D2, D4⟩, T, r, r1, e', g2⟩
  refine par_inj (r := r⁻¹ * r₀) p0 h.pq' k0 ?_
  rw [mul_smul, ← e, ← hF, e', smul_smul, inv_mul_cancel₀ r1, one_smul]

/-- Second case: `d ≥ 0` near the parameter.  Then it is a multiple root and the placement is isolated. -/
theorem case_isolated (h : Clean p q s t) (hd : ∀ T : ℝ, aeval T d = dual s t (par p q k T)) (k0 : k ≠ 0) (d4 : d.natDegree = 4)
    (P : Placement p q s t F G) (r0 : r₀ ≠ 0) (e : F 0 = r₀ • par p q k T₀) (hf : ¬∃ᶠ T in 𝓝 T₀, aeval T d < 0) :
    aeval T₀ d = 0 ∧ aeval T₀ (derivative d) = 0 ∧ Isolated p q s t F G := by
  have B := P.bases
  obtain ⟨-, cy, -⟩ := P.data h
  rw [not_frequently] at hf
  have le : aeval T₀ d ≤ 0 := by
    have := dual_nonpos (B.g_ne 0) B.xy cy
    rw [e, dual_smul] at this
    rw [hd]
    by_contra hcon
    linarith [mul_pos (sq_pos_of_ne_zero r0) (not_le.1 hcon)]
  have z : aeval T₀ d = 0 := le_antisymm le (not_lt.1 hf.self_of_nhds)
  have d0 : d ≠ 0 := by rintro rfl; simp at d4
  refine ⟨z, ?_, isolated_of h P k0 r0 e (by rw [← hd]; exact z) ?_⟩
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

end

/-- A multiple root gives six rays over `K(√D)`. -/
theorem isolated_field (hG : GramIn K b) (h : Clean p q s t) (hp : KVec K b p) (hq : KVec K b q) (hs : KVec K b s) (ht : KVec K b t)
    {k r₀ T₀ : ℝ} (hk : KVec K b (k • cr p q)) (P : Placement p q s t F G) (r0 : r₀ ≠ 0) (e : F 0 = r₀ • par p q k T₀)
    (z : dual s t (par p q k T₀) = 0) {D : ℝ} (hT : T₀ ∈ rootsField K {D}) :
    ∀ i, IsKRay (rootsField K {D}) b (F i) ∧ IsKRay (rootsField K {D}) b (G i) := by
  obtain ⟨p0, q0, s0, t0⟩ := h.ne
  have le : K ≤ rootsField K {D} := fun r hr => mem_roots hr
  have hG' := gram_mono le hG
  have ray : IsKRay (rootsField K {D}) b (F 0) := by
    rw [e]; exact ray_smul ((par_vec hG' (vec_mono le hp) (vec_mono le hq) p0 h.pq' (vec_mono le hk) hT).ray (par_ne p0 h.pq' _)) r0
  obtain ⟨D', -, -, D3, D4⟩ := G_field hG' h P (vec_mono le hs) (vec_mono le ht) ray
  have D3 := D3 (by rw [e, dual_smul, z, mul_zero])
  subst D3
  have le' : rootsField (rootsField K {D}) {0} ≤ rootsField K {D} := roots_le le_rfl (by rw [Real.sqrt_zero]; exact zero_mem _)
  exact fun i => ⟨F_rays hG' h P (ray_mono le (hp.ray p0)) (ray_mono le (hq.ray q0)) ray i, ray_mono le' (D4 i)⟩

end FourAngles
