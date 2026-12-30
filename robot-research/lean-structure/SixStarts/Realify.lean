import SixStarts.Statement

/-! # One starting ray: complex positions are real (math-model 035) -/

open scoped InnerProductSpace

namespace SixStarts

open TriangleRules SevenStarts

lemma cplx_inner (y z : E) : ⟪cplx y, cplx z⟫_ℂ = ((⟪y, z⟫_ℝ : ℝ) : ℂ) := by
  simp [cplx, PiLp.inner_apply, Fin.sum_univ_three]

lemma cplx_zero {y : E} : cplx y = 0 ↔ y = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), cplx_inner, Complex.ofReal_eq_zero, inner_self_eq_zero]

lemma cplx_smul (r : ℝ) (y : E) : cplx (r • y) = (r : ℂ) • cplx y := by
  ext i; simp [cplx]

/-- The cross product in `ℝ³`. -/
noncomputable def cr (a b : E) : E :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma cr_left (a b : E) : ⟪cr a b, a⟫_ℝ = 0 := by
  simp [cr, PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma cr_right (a b : E) : ⟪cr a b, b⟫_ℝ = 0 := by
  simp [cr, PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma cr_ne {a b : E} (ha : a ≠ 0) (h : ∀ r : ℝ, b ≠ r • a) : cr a b ≠ 0 := by
  intro h0
  have e0 := congrArg (fun z : E => z 0) h0
  have e1 := congrArg (fun z : E => z 1) h0
  have e2 := congrArg (fun z : E => z 2) h0
  simp only [cr, PiLp.zero_apply] at e0 e1 e2
  simp at e0 e1 e2
  have : ∃ i, a i ≠ 0 := by
    by_contra hn; push Not at hn; exact ha (by ext i; simpa using hn i)
  obtain ⟨i, hi⟩ := this
  refine h (b i / a i) ?_
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp
  fin_cases i <;> fin_cases j <;> simp at * <;> linarith

/-- A frame in which a given vector has real coordinates. -/
lemma real_frame {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis (Fin 3) ℂ H) (u : H) : ∃ b' : OrthonormalBasis (Fin 3) ℂ H,
      (∀ i, ∃ c : ℂ, c ≠ 0 ∧ b i = c • b' i) ∧ ∀ i, ∃ r : ℝ, ⟪b' i, u⟫_ℂ = r := by
  have ph : ∀ z : ℂ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ r : ℝ, (starRingEnd ℂ) c * z = r := by
    intro z
    by_cases hz : z = 0
    · exact ⟨1, by simp, 0, by simp [hz]⟩
    · have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
      refine ⟨z / ‖z‖, by simp [hz], ‖z‖, ?_⟩
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
      ring
  choose c hc r hr using fun i => ph ⟪b i, u⟫_ℂ
  have c0 : ∀ i, c i ≠ 0 := fun i h => by simpa [h] using hc i
  have hv : Orthonormal ℂ fun i => c i • b i := by
    refine ⟨fun i => by rw [norm_smul, hc, b.orthonormal.1, mul_one], fun i j hij => ?_⟩
    simp only [inner_smul_left, inner_smul_right]
    rw [b.orthonormal.2 hij]; simp
  have : FiniteDimensional ℂ H := b.toBasis.finiteDimensional_of_finite
  have cd : Fintype.card (Fin 3) = Module.finrank ℂ H := (Module.finrank_eq_card_basis b.toBasis).symm
  refine ⟨OrthonormalBasis.mk hv ?_, fun i => ⟨(c i)⁻¹, inv_ne_zero (c0 i), ?_⟩, fun i => ⟨r i, ?_⟩⟩
  · exact (hv.linearIndependent.span_eq_top_of_card_eq_finrank cd).ge
  · rw [OrthonormalBasis.coe_mk, smul_smul, inv_mul_cancel₀ (c0 i), one_smul]
  · rw [OrthonormalBasis.coe_mk, inner_smul_left]; exact hr i

/-- **math-model 035.** -/
theorem real_of_one : RealTheorem := by
  classical
  intro H _ _ h3 V x h0 hp G hG B u hB hbuilt
  obtain ⟨p, q, s, hpq, hps, hqs, rfl⟩ := SimpleGraph.is3Clique_iff.1 hB
  have : FiniteDimensional ℂ H := Module.finite_of_finrank_pos (by omega)
  -- the base as an orthonormal basis
  let w : Fin 3 → V := ![p, q, s]
  have n0 : ∀ v, (‖x v‖ : ℂ) ≠ 0 := fun v => by simpa using h0 v
  have hw : Orthonormal ℂ fun i => ((‖x (w i)‖ : ℂ)⁻¹) • x (w i) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 _))]
    · have a : ⟪x (w i), x (w j)⟫_ℂ = 0 := by
        have h1 := (hG hpq).2; have h2 := (hG hps).2; have h3 := (hG hqs).2
        have h1' := (hG hpq.symm).2; have h2' := (hG hps.symm).2; have h3' := (hG hqs.symm).2
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
      simp only [inner_smul_left, inner_smul_right]; rw [a]; simp
  have cd : Fintype.card (Fin 3) = Module.finrank ℂ H := by rw [h3]; rfl
  obtain ⟨b, hb, hu⟩ := real_frame (OrthonormalBasis.mk hw
    (hw.linearIndependent.span_eq_top_of_card_eq_finrank cd).ge) (x u)
  have par : ∀ v, ∃ y : E, ∃ c : ℂ, c ≠ 0 ∧ b.repr (x v) = c • cplx y := by
    intro v
    induction hbuilt v with
    | @known v hv =>
      rcases hv with hv | hv
      · obtain ⟨i, rfl⟩ : ∃ i, v = w i := by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        obtain ⟨c, hc, e⟩ := hb i
        rw [OrthonormalBasis.coe_mk] at e
        refine ⟨EuclideanSpace.single i 1, ‖x (w i)‖ * c, mul_ne_zero (n0 _) hc, ?_⟩
        have e2 : x (w i) = ((‖x (w i)‖ : ℂ) * c) • b i := by
          rw [mul_smul, ← e, smul_smul, mul_inv_cancel₀ (n0 _), one_smul]
        have e3 : cplx (EuclideanSpace.single i 1) = b.repr (b i) := by
          rw [b.repr_self]; ext j; simp only [cplx, PiLp.single_apply]; split_ifs <;> simp
        rw [e3, ← map_smul, ← e2]
      · obtain rfl : v = u := hv
        choose r hr using hu
        refine ⟨WithLp.toLp 2 r, 1, one_ne_zero, ?_⟩
        ext i; rw [b.repr_apply_apply, hr]; simp [cplx]
    | @step a d v _ _ ab va vb iha ihb =>
      obtain ⟨y, c, hc, e⟩ := iha
      obtain ⟨z, k, hk, f⟩ := ihb
      have y0 : y ≠ 0 := by
        rintro rfl
        rw [cplx_zero.2 rfl, smul_zero] at e
        exact h0 a (b.repr.map_eq_zero_iff.1 e)
      have z0 : z ≠ 0 := by
        rintro rfl
        rw [cplx_zero.2 rfl, smul_zero] at f
        exact h0 d (b.repr.map_eq_zero_iff.1 f)
      have np : ∀ r : ℝ, z ≠ r • y := by
        rintro r rfl
        refine hp a d ab (k * r * c⁻¹) (b.repr.injective ?_)
        rw [map_smul, e, f, cplx_smul, smul_smul, smul_smul, mul_assoc _ c⁻¹, inv_mul_cancel₀ hc, mul_one]
      have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 3 := by simp
      have xa : ⟪b.repr (x a), b.repr (x v)⟫_ℂ = 0 := by
        rw [LinearIsometryEquiv.inner_map_map]; exact (hG va.symm).2
      have xd : ⟪b.repr (x d), b.repr (x v)⟫_ℂ = 0 := by
        rw [LinearIsometryEquiv.inner_map_map]; exact (hG vb.symm).2
      rw [e, inner_smul_left] at xa
      rw [f, inner_smul_left] at xd
      replace xa := (mul_eq_zero.1 xa).resolve_left (by simpa using hc)
      replace xd := (mul_eq_zero.1 xd).resolve_left (by simpa using hk)
      have c1 : ⟪cplx y, cplx (cr y z)⟫_ℂ = 0 := by
        rw [cplx_inner, real_inner_comm, cr_left]; simp
      have c2 : ⟪cplx z, cplx (cr y z)⟫_ℂ = 0 := by
        rw [cplx_inner, real_inner_comm, cr_right]; simp
      have np' : ∀ t : ℂ, cplx z ≠ t • cplx y := by
        intro t ht
        refine hp a d ab (k * t * c⁻¹) (b.repr.injective ?_)
        rw [map_smul, e, f, ht, smul_smul, smul_smul, mul_assoc _ c⁻¹, inv_mul_cancel₀ hc, mul_one]
      obtain ⟨r, hr⟩ := perp_unique (𝕜 := ℂ) hfr (b := cplx y) (d := cplx z) (a := cplx (cr y z))
        (c := b.repr (x v)) (fun h => y0 (cplx_zero.1 h)) (fun h => cr_ne y0 np (cplx_zero.1 h)) np'
        c1 c2 xa xd
      refine ⟨cr y z, r, ?_, hr⟩
      rintro rfl
      rw [zero_smul] at hr
      exact h0 v (b.repr.map_eq_zero_iff.1 hr)
  choose y c hc e using par
  refine ⟨b.repr, y, ⟨fun v hv => ?_, fun v z hvz r hr => ?_⟩, fun v => ⟨c v, hc v, e v⟩, fun v z => ?_⟩
  · have := e v
    rw [hv, cplx_zero.2 rfl, smul_zero] at this
    exact h0 v (b.repr.map_eq_zero_iff.1 this)
  · refine hp v z hvz (c z * r * (c v)⁻¹) (b.repr.injective ?_)
    rw [map_smul, e, e, hr, cplx_smul, smul_smul, smul_smul, mul_assoc _ (c v)⁻¹, inv_mul_cancel₀ (hc v),
      mul_one]
  · rw [← b.repr.inner_map_map, e, e, inner_smul_left, inner_smul_right, cplx_inner]
    simp [hc]

/-- **A real exclusion is a complex one** for a graph that a triangle and one more vertex generate: if no real
positions exist (different rays, listed right angles), no complex ones do. -/
theorem no_complex {V : Type} {G : SimpleGraph V} {B : Finset V} {u : V} (hB : G.IsNClique 3 B)
    (hb : ∀ v, Built G (B ∪ {u} : Set V) v) (hr : ∀ y : V → E, ¬IsEmbedding G y)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h3 : Module.finrank ℂ H = 3) (x : V → H)
    (h0 : ∀ v, x v ≠ 0) (hp : ∀ v w, v ≠ w → ∀ r : ℂ, x w ≠ r • x v) : ¬∀ v w, G.Adj v w → ⟪x v, x w⟫_ℂ = 0 := by
  intro ho
  obtain ⟨-, y, h1, -, h2⟩ := real_of_one h3 x h0 hp G (fun v w h => ⟨h.ne, ho v w h⟩) B u hB hb
  exact hr y ⟨h1.ne_zero, h1.not_parallel, fun v w h => (h2 v w).1 (ho v w h)⟩

end SixStarts
