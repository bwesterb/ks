import PatternRule.Main

/-!
# Weights on pairs of angles: symmetries and the certificate theorem

1. The integral of a term may be computed in any orthonormal frame (`JF_eq`).
2. Its symmetries: `J_pi_left`, `J_pi_right` (a line has period 180 degrees), `J_neg_left`,
   `J_neg_right` (change of sign of one axis, for different axes), `J_rot` (quarter turn about the
   common axis).  With them every value of `J` is taken in the range of `certificate`.
3. In a position of the graph the integral of a term is a value of `J` (`value_integral`).
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace PatternRule

open TriangleRules StarBases

/-! ### Indices mod 3 -/

lemma i01 : ∀ a : Fin 3, a + 1 ≠ a := by decide
lemma i02 : ∀ a : Fin 3, a + 2 ≠ a := by decide
lemma i12 : ∀ a : Fin 3, a + 2 ≠ a + 1 := by decide
lemma i3 : ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2 := by decide

/-! ### Rotations -/

lemma dir_preserving (L : E ≃ₗᵢ[ℝ] E) : MeasurePreserving L dir dir := by
  have h := L.measurePreserving.restrict_preimage
    (Metric.isOpen_ball (x := (0 : E)) (ε := 1)).measurableSet
  have e : L ⁻¹' Metric.ball (0 : E) 1 = Metric.ball 0 1 := by ext p; simp
  rw [e] at h
  exact h.smul_measure _

lemma dir_integral (L : E ≃ₗᵢ[ℝ] E) (A : Set E) (F : E → ℝ) :
    ∫ p in L ⁻¹' A, F (L p) ∂dir = ∫ p in A, F p ∂dir :=
  (dir_preserving L).setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding F A

lemma near_iso (L : E ≃ₗᵢ[ℝ] E) (p v : E) : Near (L p) (L v) ↔ Near p v := by
  unfold Near; rw [L.norm_map, L.norm_map, L.inner_map_map]

/-- An orthonormal frame is a basis, and the image of the axes under an isometry. -/
lemma frame_iso {f : Fin 3 → E} (hf : Orthonormal ℝ f) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ E) (L : E ≃ₗᵢ[ℝ] E),
      (∀ i, b i = f i) ∧ ∀ i, L (ax i) = f i := by
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨OrthonormalBasis.mk hf hs, (EuclideanSpace.basisFun (Fin 3) ℝ).equiv
    (OrthonormalBasis.mk hf hs) (Equiv.refl _), fun i => by simp, fun i => ?_⟩
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).equiv_apply_basis (OrthonormalBasis.mk hf hs)
    (Equiv.refl _) i
  simpa [ax] using this

/-! ### The integral of a term in any frame -/

/-- The line at the angle `s` in the plane orthogonal to `f a`. -/
noncomputable def lnF (f : Fin 3 → E) (a : Fin 3) (s : ℝ) : E :=
  Real.cos s • f (a + 1) + Real.sin s • f (a + 2)

noncomputable def JF (f : Fin 3 → E) (ψ : Bool → Bool → Bool → Bool → ℝ) (a₁ a₂ : Fin 3)
    (s₁ s₂ : ℝ) : ℝ :=
  ∫ p in {p | ∀ i, ¬Near p (f i)},
    ψ (decide (Near p (lnF f a₁ s₁))) (decide (Near p (lnF f a₁ (s₁ + Real.pi / 2))))
    (decide (Near p (lnF f a₂ s₂))) (decide (Near p (lnF f a₂ (s₂ + Real.pi / 2)))) ∂dir

variable {ψ : Bool → Bool → Bool → Bool → ℝ}

lemma JF_eq {f : Fin 3 → E} (hf : Orthonormal ℝ f) (a₁ a₂ : Fin 3) (s₁ s₂ : ℝ) :
    JF f ψ a₁ a₂ s₁ s₂ = J ψ a₁ a₂ s₁ s₂ := by
  obtain ⟨-, L, -, hL⟩ := frame_iso hf
  have hl : ∀ a s, lnF f a s = L (ln a s) := fun a s => by simp [lnF, ln, hL]
  unfold JF J
  rw [← dir_integral L]
  simp only [hl, ← hL, near_iso, Set.preimage_ofPred_eq, axGap]

lemma lnF_pi (f : Fin 3 → E) (a : Fin 3) (s : ℝ) : lnF f a (s + Real.pi) = -lnF f a s := by
  simp [lnF, Real.cos_add_pi, Real.sin_add_pi]; abel

lemma near_ln_pi (p : E) (a : Fin 3) (s : ℝ) : Near p (ln a (s + Real.pi)) ↔ Near p (ln a s) := by
  rw [show ln a (s + Real.pi) = -ln a s from lnF_pi ax a s, near_neg]

lemma near_ln_pi' (p : E) (a : Fin 3) (s : ℝ) :
    Near p (ln a (s + Real.pi + Real.pi / 2)) ↔ Near p (ln a (s + Real.pi / 2)) := by
  rw [show s + Real.pi + Real.pi / 2 = s + Real.pi / 2 + Real.pi by ring, near_ln_pi]

lemma J_pi_left (a₁ a₂ : Fin 3) (s₁ s₂ : ℝ) : J ψ a₁ a₂ (s₁ + Real.pi) s₂ = J ψ a₁ a₂ s₁ s₂ := by
  simp only [J, near_ln_pi, near_ln_pi']

lemma J_pi_right (a₁ a₂ : Fin 3) (s₁ s₂ : ℝ) : J ψ a₁ a₂ s₁ (s₂ + Real.pi) = J ψ a₁ a₂ s₁ s₂ := by
  simp only [J, near_ln_pi, near_ln_pi']

lemma ax_orthonormal : Orthonormal ℝ ax := by
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  convert this using 1
  ext i : 1
  simp [ax]

/-- The axes with the sign of the axis `b` changed. -/
noncomputable def flip (b i : Fin 3) : E := if i = b then -ax i else ax i

lemma flip_orthonormal (b : Fin 3) : Orthonormal ℝ (flip b) := by
  have h := ax_orthonormal
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · unfold flip; split_ifs
    · rw [norm_neg]; exact h.1 i
    · exact h.1 i
  · have : ⟪ax i, ax j⟫_ℝ = 0 := h.2 hij
    change ⟪flip b i, flip b j⟫_ℝ = 0
    unfold flip
    split_ifs <;> simp [inner_neg_left, inner_neg_right, this]

lemma near_flip (p : E) (b i : Fin 3) : Near p (flip b i) ↔ Near p (ax i) := by
  unfold flip; split_ifs
  · exact near_neg _ _
  · rfl

lemma near_flip_self (p : E) (a : Fin 3) (s : ℝ) : Near p (lnF (flip a) a s) ↔ Near p (ln a s) := by
  have h1 := i01 a
  have h2 := i02 a
  simp [lnF, ln, flip, h1, h2]

lemma near_flip_ne (p : E) {a b : Fin 3} (hab : a ≠ b) (s : ℝ) :
    Near p (lnF (flip b) a s) ↔ Near p (ln a (-s)) := by
  have h3 : (b = a + 1 ∧ a + 2 ≠ b) ∨ (b = a + 2 ∧ a + 1 ≠ b) := by revert a b; decide
  rcases h3 with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [show lnF (flip b) a s = -ln a (-s) by simp [lnF, ln, flip, h', ← h, add_comm], near_neg]
  · rw [show lnF (flip b) a s = ln a (-s) by simp [lnF, ln, flip, h', ← h]]

lemma near_ln_neg (p : E) (a : Fin 3) (s : ℝ) :
    Near p (ln a (-(s + Real.pi / 2))) ↔ Near p (ln a (-s + Real.pi / 2)) := by
  rw [← near_ln_pi, show -(s + Real.pi / 2) + Real.pi = -s + Real.pi / 2 by ring]

/-- Different axes: the sign of the first angle does not matter. -/
lemma J_neg_left {a₁ a₂ : Fin 3} (h : a₁ ≠ a₂) (s₁ s₂ : ℝ) :
    J ψ a₁ a₂ (-s₁) s₂ = J ψ a₁ a₂ s₁ s₂ := by
  rw [← JF_eq (flip_orthonormal a₂) a₁ a₂ s₁ s₂]
  simp only [JF, near_flip, near_flip_self, near_flip_ne _ h, near_ln_neg]
  rfl

/-- Different axes: the sign of the second angle does not matter. -/
lemma J_neg_right {a₁ a₂ : Fin 3} (h : a₁ ≠ a₂) (s₁ s₂ : ℝ) :
    J ψ a₁ a₂ s₁ (-s₂) = J ψ a₁ a₂ s₁ s₂ := by
  rw [← JF_eq (flip_orthonormal a₁) a₁ a₂ s₁ s₂]
  simp only [JF, near_flip, near_flip_self, near_flip_ne _ h.symm, near_ln_neg]
  rfl

/-- The axes after a quarter turn about the axis `a`. -/
noncomputable def turn (a i : Fin 3) : E :=
  if i = a then ax a else if i = a + 1 then ax (a + 2) else -ax (a + 1)

lemma turn_orthonormal (a : Fin 3) : Orthonormal ℝ (turn a) := by
  have h := ax_orthonormal
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · unfold turn; split_ifs <;> simp [h.1]
  · have h1 : ⟪ax a, ax (a + 1)⟫_ℝ = 0 := h.2 (i01 a).symm
    have h2 : ⟪ax a, ax (a + 2)⟫_ℝ = 0 := h.2 (i02 a).symm
    have h3 : ⟪ax (a + 1), ax (a + 2)⟫_ℝ = 0 := h.2 (i12 a).symm
    have h1' := h1; have h2' := h2; have h3' := h3
    rw [real_inner_comm] at h1' h2' h3'
    change ⟪turn a i, turn a j⟫_ℝ = 0
    rcases i3 a i with hi | hi | hi <;> rcases i3 a j with hj | hj | hj <;>
      first
      | exact absurd (hi.trans hj.symm) hij
      | rw [hi, hj]; simp [turn, inner_neg_left, inner_neg_right, h1, h2, h3, h1', h2', h3']

lemma turn_gap (p : E) (a : Fin 3) : (∀ i, ¬Near p (turn a i)) ↔ ∀ i, ¬Near p (ax i) := by
  have h1 := i01 a
  have h2 := i02 a
  have h3 := i12 a
  have h4 : ∀ P : Fin 3 → Prop, (∀ i, P i) ↔ P a ∧ P (a + 1) ∧ P (a + 2) := fun P =>
    ⟨fun h => ⟨h _, h _, h _⟩, fun h i => by
      rcases i3 a i with rfl | rfl | rfl
      exacts [h.1, h.2.1, h.2.2]⟩
  rw [h4, h4]
  simp only [turn, h1, h2, h3, ite_true, ite_false, near_neg]
  tauto

lemma turn_ln (a : Fin 3) (s : ℝ) : lnF (turn a) a s = ln a (s + Real.pi / 2) := by
  have h1 := i01 a
  have h2 := i02 a
  have h3 := i12 a
  simp only [lnF, ln, turn, h1, h2, h3, ite_true, ite_false, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, smul_neg, neg_smul]
  abel

/-- Equal axes: a quarter turn of both angles changes nothing. -/
lemma J_rot (a : Fin 3) (s₁ s₂ : ℝ) :
    J ψ a a (s₁ + Real.pi / 2) (s₂ + Real.pi / 2) = J ψ a a s₁ s₂ := by
  rw [← JF_eq (turn_orthonormal a) a a s₁ s₂]
  simp only [JF, turn_ln, turn_gap]
  rfl

/-- **Every value of `J` is taken in the range of the certificate theorem.** -/
theorem J_range (ψ : Bool → Bool → Bool → Bool → ℝ) (a₁ a₂ : Fin 3) (s₁ s₂ : ℝ) :
    ∃ t₁ ∈ Set.Icc 0 (Real.pi / 2),
      ∃ t₂ ∈ Set.Icc 0 (if a₁ = a₂ then Real.pi else Real.pi / 2),
        J ψ a₁ a₂ s₁ s₂ = J ψ a₁ a₂ t₁ t₂ := by
  have hp := Real.pi_pos
  by_cases h : a₁ = a₂
  · subst h
    have per : Function.Periodic (fun u => J ψ a₁ a₁ u (u + (s₂ - s₁))) (Real.pi / 2) := fun u => by
      simp only
      rw [show u + Real.pi / 2 + (s₂ - s₁) = u + (s₂ - s₁) + Real.pi / 2 by ring, J_rot]
    obtain ⟨t₁, h1, e1⟩ := per.exists_mem_Ico₀ (by positivity) s₁
    have per2 : Function.Periodic (fun u => J ψ a₁ a₁ t₁ u) Real.pi := fun u => J_pi_right _ _ _ _
    obtain ⟨t₂, h2, e2⟩ := per2.exists_mem_Ico₀ hp (t₁ + (s₂ - s₁))
    refine ⟨t₁, ⟨h1.1, h1.2.le⟩, t₂, ?_, ?_⟩
    · simp only [↓reduceIte]; exact ⟨h2.1, h2.2.le⟩
    · refine Eq.trans ?_ (e1.trans e2); congr 1; ring
  · have half : ∀ F : ℝ → ℝ, (∀ s, F (s + Real.pi) = F s) → (∀ s, F (-s) = F s) → ∀ s,
        ∃ t ∈ Set.Icc 0 (Real.pi / 2), F s = F t := by
      intro F h1 h2 s
      obtain ⟨t, ht, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := F) h1 hp s
      by_cases h3 : t ≤ Real.pi / 2
      · exact ⟨t, ⟨ht.1, h3⟩, e⟩
      · refine ⟨Real.pi - t, ⟨by linarith [ht.2], by linarith⟩, ?_⟩
        rw [e, ← h2 t, ← h1 (-t)]; congr 1; ring
    obtain ⟨t₁, h1, e1⟩ := half (fun s => J ψ a₁ a₂ s s₂) (fun s => J_pi_left _ _ _ _)
      (fun s => J_neg_left h _ _) s₁
    obtain ⟨t₂, h2, e2⟩ := half (fun s => J ψ a₁ a₂ t₁ s) (fun s => J_pi_right _ _ _ _)
      (fun s => J_neg_right h _ _) s₂
    exact ⟨t₁, h1, t₂, by simpa only [ite_eq_right h] using h2, e1.trans e2⟩

/-! ### From a position to angles -/

lemma sum3 (a : Fin 3) (g : Fin 3 → E) : ∑ i, g i = g a + g (a + 1) + g (a + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases a
  · rfl
  · change _ = g 1 + g 2 + g 0; abel
  · change _ = g 2 + g 0 + g 1; abel

/-- A nonzero vector orthogonal to `f a` is on the line at some angle `s`; a nonzero vector
orthogonal to both is on the line at the angle `s + 90°`. -/
lemma angle_of_orth {f : Fin 3 → E} (hf : Orthonormal ℝ f) (a : Fin 3) {v : E} (hv : v ≠ 0)
    (h : ⟪f a, v⟫_ℝ = 0) : ∃ s : ℝ, (∀ p, Near p v ↔ Near p (lnF f a s)) ∧
      ∀ w, w ≠ 0 → ⟪f a, w⟫_ℝ = 0 → ⟪v, w⟫_ℝ = 0 →
        ∀ p, Near p w ↔ Near p (lnF f a (s + Real.pi / 2)) := by
  obtain ⟨b, -, hb, -⟩ := frame_iso hf
  have ex : ∀ u : E, ⟪f a, u⟫_ℝ = 0 → ∃ α β : ℝ, u = α • f (a + 1) + β • f (a + 2) := by
    intro u hu
    have e := b.sum_repr' u
    simp only [hb] at e
    rw [sum3 a, hu, zero_smul, zero_add] at e
    exact ⟨_, _, e.symm⟩
  have h12 : ⟪f (a + 1), f (a + 2)⟫_ℝ = 0 := hf.2 (i12 a).symm
  have h21 : ⟪f (a + 2), f (a + 1)⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
  have h11 : ⟪f (a + 1), f (a + 1)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf.1]; norm_num
  have h22 : ⟪f (a + 2), f (a + 2)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf.1]; norm_num
  obtain ⟨α, β, e⟩ := ex v h
  let c : ℂ := ⟨α, β⟩
  have h1 : ‖c‖ * Real.cos c.arg = α := Complex.norm_mul_cos_arg c
  have h2 : ‖c‖ * Real.sin c.arg = β := Complex.norm_mul_sin_arg c
  have ev : v = ‖c‖ • lnF f a c.arg := by
    rw [lnF, smul_add, smul_smul, smul_smul, h1, h2]; exact e
  have hc : ‖c‖ ≠ 0 := fun h0 => hv (by rw [ev, h0, zero_smul])
  refine ⟨c.arg, fun p => by rw [ev]; exact near_smul _ _ hc, fun w hw haw hvw p => ?_⟩
  obtain ⟨γ, δ, ew⟩ := ex w haw
  have h0 : Real.cos c.arg * γ + Real.sin c.arg * δ = 0 := by
    rw [ev, inner_smul_left, ew] at hvw
    simp only [lnF, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h12, h21,
      h11, h22, conj_trivial, mul_eq_zero, hc, false_or] at hvw
    linarith
  have hsc := Real.sin_sq_add_cos_sq c.arg
  have ew' : w = (δ * Real.cos c.arg - γ * Real.sin c.arg) • lnF f a (c.arg + Real.pi / 2) := by
    rw [lnF, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, smul_add, smul_smul, smul_smul, ew]
    congr 2
    · linear_combination Real.cos c.arg * h0 - γ * hsc
    · linear_combination Real.sin c.arg * h0 - δ * hsc
  have hk : δ * Real.cos c.arg - γ * Real.sin c.arg ≠ 0 := fun h0 => hw (by
    rw [ew', h0, zero_smul])
  rw [ew']; exact near_smul _ _ hk

/-! ### The certificate theorem -/

section Cert
variable {V : Type} {G : SimpleGraph V} {x : V → E}

/-- One axis with its one or two neighbours. -/
lemma group_angle (hx : IsPosition G x) {f : Fin 3 → E} (hf : Orthonormal ℝ f) {u : Fin 3 → V}
    (hu : ∀ i, f i = un (x (u i))) (a : Fin 3) (v : V) (w : Option V) (hv : G.Adj (u a) v)
    (hw : ∀ y, w = some y → G.Adj (u a) y ∧ G.Adj v y) :
    ∃ s : ℝ, (∀ p, v ∈ capSet x p ↔ Near p (lnF f a s)) ∧
      ∀ y, w = some y → ∀ p, y ∈ capSet x p ↔ Near p (lnF f a (s + Real.pi / 2)) := by
  have ho : ∀ y, G.Adj (u a) y → ⟪f a, x y⟫_ℝ = 0 := fun y hy => by
    rw [hu, un, inner_smul_left, hx.orth _ _ hy, mul_zero]
  obtain ⟨s, h1, h2⟩ := angle_of_orth hf a (hx.ne_zero v) (ho v hv)
  exact ⟨s, h1, fun y hy => h2 _ (hx.ne_zero y) (ho y (hw y hy).1) (hx.orth _ _ (hw y hy).2)⟩

/-- In a position of the graph the integral of a term is a value of `J`. -/
theorem value_integral (hx : IsPosition G x) (r : Term V) (hr : r.Fits G) :
    ∃ s₁ s₂ : ℝ, ∫ p, r.value (capSet x p) ∂dir = J r.ψ r.a₁ r.a₂ s₁ s₂ := by
  have hf : Orthonormal ℝ fun i => un (x (r.base i)) :=
    ⟨fun i => norm_un (hx.ne_zero _), fun i j hij => inner_un (hx.orth _ _ (hr.base i j hij))⟩
  obtain ⟨s₁, h1, k1⟩ := group_angle hx hf (fun _ => rfl) r.a₁ r.v₁ r.w₁ hr.v₁ hr.w₁
  obtain ⟨s₂, h2, k2⟩ := group_angle hx hf (fun _ => rfl) r.a₂ r.v₂ r.w₂ hr.v₂ hr.w₂
  refine ⟨s₁, s₂, ?_⟩
  rw [← JF_eq hf, JF, ← integral_indicator]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hb : (∀ i, r.base i ∉ capSet x p) ↔ p ∈ {p | ∀ i, ¬Near p (un (x (r.base i)))} := by
      refine forall_congr' fun i => not_congr ?_
      have := cap_un (hx.ne_zero (r.base i))
      exact (Set.ext_iff.1 this p).symm
    simp only [Term.value, Set.indicator_apply, hb, h1, h2]
    refine if_congr Iff.rfl ?_ rfl
    have e1 : ∀ k l, r.ψ (decide (Near p (lnF (fun i => un (x (r.base i))) r.a₁ s₁)))
        (decide (∃ w, r.w₁ = some w ∧ w ∈ capSet x p)) k l =
        r.ψ (decide (Near p (lnF (fun i => un (x (r.base i))) r.a₁ s₁)))
        (decide (Near p (lnF (fun i => un (x (r.base i))) r.a₁ (s₁ + Real.pi / 2)))) k l := by
      intro k l
      cases hw : r.w₁ with
      | none => rw [hr.none₁ hw, hr.none₁ hw _ (decide (Near p _))]
      | some w => simp [k1 w hw p]
    have e2 : ∀ i j, r.ψ i j (decide (Near p (lnF (fun i => un (x (r.base i))) r.a₂ s₂)))
        (decide (∃ w, r.w₂ = some w ∧ w ∈ capSet x p)) =
        r.ψ i j (decide (Near p (lnF (fun i => un (x (r.base i))) r.a₂ s₂)))
        (decide (Near p (lnF (fun i => un (x (r.base i))) r.a₂ (s₂ + Real.pi / 2)))) := by
      intro i j
      cases hw : r.w₂ with
      | none => rw [hr.none₂ hw, hr.none₂ hw _ _ _ (decide (Near p _))]
      | some w => simp [k2 w hw p]
    rw [e1, e2]
  · have : {p : E | ∀ i, ¬Near p (un (x (r.base i)))} = ⋂ i, (cap (un (x (r.base i))))ᶜ := by
      ext p; simp [cap]
    rw [this]
    exact MeasurableSet.iInter fun i => (measurableSet_cap _).compl

theorem certificate : CertificateTheorem := by
  rintro V ι _ _ G R z hR hC hz hb ⟨x, hx⟩
  have h1 := core dir (measurable_capSet x) Finset.univ (fun r => (R r).value) 1
    (Filter.Eventually.of_forall fun p => hC _ (indep_capSet hx p))
  have h2 : ∀ r ∈ Finset.univ, ∫ p, (R r).value (capSet x p) ∂dir ≤ z r := by
    intro r _
    obtain ⟨s₁, s₂, e⟩ := value_integral hx (R r) (hR r)
    obtain ⟨t₁, ht1, t₂, ht2, e'⟩ := J_range (R r).ψ (R r).a₁ (R r).a₂ s₁ s₂
    rw [e, e']
    exact hb r t₁ ht1 t₂ ht2
  linarith [Finset.sum_le_sum h2]

end Cert

end PatternRule
