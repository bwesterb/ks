import VirtualContact.Cut

/-!
# Winning, losing, and being farther from the other terminal

`a`, `y` unit vectors.  `Far a y`: the directions at which `a` is the weaker of the two.  A pair of events `L ⊆ W` ("wins and loses to a
blocker", "wins") about the axis `a` has the symmetries that a finite set of bases and of blockers has (`Ev`).  Four bounds for
`mass L + mass (W ∩ Far \ L)`: `half`, `swap`, `turned`, `whole`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace VirtualContact

open TriangleRules (E)
open StarBases Polygon Mates
open HighMultiplicity (mass_iso mass_union_eq turn)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg)

/-- The directions at which `a` is not stronger than `y`. -/
def Far (a y : E) : Set E := {p | ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2}


/-- The symmetries of "`a` wins" (`W`) and of "`a` wins and loses" (`L`), and the heights at which they happen. -/
structure Ev (a : E) (W L : Set E) : Prop where
  sub : L ⊆ W
  mW : MeasurableSet W
  mL : MeasurableSet L
  third : ∀ p ∈ W, ‖p‖ ^ 2 < 3 * ⟪p, a⟫_ℝ ^ 2
  low : ∀ p ∈ L, 2 * ⟪p, a⟫_ℝ ^ 2 < ‖p‖ ^ 2
  halfW : ∀ p, StarBases.refl a p ∈ W ↔ p ∈ W
  halfL : ∀ p, StarBases.refl a p ∈ L ↔ p ∈ L
  quarter : ∀ R : E ≃ₗᵢ[ℝ] E, R a = a → (∀ w, ⟪a, w⟫_ℝ = 0 → ⟪a, R w⟫_ℝ = 0 ∧ ⟪w, R w⟫_ℝ = 0) → ∀ p, R p ∈ W ↔ p ∈ W

/-- The part of `W` below `1/√2`. -/
def Low (a : E) (W : Set E) : Set E := W ∩ {p | 2 * ⟪p, a⟫_ℝ ^ 2 < ‖p‖ ^ 2}

lemma measurable_low {a : E} {W : Set E} (h : MeasurableSet W) : MeasurableSet (Low a W) :=
  h.inter (measurableSet_lt (by fun_prop) (by fun_prop))

/-- `1/√2` and `1/√3`. -/
noncomputable def h2 : ℝ := √(1 / 2)
noncomputable def h3 : ℝ := √(1 / 3)
lemma h2_pos : 0 < h2 := by unfold h2; positivity
lemma h3_pos : 0 < h3 := by unfold h3; positivity
lemma h2_sq : h2 ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
lemma h3_sq : h3 ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)

/-- The other terminal `y` in the frame `a, b, e`: at the quotient `T` on one side and `U = 1/T` on the other side the two are equally strong. -/
structure Two (a b e y : E) (T U : ℝ) : Prop where
  fr : Frame a b e
  T0 : 0 < T
  U0 : 0 < U
  TU : T * U = 1
  le : T ≤ 1
  far : ∀ p, ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, y⟫_ℝ ^ 2 → T * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ ∨ U * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, -b⟫_ℝ

lemma cut_mono {a b : E} {z T T' : ℝ} (h : T ≤ T') : Cut a b z T' ⊆ Cut a b z T := fun p hp =>
  ⟨hp.1, le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)) hp.2⟩

lemma frame_neg {a b e : E} (h : Frame a b e) : Frame a (-b) e :=
  ⟨h.na, by rw [norm_neg]; exact h.nb, h.nc, by rw [inner_neg_right, h.ab, neg_zero], h.ac, by rw [inner_neg_left, h.bc, neg_zero]⟩

variable {a b e y : E} {W L : Set E} {T U : ℝ}

lemma refl_a (ha : ‖a‖ = 1) (p : E) : ⟪StarBases.refl a p, a⟫_ℝ = -⟪p, a⟫_ℝ := by
  have := (StarBases.refl a).inner_map_map p a
  rw [StarBases.refl_self, inner_neg_right] at this; linarith

lemma refl_b (hb : ⟪a, b⟫_ℝ = 0) (p : E) : ⟪StarBases.refl a p, b⟫_ℝ = ⟪p, b⟫_ℝ := by
  have := (StarBases.refl a).inner_map_map p b
  rwa [StarBases.refl_orth hb] at this

/-- Winning, farther, not losing. -/
def Rest (a y : E) (W L : Set E) : Set E := (W ∩ Far a y) \ L

/-- The two parts of the cap. -/
noncomputable def caps (a b : E) (z T U : ℝ) : ℝ := mass (Cut a b h2 T) + mass (Cut a (-b) z U)

lemma one_sided (H : Ev a W L) (D : Two a b e y T U) :
    2 * mass ((Low a W ∩ {p | T * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ}) \ L) + mass L ≤ mass (Low a W) := by
  set Q := (Low a W ∩ {p | T * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ}) \ L with hQ
  have mQ : MeasurableSet Q := ((measurable_low H.mW).inter (measurableSet_le (by fun_prop) (by fun_prop))).diff H.mL
  have e1 := mass_iso (StarBases.refl a) mQ
  have na := D.fr.na
  have pos : ∀ p ∈ Q, 0 < ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ := fun p hp => by
    have h1 := H.third p hp.1.1.1
    have h2 : T * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ := hp.1.2
    have : 0 < ⟪p, a⟫_ℝ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
    nlinarith [mul_pos D.T0 this]
  have d1 : Disjoint Q (StarBases.refl a ⁻¹' Q) := disjoint_left.2 fun p h1 h2 => by
    have k1 := pos p h1
    have k2 := pos _ (mem_preimage.1 h2)
    rw [refl_a na, refl_b D.fr.ab] at k2
    linarith
  have m2 : MeasurableSet (StarBases.refl a ⁻¹' Q) := (StarBases.refl a).continuous.measurable mQ
  have d2 : Disjoint (Q ∪ StarBases.refl a ⁻¹' Q) L := disjoint_left.2 fun p h1 h2 => by
    rcases h1 with h1 | h1
    · exact h1.2 h2
    · exact (mem_preimage.1 h1).2 ((H.halfL p).2 h2)
  have s : (Q ∪ StarBases.refl a ⁻¹' Q) ∪ L ⊆ Low a W := by
    rintro p ((h | h) | h)
    · exact h.1.1
    · have := (mem_preimage.1 h).1.1
      refine ⟨(H.halfW p).1 this.1, ?_⟩
      have h3 := this.2
      rw [mem_ofPred_eq, refl_a na, neg_sq, LinearIsometryEquiv.norm_map] at h3; exact h3
    · exact ⟨H.sub h, H.low p h⟩
  have := mass_mono s
  rw [mass_union_eq d2 H.mL, mass_union_eq d1 m2, e1] at this
  linarith

/-- **The half trick.** -/
theorem half (H : Ev a W L) (D : Two a b e y T U) :
    mass L + mass (Rest a y W L) ≤ mass L / 2 + mass (Low a W) / 2 + caps a b h3 T U := by
  have h1 := one_sided H D
  have s : Rest a y W L ⊆ ((Low a W ∩ {p | T * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ}) \ L ∪ Cut a b h2 T) ∪ Cut a (-b) h3 U := by
    rintro p ⟨⟨pW, pF⟩, pL⟩
    rcases D.far p pF with h | h
    · left
      by_cases c : 2 * ⟪p, a⟫_ℝ ^ 2 < ‖p‖ ^ 2
      · exact Or.inl ⟨⟨⟨pW, c⟩, h⟩, pL⟩
      · exact Or.inr ⟨by rw [h2_sq]; linarith, h⟩
    · exact Or.inr ⟨by rw [h3_sq]; have := H.third p pW; linarith, h⟩
  have := (mass_mono s).trans ((mass_union _ _).trans (add_le_add_left (mass_union _ _) _))
  unfold caps; linarith

lemma plane_zero {v : E} (hv : v ≠ 0) : mass {p | ⟪p, v⟫_ℝ = 0} = 0 := by
  unfold mass; rw [PatternRule.dir_real, sh_plane hv, mul_zero]

/-- **The swap**: if `T² ≤ 2/3`, the part of the third behind the other side is not larger than what is missing in the cap in front. -/
theorem swap (D : Two a b e y T U) (h1 : h2 ≤ T) (h3' : 3 * T ^ 2 ≤ 2) : caps a b h3 T U ≤ mass (Cut a b h2 h2) := by
  have fr := D.fr
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, fr.na]; norm_num
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, fr.nb]; norm_num
  have ab := fr.ab
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have r1 : refl (a - b) (a + b) = a + b := refl_orth (by simp only [inner_sub_left, inner_add_right, aa, bb, ab, ba]; ring)
  have r2 : refl (a - b) (a - b) = -(a - b) := refl_self _
  have ra : refl (a - b) a = b := by
    have : (2:ℝ) • refl (a - b) a = (2:ℝ) • b := by
      rw [map_add] at r1; rw [map_sub] at r2
      have := congrArg₂ (· + ·) r1 r2
      rw [two_smul, two_smul]; calc _ = _ := by abel
        _ = _ := this
        _ = _ := by abel
    exact smul_right_injective E (two_ne_zero' ℝ) this
  have rb : refl (a - b) b = a := by have := refl_refl (a - b) a; rwa [ra] at this
  -- the isometry
  set R : E ≃ₗᵢ[ℝ] E := (StarBases.refl (a - b)).trans (StarBases.refl b) with hR
  have Ra : R a = -b := by show refl b (refl (a - b) a) = -b; rw [ra, refl_self]
  have Rb : R b = a := by show refl b (refl (a - b) b) = a; rw [rb, refl_orth ba]
  have ka : ∀ p, ⟪R p, b⟫_ℝ = -⟪p, a⟫_ℝ := fun p => by
    have := R.inner_map_map p a; rw [Ra, inner_neg_right] at this; linarith
  have kb : ∀ p, ⟪R p, a⟫_ℝ = ⟪p, b⟫_ℝ := fun p => by
    have := R.inner_map_map p b; rwa [Rb] at this
  set M : Set E := Cut a b h2 h2 ∩ {p | ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ < T * ⟪p, a⟫_ℝ ^ 2} with hM
  have mM : MeasurableSet M := (measurable_Cut _ _ _ _).inter (measurableSet_lt (by fun_prop) (by fun_prop))
  have T0 := D.T0
  have U0 := D.U0
  have TU := D.TU
  have s1 : Cut a (-b) h3 U ⊆ R ⁻¹' M ∪ {p | ⟪p, a + T • b⟫_ℝ = 0} := by
    rintro p ⟨q1, q2⟩
    rw [inner_neg_right] at q2
    rw [h3_sq] at q1
    by_cases h0 : ⟪p, a + T • b⟫_ℝ = 0
    · exact Or.inr h0
    left
    rw [inner_add_right, inner_smul_right] at h0
    have n1 := fr.norm_sq p
    set X := ⟪p, a⟫_ℝ
    set Y := ⟪p, b⟫_ℝ
    have X2 : 0 ≤ X ^ 2 := sq_nonneg _
    have neg : X * Y ≤ 0 := by nlinarith
    have X0 : X ≠ 0 := by
      intro h; rw [h] at q1
      have : Y ≠ 0 := by rintro h'; rw [h, h'] at h0; simp at h0
      have : 0 < Y ^ 2 := by positivity
      nlinarith [sq_nonneg (⟪p, e⟫_ℝ)]
    have X2' : 0 < X ^ 2 := by positivity
    -- `T |Y| ≥ |X|`
    have c1 : X ^ 2 ≤ T * -(X * Y) := by
      have := mul_le_mul_of_nonneg_left q2 T0.le
      rw [← mul_assoc, TU, one_mul] at this; linarith
    have c2 : X ^ 2 ≤ T ^ 2 * Y ^ 2 := by
      have : (X ^ 2) ^ 2 ≤ (T * -(X * Y)) ^ 2 := pow_le_pow_left₀ X2 c1 2
      have : X ^ 2 * X ^ 2 ≤ X ^ 2 * (T ^ 2 * Y ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this X2'
    have Y2 : 3 * X ^ 2 ≤ 2 * Y ^ 2 := by nlinarith [sq_nonneg Y]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h2_sq, LinearIsometryEquiv.norm_map, kb]; show _ ≤ Y ^ 2; linarith
    · rw [ka, kb]; show h2 * Y ^ 2 ≤ Y * -X
      -- `Y² ≤ 2 X²`
      have c3 : Y ^ 2 ≤ 2 * X ^ 2 := by nlinarith [sq_nonneg (⟪p, e⟫_ℝ)]
      refine le_of_sq_le_sq ?_ (by linarith)
      have : (h2 * Y ^ 2) ^ 2 = 1 / 2 * (Y ^ 2 * Y ^ 2) := by rw [mul_pow, h2_sq]; ring
      rw [this]; nlinarith [sq_nonneg Y]
    · show ⟪R p, a⟫_ℝ * ⟪R p, b⟫_ℝ < T * ⟪R p, a⟫_ℝ ^ 2
      rw [ka, kb]; show Y * -X < T * Y ^ 2
      have c4 : (X + T * Y) ^ 2 > 0 := by positivity
      nlinarith
  have ne : a + T • b ≠ 0 := by
    intro h
    have : ⟪a, a + T • b⟫_ℝ = 0 := by rw [h, inner_zero_right]
    rw [inner_add_right, inner_smul_right, aa, ab] at this; norm_num at this
  have k1 := (mass_mono s1).trans (mass_union _ _)
  rw [plane_zero ne, mass_iso R mM, add_zero] at k1
  have dis : Disjoint M (Cut a b h2 T) := disjoint_left.2 fun p h1 h2 => absurd h2.2 (not_le.2 h1.2)
  have k2 := mass_mono (union_subset (inter_subset_left : M ⊆ _) (cut_mono (a := a) (b := b) (z := h2) h1))
  rw [mass_union_eq dis (measurable_Cut _ _ _ _)] at k2
  unfold caps; linarith

lemma cut_zero (h : Frame a b e) {T : ℝ} (hT : 1 ≤ T) : mass (Cut a b h2 T) = 0 := by
  have := cut_le h (T := 1) one_pos h2_pos le_rfl (by rw [h2_sq]; norm_num)
  simp only [zero_div, Real.arctan_zero, mul_zero, sub_zero] at this
  exact le_antisymm ((mass_mono (cut_mono hT)).trans this) (mass_nonneg _)

lemma U_ge (D : Two a b e y T U) : 1 ≤ U := by
  have := D.TU; have := D.le; have := D.U0; nlinarith

/-- **The quarter turn.** -/
theorem turned (H : Ev a W L) (D : Two a b e y T U) :
    mass L + mass (Rest a y W L) ≤ mass L + mass (Low a W) / 2 + mass (Cut a b h2 T) := by
  have T0 := D.T0
  have U0 := D.U0
  have fr := D.fr
  have na := fr.na
  have a0 : a ≠ 0 := by rintro rfl; simp at na
  have b0 : b ≠ 0 := by rintro rfl; have := fr.nb; simp at this
  have aa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, na]; norm_num
  set P : ℝ → E → Set E := fun t c => Low a W ∩ {p | t * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ * ⟪p, c⟫_ℝ} with hP
  have mP : ∀ t c, MeasurableSet (P t c) := fun t c => (measurable_low H.mW).inter (measurableSet_le (by fun_prop) (by fun_prop))
  have X2 : ∀ p ∈ W, 0 < ⟪p, a⟫_ℝ ^ 2 := fun p hp => by have := H.third p hp; nlinarith [sq_nonneg ‖p‖]
  -- both signs
  have two : ∀ t c, 0 < t → ⟪a, c⟫_ℝ = 0 → 2 * mass (P t c) ≤ mass (Low a W ∩ {p | t ^ 2 * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2}) := by
    intro t c t0 ac
    have e1 := mass_iso (StarBases.refl a) (mP t c)
    have m2 : MeasurableSet (StarBases.refl a ⁻¹' P t c) := (StarBases.refl a).continuous.measurable (mP t c)
    have d1 : Disjoint (P t c) (StarBases.refl a ⁻¹' P t c) := disjoint_left.2 fun p h1 h2 => by
      have k1 : t * ⟪p, a⟫_ℝ ^ 2 ≤ _ := h1.2
      have k2 : t * ⟪StarBases.refl a p, a⟫_ℝ ^ 2 ≤ _ := (mem_preimage.1 h2).2
      rw [refl_a na, refl_b ac] at k2
      nlinarith [mul_pos t0 (X2 p h1.1.1)]
    have sq : ∀ p ∈ P t c, t ^ 2 * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2 := fun p hp => by
      have k1 : t * ⟪p, a⟫_ℝ ^ 2 ≤ _ := hp.2
      have x := X2 p hp.1.1
      have k2 := pow_le_pow_left₀ (by positivity) k1 2
      have : ⟪p, a⟫_ℝ ^ 2 * (t ^ 2 * ⟪p, a⟫_ℝ ^ 2) ≤ ⟪p, a⟫_ℝ ^ 2 * ⟪p, c⟫_ℝ ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left this x
    have s : P t c ∪ StarBases.refl a ⁻¹' P t c ⊆ Low a W ∩ {p | t ^ 2 * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2} := by
      rintro p (h | h)
      · exact ⟨h.1, sq p h⟩
      · have h := mem_preimage.1 h
        have k := sq _ h
        have l := h.1.2
        rw [mem_ofPred_eq, refl_a na, neg_sq, LinearIsometryEquiv.norm_map] at l
        rw [refl_a na, refl_b ac, neg_sq] at k
        exact ⟨⟨(H.halfW p).1 h.1.1, l⟩, k⟩
    have := mass_mono s
    rw [mass_union_eq d1 m2, e1] at this; linarith
  have i1 := two T b T0 fr.ab
  have i2 := two U (-b) U0 (by rw [inner_neg_right, fr.ab, neg_zero])
  -- the quarter turn
  obtain ⟨R, Ra, Rw⟩ := turn a0 b0 fr.ab
  set A := Low a W ∩ {p | T ^ 2 * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2} with hA
  set B := Low a W ∩ {p | U ^ 2 * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, -b⟫_ℝ ^ 2} with hB
  have mB : MeasurableSet B := (measurable_low H.mW).inter (measurableSet_le (by fun_prop) (by fun_prop))
  have e1 := mass_iso R mB
  have m2 : MeasurableSet (R ⁻¹' B) := R.continuous.measurable mB
  have pa : ∀ p, ⟪R p, a⟫_ℝ = ⟪p, a⟫_ℝ := fun p => by have := R.inner_map_map p a; rwa [Ra] at this
  obtain ⟨w1, w2⟩ := Rw b fr.ab
  -- `⟪R p, b⟫² + ⟪p, b⟫² = ` the horizontal part
  have hz : ∀ p, ‖p‖ ^ 2 = ⟪p, a⟫_ℝ ^ 2 + ⟪R p, b⟫_ℝ ^ 2 + ⟪R p, R b⟫_ℝ ^ 2 := fun p => by
    have := (Frame.norm_sq (a := a) (b := b) (c := R b) ⟨na, fr.nb, by rw [LinearIsometryEquiv.norm_map]; exact fr.nb, fr.ab, w1, w2⟩ (R p))
    rwa [LinearIsometryEquiv.norm_map, pa] at this
  have TU2 : 2 ≤ T ^ 2 + U ^ 2 := by nlinarith [sq_nonneg (T - U), D.TU]
  have dis : Disjoint A (R ⁻¹' B) := disjoint_left.2 fun p h1 h2 => by
    have k1 : T ^ 2 * ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2 := h1.2
    have k2 : U ^ 2 * ⟪R p, a⟫_ℝ ^ 2 ≤ ⟪R p, -b⟫_ℝ ^ 2 := (mem_preimage.1 h2).2
    rw [pa, inner_neg_right, neg_sq] at k2
    have k3 := hz p
    rw [R.inner_map_map] at k3
    have := H.third p h1.1.1
    nlinarith [X2 p h1.1.1]
  have s : A ∪ R ⁻¹' B ⊆ Low a W := by
    rintro p (h | h)
    · exact h.1
    · have h := (mem_preimage.1 h).1
      have l := h.2
      rw [mem_ofPred_eq, pa, LinearIsometryEquiv.norm_map] at l
      exact ⟨(H.quarter R Ra Rw p).1 h.1, l⟩
  have i3 := mass_mono s
  rw [mass_union_eq dis m2, e1] at i3
  have s2 : Rest a y W L ⊆ (P T b ∪ P U (-b)) ∪ (Cut a b h2 T ∪ Cut a (-b) h2 U) := by
    rintro p ⟨⟨pW, pF⟩, pL⟩
    by_cases c : 2 * ⟪p, a⟫_ℝ ^ 2 < ‖p‖ ^ 2
    · exact Or.inl ((D.far p pF).imp (fun h => ⟨⟨pW, c⟩, h⟩) fun h => ⟨⟨pW, c⟩, h⟩)
    · exact Or.inr ((D.far p pF).imp (fun h => ⟨by rw [h2_sq]; linarith, h⟩) fun h => ⟨by rw [h2_sq]; linarith, h⟩)
  have := (mass_mono s2).trans ((mass_union _ _).trans (add_le_add (mass_union _ _) (mass_union _ _)))
  rw [cut_zero (frame_neg fr) (U_ge D)] at this
  linarith

/-- All of `W`. -/
theorem whole (H : Ev a W L) (D : Two a b e y T U) :
    mass L + mass (Rest a y W L) ≤ mass (Low a W) + mass (Cut a b h2 T) := by
  have mR : MeasurableSet (Rest a y W L) := (H.mW.inter (measurableSet_le (by fun_prop) (by fun_prop))).diff H.mL
  have dis : Disjoint L (Rest a y W L) := disjoint_left.2 fun p h1 h2 => h2.2 h1
  have s : L ∪ Rest a y W L ⊆ Low a W ∪ (Cut a b h2 T ∪ Cut a (-b) h2 U) := by
    rintro p (h | ⟨⟨pW, pF⟩, pL⟩)
    · exact Or.inl ⟨H.sub h, H.low p h⟩
    by_cases c : 2 * ⟪p, a⟫_ℝ ^ 2 < ‖p‖ ^ 2
    · exact Or.inl ⟨pW, c⟩
    · exact Or.inr ((D.far p pF).imp (fun h => ⟨by rw [h2_sq]; linarith, h⟩) fun h => ⟨by rw [h2_sq]; linarith, h⟩)
  have := (mass_mono s).trans ((mass_union _ _).trans (add_le_add_right (mass_union _ _) _))
  rw [mass_union_eq dis mR, cut_zero (frame_neg D.fr) (U_ge D), add_zero] at this
  exact this

end VirtualContact
