import LoopSeries.Private
import Mathlib.GroupTheory.CosetCover

/-!
# Rays in space: the family of a list of bases, and local probabilities from a point of the sphere
-/

open Finset
open scoped InnerProductSpace
open TriangleRules Cutting

namespace LoopSeries

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-! ### Vectors -/

theorem no_four {f : Fin 4 → E} (h0 : ∀ i, f i ≠ 0) (h : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) : False := by
  have := (linearIndependent_of_ne_zero_of_inner_eq_zero h0 fun i j hij => h i j hij).fintype_card_le_finrank
  simp at this

theorem proj_nonneg (u v : E) : 0 ≤ proj u v := div_nonneg (sq_nonneg _) real_inner_self_nonneg

theorem proj_eq_zero {u v : E} (hv : v ≠ 0) : proj u v = 0 ↔ ⟪u, v⟫_ℝ = 0 := by
  unfold proj; simp [hv]

/-- The projections on orthogonal nonzero vectors: the rest of `u` has the rest of the squared length. -/
theorem parseval {u a b c : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) :
    u = (⟪u, a⟫_ℝ / ⟪a, a⟫_ℝ) • a + (⟪u, b⟫_ℝ / ⟪b, b⟫_ℝ) • b + (⟪u, c⟫_ℝ / ⟪c, c⟫_ℝ) • c := by
  have A : ⟪a, a⟫_ℝ ≠ 0 := inner_self_ne_zero.2 ha
  have B : ⟪b, b⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hb
  have C : ⟪c, c⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hc
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm, ab]
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm, ac]
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm, bc]
  by_contra hne
  set r := u - ((⟪u, a⟫_ℝ / ⟪a, a⟫_ℝ) • a + (⟪u, b⟫_ℝ / ⟪b, b⟫_ℝ) • b + (⟪u, c⟫_ℝ / ⟪c, c⟫_ℝ) • c) with hr
  have r0 : r ≠ 0 := sub_ne_zero.2 hne
  have ra : ⟪r, a⟫_ℝ = 0 := by
    rw [hr]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, ba, ca]; field_simp; ring
  have rb : ⟪r, b⟫_ℝ = 0 := by
    rw [hr]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, ab, cb]; field_simp; ring
  have rc : ⟪r, c⟫_ℝ = 0 := by
    rw [hr]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, ac, bc]; field_simp; ring
  have ar : ⟪a, r⟫_ℝ = 0 := by rw [real_inner_comm, ra]
  have br : ⟪b, r⟫_ℝ = 0 := by rw [real_inner_comm, rb]
  have cr : ⟪c, r⟫_ℝ = 0 := by rw [real_inner_comm, rc]
  refine no_four (f := ![r, a, b, c]) ?_ ?_
  · intro i; fin_cases i <;> assumption
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

theorem proj_sum {u a b c : E} (hu : ‖u‖ = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0)
    (bc : ⟪b, c⟫_ℝ = 0) : proj u a + proj u b + proj u c = 1 := by
  have A : ⟪a, a⟫_ℝ ≠ 0 := inner_self_ne_zero.2 ha
  have B : ⟪b, b⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hb
  have C : ⟪c, c⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hc
  have h := congrArg (fun z => ⟪u, z⟫_ℝ) (parseval (u := u) ha hb hc ab ac bc)
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq u, hu] at h
  unfold proj
  rw [one_pow] at h
  rw [h]; ring

theorem proj_le_one {u v : E} (hu : ‖u‖ = 1) : proj u v ≤ 1 := by
  unfold proj
  refine div_le_one_of_le₀ ?_ real_inner_self_nonneg
  have := real_inner_mul_inner_self_le u v
  rw [real_inner_self_eq_norm_sq u, hu] at this
  nlinarith

theorem proj_eq_one {u v : E} (hu : ‖u‖ = 1) (hv : v ≠ 0) (h : proj u v = 1) : ∃ r : ℝ, u = r • v := by
  have A : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hv
  refine ⟨⟪u, v⟫_ℝ / ⟪v, v⟫_ℝ, sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)⟩
  unfold proj at h
  rw [div_eq_one_iff_eq A] at h
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq u, hu, real_inner_comm u v]
  field_simp; linarith

theorem proj_add_lt {u v w : E} (hu : ‖u‖ = 1) (hv : v ≠ 0) (hw : w ≠ 0) (vw : ⟪v, w⟫_ℝ = 0) (h : ∀ r s : ℝ, u ≠ r • v + s • w) :
    proj u v + proj u w < 1 := by
  have A : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hv
  have B : ⟪w, w⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hw
  have h0 := real_inner_self_pos.2 (sub_ne_zero.2 (h (⟪u, v⟫_ℝ / ⟪v, v⟫_ℝ) (⟪u, w⟫_ℝ / ⟪w, w⟫_ℝ)))
  have wv : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm, vw]
  have e : ⟪u - ((⟪u, v⟫_ℝ / ⟪v, v⟫_ℝ) • v + (⟪u, w⟫_ℝ / ⟪w, w⟫_ℝ) • w), u - ((⟪u, v⟫_ℝ / ⟪v, v⟫_ℝ) • v + (⟪u, w⟫_ℝ / ⟪w, w⟫_ℝ) • w)⟫_ℝ
      = 1 - (proj u v + proj u w) := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq u, hu, real_inner_comm u v, real_inner_comm u w, vw, wv]
    unfold proj; field_simp; ring
  linarith

/-! ### The family -/

theorem site_card (hT : Realizes x T) (F : {F : Finset V // IsSite x T F}) : ((ofRays x T).rays F).card ≤ 3 := by
  classical
  obtain ⟨F, hF | ⟨v, w, -, -, h, -⟩⟩ := F
  · exact (hT F hF).1.le
  · have : F = {v, w} := by ext z; simp [h]
    change F.card ≤ 3
    rw [this]; exact card_le_two.trans (by norm_num)

theorem amo_iff (hT : Realizes x T) (c : Set V) :
    (∀ F, ∀ v ∈ (ofRays x T).rays F, ∀ w ∈ (ofRays x T).rays F, v ∈ c → w ∈ c → v = w) ↔ NoRightAngle x c := by
  classical
  constructor
  · intro h v hv w hw hvw h0
    by_cases ht : ∃ t ∈ T, v ∈ t ∧ w ∈ t
    · obtain ⟨t, ht, h1, h2⟩ := ht
      exact hvw (h ⟨t, Or.inl ht⟩ v h1 w h2 hv hw)
    · refine hvw (h ⟨{v, w}, Or.inr ⟨v, w, hvw, h0, by simp, fun t ht' hs => ht ⟨t, ht', hs (by simp), hs (by simp)⟩⟩⟩ v ?_ w ?_ hv hw)
      · change v ∈ ({v, w} : Finset V); simp
      · change w ∈ ({v, w} : Finset V); simp
  · rintro h ⟨F, hF | ⟨a, b, hab, h0, hr, hs⟩⟩ v hv w hw hvc hwc
    · by_contra hvw; exact h v hvc w hwc hvw ((hT F hF).2.2 v hv w hw hvw)
    · by_contra hvw
      refine h v hvc w hwc hvw ?_
      rcases (hr v).1 hv with rfl | rfl <;> rcases (hr w).1 hw with rfl | rfl
      · exact absurd rfl hvw
      · exact h0
      · rw [real_inner_comm]; exact h0
      · exact absurd rfl hvw

/-- The colourings of the family are the colourings of the rays. -/
theorem colouring_iff (hT : Realizes x T) (c : Set V) : (ofRays x T).IsColouring c ↔ RayColouring x T c := by
  unfold Family.IsColouring RayColouring
  rw [amo_iff hT]
  exact and_congr_right fun _ => ⟨fun h t ht => h ⟨t, Or.inl ht⟩ ht, fun h F hF => h F.1 hF⟩

theorem colouringWithout_iff (hT : Realizes x T) (a : V) (c : Set V) :
    (ofRays x T).IsColouringWithout a c ↔ RayColouringWithout x T a c := by
  unfold Family.IsColouringWithout RayColouringWithout
  rw [amo_iff hT]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h t ht => h ⟨t, Or.inl ht⟩ ht, fun h F hF => h F.1 hF⟩

theorem uncolourable_iff (hT : Realizes x T) : (¬∃ c, (ofRays x T).IsColouring c) ↔ VectorUncolourable x T := by
  simp_rw [colouring_iff hT]
  constructor
  · intro h c hc
    by_contra hn
    push Not at hn
    exact h ⟨c, hc, hn⟩
  · rintro h ⟨c, hc, hit⟩
    obtain ⟨t, ht, hn⟩ := h c hc
    obtain ⟨v, hv, hvc⟩ := hit t ht
    exact hn v hv hvc

/-- Sums over the sites, for any function of the rays. -/
theorem admissible_of (hT : Realizes x T) {p : V → ℝ} (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v < 1)
    (h3 : ∀ a b c, x a ≠ 0 → x b ≠ 0 → x c ≠ 0 → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x c⟫_ℝ = 0 → ⟪x b, x c⟫_ℝ = 0 → p a + p b + p c = 1)
    (h2 : ∀ a b, a ≠ b → ⟪x a, x b⟫_ℝ = 0 → (∀ t ∈ T, a ∈ t → b ∉ t) → p a + p b < 1) : (ofRays x T).Admissible p := by
  classical
  refine ⟨h0, h1, fun F hF => ?_, ?_⟩
  · obtain ⟨hc, hn, ho⟩ := hT F.1 hF
    obtain ⟨a, b, c, ab, ac, bc, e⟩ := card_eq_three.1 hc
    change ∑ v ∈ F.1, p v = 1
    have ha : a ∈ F.1 := by rw [e]; simp
    have hb : b ∈ F.1 := by rw [e]; simp
    have hc' : c ∈ F.1 := by rw [e]; simp
    rw [e, sum_insert (by simp [ab, ac]), sum_pair bc, ← add_assoc]
    exact h3 a b c (hn a ha) (hn b hb) (hn c hc') (ho a ha b hb ab) (ho a ha c hc' ac) (ho b hb c hc' bc)
  · rintro ⟨F, hF⟩ hnb
    rcases hF with hF | ⟨a, b, ab, o, hr, hs⟩
    · exact absurd hF hnb
    · have e : F = {a, b} := by ext z; simp [hr]
      change ∑ v ∈ F, p v < 1
      rw [e, sum_pair ab]
      exact h2 a b ab o fun t ht hat hbt => hs t ht (by rw [e]; intro z hz; rcases mem_insert.1 hz with rfl | hz; exacts [hat, mem_singleton.1 hz ▸ hbt])

/-- **First choice of `p`**: one third everywhere. -/
theorem thirds_admissible (hT : Realizes x T) : (ofRays x T).Admissible fun _ => 1 / 3 :=
  admissible_of hT (fun _ => by norm_num) (fun _ => by norm_num) (fun _ _ _ _ _ _ _ _ _ => by norm_num) fun _ _ _ _ _ => by norm_num

/-- **Second choice of `p`**: the squared projection of a unit vector `u` that is on no ray, at a right angle to no ray, and in no plane of
an orthogonal pair. -/
theorem proj_admissible (hx : IsRays x) (hT : Realizes x T) {u : E} (hu : ‖u‖ = 1) (h0 : ∀ v, ⟪u, x v⟫_ℝ ≠ 0) (h1 : ∀ v (r : ℝ), u ≠ r • x v)
    (h2 : ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → ∀ r s : ℝ, u ≠ r • x v + s • x w) :
    (ofRays x T).Admissible (fun v => proj u (x v)) ∧ ∀ v, 0 < proj u (x v) := by
  refine ⟨admissible_of hT (fun v => proj_nonneg _ _) (fun v => ?_) (fun a b c ha hb hc ab ac bc => proj_sum hu ha hb hc ab ac bc)
    fun a b hab o _ => proj_add_lt hu (hx.ne_zero a) (hx.ne_zero b) o (h2 a b hab o), fun v => ?_⟩
  · refine lt_of_le_of_ne (proj_le_one hu) fun e => ?_
    obtain ⟨r, hr⟩ := proj_eq_one hu (hx.ne_zero v) e
    exact h1 v r hr
  · exact lt_of_le_of_ne (proj_nonneg _ _) fun e => h0 v ((proj_eq_zero (hx.ne_zero v)).1 e.symm)

/-- Such unit vectors exist. -/
theorem exists_generic [Finite V] (hx : IsRays x) : ∃ u : E, ‖u‖ = 1 ∧ (∀ v, ⟪u, x v⟫_ℝ ≠ 0) ∧ (∀ v (r : ℝ), u ≠ r • x v) ∧
    ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → ∀ r s : ℝ, u ≠ r • x v + s • x w := by
  classical
  have := Fintype.ofFinite V
  let P : V ⊕ V × V → Submodule ℝ E := Sum.elim (fun v => (ℝ ∙ x v)ᗮ) fun z => Submodule.span ℝ {x z.1, x z.2}
  have key := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := E) (s := univ.image P) (by
    rw [mem_image]
    rintro ⟨i, -, hi⟩
    rcases i with v | ⟨v, w⟩
    · have : x v ∈ (ℝ ∙ x v)ᗮ := by change P (.inl v) = ⊤ at hi; rw [show (ℝ ∙ x v)ᗮ = P (.inl v) from rfl, hi]; trivial
      exact hx.ne_zero v (inner_self_eq_zero (𝕜 := ℝ).1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 this))
    · have h1 : Module.finrank ℝ (Submodule.span ℝ ({x v, x w} : Set E)) ≤ 2 := by
        have h := finrank_span_finset_le_card (R := ℝ) ({x v, x w} : Finset E)
        have e : (({x v, x w} : Finset E) : Set E) = {x v, x w} := by simp
        rw [e] at h
        exact h.trans card_le_two
      change Submodule.span ℝ {x v, x w} = ⊤ at hi
      rw [hi, finrank_top] at h1
      simp at h1)
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 key
  have hz' : ∀ i, z ∉ P i := fun i hi => hz (Set.mem_biUnion (mem_coe.2 (mem_image_of_mem P (mem_univ i))) hi)
  have hn : ∀ v, ⟪z, x v⟫_ℝ ≠ 0 := fun v h => hz' (.inl v) (Submodule.mem_orthogonal_singleton_iff_inner_left.2 h)
  have hp : ∀ v w (r s : ℝ), z ≠ r • x v + s • x w := fun v w r s h => hz' (.inr (v, w)) (Submodule.mem_span_pair.2 ⟨r, s, h.symm⟩)
  by_cases z0 : z = 0
  · -- only possible without rays
    have ne : IsEmpty V := ⟨fun v => hn v (by simp [z0])⟩
    exact ⟨EuclideanSpace.single 0 1, by simp, fun v => ne.elim v, fun v => ne.elim v, fun v => ne.elim v⟩
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 z0
  have back : ∀ y : E, ‖z‖⁻¹ • z = y → z = ‖z‖ • y := fun y h => by rw [← h, smul_smul, mul_inv_cancel₀ nz, one_smul]
  refine ⟨‖z‖⁻¹ • z, norm_smul_inv_norm (𝕜 := ℝ) z0, fun v => ?_, fun v r h => ?_, fun v w _ _ r s h => ?_⟩
  · rw [real_inner_smul_left]; exact mul_ne_zero (inv_ne_zero nz) (hn v)
  · refine hp v v (‖z‖ * r) 0 ?_
    rw [zero_smul, add_zero, mul_smul]; exact back _ h
  · refine hp v w (‖z‖ * r) (‖z‖ * s) ?_
    rw [mul_smul, mul_smul, ← smul_add]; exact back _ h

/-- **The choice of 083b**: `p v = (1 - (u·v)²)/2`, for a unit vector `u` that is not at a right angle to both rays of an extra pair. -/
theorem half_admissible (hx : IsRays x) (hT : Realizes x T) {u : E} (hu : ‖u‖ = 1)
    (h2 : ∀ a b, a ≠ b → ⟪x a, x b⟫_ℝ = 0 → (∀ t ∈ T, a ∈ t → b ∉ t) → ⟪u, x a⟫_ℝ ≠ 0 ∨ ⟪u, x b⟫_ℝ ≠ 0) :
    (ofRays x T).Admissible fun v => (1 - proj u (x v)) / 2 := by
  refine admissible_of hT (fun v => by linarith [proj_le_one (v := x v) hu]) (fun v => by linarith [proj_nonneg u (x v)])
    (fun a b c ha hb hc ab ac bc => by linarith [proj_sum hu ha hb hc ab ac bc]) fun a b hab o hl => ?_
  have pos : ∀ v, ⟪u, x v⟫_ℝ ≠ 0 → 0 < proj u (x v) := fun v h =>
    lt_of_le_of_ne (proj_nonneg _ _) fun e => h ((proj_eq_zero (hx.ne_zero v)).1 e.symm)
  rcases h2 a b hab o hl with h | h
  · linarith [pos a h, proj_nonneg u (x b)]
  · linarith [pos b h, proj_nonneg u (x a)]

end LoopSeries
