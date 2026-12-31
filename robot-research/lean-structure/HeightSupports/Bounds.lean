import HeightSupports.Statement

/-!
# Section 1 of 056bc: the interval for the height of a ray

`support_interval` is (1); `span_bound` the general form with a set `D`; `pair_bound` the case of two perpendicular rays.
Additions: `two_le_forbidSize`, `three_le_forceSize`, `ten_le`, `mate_forbid`, `one_mate`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (height_sum)
open NineCuts (bud Both budget)

namespace HeightSupports

variable {V : Type} {H H' : SimpleGraph V} {S S' : Set V} {F F' G : Finset (Finset V)} {x : V → E} {X : E} {v : V}

/-! ### The table -/

theorem bud_nonneg {k : ℕ} (hk : k ≤ 8) : 0 ≤ bud k := by
  interval_cases k <;> simp only [bud] <;> norm_num

theorem bud_lt_one {k : ℕ} (hk : k ≤ 8) : bud k < 1 := by
  interval_cases k <;> simp only [bud] <;> norm_num

theorem B_nat {k : ℕ} (hk : k ≤ 8) : B k = bud k := by
  unfold B; rw [ite_eq_left (by exact_mod_cast hk)]; rfl

theorem B_big {k : ℕ∞} (hk : ¬k ≤ 8) : B k = 1 := ite_eq_right hk

theorem B_top : B ⊤ = 1 := B_big (by simp)

theorem le_eight {k : ℕ∞} (hk : k ≤ 8) : ∃ n : ℕ, n ≤ 8 ∧ k = n := by
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) hk)
  exact ⟨n, by exact_mod_cast hk, rfl⟩

theorem B_nonneg (k : ℕ∞) : 0 ≤ B k := by
  by_cases h : k ≤ 8
  · obtain ⟨n, hn, rfl⟩ := le_eight h; rw [B_nat hn]; exact bud_nonneg hn
  · rw [B_big h]; norm_num

theorem B_le_one (k : ℕ∞) : B k ≤ 1 := by
  by_cases h : k ≤ 8
  · obtain ⟨n, hn, rfl⟩ := le_eight h; rw [B_nat hn]; exact (bud_lt_one hn).le
  · rw [B_big h]

theorem bud_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 8) : bud i ≤ bud j := by
  have : i ≤ 8 := by omega
  interval_cases j <;> interval_cases i <;> first | exact le_rfl | (simp only [bud]; norm_num)

theorem B_mono : Monotone B := by
  intro a b h
  by_cases hb : b ≤ 8
  · obtain ⟨n, hn, rfl⟩ := le_eight hb
    obtain ⟨m, hm, rfl⟩ := le_eight (h.trans hb)
    rw [B_nat hn, B_nat hm]; exact bud_mono (by exact_mod_cast h) hn
  · rw [B_big hb]; exact B_le_one a

/-- **027h (1)** in terms of `B`: at least ten together, if both are positive and the values add up to at least 1. -/
theorem ten_of_sum {i j : ℕ∞} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : 1 ≤ B i + B j) : 10 ≤ i + j := by
  by_contra hcon
  have hc : i + j < 10 := not_le.1 hcon
  have i9 : i ≠ ⊤ := by rintro rfl; simp at hc
  have j9 : j ≠ ⊤ := by rintro rfl; simp at hc
  obtain ⟨a, rfl⟩ := ENat.ne_top_iff_exists.1 i9
  obtain ⟨b, rfl⟩ := ENat.ne_top_iff_exists.1 j9
  have ha : 1 ≤ a := by exact_mod_cast hi
  have hb : 1 ≤ b := by exact_mod_cast hj
  have hc : a + b < 10 := by exact_mod_cast hc
  rw [B_nat (by omega), B_nat (by omega)] at h
  linarith [NineCuts.two_sum ha hb (by omega)]

/-! ### Squared cosines -/

theorem cosSq_nonneg' (u w : E) : 0 ≤ cosSq u w := by unfold cosSq; positivity

theorem cosSq_le_one (u w : E) : cosSq u w ≤ 1 := by
  unfold cosSq
  rw [← mul_pow, ← sq_abs ⟪u, w⟫_ℝ]
  exact div_le_one_of_le₀ (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u w) 2) (by positivity)

theorem cosSq_eq_zero {u w : E} (hu : u ≠ 0) (hw : w ≠ 0) : cosSq u w = 0 ↔ ⟪u, w⟫_ℝ = 0 := by
  unfold cosSq
  have := norm_ne_zero_iff.2 hu
  have := norm_ne_zero_iff.2 hw
  rw [div_eq_zero_iff, or_iff_left (by positivity), pow_eq_zero_iff two_ne_zero]

/-! ### The basic step -/

/-- **"In each application a selection with the two prescriptions and all true perpendicularities would restrict to a selection with the specified
pairs."**  If the directions `X` and `w` can both be 1 over `G` for all true right angles, the witness is a selection for the weakened problem,
and it contains no ray perpendicular to `w`. -/
theorem weaken (h : Realises H S F x X) {w : E} (hb : Both x X w G) :
    ∃ c, Indep H S c ∧ Meets G c ∧ NoRightAngle x c ∧ ∀ a ∈ c, ⟪X, x a⟫_ℝ ≠ 0 ∧ ⟪w, x a⟫_ℝ ≠ 0 := by
  obtain ⟨-, c, c1, c2, c3⟩ := hb
  exact ⟨c, ⟨fun a ha => h.active a (c3 a ha).1, fun a ha b hb hab => c1 a ha b hb hab.ne (h.pairs a b hab)⟩, c2, c1, c3⟩

/-- A support of the first kind forbids `X` and `v` together. -/
theorem not_both_of_select (h : Realises H S F x X) (hs : ¬CanSelect H S G v) : ¬Both x X (x v) G := by
  intro hb
  obtain ⟨c, c1, c2, c3, c4⟩ := weaken h hb
  refine hs ⟨insert v c, ⟨?_, ?_⟩, fun t ht => ?_, Set.mem_insert _ _⟩
  · rintro a (rfl | ha)
    · exact h.active _ hb.1
    · exact c1.1 ha
  · rintro a (rfl | ha) b (rfl | hb') hab
    · exact H.loopless.irrefl _ hab
    · exact (c4 b hb').2 (h.pairs _ _ hab)
    · exact (c4 a ha).2 (by rw [real_inner_comm]; exact h.pairs _ _ hab)
    · exact c1.2 a ha b hb' hab
  · obtain ⟨a, a1, a2⟩ := c2 t ht; exact ⟨a, a1, Or.inr a2⟩

/-- A subfamily that requires a member of `D` forbids `X` together with every direction perpendicular to `D`. -/
theorem not_both_of_requires (h : Realises H S F x X) {D : Set V} (hs : Requires H S G D) {w : E} (hw : ∀ a ∈ D, ⟪w, x a⟫_ℝ = 0) : ¬Both x X w G := by
  intro hb
  obtain ⟨c, c1, c2, -, c4⟩ := weaken h hb
  obtain ⟨a, aD, ac⟩ := hs c c1 c2
  exact (c4 a ac).2 (hw a aD)

theorem requires_singleton : Requires H S G {v} ↔ ¬CanOmit H S G v := by
  constructor
  · rintro h ⟨c, c1, c2, c3⟩
    obtain ⟨a, rfl, ha⟩ := h c c1 c2; exact c3 ha
  · intro h c c1 c2
    by_contra hcon
    exact h ⟨c, c1, c2, fun hv => hcon ⟨v, rfl, hv⟩⟩

/-! ### The bounds for one subfamily -/

/-- The upper bound from one subfamily. -/
theorem upper_of_support (h : Realises H S F x X) (hG : G ⊆ F) (hs : ¬CanSelect H S G v) : cosSq X (x v) ≤ B G.card := by
  by_cases h8 : G.card ≤ 8
  · rw [B_nat h8]
    exact budget h.rays (fun t ht => h.bases t (hG ht)) h8 le_rfl h.pole (h.rays.ne_zero v) (not_both_of_select h hs)
  · rw [B_big (by exact_mod_cast h8)]; exact cosSq_le_one _ _

/-- A subfamily that requires a member of `D`: every direction `w` perpendicular to `D` has squared overlap at most `B(k)` with `X`. -/
theorem perp_bound (h : Realises H S F x X) (hG : G ⊆ F) {D : Set V} (hs : Requires H S G D) {w : E} (w0 : w ≠ 0) (hw : ∀ a ∈ D, ⟪w, x a⟫_ℝ = 0) :
    cosSq X w ≤ B G.card := by
  by_cases h8 : G.card ≤ 8
  · rw [B_nat h8]
    exact budget h.rays (fun t ht => h.bases t (hG ht)) h8 le_rfl h.pole w0 (not_both_of_requires h hs hw)
  · rw [B_big (by exact_mod_cast h8)]; exact cosSq_le_one _ _

/-- The lower bound from one subfamily. -/
theorem lower_of_support (h : Realises H S F x X) (hG : G ⊆ F) (hs : ¬CanOmit H S G v) : 1 - B G.card ≤ cosSq X (x v) := by
  obtain ⟨w, w0, w1, w2⟩ := NineCuts.exists_perp X h.pole (h.rays.ne_zero v)
  have := perp_bound h hG (requires_singleton.2 hs) w0 (by rintro a rfl; rw [real_inner_comm]; exact w1)
  linarith

/-- **The general form.**  If a subfamily of size `k` requires selecting some member of `D`, the squared norm of the orthogonal projection of the unit
vector of `X` onto the span of `D` is at least `1 - B(k)`.  `D` may be any set, also empty. -/
theorem span_bound (h : Realises H S F x X) (hG : G ⊆ F) {D : Set V} (hs : Requires H S G D) :
    1 - B G.card ≤ ‖(Submodule.span ℝ (x '' D)).starProjection X‖ ^ 2 / ‖X‖ ^ 2 := by
  set K := Submodule.span ℝ (x '' D) with hK
  have nX : 0 < ‖X‖ ^ 2 := by have := norm_pos_iff.2 h.pole; positivity
  set w := X - K.starProjection X with hwdef
  have hwK : ∀ u ∈ K, ⟪w, u⟫_ℝ = 0 := fun u hu => by
    have := (K.mem_orthogonal' w).1 (K.sub_starProjection_mem_orthogonal X) u hu
    exact this
  have hP : ⟪w, K.starProjection X⟫_ℝ = 0 := hwK _ (K.starProjection_apply_mem X)
  have hXw : ⟪X, w⟫_ℝ = ‖w‖ ^ 2 := by
    have e : X = w + K.starProjection X := by rw [hwdef]; abel
    nth_rw 1 [e]
    rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm, hP, add_zero]
  have pyth : ‖X‖ ^ 2 = ‖w‖ ^ 2 + ‖K.starProjection X‖ ^ 2 := by
    have e : X = w + K.starProjection X := by rw [hwdef]; abel
    nth_rw 1 [e]
    rw [norm_add_sq_real, hP]; ring
  by_cases w0 : w = 0
  · rw [w0, norm_zero] at pyth
    have : ‖K.starProjection X‖ ^ 2 / ‖X‖ ^ 2 = 1 := by rw [← pyth_aux pyth]; exact div_self nX.ne'
    rw [this]; linarith [B_nonneg (G.card : ℕ∞)]
  · have hb := perp_bound h hG hs w0 fun a ha => hwK _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    have nw : 0 < ‖w‖ ^ 2 := by have := norm_pos_iff.2 w0; positivity
    have e : cosSq X w = ‖w‖ ^ 2 / ‖X‖ ^ 2 := by
      unfold cosSq; rw [hXw]; field_simp
    rw [e] at hb
    have : ‖K.starProjection X‖ ^ 2 / ‖X‖ ^ 2 = 1 - ‖w‖ ^ 2 / ‖X‖ ^ 2 := by
      rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← pyth, div_self nX.ne']
    rw [this]; linarith
where
  pyth_aux {a b : ℝ} (h : a = 0 ^ 2 + b) : a = b := by rw [h]; ring

/-- **Two perpendicular rays**: `D = {u, v}` gives a lower bound on `c(u) + c(v)`. -/
theorem pair_bound (h : Realises H S F x X) (hG : G ⊆ F) {u : V} (huv : ⟪x u, x v⟫_ℝ = 0) (hs : Requires H S G {u, v}) :
    1 - B G.card ≤ cosSq X (x u) + cosSq X (x v) := by
  obtain ⟨n, n0, n1, n2, n3⟩ := third_axis (h.rays.ne_zero u) (h.rays.ne_zero v) huv
  have hb := perp_bound h hG hs n0 (by rintro a (rfl | rfl); exacts [n1, n2])
  linarith [n3 X h.pole]
where
  /-- the common perpendicular of two perpendicular rays, with the sum of the three squared cosines -/
  third_axis {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) :
      ∃ n : E, n ≠ 0 ∧ ⟪n, a⟫_ℝ = 0 ∧ ⟪n, b⟫_ℝ = 0 ∧ ∀ y : E, y ≠ 0 → cosSq y a + cosSq y b + cosSq y n = 1 := by
    have hfin : Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) < Module.finrank ℝ E := by
      refine lt_of_le_of_lt (finrank_span_le_card _) ?_
      have : Module.finrank ℝ E = 3 := by simp [TriangleRules.E]
      rw [this]
      have : ({a, b} : Set E).toFinset.card ≤ 2 := by
        classical
        rw [Set.toFinset_insert, Set.toFinset_singleton]; exact Finset.card_le_two
      omega
    obtain ⟨n, n0, hn⟩ : ∃ n : E, n ≠ 0 ∧ n ∈ (Submodule.span ℝ ({a, b} : Set E))ᗮ := by
      by_contra hcon
      push Not at hcon
      have : (Submodule.span ℝ ({a, b} : Set E))ᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro n hn; by_contra n0; exact hcon n n0 hn
      rw [Submodule.orthogonal_eq_bot_iff] at this
      rw [this, finrank_top] at hfin
      exact lt_irrefl _ hfin
    have na : ⟪n, a⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).1 hn a (Submodule.subset_span (by simp))
    have nb : ⟪n, b⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).1 hn b (Submodule.subset_span (by simp))
    refine ⟨n, n0, na, nb, fun y hy => ?_⟩
    have := SevenApart.sum_one (SevenApart.nn_norm hy) (SevenApart.nn_norm ha) (SevenApart.nn_norm hb) (SevenApart.nn_norm n0)
      (SevenApart.nn_orth hab) (SevenApart.nn_orth (by rw [real_inner_comm]; exact na)) (SevenApart.nn_orth (by rw [real_inner_comm]; exact nb))
    rwa [SevenApart.nn_sq, SevenApart.nn_sq, SevenApart.nn_sq] at this

/-! ### The smallest supports, and (1) -/

/-- An infimum of sizes is attained or infinite. -/
theorem size_cases (P : Finset (Finset V) → Prop) :
    (⨅ (G : Finset (Finset V)) (_ : P G), (G.card : ℕ∞)) = ⊤ ∨ ∃ G, P G ∧ (⨅ (G : Finset (Finset V)) (_ : P G), (G.card : ℕ∞)) = G.card := by
  classical
  by_cases h : ∃ G, P G
  · right
    have hn : ∃ n, ∃ G, P G ∧ G.card = n := by obtain ⟨G, hG⟩ := h; exact ⟨_, G, hG, rfl⟩
    obtain ⟨G, hG, e⟩ := Nat.find_spec hn
    refine ⟨G, hG, le_antisymm (iInf₂_le G hG) (le_iInf₂ fun G' h' => ?_)⟩
    rw [e]; exact_mod_cast Nat.find_min' hn ⟨G', h', rfl⟩
  · left
    push Not at h
    simp only [iInf_eq_top]
    exact fun G hG => absurd hG (h G)

theorem forbidSize_cases (v : V) : forbidSize H S F v = ⊤ ∨ ∃ G, G ⊆ F ∧ ¬CanSelect H S G v ∧ forbidSize H S F v = G.card := by
  rcases size_cases fun G => G ⊆ F ∧ ¬CanSelect H S G v with h | ⟨G, h1, h2⟩
  exacts [Or.inl h, Or.inr ⟨G, h1.1, h1.2, h2⟩]

theorem forceSize_cases (v : V) : forceSize H S F v = ⊤ ∨ ∃ G, G ⊆ F ∧ ¬CanOmit H S G v ∧ forceSize H S F v = G.card := by
  rcases size_cases fun G => G ⊆ F ∧ ¬CanOmit H S G v with h | ⟨G, h1, h2⟩
  exacts [Or.inl h, Or.inr ⟨G, h1.1, h1.2, h2⟩]

theorem forbidSize_le (hG : G ⊆ F) (h : ¬CanSelect H S G v) : forbidSize H S F v ≤ G.card := iInf₂_le G ⟨hG, h⟩

theorem forceSize_le (hG : G ⊆ F) (h : ¬CanOmit H S G v) : forceSize H S F v ≤ G.card := iInf₂_le G ⟨hG, h⟩

/-- **056bc (1), the support interval**: `1 - B(j(v)) ≤ c(v) ≤ B(i(v))` in every realisation.
It is not needed that `v` is active, nor that `v` is not `X`, nor that the pairs inside the triples are specified. -/
theorem support_interval (h : Realises H S F x X) (v : V) :
    1 - B (forceSize H S F v) ≤ cosSq X (x v) ∧ cosSq X (x v) ≤ B (forbidSize H S F v) := by
  constructor
  · rcases forceSize_cases (H := H) (S := S) (F := F) v with e | ⟨G, h1, h2, e⟩
    · rw [e, B_top, sub_self]; exact cosSq_nonneg' _ _
    · rw [e]; exact lower_of_support h h1 h2
  · rcases forbidSize_cases (H := H) (S := S) (F := F) v with e | ⟨G, h1, h2, e⟩
    · rw [e, B_top]; exact cosSq_le_one _ _
    · rw [e]; exact upper_of_support h h1 h2

/-- (1) for the text's own setting: `S` is the set of all rays not perpendicular to `X`. -/
theorem support_interval_active (hx : IsRays x) (hX : X ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hH : H ≤ orthGraph x) (v : V) :
    1 - B (forceSize H {a | ⟪X, x a⟫_ℝ ≠ 0} F v) ≤ cosSq X (x v) ∧ cosSq X (x v) ≤ B (forbidSize H {a | ⟪X, x a⟫_ℝ ≠ 0} F v) :=
  support_interval ⟨hx, hX, hF, fun _ _ hab => (hH hab).2, fun _ h => h⟩ v

/-! ### Weakening -/

/-- **Fewer specified pairs, more selectable rays, fewer triples: larger sizes**, so a weaker but valid interval. -/
theorem forbidSize_anti (h1 : H ≤ H') (h2 : S' ⊆ S) (h3 : F ⊆ F') (v : V) : forbidSize H' S' F' v ≤ forbidSize H S F v :=
  le_iInf₂ fun _ hG => iInf₂_le_of_le _ ⟨hG.1.trans h3, fun ⟨c, c1, c2, c3⟩ => hG.2 ⟨c, ⟨c1.1.trans h2, fun a ha b hb hab => c1.2 a ha b hb (h1 hab)⟩, c2, c3⟩⟩ le_rfl

theorem forceSize_anti (h1 : H ≤ H') (h2 : S' ⊆ S) (h3 : F ⊆ F') (v : V) : forceSize H' S' F' v ≤ forceSize H S F v :=
  le_iInf₂ fun _ hG => iInf₂_le_of_le _ ⟨hG.1.trans h3, fun ⟨c, c1, c2, c3⟩ => hG.2 ⟨c, ⟨c1.1.trans h2, fun a ha b hb hab => c1.2 a ha b hb (h1 hab)⟩, c2, c3⟩⟩ le_rfl

/-! ### 027c, and what it says about the sizes -/

/-- **027c for the weakened problem**: every subfamily of at most eight triples can be met. -/
theorem can_meet (h : Realises H S F x X) (hG : G ⊆ F) (h8 : G.card ≤ 8) : ∃ c, Indep H S c ∧ Meets G c := by
  obtain ⟨c, c1, c2, -⟩ := weaken h (NineCuts.level_nine.zero x X G h.rays h.pole (fun t ht => h.bases t (hG ht)) (by omega))
  exact ⟨c, c1, c2⟩

/-- An active ray has `i(v) ≥ 2`. -/
theorem two_le_forbidSize (h : Realises H S F x X) (ha : ⟪X, x v⟫_ℝ ≠ 0) : 2 ≤ forbidSize H S F v := by
  by_contra hcon
  have hc := not_le.1 hcon
  have h1 := (support_interval h v).2
  have h2 : 0 < cosSq X (x v) := lt_of_le_of_ne (cosSq_nonneg' _ _) fun e => ha ((cosSq_eq_zero h.pole (h.rays.ne_zero v)).1 e.symm)
  obtain ⟨n, hn, e⟩ := le_eight (hc.le.trans (by norm_num))
  rw [e] at hc h1
  have : n < 2 := by exact_mod_cast hc
  rw [B_nat hn] at h1
  interval_cases n <;> simp only [bud] at h1 <;> linarith

/-- `j(v) ≥ 1` always. -/
theorem one_le_forceSize : 1 ≤ forceSize H S F v := by
  rcases forceSize_cases (H := H) (S := S) (F := F) v with e | ⟨G, h1, h2, e⟩
  · rw [e]; exact le_top
  · rw [e]
    have : G.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl
      exact h2 ⟨∅, ⟨Set.empty_subset _, by simp⟩, by simp [Meets], by simp⟩
    exact_mod_cast this.card_pos

/-- **`i(v) + j(v) ≥ 10`** for every active ray. -/
theorem ten_le (h : Realises H S F x X) (ha : ⟪X, x v⟫_ℝ ≠ 0) : 10 ≤ forbidSize H S F v + forceSize H S F v := by
  obtain ⟨h1, h2⟩ := support_interval h v
  exact ten_of_sum (le_trans (by norm_num) (two_le_forbidSize h ha)) one_le_forceSize (by linarith)

/-- **A support of the second kind of size at most 8 contains `v`** (027c), and if `A` is a triple of it through `v`, then the support without `A` cannot
be met with any other member of `A` selected. -/
theorem mate_support [DecidableEq V] (h : Realises H S F x X) (hG : G ⊆ F) (h8 : G.card ≤ 8) (hs : ¬CanOmit H S G v) :
    ∃ A ∈ G, v ∈ A ∧ ∀ q ∈ A, H.Adj q v → ¬CanSelect H S (G.erase A) q := by
  obtain ⟨c, c1, c2⟩ := can_meet h hG h8
  have : ∃ A ∈ G, v ∈ A := by
    by_contra hcon
    push Not at hcon
    refine hs ⟨c \ {v}, ⟨fun a ha => c1.1 ha.1, fun a ha b hb => c1.2 a ha.1 b hb.1⟩, fun t ht => ?_, by simp⟩
    obtain ⟨a, a1, a2⟩ := c2 t ht
    exact ⟨a, a1, a2, fun e => hcon t ht (e ▸ a1)⟩
  obtain ⟨A, hA, hv⟩ := this
  refine ⟨A, hA, hv, fun q hq hqv => ?_⟩
  rintro ⟨d, d1, d2, d3⟩
  refine hs ⟨d, d1, fun t ht => ?_, fun hvd => d1.2 q d3 v hvd hqv⟩
  by_cases e : t = A
  · exact ⟨q, e ▸ hq, d3⟩
  · exact d2 t (Finset.mem_erase.2 ⟨e, ht⟩)

/-- **An improvement of the lower bound.**  Let `j(v) = k + 1 ≤ 8`.  Then `v` lies in a triple `{v, p, q}` with `c(p), c(q) ≤ B(k)`.  In particular, if `p` is
perpendicular to `X` then `1 - c(v) = c(q) ≤ B(k)`: the bound for one triple fewer than in (1). -/
theorem one_less [DecidableEq V] (h : Realises H S F x X) (hf : Full H F) {k : ℕ} (hk : k + 1 ≤ 8) (hj : forceSize H S F v = (k + 1 : ℕ)) :
    ∃ A ∈ F, ∃ p ∈ A, ∃ q ∈ A, v ∈ A ∧ v ≠ p ∧ v ≠ q ∧ p ≠ q ∧ cosSq X (x v) + cosSq X (x p) + cosSq X (x q) = 1 ∧
      cosSq X (x p) ≤ B k ∧ cosSq X (x q) ≤ B k ∧ (⟪X, x p⟫_ℝ = 0 → 1 - B k ≤ cosSq X (x v)) := by
  rcases forceSize_cases (H := H) (S := S) (F := F) v with e | ⟨G, h1, h2, e⟩
  · rw [e] at hj; exact absurd hj (ENat.natCast_ne_top _).symm
  have hc : G.card = k + 1 := by rw [e] at hj; exact_mod_cast hj
  obtain ⟨A, hA, hv, hm⟩ := mate_support h h1 (by omega) h2
  have hB := h.bases A (h1 hA)
  obtain ⟨p, q, hp, hq, vp, vq, pq⟩ : ∃ p q, p ∈ A ∧ q ∈ A ∧ v ≠ p ∧ v ≠ q ∧ p ≠ q := by
    have h2 : 1 < (A.erase v).card := by rw [Finset.card_erase_of_mem hv, hB.card_eq]; norm_num
    obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.1 h2
    rw [Finset.mem_erase] at hp hq
    exact ⟨p, q, hp.2, hq.2, hp.1.symm, hq.1.symm, pq⟩
  have sum := height_sum h.rays h.pole hB hv hp hq vp vq pq
  have hE : (G.erase A).card = k := by rw [Finset.card_erase_of_mem hA, hc]; rfl
  have bp := upper_of_support h ((Finset.erase_subset _ _).trans h1) (hm p hp (hf A (h1 hA) p hp v hv vp.symm))
  have bq := upper_of_support h ((Finset.erase_subset _ _).trans h1) (hm q hq (hf A (h1 hA) q hq v hv vq.symm))
  rw [hE] at bp bq
  refine ⟨A, h1 hA, p, hp, q, hq, hv, vp, vq, pq, sum, bp, bq, fun h0 => ?_⟩
  rw [(cosSq_eq_zero h.pole (h.rays.ne_zero p)).2 h0] at sum
  linarith

/-- **`j(v) ≥ 3`** for every ray that is not on the line of `X`. -/
theorem three_le_forceSize (h : Realises H S F x X) (hf : Full H F) (hv : cosSq X (x v) ≠ 1) : 3 ≤ forceSize H S F v := by
  classical
  by_contra hcon
  have hc := not_le.1 hcon
  obtain ⟨n, hn, e⟩ := le_eight (hc.le.trans (by norm_num))
  have h1 : 1 ≤ n := by have := one_le_forceSize (H := H) (S := S) (F := F) (v := v); rw [e] at this; exact_mod_cast this
  have h2 : n < 3 := by rw [e] at hc; exact_mod_cast hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨A, -, p, -, q, -, -, -, -, -, sum, bp, bq, -⟩ := one_less h hf hn e
  have : B (k : ℕ∞) = 0 := by
    have hk : k ≤ 1 := by omega
    rw [B_nat (by omega)]; interval_cases k <;> rfl
  rw [this] at bp bq
  exact hv (by linarith [cosSq_nonneg' X (x p), cosSq_nonneg' X (x q)])

/-- **In an impossible problem all sizes are finite**: if `F` cannot be met, both are at most the number of triples. -/
theorem sizes_le (hF : ¬∃ c, Indep H S c ∧ Meets F c) (v : V) : forbidSize H S F v ≤ F.card ∧ forceSize H S F v ≤ F.card :=
  ⟨forbidSize_le le_rfl fun ⟨c, c1, c2, _⟩ => hF ⟨c, c1, c2⟩, forceSize_le le_rfl fun ⟨c, c1, c2, _⟩ => hF ⟨c, c1, c2⟩⟩

end HeightSupports
