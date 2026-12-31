import EveryDirection.Blocker
import EveryDirection.Rule

/-!
# Islands when no cap hits all bases

The facts of `Islands` (math-model 038) under the weaker hypothesis `NoCap`: an island is the intersection of the caps of
its selected rays, the values are constant on it, no ray of a base is at exactly 45 degrees, there are finitely many
islands, and each has at most the share `F(1)`.
-/

open MeasureTheory Set
open PatternRule
open scoped InnerProductSpace Pointwise
open Classical TriangleRules OneMistake Islands Exchange

namespace EveryDirection

open StarBases (gap g c45 c45_sq c45_gt c45_lt un norm_un sh)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

section
variable (h : NoCap x T)
include h

lemma cliq : Cliques (orthGraph x) T := fun t ht _ hv _ hw hne => (h.triples t ht).isClique hv hw hne

omit h in
lemma near_zero (y : E) : ¬Near (0:E) y := by unfold Near; simp

lemma fails_one (p : E) : 1 ≤ (failing T (capSet (1 / 2) x p)).card := by
  rw [← cap_eq]
  by_cases hp : p = 0
  · subst hp
    obtain ⟨t, ht, -⟩ := h.stuck (EuclideanSpace.single 0 1) (by simp)
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, fun v _ => near_zero _⟩⟩
  · exact h.pos hp

theorem island_cell {p : E} (hp : p ∈ single x T) : connectedComponentIn (single x T) p = Cell (1 / 2) T x p := by
  have e : single x T = {q | (failing T (capSet (1 / 2) x q)).card = 1} := by
    ext q; unfold Islands.single; rw [mem_ofPred_eq, mem_ofPred_eq, cap_eq]
  rw [e] at hp ⊢
  exact component_eq_cell le_rfl (orthogonal x) (cliq h) (fails_one h) hp

theorem isl_eq {p : E} (hp : p ∈ single x T) :
    island x T p = {q | ∀ v, (∃ t ∈ T, v ∈ t) → Near p (x v) → Near q (x v)} := by
  unfold Islands.island
  rw [island_cell h hp, ← cell_union_neg le_rfl p]
  simp only [near_iff_cap]

theorem isl_same {p q : E} (hp : p ∈ single x T) (hq : q ∈ island x T p) :
    failing T (cap x q) = failing T (cap x p) ∧ ∀ v, (∃ t ∈ T, v ∈ t) → (Near q (x v) ↔ Near p (x v)) := by
  rw [isl_eq h hp] at hq
  have hp' : (failing T (capSet (1 / 2) x p)).card = 1 := by rw [← cap_eq]; exact hp
  obtain ⟨h1, h2⟩ := same_caps le_rfl (orthogonal x) (cliq h)
    (by rw [hp']; exact fails_one h q) fun v hv hc => near_iff_cap.1 (hq v hv (near_iff_cap.2 hc))
  rw [cap_eq, cap_eq]
  exact ⟨h1, fun v hv => by rw [near_iff_cap, near_iff_cap]; exact h2 v hv⟩

theorem isl_congr {p q : E} (hp : p ∈ single x T) (hq : q ∈ island x T p) :
    q ∈ single x T ∧ island x T q = island x T p := by
  obtain ⟨h1, h2⟩ := isl_same h hp hq
  have hq' : q ∈ single x T := by unfold Islands.single; rw [mem_ofPred_eq, h1]; exact hp
  refine ⟨hq', ?_⟩
  rw [isl_eq h hp, isl_eq h hq']
  ext r
  exact forall₂_congr fun v hv => by rw [h2 v hv]

theorem isl_finite : (islands x T).Finite := by
  let W := T.biUnion id
  refine ((W.powerset.finite_toSet).image fun D => {q : E | ∀ v ∈ D, Near q (x v)}).subset ?_
  rintro P ⟨p, hp, rfl⟩
  refine ⟨W.filter fun v => Near p (x v), Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
  rw [isl_eq h hp]
  ext q
  simp only [W, Finset.mem_filter, Finset.mem_biUnion, id, mem_ofPred_eq, and_imp]

theorem isl_measurable {I : Set E} (hI : I ∈ islands x T) : MeasurableSet I := by
  obtain ⟨p, hp, rfl⟩ := hI
  have o : IsOpen (Cell (1 / 2) T x p) := cell_open p
  unfold Islands.island; rw [island_cell h hp]
  exact o.measurableSet.union (measurable_neg o.measurableSet)

lemma single_ne {p : E} (hp : p ∈ single x T) : p ≠ 0 := by
  rintro rfl
  have c : (failing T (cap x 0)).card = 1 := hp
  have e : failing T (cap x (0:E)) = T := by
    ext t; exact ⟨fun k => (Finset.mem_filter.1 k).1, fun k => Finset.mem_filter.2 ⟨k, fun v _ => near_zero _⟩⟩
  rw [e] at c
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 c
  obtain ⟨a, b, d, -, -, -, rfl, -⟩ := triple (h.triples t (by simp))
  obtain ⟨t', ht', k⟩ := h.stuck (x a) (h.ne_zero a)
  rw [Finset.mem_singleton] at ht'; subst ht'
  refine k a (by simp) ?_
  have := norm_pos_iff.2 (h.ne_zero a)
  unfold Near; rw [real_inner_self_eq_norm_sq]; nlinarith [pow_pos this 4]

/-- **No ray of a base is at exactly 45 degrees from a direction with one failure.** -/
theorem no_tie {q : E} (hq : q ∈ single x T) {v : V} (hv : ∃ t ∈ T, v ∈ t) : Near q (x v) ∨ Far q (x v) := by
  rcases lt_trichotomy (‖q‖ ^ 2 * ‖x v‖ ^ 2) (2 * ⟪q, x v⟫_ℝ ^ 2) with k | k | k
  · exact Or.inl k
  swap
  · exact Or.inr k
  exfalso
  have nq := norm_pos_iff.2 (single_ne h hq)
  have nv := norm_pos_iff.2 (h.ne_zero v)
  -- move towards `x v`
  have near : ∀ ε : ℝ, 0 < ε → Near (q + ε • (⟪q, x v⟫_ℝ • x v)) (x v) := by
    intro ε hε
    unfold Near
    have e1 : ⟪q + ε • (⟪q, x v⟫_ℝ • x v), x v⟫_ℝ = ⟪q, x v⟫_ℝ * (1 + ε * ‖x v‖ ^ 2) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp; ring
    have e2 : ‖q + ε • (⟪q, x v⟫_ℝ • x v)‖ ^ 2 = ‖q‖ ^ 2 + 2 * ε * ⟪q, x v⟫_ℝ ^ 2 + ε ^ 2 * ⟪q, x v⟫_ℝ ^ 2 * ‖x v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_right, inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]; ring
    rw [e1, e2]
    set A := ⟪q, x v⟫_ℝ ^ 2
    set N := ‖x v‖ ^ 2
    have hN : 0 < N := by positivity
    have hA : 0 < A := by have : 0 < ‖q‖ ^ 2 * N := by positivity
                          linarith
    have : 0 < 2 * ε * A * N := by positivity
    have : 0 < ε ^ 2 * A * N ^ 2 := by positivity
    rw [mul_pow]; nlinarith
  have cnt : Filter.Tendsto (fun ε : ℝ => q + ε • (⟪q, x v⟫_ℝ • x v)) (nhdsWithin 0 (Ioi 0)) (nhds q) := by
    have : Continuous fun ε : ℝ => q + ε • (⟪q, x v⟫_ℝ • x v) := by fun_prop
    have := this.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have o : IsOpen (Cell (1 / 2) T x q) := cell_open q
  have ev := cnt.eventually (o.mem_nhds (mem_cell_self (by norm_num) q))
  obtain ⟨ε, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
  have m : q + ε • (⟪q, x v⟫_ℝ • x v) ∈ island x T q := by
    unfold Islands.island; rw [island_cell h hq]; exact Or.inl h1
  have := ((isl_same h hq m).2 v hv).1 (near ε h2)
  unfold Near at this; linarith

/-- **An island has at most the share `F(1)`.** -/
theorem isl_area {I : Set E} (hI : I ∈ islands x T) : sh I ≤ F 1 := by
  obtain ⟨p, hp, rfl⟩ := hI
  obtain ⟨A, hA⟩ := Finset.card_eq_one.1 hp
  have hAT : A ∈ failing T (cap x p) := by rw [hA]; exact Finset.mem_singleton_self A
  have hT := (Finset.mem_filter.1 hAT).1
  have c0 : 0 < c45 := by linarith [c45_gt]
  -- the selected rays, on the side of `p`
  let sg : V → ℝ := fun v => if 0 < ⟪p, x v⟫_ℝ then 1 else -1
  have sg1 : ∀ v, sg v = 1 ∨ sg v = -1 := fun v => by by_cases k : 0 < ⟪p, x v⟫_ℝ <;> simp [sg, k]
  let W := (T.biUnion id).filter fun v => Near p (x v)
  let S : Finset E := W.image fun v => sg v • un (x v)
  have hW : ∀ v, v ∈ W ↔ (∃ t ∈ T, v ∈ t) ∧ Near p (x v) := fun v => by simp [W]
  have hS : ∀ u ∈ S, ‖u‖ = 1 := by
    intro u hu
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    rw [norm_smul, norm_un (h.ne_zero v)]; rcases sg1 v with k | k <;> simp [k]
  have mem : ∀ q : E, q ∈ Cell (1 / 2) T x p ↔ ∀ u ∈ S, c45 * ‖q‖ < ⟪q, u⟫_ℝ := by
    intro q
    have one : ∀ v, Near p (x v) → ((Cap (1 / 2) q (x v) ∧ 0 < ⟪p, x v⟫_ℝ * ⟪q, x v⟫_ℝ) ↔ c45 * ‖q‖ < ⟪q, sg v • un (x v)⟫_ℝ) := by
      intro v hv
      have nv := norm_pos_iff.2 (h.ne_zero v)
      have pn : ⟪p, x v⟫_ℝ ≠ 0 := by
        intro k; unfold Near at hv; rw [k] at hv
        have : 0 ≤ ‖p‖ ^ 2 * ‖x v‖ ^ 2 := by positivity
        linarith
      rw [← near_iff_cap]
      have e : ⟪q, sg v • un (x v)⟫_ℝ = sg v * ⟪q, x v⟫_ℝ / ‖x v‖ := by
        unfold un; rw [inner_smul_right, inner_smul_right]; field_simp
      have s2 : sg v ^ 2 = 1 := by rcases sg1 v with k | k <;> rw [k] <;> norm_num
      have sp : 0 < sg v * ⟪p, x v⟫_ℝ := by
        by_cases k : 0 < ⟪p, x v⟫_ℝ
        · simp only [sg, k, ite_true, one_mul]
        · have : ⟪p, x v⟫_ℝ < 0 := lt_of_le_of_ne (not_lt.1 k) pn
          simp [sg, k, this]
      have sq : 0 < ⟪p, x v⟫_ℝ * ⟪q, x v⟫_ℝ ↔ 0 < sg v * ⟪q, x v⟫_ℝ := by
        have : ⟪p, x v⟫_ℝ * ⟪q, x v⟫_ℝ = (sg v * ⟪p, x v⟫_ℝ) * (sg v * ⟪q, x v⟫_ℝ) := by linear_combination -(⟪p, x v⟫_ℝ * ⟪q, x v⟫_ℝ) * s2
        rw [this, mul_pos_iff_of_pos_left sp]
      rw [e, lt_div_iff₀ nv, sq]
      have n2 : Near q (x v) ↔ (c45 * ‖q‖ * ‖x v‖) ^ 2 < (sg v * ⟪q, x v⟫_ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, c45_sq, s2, one_mul]; unfold Near
        constructor <;> intro k <;> linarith
      rw [n2]
      constructor
      · rintro ⟨k1, k2⟩; exact lt_of_pow_lt_pow_left₀ 2 k2.le k1
      · intro k
        have : 0 ≤ c45 * ‖q‖ * ‖x v‖ := by positivity
        exact ⟨pow_lt_pow_left₀ k this two_ne_zero, this.trans_lt k⟩
    constructor
    · intro hq u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨v1, v2⟩ := (hW v).1 hv
      exact (one v v2).1 (hq v v1 (near_iff_cap.1 v2))
    · intro hq v v1 v2
      have v2 := near_iff_cap.2 v2
      exact (one v v2).2 (hq _ (Finset.mem_image_of_mem _ ((hW v).2 ⟨v1, v2⟩)))
  have isl : island x T p = Cell (1 / 2) T x p ∪ -Cell (1 / 2) T x p := by unfold Islands.island; rw [island_cell h hp]
  have far : ∀ q ∈ island x T p, ∀ v ∈ A, ¬Near q (x v) := by
    intro q hq v hv
    have := (isl_same h hp hq).1
    rw [hA] at this
    have m : A ∈ failing T (cap x q) := by rw [this]; exact Finset.mem_singleton_self A
    exact (Finset.mem_filter.1 m).2 v hv
  have pp : p ∈ Cell (1 / 2) T x p := mem_cell_self (by norm_num) p
  -- the three orthogonal caps
  have bl : ∀ a ∈ A, ∃ u : E, u ≠ 0 ∧ ⟪u, x a⟫_ℝ = 0 ∧ ∀ q ∈ island x T p, Near q u := by
    intro a ha
    obtain ⟨u, u0, ua, hu⟩ := blocker hS (norm_un (h.ne_zero a)) ((mem p).1 pp) fun q _ hq hn => by
      refine far q (by rw [isl]; exact Or.inl ((mem q).2 hq)) a ha ?_
      exact (StarBases.near_smul q (x a) (inv_ne_zero (norm_ne_zero_iff.2 (h.ne_zero a)))).1 hn
    refine ⟨u, u0, ?_, fun q hq => ?_⟩
    · unfold un at ua; rw [inner_smul_right] at ua
      exact (mul_eq_zero.1 ua).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (h.ne_zero a)))
    · rw [isl] at hq
      rcases hq with hq | hq
      · exact hu q ((mem q).1 hq)
      · have := hu (-q) ((mem (-q)).1 hq)
        unfold Near at this ⊢; simpa using this
  obtain ⟨a, b, c, ab, ac, bc, rfl, o1, o2, o3⟩ := triple (h.triples A hT)
  obtain ⟨u, u0, ua, hu⟩ := bl a (by simp)
  obtain ⟨v, v0, vb, hv⟩ := bl b (by simp)
  obtain ⟨w, w0, wc, hw⟩ := bl c (by simp)
  have o1' : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact o1
  have o2' : ⟪x c, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact o2
  have o3' : ⟪x c, x b⟫_ℝ = 0 := by rw [real_inner_comm]; exact o3
  have hp' : p ∈ island x T p := by rw [isl]; exact Or.inl pp
  have L := localBound (x a) (x b) (x c) p {u} {v} {w} (h.ne_zero a) (h.ne_zero b) (h.ne_zero c) o1 o2 o3
    (by simp [u0, ua]) (by simp [v0, vb]) (by simp [w0, wc])
  simp only [Finset.card_singleton] at L
  unfold F
  refine le_trans (StarBases.sh_mono fun q hq => ?_) (L.trans (by linarith))
  have fa := fun q hq => far q hq a (by simp)
  have fb := fun q hq => far q hq b (by simp)
  have fc := fun q hq => far q hq c (by simp)
  refine ⟨⟨fa q hq, fb q hq, fc q hq⟩, ?_, ?_, ⟨u, by simp, hu q hq⟩, ⟨v, by simp, hv q hq⟩, ⟨w, by simp, hw q hq⟩⟩
  · have k : ∀ q ∈ island x T p, _ := fun q hq => sign_rule' (h.ne_zero c) (h.ne_zero a) (h.ne_zero b) w0 o2' o3' o1 wc
      (fa q hq) (fb q hq) (hw q hq)
    exact pos_trans (k p hp') (by rw [mul_comm]; exact k q hq)
  · have k : ∀ q ∈ island x T p, _ := fun q hq => sign_rule' (h.ne_zero b) (h.ne_zero a) (h.ne_zero c) v0 o1' o3 o2 vb
      (fa q hq) (fc q hq) (hv q hq)
    exact pos_trans (k p hp') (by rw [mul_comm]; exact k q hq)

end

/-- **Islands without the hypothesis "no colouring".** -/
theorem islandArea : IslandArea := fun x T h => ⟨isl_finite h, fun I hI => by rw [dir_real]; exact isl_area h hI⟩

theorem throughout : Throughout := by
  intro V x T h I hI q hq r hr
  obtain ⟨p, hp, rfl⟩ := hI
  obtain ⟨q1, q2⟩ := isl_same h hp hq
  obtain ⟨r1, r2⟩ := isl_same h hp hr
  have hq' := (isl_congr h hp hq).1
  exact ⟨hq', by rw [q1, r1], fun v hv => ⟨by rw [q2 v hv, r2 v hv], no_tie h hq' hv⟩⟩

/-- Lists without a colouring are such lists. -/
theorem noCap_of_uncolourable (h : Uncolourable x T) : NoCap x T where
  ne_zero := h.ne_zero
  triples := h.triples
  stuck := fun q _ => by
    have := one_fails h q
    rw [← cap_eq] at this
    obtain ⟨t, ht⟩ := Finset.card_pos.1 this
    exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩

end EveryDirection
