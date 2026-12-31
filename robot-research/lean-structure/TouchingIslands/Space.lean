import TouchingIslands.Vec

/-! # Islands are intersections of open caps; what happens at a common border point -/

open scoped InnerProductSpace Topology
open Classical TriangleRules OneMistake

namespace TouchingIslands
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S S' : Set V} {F F' : Finset V} {P Q : Set E}

lemma sq_eq_half {a b : ℝ} (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2) : a = b ∨ a = -b := by
  rcases mul_eq_zero.1 (show (a - b) * (a + b) = 0 by linear_combination ha - hb) with e | e
  · exact .inl (by linarith)
  · exact .inr (by linarith)

section
variable (hU : RaySystem x T)
include hU

omit hU in
lemma near_ne {p v : E} (h : StarBases.Near p v) : p ≠ 0 := by
  rintro rfl
  unfold StarBases.Near at h
  simp at h

omit hU in
lemma sel_indep (p : E) : Indep (orthGraph x) (sel x T p) := fun v hv w hw a => by
  exact capSet_indep le_rfl (orthogonal x) p v (near_iff_cap.1 hv.2) w (near_iff_cap.1 hw.2) a

omit hU in
lemma failing_sel (p : E) : failing T (sel x T p) = failing T (cap x p) := by
  unfold failing
  refine Finset.filter_congr fun t ht => forall₂_congr fun v hv => not_congr ⟨fun h => h.2, fun h => ⟨⟨t, ht, hv⟩, h⟩⟩

/-- An island is the intersection of the open caps of its selection, a single failure. -/
theorem IsIsland.spec (h : IsIsland x T P S F) : SingleFailure (orthGraph x) T S F ∧ P = openCaps x S ∧ P.Nonempty := by
  obtain ⟨p, hp, rfl, rfl, hF⟩ := h
  refine ⟨⟨fun v hv => hv.1, sel_indep p, by rw [failing_sel, hF]⟩, ?_, ⟨p, Islands.mem_island hp⟩⟩
  rw [Islands.island_eq hU.uncol hp]
  ext q
  exact ⟨fun k v hv => k v hv.1 hv.2, fun k v hv hn => k v ⟨hv, hn⟩⟩

/-- At a common point of its open caps a single failure is the whole selection. -/
lemma sel_eq (hS : SingleFailure (orthGraph x) T S F) {p : E} (hp : p ∈ openCaps x S) : sel x T p = S :=
  hS.maximal hU.sys (fun _ hv => hv.1) (sel_indep p) fun v hv => ⟨hS.sub hv, hp v hv⟩

/-- **Conversely**, a single failure whose open caps meet gives an island. -/
theorem isIsland_of (hS : SingleFailure (orthGraph x) T S F) (hne : (openCaps x S).Nonempty) : IsIsland x T (openCaps x S) S F := by
  obtain ⟨p, hp⟩ := hne
  have e := sel_eq hU hS hp
  have hF : failing T (cap x p) = {F} := by rw [← failing_sel, e, hS.one.fails]
  have hs : p ∈ Islands.single x T := by change (failing T (cap x p)).card = 1; rw [hF]; simp
  refine ⟨p, hs, ?_, e.symm, hF⟩
  rw [Islands.island_eq hU.uncol hs]
  ext q
  refine ⟨fun k v _ hn => k v (e ▸ ⟨‹_›, hn⟩), fun k v hv => k v (hS.sub hv) (hp v hv)⟩

/-- Selection and missed base are determined by the island. -/
theorem IsIsland.unique (h : IsIsland x T P S F) (h' : IsIsland x T P S' F') : S = S' ∧ F = F' := by
  obtain ⟨a, b, q, hq⟩ := h.spec hU
  obtain ⟨a', b', -⟩ := h'.spec hU
  have e : S = S' := by rw [← sel_eq hU a (b ▸ hq), sel_eq hU a' (b' ▸ hq)]
  subst e
  exact ⟨rfl, Finset.singleton_injective (a.one.fails.symm.trans a'.one.fails)⟩

/-- Different islands have different selections. -/
theorem IsIsland.ne (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') (hne : P ≠ Q) : S ≠ S' := by
  rintro rfl
  exact hne ((h.spec hU).2.1.trans (h'.spec hU).2.1.symm)

/-- Towards a point of the closed caps and towards a point of the open caps the members have the same signs, up to one common sign. -/
lemma same_signs (hi : Indep (orthGraph x) S) {p q : E} (hp : p ∈ closedCaps x S) (hq : ‖q‖ = 1) (hq' : q ∈ openCaps x S) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ v ∈ S, 0 < s * (⟪p, ray x v⟫_ℝ * ⟪q, ray x v⟫_ℝ) := by
  have two : ∀ v ∈ S, ∀ w ∈ S, 0 < (⟪p, ray x v⟫_ℝ * ⟪q, ray x v⟫_ℝ) * (⟪p, ray x w⟫_ℝ * ⟪q, ray x w⟫_ℝ) := by
    intro v hv w hw
    have ne := hU.ne_zero hi hv hw
    have h1 := tri_pos hp.1 (hU.unit v) (hU.unit w) (hp.2 v hv) (hp.2 w hw) ne
    have h2 := tri_pos hq (hU.unit v) (hU.unit w) ((hU.near hq v).1 (hq' v hv)).le ((hU.near hq w).1 (hq' w hw)).le ne
    have h3 := mul_pos h1 h2
    have h4 : 0 < ⟪ray x v, ray x w⟫_ℝ ^ 2 := by positivity
    refine (mul_pos_iff_of_pos_left h4).1 (h3.trans_eq (by ring))
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨1, .inl rfl, fun _ h => absurd h (Set.notMem_empty _)⟩
  have h0 : ⟪p, ray x v⟫_ℝ * ⟪q, ray x v⟫_ℝ ≠ 0 := fun e => by have := two v hv v hv; rw [e] at this; simp at this
  rcases lt_or_gt_of_ne h0 with h | h
  · exact ⟨-1, .inr rfl, fun w hw => by nlinarith [two v hv w hw]⟩
  · exact ⟨1, .inl rfl, fun w hw => by nlinarith [two v hv w hw]⟩

omit hU in
lemma smul_near {q v : E} {r : ℝ} (hr : r ≠ 0) (h : StarBases.Near q v) : StarBases.Near (r • q) v := by
  unfold StarBases.Near at h ⊢
  rw [norm_smul, inner_smul_left, mul_pow, conj_trivial, mul_pow, Real.norm_eq_abs, sq_abs]
  have : 0 < r ^ 2 := by positivity
  nlinarith

/-- **The closure of an island is the intersection of the closed caps.** -/
theorem border_eq (hi : Indep (orthGraph x) S) (hne : (openCaps x S).Nonempty) (h0 : S.Nonempty) : border (openCaps x S) = closedCaps x S := by
  have cl : IsClosed (closedCaps x S) := by
    have : closedCaps x S = {p : E | ‖p‖ = 1} ∩ ⋂ v ∈ S, {p : E | 1 / 2 ≤ ⟪p, ray x v⟫_ℝ ^ 2} := by
      ext p; simp [closedCaps]
    rw [this]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_biInter fun v _ => isClosed_le (by fun_prop) (by fun_prop))
  refine Set.Subset.antisymm (closure_minimal ?_ cl) fun p hp => ?_
  · rintro p ⟨h1, h2⟩
    have h2 : ‖p‖ = 1 := by simpa using h2
    exact ⟨h2, fun v hv => ((hU.near h2 v).1 (h1 v hv)).le⟩
  obtain ⟨q', hq'⟩ := hne
  obtain ⟨v0, hv0⟩ := h0
  have hq0 : q' ≠ 0 := near_ne (hq' v0 hv0)
  have hq : ‖StarBases.un q'‖ = 1 := StarBases.norm_un hq0
  have hqo : StarBases.un q' ∈ openCaps x S := fun v hv => smul_near (inv_ne_zero (norm_ne_zero_iff.2 hq0)) (hq' v hv)
  obtain ⟨s, hs, hs'⟩ := same_signs hU hi hp hq hqo
  set q := s • StarBases.un q' with hqd
  have q1 : ‖q‖ = 1 := by rw [hqd, norm_smul, hq]; rcases hs with rfl | rfl <;> simp
  have qo : ∀ v ∈ S, 1 / 2 < ⟪q, ray x v⟫_ℝ ^ 2 ∧ 0 < ⟪p, ray x v⟫_ℝ * ⟪q, ray x v⟫_ℝ := by
    intro v hv
    have h1 := (hU.near hq v).1 (hqo v hv)
    have h2 := hs' v hv
    have e : ⟪q, ray x v⟫_ℝ = s * ⟪StarBases.un q', ray x v⟫_ℝ := by rw [hqd, real_inner_smul_left]
    refine ⟨?_, by rw [e]; linarith [h2]⟩
    rw [e, mul_pow]
    rcases hs with rfl | rfl <;> norm_num <;> linarith
  let f : ℝ → E := fun ε => StarBases.un (p + ε • q)
  have near : ∀ ε : ℝ, 0 < ε → p + ε • q ∈ openCaps x S := by
    intro ε hε v hv
    have hp1 := hp.2 v hv
    obtain ⟨h1, h2⟩ := qo v hv
    have := StarBases.near_smul (p + ε • q) (x v) (inv_ne_zero (norm_ne_zero_iff.mpr (hU.rays.ne_zero v)))
    rw [← this]
    change ‖p + ε • q‖ ^ 2 * ‖ray x v‖ ^ 2 < 2 * ⟪p + ε • q, ray x v⟫_ℝ ^ 2
    have pq : ⟪p, q⟫_ℝ ≤ 1 := by have := real_inner_le_norm p q; rwa [hp.1, q1, one_mul] at this
    rw [hU.unit, norm_add_sq_real, norm_smul, hp.1, q1, inner_add_left, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs,
      mul_one, sq_abs]
    set a := ⟪p, ray x v⟫_ℝ
    set b := ⟪q, ray x v⟫_ℝ
    have ab : 1 / 2 ≤ a * b := by
      have : (1 / 2 : ℝ) ^ 2 ≤ (a * b) ^ 2 := by rw [mul_pow]; nlinarith
      exact (sq_le_sq₀ (by norm_num) h2.le).1 this
    nlinarith [mul_pos hε hε, mul_nonneg hε.le (sub_nonneg.2 ab), mul_nonneg hε.le (sub_nonneg.2 pq)]
  have f0 : f 0 = p := by simp only [f, zero_smul, add_zero, StarBases.un, hp.1, inv_one, one_smul]
  have ct : ContinuousAt f 0 := by
    have hne : p + (0:ℝ) • q ≠ 0 := by
      rw [zero_smul, add_zero]; intro h; have := hp.1; rw [h, norm_zero] at this; norm_num at this
    have c : ContinuousAt (fun ε : ℝ => p + ε • q) 0 := by fun_prop
    exact (c.norm.inv₀ (norm_ne_zero_iff.2 hne)).smul c
  have lim : Filter.Tendsto f (𝓝[>] 0) (𝓝 p) := by rw [← f0]; exact ct.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  have h1 := near ε hε
  have h2 := near_ne (h1 v0 hv0)
  exact ⟨fun v hv => smul_near (inv_ne_zero (norm_ne_zero_iff.2 h2)) (h1 v hv), by simpa using StarBases.norm_un h2⟩

theorem IsIsland.border (h : IsIsland x T P S F) : TouchingIslands.border P = closedCaps x S := by
  obtain ⟨a, b, hne⟩ := h.spec hU
  rw [b] at hne ⊢
  obtain ⟨z, hz, -⟩ : ∃ z ∈ S, True := by
    obtain ⟨v, -⟩ := Finset.card_pos.1 (by rw [(hU.sys.tri F a.miss.1).card_eq]; norm_num : 0 < F.card)
    obtain ⟨z, hz, -⟩ := a.two hU.sys v; exact ⟨z, hz, trivial⟩
  exact border_eq hU a.one.indep hne ⟨z, hz⟩

/-! ### Ties -/

/-- The rays at 45 degrees from `p` are matched by orthogonality. -/
theorem ties_matched {p : E} (hp : ‖p‖ = 1) : Matched (orthGraph x) (ties x T p) := by
  intro v hv y hy y' hy' a a'
  have e1 := two_ties hp (hU.unit v) (hU.unit y) hv.2 hy.2 (hU.adj a)
  have e2 := two_ties hp (hU.unit v) (hU.unit y') hv.2 hy'.2 (hU.adj a')
  have e3 : ⟪p, ray x y⟫_ℝ • ray x y = ⟪p, ray x y'⟫_ℝ • ray x y' := add_left_cancel (e1.symm.trans e2)
  have e4 := congrArg (fun u => ⟪u, ray x y⟫_ℝ) e3
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hU.unit] at e4
  refine (hU.eq_of (v := y') (w := y) ?_).symm
  have h1 := hy.2; have h2 := hy'.2
  have : (⟪p, ray x y⟫_ℝ) ^ 2 = ⟪p, ray x y'⟫_ℝ ^ 2 * ⟪ray x y', ray x y⟫_ℝ ^ 2 := by rw [← mul_pow, ← e4]; ring
  rw [h1, h2] at this
  linarith

/-- At a common point of the closed caps everything that changes is a tie. -/
theorem changes_ties (hS : SingleFailure (orthGraph x) T S F) (hS' : SingleFailure (orthGraph x) T S' F') {p : E}
    (h : p ∈ closedCaps x S) (h' : p ∈ closedCaps x S') : symmDiff S S' ⊆ ties x T p := by
  rintro v (hv | hv)
  · obtain ⟨w, hw, -, a⟩ := exists_partner hU.sys hS hS' hv.1 hv.2
    exact ⟨hS.sub hv.1, (orth_ties h.1 (hU.unit v) (hU.unit w) (h.2 v hv.1) (h'.2 w hw) (hU.adj a)).1⟩
  · obtain ⟨w, hw, -, a⟩ := exists_partner hU.sys hS' hS hv.1 hv.2
    exact ⟨hS'.sub hv.1, (orth_ties h.1 (hU.unit v) (hU.unit w) (h'.2 v hv.1) (h.2 w hw) (hU.adj a)).1⟩

lemma changes_matched (hS : SingleFailure (orthGraph x) T S F) (hS' : SingleFailure (orthGraph x) T S' F') {p : E}
    (h : p ∈ closedCaps x S) (h' : p ∈ closedCaps x S') : Matched (orthGraph x) (symmDiff S S') := fun v hv y hy y' hy' =>
  ties_matched hU (T := T) h.1 v (changes_ties hU hS hS' h h' hv) y (changes_ties hU hS hS' h h' hy) y' (changes_ties hU hS hS' h h' hy')

/-- **One bisector only.**  A selected ray `u` and a ray `y` orthogonal to it: the closed caps of the selection contain at most one of the two
bisectors of `u` and `y` (up to sign). -/
theorem one_bisector (hS : SingleFailure (orthGraph x) T S F) {u y : V} (hu : u ∈ S) (a : (orthGraph x).Adj u y) {p p' : E}
    (h : p ∈ closedCaps x S) (h' : p' ∈ closedCaps x S) (t1 : ⟪p, ray x u⟫_ℝ ^ 2 = 1 / 2) (t2 : ⟪p, ray x y⟫_ℝ ^ 2 = 1 / 2)
    (t1' : ⟪p', ray x u⟫_ℝ ^ 2 = 1 / 2) (t2' : ⟪p', ray x y⟫_ℝ ^ 2 = 1 / 2) : p' = p ∨ p' = -p := by
  obtain ⟨z, hz, zu⟩ := hS.two hU.sys u
  have o := hU.adj a
  have e := two_ties h.1 (hU.unit u) (hU.unit y) t1 t2 o
  have e' := two_ties h'.1 (hU.unit u) (hU.unit y) t1' t2' o
  have b1 := h.2 z hz
  have b2 := h'.2 z hz
  have g := gram_nonneg (hU.unit z) (hU.unit u) (hU.unit y)
  rw [o] at g
  have ne := hU.ne_zero hS.one.indep hz hu
  have ne1 : ⟪ray x z, ray x u⟫_ℝ ^ 2 < 1 := by
    by_contra hn; exact zu (hU.eq_of (not_lt.1 hn))
  have i1 : ⟪p, ray x z⟫_ℝ = ⟪p, ray x u⟫_ℝ * ⟪ray x z, ray x u⟫_ℝ + ⟪p, ray x y⟫_ℝ * ⟪ray x z, ray x y⟫_ℝ := by
    conv_lhs => rw [e]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (ray x z), real_inner_comm (ray x z)]
  have i2 : ⟪p', ray x z⟫_ℝ = ⟪p', ray x u⟫_ℝ * ⟪ray x z, ray x u⟫_ℝ + ⟪p', ray x y⟫_ℝ * ⟪ray x z, ray x y⟫_ℝ := by
    conv_lhs => rw [e']
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (ray x z), real_inner_comm (ray x z)]
  rw [i1] at b1
  rw [i2] at b2
  -- opposite signs are impossible
  have key : ∀ a b X Y : ℝ, a ^ 2 = 1 / 2 → b ^ 2 = 1 / 2 → 1 / 2 ≤ (a * X + b * Y) ^ 2 → 1 / 2 ≤ (a * X + -b * Y) ^ 2 →
      X ^ 2 + Y ^ 2 ≤ 1 → X ≠ 0 → X ^ 2 < 1 → False := by
    intro a b X Y ha hb h1 h2 h3 h4 h5
    have e1 : (a * X + b * Y) ^ 2 = 1 / 2 * (X ^ 2 + Y ^ 2) + 2 * (a * b * X * Y) := by linear_combination X ^ 2 * ha + Y ^ 2 * hb
    have e2 : (a * X + -b * Y) ^ 2 = 1 / 2 * (X ^ 2 + Y ^ 2) - 2 * (a * b * X * Y) := by linear_combination X ^ 2 * ha + Y ^ 2 * hb
    have h6 : a * b * X * Y = 0 := by linarith
    have h7 : (a * b * X * Y) ^ 2 = 1 / 4 * (X ^ 2 * Y ^ 2) := by
      rw [show (a * b * X * Y) ^ 2 = a ^ 2 * b ^ 2 * (X ^ 2 * Y ^ 2) by ring, ha, hb]; ring
    rw [h6] at h7
    have h8 : X ^ 2 * Y ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h8 with h | h
    · exact h4 (by simpa using h)
    · linarith
  have g' : ⟪ray x z, ray x u⟫_ℝ ^ 2 + ⟪ray x z, ray x y⟫_ℝ ^ 2 ≤ 1 := by linarith
  rcases sq_eq_half t1' t1 with c1 | c1 <;> rcases sq_eq_half t2' t2 with c2 | c2
  · left; rw [e', e, c1, c2, ← e]
  · rw [c1, c2] at b2
    exact (key _ _ _ _ t1 t2 b1 b2 g' ne ne1).elim
  · rw [c1, c2] at b2
    exact (key _ _ _ _ t1 t2 b1 (by rw [← neg_sq]; convert b2 using 2; ring) g' ne ne1).elim
  · right; rw [e', c1, c2, neg_smul, neg_smul, ← neg_add, ← e]

end
end TouchingIslands
