import IndividualDescents.Statement

/-!
# Geometry of the sides, and what the table gives in one row
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange Cutting ThreeSquares ActivePairs TwoSidedRepairs
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace IndividualDescents

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)}

/-! ### Horizontals -/

theorem not_flat_self (hx : IsRays x) : ¬Flat x v v := fun h => hx.ne_zero v (inner_self_eq_zero.1 h)

theorem height_pos (hx : IsRays x) {a : V} (h : ¬Flat x v a) : 0 < cosSq (x v) (x a) := (cosSq_pos_iff hx a).2 h

/-- An active ray has at most one horizontal neighbour. -/
theorem foot (hx : IsRays x) {h k u : V} (hh : Flat x v h) (hk : Flat x v k) (hu : ⟪x h, x u⟫_ℝ = 0) (ku : ⟪x k, x u⟫_ℝ = 0) (n : u ≠ v) :
    h = k := by
  by_contra e
  have sy : ∀ a b : V, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun a b h => by rw [real_inner_comm]; exact h
  exact BowTies.no_ring_of_four (bowRays hx) (a := v) (b := h) (c := u) (d := k) n.symm e hh hu (sy _ _ ku) (sy _ _ hk)

theorem base_orth {t : Finset V} (tb : IsBase x t) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (n : a ≠ b) : ⟪x a, x b⟫_ℝ = 0 :=
  (tb.isClique ha hb n).2

/-- No triple contains `v`. -/
theorem Family.v_notMem (F : Family x v T) {t : Finset V} (ht : t ∈ T) : v ∉ t := by
  classical
  intro hv
  have tb := F.bases t ht
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 tb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  have sy : ∀ a b : V, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun a b h => by rw [real_inner_comm]; exact h
  rcases hv with rfl | rfl | rfl
  · exact F.noPerp b c h1.2 h2.2 h3.2
  · exact F.noPerp a c (sy _ _ h1.2) h3.2 h2.2
  · exact F.noPerp a b (sy _ _ h2.2) (sy _ _ h3.2) h1.2

theorem Family.good (F : Family x v T) : ∀ t ∈ T, IsBase x t ∧ v ∉ t := fun t ht => ⟨F.bases t ht, F.v_notMem ht⟩

theorem Family.flat_uniq (F : Family x v T) {t : Finset V} (ht : t ∈ T) {h k : V} (h1 : h ∈ t) (k1 : k ∈ t) (hh : Flat x v h)
    (hk : Flat x v k) : h = k := by
  by_contra n
  exact F.noPerp h k hh hk (base_orth (F.bases t ht) h1 k1 n)

theorem mem_untouched {t : Finset V} : t ∈ untouched x v T ↔ t ∈ T ∧ ¬Touched x v t := by classical exact Finset.mem_filter
theorem mem_sides {t : Finset V} : t ∈ sides x v T ↔ t ∈ T ∧ Touched x v t := by classical exact Finset.mem_filter
theorem mem_anchors {a : V} : a ∈ anchors x v T ↔ ∃ t ∈ T, ¬Touched x v t ∧ a ∈ t := by
  classical
  unfold anchors
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, h1, h2⟩; exact ⟨t, (mem_untouched.1 h1).1, (mem_untouched.1 h1).2, h2⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, mem_untouched.2 ⟨h1, h2⟩, h3⟩

theorem anchor_active {a : V} (h : a ∈ anchors x v T) : ¬Flat x v a := by
  obtain ⟨t, -, h2, h3⟩ := mem_anchors.1 h
  exact fun f => h2 ⟨a, h3, f⟩

/-- A ray of a triple other than `v` has height less than one. -/
theorem height_lt (hx : IsRays x) {a : V} (n : a ≠ v) : cosSq (x v) (x a) < 1 := by
  have nn := CapCircles.cosSq_nonneg' (x v)
  have h1 := norm_pos_iff.2 (hx.ne_zero v)
  have h2 := norm_pos_iff.2 (hx.ne_zero a)
  unfold cosSq
  rw [div_lt_one (by positivity)]
  by_contra h
  rw [not_lt] at h
  have h3 : ⟪x v, x v⟫_ℝ = ‖x v‖ ^ 2 := real_inner_self_eq_norm_sq _
  have h4 : ⟪x a, x a⟫_ℝ = ‖x a‖ ^ 2 := real_inner_self_eq_norm_sq _
  have z : ⟪‖x v‖ ^ 2 • x a - ⟪x v, x a⟫_ℝ • x v, ‖x v‖ ^ 2 • x a - ⟪x v, x a⟫_ℝ • x v⟫_ℝ =
      ‖x v‖ ^ 2 * (‖x v‖ ^ 2 * ‖x a‖ ^ 2 - ⟪x v, x a⟫_ℝ ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h3, h4, real_inner_comm (x a) (x v)]
    ring_nf
  have z0 : ‖x v‖ ^ 2 • x a - ⟪x v, x a⟫_ℝ • x v = 0 := by
    refine inner_self_eq_zero.1 (le_antisymm ?_ real_inner_self_nonneg)
    rw [z]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  refine hx.not_parallel v a n.symm ((‖x v‖ ^ 2)⁻¹ * ⟪x v, x a⟫_ℝ) ?_
  rw [mul_smul, ← sub_eq_zero.1 z0, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The three rays of a side seen from one of its options. -/
theorem Family.trio (F : Family x v T) {t : Finset V} (ht : t ∈ T) {u h : V} (hu : u ∈ t) (hh : h ∈ t) (au : ¬Flat x v u) (h0 : Flat x v h) :
    ∃ w, Trio x v t u w h := exists_trio F.rays (F.bases t ht) (F.v_notMem ht) hu hh au h0

/-- A side with its options. -/
theorem Family.exists_side (F : Family x v T) {t : Finset V} (ht : t ∈ sides x v T) : ∃ u w h, Trio x v t u w h := by
  obtain ⟨tT, h, hh, h0⟩ := mem_sides.1 ht
  obtain ⟨u, hu, n⟩ : ∃ u ∈ t, u ≠ h := by
    by_contra k
    push Not at k
    have c := Finset.card_le_card (fun u hu => Finset.mem_singleton.2 (k u hu) : t ⊆ {h})
    rw [(F.bases t tT).card_eq, Finset.card_singleton] at c
    omega
  have au : ¬Flat x v u := fun k => n (F.flat_uniq tT hu hh k h0)
  obtain ⟨w, W⟩ := F.trio tT hu hh au h0
  exact ⟨u, w, h, W⟩

/-! ### Directions -/

section
variable {dir pole : E → UnitAddCircle}

theorem quarter {q y : UnitAddCircle} (h : ‖y - q‖ = 1 / 4) : y = pt q 1 (1 / 4) ∨ y = pt q 1 (-(1 / 4)) := by
  obtain ⟨r, hr, e, n⟩ := exists_pt (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) q y
  rw [h] at n
  rcases abs_cases r with ⟨e', _⟩ | ⟨e', _⟩
  · left; rw [e]; congr 1; linarith
  · right; rw [e]; congr 1; linarith

/-- Every active neighbour of the horizontal has the direction of one of the two options. -/
theorem dir_or (hx : IsRays x) (hd : Dirs x v dir pole) {t : Finset V} {u w h y : V} (W : Trio x v t u w h) (ny : y ≠ v)
    (hy : ⟪x h, x y⟫_ℝ = 0) : dir (x y) = dir (x u) ∨ dir (x y) = dir (x w) := by
  have cu := height_pos hx W.actu
  have cw := height_pos hx W.actw
  have q := fun a (o : ⟪x h, x a⟫_ℝ = 0) (l : cosSq (x v) (x a) < 1) => quarter ((hd.side (x h) (x a) (hx.ne_zero h) W.h0 (hx.ne_zero a) l).2.2 o)
  have d : dir (x u) ≠ dir (x w) := by
    intro e
    have g := hd.good (x u) (x w) (hx.ne_zero u) (hx.ne_zero w) W.orth cu cw W.sum.le
    rw [e, sub_self, norm_zero, D_one W.sum cu cw] at g
    norm_num at g
  rcases q y hy (height_lt hx ny) with h1 | h1 <;> rcases q u W.orthu (by linarith [W.sum]) with h2 | h2
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inr (h1.trans ((q w W.orthw (by linarith [W.sum])).resolve_right fun h3 => d (h2.trans h3.symm)).symm)
  · exact Or.inr (h1.trans ((q w W.orthw (by linarith [W.sum])).resolve_left fun h3 => d (h2.trans h3.symm)).symm)
  · exact Or.inl (h1.trans h2.symm)

/-- The sign in `Aligned` is the side of a suitable pole. -/
theorem aligned_half (hx : IsRays x) (hd : Dirs x v dir pole) {a : V} (ha : ¬Flat x v a) (na : a ≠ v) :
    ∃ q, ‖dir (x a) - q‖ < 1 / 4 ∧ ∀ y, y ≠ v → ¬Flat x v y → (Aligned x v a y ↔ ‖dir (x y) - q‖ < 1 / 4) := by
  let k : E := ⟪x v, x a⟫_ℝ • (⟪x v, x v⟫_ℝ • x a - ⟪x v, x a⟫_ℝ • x v)
  have kv : ⟪x v, k⟫_ℝ = 0 := by
    simp only [k, inner_sub_right, real_inner_smul_right]; ring
  have ky : ∀ y, ⟪k, x y⟫_ℝ * ⟪x v, x y⟫_ℝ =
      ⟪x v, x a⟫_ℝ * ⟪x v, x y⟫_ℝ * (⟪x v, x v⟫_ℝ * ⟪x a, x y⟫_ℝ - ⟪x v, x a⟫_ℝ * ⟪x v, x y⟫_ℝ) := fun y => by
    simp only [k, inner_sub_left, real_inner_smul_left]; ring
  have aa : 0 < ⟪k, x a⟫_ℝ * ⟪x v, x a⟫_ℝ := by
    rw [ky]
    have l := height_lt hx na
    have h1 := norm_pos_iff.2 (hx.ne_zero v)
    have h2 := norm_pos_iff.2 (hx.ne_zero a)
    unfold cosSq at l
    rw [div_lt_one (by positivity)] at l
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have : ⟪x v, x a⟫_ℝ ≠ 0 := ha
    have h3 : 0 < ⟪x v, x a⟫_ℝ * ⟪x v, x a⟫_ℝ := mul_self_pos.2 this
    exact mul_pos h3 (by nlinarith)
  have k0 : k ≠ 0 := fun e => by rw [e, inner_zero_left, zero_mul] at aa; exact lt_irrefl _ aa
  refine ⟨pole k, (hd.side k (x a) k0 kv (hx.ne_zero a) (height_lt hx na)).1 aa, fun y ny fy => ?_⟩
  have S := hd.side k (x y) k0 kv (hx.ne_zero y) (height_lt hx ny)
  unfold Aligned
  rw [← ky]
  refine ⟨S.1, fun h => ?_⟩
  rcases lt_trichotomy (⟪k, x y⟫_ℝ * ⟪x v, x y⟫_ℝ) 0 with l | l | l
  · linarith [S.2.1 l]
  · linarith [S.2.2 ((mul_eq_zero.1 l).resolve_right fy)]
  · exact l

/-- Equal directions are aligned. -/
theorem aligned_of_dir (hx : IsRays x) (hd : Dirs x v dir pole) {a y : V} (ha : ¬Flat x v a) (na : a ≠ v) (fy : ¬Flat x v y) (ny : y ≠ v)
    (e : dir (x y) = dir (x a)) : Aligned x v a y := by
  obtain ⟨q, h1, h2⟩ := aligned_half hx hd ha na
  exact (h2 y ny fy).2 (e ▸ h1)

end

/-! ### The table -/

section
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {e : ι → ℝ} {L B P H : ℝ}

theorem ovl_zero {p s δ : ℝ} (hp : 0 < p) (h : s ≤ p * δ) (hδ : δ ≤ 1) : ovl p s δ = 0 := by
  unfold ovl
  have : p * δ ≤ p := by nlinarith
  rw [max_eq_left]
  exact max_le (by linarith) (by linarith)

theorem Flanks.ovt (F : Flanks p w e L B P H) (i : ι) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hs : c + d ≤ 1) :
    ovt (p i) (w i) c d = 0 := by
  unfold NineRequired.ovt
  split_ifs with h
  · exact ovl_zero (F.p_pos i) (F.apart i c d hc hd hs h.1 h.2) (D_le_one _ _)
  · rfl

theorem Flanks.ov (F : Flanks p w e L B P H) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hs : c + d ≤ 1) : ov p w c d = 0 :=
  Finset.sum_eq_zero fun i _ => F.ovt i hc hd hs

theorem Flanks.isTable (F : Flanks p w e L B P H) : IsTable p w L B 0 where
  p_nonneg i := (F.p_pos i).le
  w_nonneg := F.w_nonneg
  w_le := F.w_le
  triple c d f hc hd hf hs := by
    rw [F.ov hc hd (by linarith), F.ov hc hf (by linarith), F.ov hd hf (by linarith)]
    linarith [F.triple c d f hc hd hf hs]
  pair c d hc hd hs := by rw [F.ov hc hd hs.le]; linarith [F.pair c d hc hd hs]
  contact c d hc hd hs := (F.ov hc hd hs).le

theorem Flanks.row (F : Flanks p w e L B P H) (i : ι) : Row (p i) (e i) (w i) 0 where
  p_pos := F.p_pos i
  w_nonneg := F.w_nonneg i
  w_le := F.w_le i
  nonneg := F.e_nonneg i
  half := F.e_half i
  pos c h _ _ := F.pos i c h
  cross c d _ _ hs := by
    have h1 := F.mono i (show d ≤ 1 - c by linarith)
    have h2 := mul_nonneg (F.p_pos i).le (sub_nonneg.2 (D_le_one c d))
    linarith
  turn c d _ _ hs := by
    have h1 := F.mono i (show d ≤ 1 - c by linarith)
    have h2 := F.mono i (show c ≤ 1 - d by linarith)
    linarith
  Γ_nonneg := le_rfl

theorem Flanks.isSided (F : Flanks p w e L B P H) : IsSided p w e fun _ => 0 := ⟨fun i _ => F.row i, F.zero, fun _ => le_rfl⟩

end

end IndividualDescents
