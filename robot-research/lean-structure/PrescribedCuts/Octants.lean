import PrescribedCuts.Pair

/-! Section 5, last part: the four bases in the orthogonal frame of `X`, `h` and their absent common perpendicular. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber TypeCosts
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {X h u w y : V} {p a b n k : E}

theorem quad_cells {α β : ℝ} (hα : α ≠ 0) : (quad α β = 0 ↔ 0 < α ∧ 0 ≤ β) ∧ (quad α β = 1 ↔ α < 0 ∧ 0 < β) ∧ (quad α β = 2 ↔ α < 0 ∧ β ≤ 0) ∧
    (quad α β = 3 ↔ 0 < α ∧ β < 0) := by
  have d : (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 2 ∧ (0 : ZMod 4) ≠ 3 ∧ (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 3 ∧
      (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by decide
  unfold quad
  rcases lt_or_gt_of_ne hα with h1 | h1
  · rcases le_or_gt β 0 with h2 | h2
    · simp [h1, h2, h1.not_gt, h1.le, d, h2.not_gt]
    · simp [h1, h2, h1.not_gt, h1.le, d, h2.not_ge]
  · rcases le_or_gt 0 β with h2 | h2
    · simp [h1, h2, h1.not_gt, h1.not_ge, d, h2.not_gt]
    · simp [h1, h2, h1.not_gt, h1.not_ge, d, h2.not_ge]

/-- The octant that belongs to quadrant `i`. -/
def octantOf (i : ZMod 4) : Bool × Bool := (decide (i = 0 ∨ i = 3), decide (i = 0 ∨ i = 1))

theorem octantOf_bij : Function.Bijective octantOf := by decide

/-- The coordinates in the horizontal plane, normalised to the side of `p`, have the signs of the octant. -/
theorem octant_quadrant (hk : k ≠ 0) (hn : n ≠ 0) {y : E} (hy : Interior p k n y) :
    octant p k n y = octantOf (quadrant p (‖k‖⁻¹ • k) (‖n‖⁻¹ • n) y) := by
  obtain ⟨h1, h2, h3⟩ := hy
  have pos : ∀ z : E, z ≠ 0 → (0 < side p y * ⟪y, ‖z‖⁻¹ • z⟫_ℝ ↔ 0 < ⟪p, y⟫_ℝ * ⟪z, y⟫_ℝ) := by
    intro z hz
    have hz : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz)
    rw [real_inner_smul_right, real_inner_comm y z, mul_left_comm, mul_pos_iff_of_pos_left hz]
    unfold QuadrantSwitches.side
    split_ifs with c
    · constructor <;> intro q <;> nlinarith
    · have c : 0 < ⟪p, y⟫_ℝ := lt_of_le_of_ne (not_lt.1 c) h1.symm
      rw [one_mul, mul_pos_iff_of_pos_left c]
  have ne : ∀ z : E, z ≠ 0 → ⟪z, y⟫_ℝ ≠ 0 → side p y * ⟪y, ‖z‖⁻¹ • z⟫_ℝ ≠ 0 := by
    intro z hz q
    rw [real_inner_smul_right, real_inner_comm]
    exact mul_ne_zero (by unfold QuadrantSwitches.side; split_ifs <;> norm_num) (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hz)) q)
  unfold octant quadrant
  simp only [← pos k hk, ← pos n hn]
  have a1 := ne k hk h2
  have a2 := ne n hn h3
  generalize side p y * ⟪y, ‖k‖⁻¹ • k⟫_ℝ = α at *
  generalize side p y * ⟪y, ‖n‖⁻¹ • n⟫_ℝ = β at *
  obtain ⟨c0, c1, c2, c3⟩ := quad_cells (β := β) a1
  rcases lt_or_gt_of_ne a1 with q | q <;> rcases lt_or_gt_of_ne a2 with r | r
  · rw [c2.2 ⟨q, r.le⟩]; simp [octantOf, q.not_gt, r.not_gt, (by decide : (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 1)]
  · rw [c1.2 ⟨q, r⟩]; simp [octantOf, q.not_gt, r, (by decide : (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 3)]
  · rw [c3.2 ⟨q, r⟩]; simp [octantOf, q, r.not_gt, (by decide : (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1)]
  · rw [c0.2 ⟨q, r.le⟩]; simp [octantOf, q, r]

/-- Coordinates of the horizontal ray `h` itself: quadrant 0, angle 0. -/
theorem first_axis (X' : Axes p a b) {h : E} (hh : ⟪p, h⟫_ℝ = 0) (h0 : h ≠ 0) (ea : a = ‖h‖⁻¹ • h) : quadrant p a b h = 0 ∧ angle p a b h = 0 := by
  have np := norm_pos_iff.2 h0
  have e : h = ‖h‖ • a := by rw [ea, smul_smul, mul_inv_cancel₀ np.ne', one_smul]
  have s : side p h = 1 := by unfold QuadrantSwitches.side; rw [hh]; simp
  have c1 : ⟪h, a⟫_ℝ = ‖h‖ := by
    conv_lhs => rw [e]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, X'.norm_a]; ring
  have c2 : ⟪h, b⟫_ℝ = 0 := by
    conv_lhs => rw [e]
    rw [real_inner_smul_left, X'.ab, mul_zero]
  have q : quad ‖h‖ 0 = 0 := (quad_cells np.ne').1.2 ⟨np, le_rfl⟩
  unfold quadrant angle residue
  rw [s, c1, c2, one_mul, mul_zero, q]; simp

theorem residue_nonneg {α β : ℝ} (n : ¬(α = 0 ∧ β = 0)) : 0 ≤ residue α β := by
  obtain ⟨P, R, hP, hR, e, -⟩ := quad_form n
  rw [e]; positivity

section
variable (hx : IsRays x) (hT : Bases x T) (o : Orth x X h) (hn : ∀ u, ¬(Orth x X u ∧ Orth x h u)) (hB : Blocks x T (x X))
  (hk : beside x T X + beside x T h + 4 = T.card)
include hx hT o hn hB hk

/-- With `h` on the first axis, selection `i` contains the active rays of quadrant `i` that are not perpendicular to `h`. -/
theorem quadrant_selections (A : Axes (x X) a b) (ea : a = ‖x h‖⁻¹ • x h) : ∃ (c : ZMod 4 → Set V) (B : ZMod 4 → Finset V),
    FourFailures x T (x X) {u | Active x (x X) u ∧ Orth x h u} {h} {h' | Horizontal x (x X) h' ∧ Orth x h h'} c B ∧
      ∀ i u, Active x (x X) u → ¬Orth x h u → (u ∈ c i ↔ colour x (x X) a b u = i) := by
  have hp := hx.ne_zero X
  have h1 := untouched_count hT X
  have h2 := meeting_count hx hT o hn
  have hh : Horizontal x (x X) h := o
  have vac : ∀ h', Horizontal x (x X) h' → Orth x h h' → ∀ u, Active x (x X) u → ¬Orth x h' u := fun h' hh' o' => absurd ⟨hh', o'⟩ (hn h')
  obtain ⟨B, F⟩ := four_failures_axes hx hT hp hB A hh vac (by omega)
  refine ⟨_, B, F, fun i u hu nu => ?_⟩
  rw [mem_pick_active hu]
  unfold turnSlots
  rw [ite_eq_right fun e => nu ((active_block_hor hx hp hh vac hu).1 e), ite_eq_right]
  rw [not_lt, blockPhase_eq hx hp A (hh.off hx hp), blockPhase_eq hx hp A hu.2]
  unfold phase
  rw [(first_axis A hh (hx.ne_zero h) ea).2, Real.arctan_zero, zero_div]
  have := Real.arctan_nonneg.2 (residue_nonneg (A.plane' hp hu.2))
  have pp := Real.pi_pos
  exact div_nonneg this (by positivity)

/-- No ray of the four bases is perpendicular to the absent third axis `n` (the rays on the border of the quadrants).  Proof: turn the half-open convention around. -/
theorem no_border (A : Axes (x X) a b) (ea : a = ‖x h‖⁻¹ • x h) {t : Finset V} (ht : t ∈ T) (kt : ∀ u ∈ t, ¬Orth x X u ∧ ¬Orth x h u) (hu : u ∈ t) :
    ⟪x u, b⟫_ℝ ≠ 0 := by
  intro bu
  have hp := hx.ne_zero X
  have A' : Axes (x X) a (-b) := ⟨A.norm_a, by rw [norm_neg]; exact A.norm_b, by rw [inner_neg_right, A.ab, neg_zero], A.pa, by rw [inner_neg_right, A.pb, neg_zero]⟩
  obtain ⟨c, B, F, S⟩ := quadrant_selections hx hT o hn hB hk A ea
  obtain ⟨c', B', F', S'⟩ := quadrant_selections hx hT o hn hB hk A' ea
  have act : ∀ s ∈ T, (∀ u ∈ s, ¬Orth x X u ∧ ¬Orth x h u) → ∀ u ∈ s, Active x (x X) u := fun s hs ks u hu =>
    active_of_untouched hx hT (mem_untouched.2 ⟨hs, fun u hu => (ks u hu).1⟩) hu
  have good : ∀ i, B' i ∈ T ∧ ∀ u ∈ B' i, ¬Orth x X u ∧ ¬Orth x h u := fun i => by
    obtain ⟨h1, h2⟩ := (F'.range (B' i)).1 ⟨i, rfl⟩
    exact ⟨(mem_untouched.1 h1).1, fun u hu => ⟨(mem_untouched.1 h1).2 u hu, fun o => h2 u hu ⟨active_of_untouched hx hT h1 hu, o⟩⟩⟩
  have ax : ∀ {w}, ¬Orth x h w → side (x X) (x w) * ⟪x w, a⟫_ℝ ≠ 0 := fun {w} nw q => by
    rcases mul_eq_zero.1 q with q | q
    · revert q; unfold QuadrantSwitches.side; split_ifs <;> norm_num
    · rw [ea, real_inner_smul_right] at q
      have := (mul_eq_zero.1 q).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero h)))
      exact nw (by unfold Orth; rw [real_inner_comm]; exact this)
  have cB : ∀ w, side (x X) (x w) * ⟪x w, -b⟫_ℝ = -(side (x X) (x w) * ⟪x w, b⟫_ℝ) := fun w => by rw [inner_neg_right, mul_neg]
  have ua := act t ht kt u hu
  -- the core: slot `i₁` of the first convention is part of slot `i₂` of the second; `u` is in the second only; no ray of `t` is in the first
  have core : ∀ i₁ i₂ : ZMod 4, (∀ w, ¬Orth x h w → colour x (x X) a b w = i₁ → colour x (x X) a (-b) w = i₂) → colour x (x X) a (-b) u = i₂ →
      (∀ w ∈ t, colour x (x X) a b w ≠ i₁) → False := by
    intro i₁ i₂ k1 k2 k3
    have e1 : B' i₂ = B i₁ := (F.miss i₁ _ (good i₂).1).1 fun w hw hc => by
      have kw := (good i₂).2 w hw
      have aw := act _ (good i₂).1 (good i₂).2 w hw
      exact (F'.miss i₂ _ (good i₂).1).2 rfl w hw ((S' i₂ w aw kw.2).2 (k1 w kw.2 ((S i₁ w aw kw.2).1 hc)))
    have e2 : t = B i₁ := (F.miss i₁ t ht).1 fun w hw hc => k3 w hw ((S i₁ w (act t ht kt w hw) (kt w hw).2).1 hc)
    exact (F'.miss i₂ t ht).2 (e2.trans e1.symm) u hu ((S' i₂ u ua (kt u hu).2).2 k2)
  have uβ : side (x X) (x u) * ⟪x u, b⟫_ℝ = 0 := by rw [bu, mul_zero]
  have uα := ax (kt u hu).2
  have sep : ∀ w ∈ t, w ≠ u → (side (x X) (x u) * ⟪x u, a⟫_ℝ) * (side (x X) (x w) * ⟪x w, a⟫_ℝ) < 0 := by
    intro w hw ne
    have ow : ⟪x u, x w⟫_ℝ = 0 := base_orth (hT t ht) hu hw ne.symm
    rw [A.inner hp, bu, zero_mul, add_zero] at ow
    have h1 := mul_pos (side_pos ua.1) (side_pos (act t ht kt w hw).1)
    have h2 : 0 < (‖x X‖⁻¹) ^ 2 := by have := norm_pos_iff.2 hp; positivity
    have h3 : side (x X) (x u) * side (x X) (x w) * (⟪x u, a⟫_ℝ * ⟪x w, a⟫_ℝ) + (‖x X‖⁻¹) ^ 2 * (side (x X) (x u) * ⟪x X, x u⟫_ℝ * (side (x X) (x w) * ⟪x X, x w⟫_ℝ)) = 0 := by
      linear_combination (side (x X) (x u) * side (x X) (x w)) * ow
    have := mul_pos h2 h1
    nlinarith
  rcases lt_or_gt_of_ne uα with s | s
  · refine core 1 2 (fun w nw q => ?_) ?_ fun w hw q => ?_
    · unfold colour quadrant at q ⊢
      rw [cB]
      have := (quad_cells (ax nw)).2.1.1 q
      exact (quad_cells (ax nw)).2.2.1.2 ⟨this.1, by linarith⟩
    · unfold colour quadrant
      rw [cB, uβ]
      exact (quad_cells uα).2.2.1.2 ⟨s, by simp⟩
    · unfold colour quadrant at q
      by_cases e : w = u
      · subst e; rw [uβ] at q; exact lt_irrefl _ ((quad_cells uα).2.1.1 q).2
      · have := (quad_cells (ax (kt w hw).2)).2.1.1 q
        have := sep w hw e; nlinarith
  · refine core 3 0 (fun w nw q => ?_) ?_ fun w hw q => ?_
    · unfold colour quadrant at q ⊢
      rw [cB]
      have := (quad_cells (ax nw)).2.2.2.1 q
      exact (quad_cells (ax nw)).1.2 ⟨this.1, by linarith⟩
    · unfold colour quadrant
      rw [cB, uβ]
      exact (quad_cells uα).1.2 ⟨s, by simp⟩
    · unfold colour quadrant at q
      by_cases e : w = u
      · subst e; rw [uβ] at q; exact lt_irrefl _ ((quad_cells uα).2.2.2.1 q).2
      · have := (quad_cells (ax (kt w hw).2)).2.2.2.1 q
        have := sep w hw e; nlinarith

/-- **Section 5 in the frame `X`, `h`, `n`** (`n` a vector at right angles to both).  The four bases are exactly the bases of the list whose three rays are interior (perpendicular to none of `X`, `h`,
`n`).  Base `B i` has rays in all octants except `q i`, and `q` is a bijection from the four selections to the four octants.  An interior ray is 1 in selection `i` if and only if it lies in the
octant that `B i` misses. -/
theorem octants (hn0 : n ≠ 0) (n1 : ⟪x X, n⟫_ℝ = 0) (n2 : ⟪x h, n⟫_ℝ = 0) : ∃ (c : ZMod 4 → Set V) (B : ZMod 4 → Finset V) (q : ZMod 4 → Bool × Bool),
    Function.Bijective q ∧ Function.Injective B ∧ (∀ t, (∃ i, B i = t) ↔ t ∈ T ∧ ∀ u ∈ t, Interior (x X) (x h) n (x u)) ∧
    (∀ i, Colours (orthGraph x) (T.erase (B i)) (c i) ∧ X ∉ c i ∧ h ∉ c i) ∧
    (∀ i r, (∀ u ∈ B i, octant (x X) (x h) n (x u) ≠ r) ↔ r = q i) ∧
    ∀ y, Interior (x X) (x h) n (x y) → ∀ i, y ∈ c i ↔ octant (x X) (x h) n (x y) = q i := by
  have hp := hx.ne_zero X
  have h0 := hx.ne_zero h
  have nh := norm_ne_zero_iff.2 h0
  have nn := norm_ne_zero_iff.2 hn0
  have o' : ⟪x X, x h⟫_ℝ = 0 := o
  have A : Axes (x X) (‖x h‖⁻¹ • x h) (‖n‖⁻¹ • n) := by
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nh], by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nn], ?_, ?_, ?_⟩ <;>
      simp only [real_inner_smul_left, real_inner_smul_right, o', n1, n2, mul_zero]
  obtain ⟨c, B, F, S⟩ := quadrant_selections hx hT o hn hB hk A rfl
  have R : ∀ t, (∃ i, B i = t) ↔ t ∈ T ∧ ∀ u ∈ t, ¬Orth x X u ∧ ¬Orth x h u := fun t => (F.range t).trans
    ⟨fun ⟨ht, k⟩ => ⟨(mem_untouched.1 ht).1, fun u hu => ⟨(mem_untouched.1 ht).2 u hu, fun ou => k u hu ⟨active_of_untouched hx hT ht hu, ou⟩⟩⟩,
      fun ⟨ht, k⟩ => ⟨mem_untouched.2 ⟨ht, fun u hu => (k u hu).1⟩, fun u hu ku => (k u hu).2 ku.2⟩⟩
  have int : ∀ t ∈ T, (∀ u ∈ t, ¬Orth x X u ∧ ¬Orth x h u) → ∀ u ∈ t, Interior (x X) (x h) n (x u) := fun t ht k u hu =>
    ⟨(k u hu).1, (k u hu).2, fun e => no_border hx hT o hn hB hk A rfl ht k hu (by rw [real_inner_smul_right, real_inner_comm, e, mul_zero])⟩
  have oc : ∀ y, Interior (x X) (x h) n (x y) → octant (x X) (x h) n (x y) = octantOf (colour x (x X) (‖x h‖⁻¹ • x h) (‖n‖⁻¹ • n) y) := fun y hy => octant_quadrant h0 hn0 hy
  have off : ∀ y, Interior (x X) (x h) n (x y) → Active x (x X) y := fun y hy => ⟨hy.1, fun r e => hy.2.1 (by rw [e, real_inner_smul_right, real_inner_comm, o', mul_zero])⟩
  have mem : ∀ y, Interior (x X) (x h) n (x y) → ∀ i, y ∈ c i ↔ octant (x X) (x h) n (x y) = octantOf i := fun y hy i => by
    rw [S i y (off y hy) hy.2.1, oc y hy]; exact octantOf_bij.1.eq_iff.symm
  refine ⟨c, B, octantOf, octantOf_bij, F.different, fun t => (R t).trans (and_congr_right fun ht => ⟨int t ht, fun k u hu => ⟨(k u hu).1, (k u hu).2.1⟩⟩),
    fun i => ⟨⟨fun u hu w hw a => F.free i u hu w hw a.1 a.2, fun t ht => ?_⟩, fun k => F.off i X k 1 (one_smul ℝ _).symm, F.never h rfl i⟩, fun i r => ?_, mem⟩
  · obtain ⟨ne, ht⟩ := Finset.mem_erase.1 ht
    by_contra! k
    exact ne ((F.miss i t ht).1 k)
  · obtain ⟨ht, k⟩ := (R (B i)).1 ⟨i, rfl⟩
    have ib := int _ ht k
    have mi := (F.miss i _ ht).2 rfl
    constructor
    · intro all
      obtain ⟨j, rfl⟩ := octantOf_bij.2 r
      by_contra ne
      have ne : j ≠ i := fun e => ne (congrArg octantOf e)
      let f : V → ZMod 4 := colour x (x X) (‖x h‖⁻¹ • x h) (‖n‖⁻¹ • n)
      have sub : (B i).image f ⊆ ({i, j} : Finset (ZMod 4))ᶜ := by
        intro m hm
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hm
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => mi u hu ((S i u (off u (ib u hu)) (k u hu).2).2 e), fun e => all u hu (by rw [oc u (ib u hu)]; exact congrArg octantOf e)⟩
      have c1 := Finset.card_le_card sub
      rw [Finset.card_image_of_injOn, (hT _ ht).2, Finset.card_compl, Finset.card_pair ne.symm, ZMod.card] at c1
      · omega
      · intro u hu w hw e
        by_contra nuw
        exact colour_ne hp A ⟨off u (ib u hu), off w (ib w hw), base_orth (hT _ ht) hu hw nuw⟩ e
    · rintro rfl u hu e
      exact mi u hu ((mem u (ib u hu) i).2 e)

/-- **"Deletion of even one of these four requirements can force an interior ray to one only if its octant agrees with that omission."** -/
theorem octant_forced (hn0 : n ≠ 0) (n1 : ⟪x X, n⟫_ℝ = 0) (n2 : ⟪x h, n⟫_ℝ = 0) {t : Finset V} (ht : t ∈ T) (kt : ∀ u ∈ t, Interior (x X) (x h) n (x u))
    (hy : Interior (x X) (x h) n (x y)) (hf : ∀ c, Colours (orthGraph x) (T.erase t) c → X ∉ c → h ∉ c → y ∈ c) :
    ∀ u ∈ t, octant (x X) (x h) n (x u) ≠ octant (x X) (x h) n (x y) := by
  obtain ⟨c, B, q, -, -, R, C, Q, M⟩ := octants hx hT o hn hB hk hn0 n1 n2
  obtain ⟨i, rfl⟩ := (R t).2 ⟨ht, kt⟩
  exact (Q i _).2 ((M y hy i).1 (hf _ (C i).1 (C i).2.1 (C i).2.2))

end

end PrescribedCuts
