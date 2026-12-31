import TwoSidedRepairs.Statement
import TwoSidedRepairs.Sides

/-!
# The two gaps of a pair context, in one row of a table (056ae section 3)

`wd` is the width of a row after the change of section 2: 0 up to the threshold, the full circle from `1 - θ` on (if `θ > 0`), else `w`.
`gap … t h up`: the points missed by `t` in the half of the circle on the side `up` of `h`.
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares ActivePairs
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace TwoSidedRepairs

/-- **What the proof needs from one row**: `θ` the activation threshold, `w` the weighted widths, `p` the weight.  `cross` is inequality (2)
of 056al; for nondecreasing widths it is trivial.  `Γ` bounds the sum of the two changes `w c - w (1 - c)`, 0 for nondecreasing widths. -/
structure Row (p θ : ℝ) (w : ℝ → ℝ) (Γ : ℝ) : Prop where
  p_pos : 0 < p
  w_nonneg : ∀ c, 0 ≤ w c
  w_le : ∀ c, w c ≤ p
  nonneg : 0 ≤ θ
  half : θ < 1 / 2
  pos : ∀ c, θ < c → c < 1 → ¬(0 < θ ∧ 1 - θ ≤ c) → 0 < w c
  cross : ∀ c d, θ < c → θ < d → c + d ≤ 1 → w d - w (1 - c) ≤ p * (1 - D c d)
  turn : ∀ c d, θ < c → θ < d → c + d ≤ 1 → w c - w (1 - c) + (w d - w (1 - d)) ≤ Γ
  Γ_nonneg : 0 ≤ Γ

/-- The width of 056ae, section 2. -/
noncomputable def wd (p θ : ℝ) (w : ℝ → ℝ) (c : ℝ) : ℝ := nw p θ w False c

/-- The widths of the rays. -/
noncomputable def rw' {V : Type} (x : V → E) (v : V) (p θ : ℝ) (w : ℝ → ℝ) (a : V) : ℝ := wd p θ w (cosSq (x v) (x a))

section
variable {p θ Γ : ℝ} {w : ℝ → ℝ} (H : Row p θ w Γ) {c d : ℝ}
include H

theorem Row.wd_nonneg : 0 ≤ wd p θ w c := nw_nonneg H.p_pos.le H.w_nonneg
theorem Row.wd_le : wd p θ w c ≤ p := nw_le H.p_pos.le H.w_nonneg H.w_le

/-- Below the threshold: no arc, and the partner has the full circle. -/
theorem Row.wd_none (h0 : 0 < c) (h : c ≤ θ) : wd p θ w c = 0 ∧ wd p θ w (1 - c) = p :=
  ⟨nw_low h, nw_high (by linarith [H.half]) ⟨by linarith, by linarith⟩⟩

omit H in
/-- Two heights of a right angle, both above the threshold: all widths are the original ones. -/
theorem wd_mid (h : θ < c) (h' : θ < d) (hs : c + d ≤ 1) : wd p θ w c = w c ∧ wd p θ w (1 - c) = w (1 - c) :=
  ⟨nw_plain (not_le.2 h) (fun k => by linarith [k.2]) id, nw_plain (by linarith) (fun k => by linarith [k.2]) id⟩

end

variable {V : Type} {x : V → E} {v : V}

/-- One half of the circle. -/
def half (q : UnitAddCircle) (up : Bool) : Set UnitAddCircle := if up then {y | ‖y - q‖ < 1 / 4} else {y | 1 / 4 < ‖y - q‖}

/-- **The gap** of `t` on the side `up`. -/
def gap (x : V → E) (dir pole : E → UnitAddCircle) (p : ℝ) (ω : V → ℝ) (t : Finset V) (h : V) (up : Bool) : Set UnitAddCircle :=
  miss x dir p ω t ∩ half (pole (x h)) up

theorem half_disj {q y : UnitAddCircle} {up up' : Bool} (h : y ∈ half q up) (h' : y ∈ half q up') : up = up' := by
  unfold half at h h'
  cases up <;> cases up' <;> simp only [Bool.false_eq_true, ite_true, ite_false, mem_ofPred_eq] at h h' ⊢ <;> linarith

/-- The three positions on the circle relative to the pole `pt c η (1/4)`. -/
theorem half_pos {η : ℝ} (hη : η = 1 ∨ η = -1) (c : UnitAddCircle) {r : ℝ} (h : |r| ≤ 1 / 2) :
    (0 < r → r < 1 / 2 → ‖pt c η r - pt c η (1 / 4)‖ < 1 / 4) ∧ (r < 0 → -(1 / 2) < r → 1 / 4 < ‖pt c η r - pt c η (1 / 4)‖) ∧
      (r = 0 ∨ |r| = 1 / 2 → ‖pt c η r - pt c η (1 / 4)‖ = 1 / 4) := by
  rw [pt_sub]
  have h' := abs_le.1 h
  have n1 : -(1 / 4) ≤ r → ‖((η * (r - 1 / 4) : ℝ) : UnitAddCircle)‖ = |r - 1 / 4| := fun k => by
    rw [nrm (by rw [abs_sign hη, abs_le]; constructor <;> linarith), abs_sign hη]
  have n2 : r < -(1 / 4) → ‖((η * (r - 1 / 4) : ℝ) : UnitAddCircle)‖ = 3 / 4 + r := fun k => by
    have e : |r - 1 / 4| = -(r - 1 / 4) := abs_of_neg (by linarith)
    rw [nrm' (by rw [abs_sign hη, e]; linarith) (by rw [abs_sign hη, e]; linarith), abs_sign hη, e]; ring
  refine ⟨fun a b => ?_, fun a b => ?_, fun a => ?_⟩
  · rw [n1 (by linarith), abs_lt]; constructor <;> linarith
  · rcases lt_or_ge r (-(1 / 4)) with k | k
    · rw [n2 k]; linarith
    · rw [n1 k, abs_of_neg (by linarith)]; linarith
  · have : r = 0 ∨ r = 1 / 2 ∨ r = -(1 / 2) := by
      rcases a with a | a
      · exact Or.inl a
      · rcases abs_cases r with ⟨e, _⟩ | ⟨e, _⟩
        · right; left; linarith
        · right; right; linarith
    rcases this with rfl | rfl | rfl
    · rw [n1 (by norm_num)]; norm_num
    · rw [n1 (by norm_num)]; norm_num [abs_of_pos]
    · rw [n2 (by norm_num)]; norm_num

/-- What is used of the directions. -/
structure Dirs (x : V → E) (v : V) (dir pole : E → UnitAddCircle) : Prop where
  good : GoodDir x v dir
  side : ∀ h y : E, h ≠ 0 → ⟪x v, h⟫_ℝ = 0 → y ≠ 0 → cosSq (x v) y < 1 →
      (0 < ⟪h, y⟫_ℝ * ⟪x v, y⟫_ℝ → ‖dir y - pole h‖ < 1 / 4) ∧ (⟪h, y⟫_ℝ * ⟪x v, y⟫_ℝ < 0 → 1 / 4 < ‖dir y - pole h‖) ∧
        (⟪h, y⟫_ℝ = 0 → ‖dir y - pole h‖ = 1 / 4)

theorem exists_dirs (hx : IsRays x) (v : V) : ∃ dir pole, Dirs x v dir pole := by
  obtain ⟨dir, pole, h1, h2⟩ := exists_dir_pole (hx.ne_zero v)
  exact ⟨dir, pole, h1, h2⟩

/-- The rays of a pair context: `u` active, `h` not; then the third, `w`, is active. -/
structure Trio (x : V → E) (v : V) (t : Finset V) (u w h : V) : Prop where
  memu : u ∈ t
  memw : w ∈ t
  memh : h ∈ t
  only : ∀ a ∈ t, a = u ∨ a = w ∨ a = h
  ne : u ≠ w
  orth : ⟪x u, x w⟫_ℝ = 0
  orthu : ⟪x h, x u⟫_ℝ = 0
  orthw : ⟪x h, x w⟫_ℝ = 0
  actu : ⟪x v, x u⟫_ℝ ≠ 0
  actw : ⟪x v, x w⟫_ℝ ≠ 0
  h0 : ⟪x v, x h⟫_ℝ = 0
  sum : cosSq (x v) (x u) + cosSq (x v) (x w) = 1

theorem exists_trio (hx : IsRays x) {t : Finset V} (tb : IsBase x t) (vt : v ∉ t) {u h : V} (hu : u ∈ t) (hh : h ∈ t)
    (au : ⟪x v, x u⟫_ℝ ≠ 0) (h0 : ⟪x v, x h⟫_ℝ = 0) : ∃ w, Trio x v t u w h := by
  classical
  have nn := CapCircles.cosSq_nonneg' (x v)
  have ah : u ≠ h := fun e => au (e ▸ h0)
  obtain ⟨b, hb, hbn⟩ : ∃ b ∈ t, b ∉ ({u, h} : Finset V) := by
    by_contra h
    push Not at h
    have := (Finset.card_le_card h).trans Finset.card_le_two
    have := tb.card_eq
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbn
  have bb : ⟪x v, x b⟫_ℝ ≠ 0 := fun h' => hbn.2 (separate hx tb vt hb hh h' h0)
  have et : t = {u, b, h} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    · rw [tb.card_eq, Finset.card_eq_three.2 ⟨u, b, h, Ne.symm hbn.1, ah, hbn.2, rfl⟩]
  have cs := CapCircles.base_cosSq hx.ne_zero (hx.ne_zero v) tb
  have c0 : cosSq (x v) (x h) = 0 := le_antisymm (not_lt.1 fun h' => (cosSq_pos_iff hx h).1 h' h0) (nn _)
  rw [et, Finset.sum_insert (by simp [Ne.symm hbn.1, ah]), Finset.sum_insert (by simp [hbn.2]), Finset.sum_singleton, c0, add_zero] at cs
  exact ⟨b, hu, hb, hh, fun a ha => by rw [et] at ha; simpa using ha, Ne.symm hbn.1, (tb.isClique hu hb (Ne.symm hbn.1)).2,
    (tb.isClique hh hu ah.symm).2, (tb.isClique hh hb (Ne.symm hbn.2)).2, au, bb, h0, cs⟩

/-- The direction with the sign of the side. -/
def sg (η : ℝ) (up : Bool) : ℝ := if up then η else -η

theorem sg_or {η : ℝ} (hη : η = 1 ∨ η = -1) (up : Bool) : sg η up = 1 ∨ sg η up = -1 := by
  unfold sg; cases up <;> rcases hη with rfl | rfl <;> simp

theorem sg_not (η : ℝ) (up : Bool) : sg η (!up) = -sg η up := by unfold sg; cases up <;> simp

/-- **The gaps seen from the active ray `u`.**  With a sign `η` that depends on `t`, `h` and `u` only: the gap on the side `up` consists of the
points at distance `s` from `u` in the direction `sg η up`, where `s` is between the half width of `u` and `1/2` minus that of `w`;
and a ray `y` at a right angle to `u` on the side `up` lies in that direction. -/
theorem exists_coords (hx : IsRays x) {dir pole : E → UnitAddCircle} (hd : Dirs x v dir pole) {t : Finset V} {u w h : V}
    (T : Trio x v t u w h) : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
      (∀ (p θ Γ : ℝ) (wt : ℝ → ℝ), Row p θ wt Γ → ∀ up, gap x dir pole p (rw' x v p θ wt) t h up =
        pt (dir (x u)) (sg η up) '' Ioo (rw' x v p θ wt u / (2 * p)) (1 / 2 - rw' x v p θ wt w / (2 * p))) ∧
      ∀ y up, ⟪x v, x y⟫_ℝ ≠ 0 → ⟪x u, x y⟫_ℝ = 0 → Side x v h up y →
        dir (x y) = pt (dir (x u)) (sg η up) (D (cosSq (x v) (x u)) (cosSq (x v) (x y)) / 2) ∧
          D (cosSq (x v) (x u)) (cosSq (x v) (x y)) < 1 := by
  have cu := (cosSq_pos_iff hx u).2 T.actu
  have cw := (cosSq_pos_iff hx w).2 T.actw
  have nh := hx.ne_zero h
  have q := (hd.side (x h) (x u) nh T.h0 (hx.ne_zero u) (by linarith [T.sum])).2.2 T.orthu
  obtain ⟨r, hr, er, nr⟩ := exists_pt (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (dir (x u)) (pole (x h))
  rw [norm_sub_rev, nr] at q
  obtain ⟨η, hη, eη⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ pole (x h) = pt (dir (x u)) η (1 / 4) := by
    rcases abs_cases r with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨1, Or.inl rfl, by rw [er]; congr 1; linarith⟩
    · exact ⟨-1, Or.inr rfl, by rw [er, ← pt_neg]; congr 1; linarith⟩
  -- a point of a half
  have inhalf : ∀ y up, y ∈ half (pole (x h)) up ↔ ∃ s, 0 < s ∧ s < 1 / 2 ∧ y = pt (dir (x u)) (sg η up) s := by
    intro y up
    constructor
    · intro hy
      obtain ⟨r, hr, rfl, -⟩ := exists_pt hη (dir (x u)) y
      obtain ⟨c1, c2, c3⟩ := half_pos hη (dir (x u)) hr
      rw [← eη] at c1 c2 c3
      have hr' := abs_le.1 hr
      unfold half at hy
      cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false, mem_ofPred_eq] at hy
      · refine ⟨-r, ?_, ?_, ?_⟩
        · by_contra h1
          rcases (show 0 ≤ r by linarith).eq_or_lt with h2 | h2
          · linarith [c3 (Or.inl h2.symm)]
          · rcases hr'.2.eq_or_lt with h3 | h3
            · linarith [c3 (Or.inr (by rw [h3]; norm_num [abs_of_pos]))]
            · linarith [c1 h2 h3]
        · by_contra h1
          have : r = -(1 / 2) := by linarith
          linarith [c3 (Or.inr (by rw [this, abs_neg]; norm_num [abs_of_pos]))]
        · simp only [sg, Bool.false_eq_true, ite_false]; rw [← pt_neg, neg_neg]
      · refine ⟨r, ?_, ?_, by simp [sg]⟩
        · by_contra h1
          rcases (show r ≤ 0 by linarith).eq_or_lt with h2 | h2
          · linarith [c3 (Or.inl h2)]
          · rcases hr'.1.eq_or_lt with h3 | h3
            · linarith [c3 (Or.inr (by rw [← h3, abs_neg]; norm_num [abs_of_pos]))]
            · linarith [c2 h2 (by linarith)]
        · by_contra h1
          have : r = 1 / 2 := by linarith
          linarith [c3 (Or.inr (by rw [this]; norm_num [abs_of_pos]))]
    · rintro ⟨s, s0, s1, rfl⟩
      unfold half
      cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false, mem_ofPred_eq, sg]
      · rw [← pt_neg, eη]
        exact (half_pos hη _ (by rw [abs_neg, abs_of_pos s0]; exact s1.le)).2.1 (by linarith) (by linarith)
      · rw [eη]
        exact (half_pos hη _ (by rw [abs_of_pos s0]; exact s1.le)).1 s0 s1
  refine ⟨η, hη, fun p θ Γ wt R up => ?_, fun y up ay oy hy => ?_⟩
  · have hζ := sg_or hη up
    set ζ := sg η up
    have hp := R.p_pos
    have ew : dir (x w) = pt (dir (x u)) ζ (1 / 2) := by
      have g := hd.good (x u) (x w) (hx.ne_zero u) (hx.ne_zero w) T.orth cu cw T.sum.le
      rw [D_one T.sum cu cw] at g
      obtain ⟨r, hr, e, n⟩ := exists_pt hζ (dir (x u)) (dir (x w))
      rw [g] at n
      rcases abs_cases r with ⟨e', _⟩ | ⟨e', _⟩
      · rw [e]; congr 1; linarith
      · have : r = 1 / 2 - 1 := by linarith
        rw [e, this]; unfold pt
        rw [mul_sub, AddCircle.coe_sub]
        have : ((ζ * 1 : ℝ) : UnitAddCircle) = 0 := by
          rcases hζ with h | h <;> rw [h]
          · rw [one_mul, coe_one]
          · rw [neg_one_mul, AddCircle.coe_neg, coe_one, neg_zero]
        rw [this, sub_zero]
    have au : ∀ s, 0 < s → s < 1 / 2 → (pt (dir (x u)) ζ s ∉ arc x dir p (rw' x v p θ wt u) u ↔ rw' x v p θ wt u / (2 * p) < s) := by
      intro s s0 s1
      unfold arc
      split_ifs with k
      · rw [mem_closedBall, dist_eq_norm, pt_norm hζ _ (by rw [abs_of_pos s0]; exact s1.le), abs_of_pos s0, not_le]
      · have : rw' x v p θ wt u = 0 := le_antisymm (not_lt.1 k) R.wd_nonneg
        rw [this, zero_div]; simp [s0]
    have aw : ∀ s, 0 < s → s < 1 / 2 → (pt (dir (x u)) ζ s ∉ arc x dir p (rw' x v p θ wt w) w ↔ s < 1 / 2 - rw' x v p θ wt w / (2 * p)) := by
      intro s s0 s1
      unfold arc
      split_ifs with k
      · have e : |s - 1 / 2| = 1 / 2 - s := by rw [abs_of_neg (by linarith)]; ring
        rw [mem_closedBall, dist_eq_norm, ew, pt_sub, nrm (by rw [abs_sign hζ, e]; linarith), abs_sign hζ, e, not_le]
        constructor <;> intro <;> linarith
      · have : rw' x v p θ wt w = 0 := le_antisymm (not_lt.1 k) R.wd_nonneg
        rw [this, zero_div]; exact ⟨fun _ => by linarith, fun _ => notMem_empty _⟩
    have ah : arc x dir p (rw' x v p θ wt h) h = ∅ := by
      have : rw' x v p θ wt h = 0 := by
        have c0 : cosSq (x v) (x h) = 0 := le_antisymm (not_lt.1 fun h' => (cosSq_pos_iff hx h).1 h' T.h0) (CapCircles.cosSq_nonneg' (x v) _)
        unfold rw' wd; rw [c0, nw_low R.nonneg]
      unfold arc; rw [this, ite_eq_right (lt_irrefl _)]
    have mm : ∀ y, y ∈ miss x dir p (rw' x v p θ wt) t ↔ y ∉ arc x dir p (rw' x v p θ wt u) u ∧ y ∉ arc x dir p (rw' x v p θ wt w) w := by
      intro y
      simp only [miss, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      refine ⟨fun k => ⟨k u T.memu, k w T.memw⟩, fun k a ha => ?_⟩
      rcases T.only a ha with rfl | rfl | rfl
      · exact k.1
      · exact k.2
      · rw [ah]; exact notMem_empty _
    have n1 : 0 ≤ rw' x v p θ wt u / (2 * p) := div_nonneg R.wd_nonneg (by linarith)
    have n2 : 0 ≤ rw' x v p θ wt w / (2 * p) := div_nonneg R.wd_nonneg (by linarith)
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, s0, s1, rfl⟩ := (inhalf _ _).1 h2
      obtain ⟨h1, h3⟩ := (mm _).1 h1
      exact ⟨s, ⟨(au s s0 s1).1 h1, (aw s s0 s1).1 h3⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      have s0 : 0 < s := n1.trans_lt hs.1
      have s1 : s < 1 / 2 := by linarith [hs.2]
      exact ⟨(mm _).2 ⟨(au s s0 s1).2 hs.1, (aw s s0 s1).2 hs.2⟩, (inhalf _ _).2 ⟨s, s0, s1, rfl⟩⟩
  · have cy := (cosSq_pos_iff hx y).2 ay
    have hs := cosSq_add_le (hx.ne_zero u) (hx.ne_zero y) (hx.ne_zero v) oy
    have g := hd.good (x u) (x y) (hx.ne_zero u) (hx.ne_zero y) oy cu cy hs
    have S := hd.side (x h) (x y) nh T.h0 (hx.ne_zero y) (by linarith)
    have : dir (x y) ∈ half (pole (x h)) up := by
      unfold Side at hy; unfold half
      cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false, mem_ofPred_eq] at hy ⊢
      exacts [S.2.1 hy, S.1 hy]
    obtain ⟨s, s0, s1, e⟩ := (inhalf _ _).1 this
    rw [e, pt_norm (sg_or hη up) _ (by rw [abs_of_pos s0]; exact s1.le), abs_of_pos s0] at g
    exact ⟨by rw [e, g], by linarith⟩

/-- Outside two points a missed point lies in one of the gaps. -/
theorem miss_sub (dir pole : E → UnitAddCircle) (p : ℝ) (ω : V → ℝ) (t : Finset V) (h : V) (up : Bool) :
    ∃ Z : Set UnitAddCircle, Z.Finite ∧ miss x dir p ω t ⊆ (gap x dir pole p ω t h up ∪ gap x dir pole p ω t h (!up)) ∪ Z := by
  refine ⟨{y | ‖y - pole (x h)‖ = 1 / 4}, (Set.toFinite {pt (pole (x h)) 1 (1 / 4), pt (pole (x h)) 1 (-(1 / 4))}).subset fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨r, hr, e, n⟩ := exists_pt (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (pole (x h)) y
    have hy : ‖y - pole (x h)‖ = 1 / 4 := hy
    rw [hy] at n
    rcases abs_cases r with ⟨e', _⟩ | ⟨e', _⟩
    · left; rw [e]; congr 1; linarith
    · right; rw [mem_singleton_iff, e]; congr 1; linarith
  · rcases lt_trichotomy ‖y - pole (x h)‖ (1 / 4) with k | k | k
    · left
      cases up
      · right; exact ⟨hy, by simpa [half] using k⟩
      · left; exact ⟨hy, by simpa [half] using k⟩
    · right; exact k
    · left
      cases up
      · left; exact ⟨hy, by simpa [half] using k⟩
      · right; exact ⟨hy, by simpa [half] using k⟩

end TwoSidedRepairs
