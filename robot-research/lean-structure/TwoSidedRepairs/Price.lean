import TwoSidedRepairs.Gaps

/-!
# What a contact costs after the repairs, in one row (056ae section 3, 056al section 4)

`a`, `b` are the ends of a contact.  If `a` is added on its free gap, the contact with the arc of `b` was already paid (`clash`).  If both are
added, the free gaps meet in no more than the blocked ones, up to `Γ / 2` (`free_blocked`).
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares ActivePairs
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace TwoSidedRepairs

variable {V : Type} {x : V → E} {v : V} {dir pole : E → UnitAddCircle} {p θ Γ : ℝ} {w : ℝ → ℝ}

theorem half_meas (q : UnitAddCircle) (up : Bool) : MeasurableSet (half q up) := by
  unfold half
  have : Measurable fun y : UnitAddCircle => ‖y - q‖ := (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  cases up
  · exact measurableSet_lt measurable_const this
  · exact measurableSet_lt this measurable_const

theorem gap_eq (_ : IsRays x) {t : Finset V} {u w' h : V} (T : Trio x v t u w' h) :
    rw' x v p θ w w' = wd p θ w (1 - cosSq (x v) (x u)) := by
  unfold rw'; congr 1; linarith [T.sum]

/-- **Each gap is at most half of what is missed.** -/
theorem gap_half (R : Row p θ w Γ) (hx : IsRays x) (hd : Dirs x v dir pole) {t : Finset V} {u w' h : V} (T : Trio x v t u w' h) (up : Bool) :
    2 * volume.real (gap x dir pole p (rw' x v p θ w) t h up) ≤ volume.real (miss x dir p (rw' x v p θ w) t) := by
  obtain ⟨η, hη, h1, -⟩ := exists_coords hx hd T
  have hp := R.p_pos
  have n1 : 0 ≤ rw' x v p θ w u / (2 * p) := div_nonneg R.wd_nonneg (by linarith)
  have n2 : 0 ≤ rw' x v p θ w w' / (2 * p) := div_nonneg R.wd_nonneg (by linarith)
  have a := vol_le (sg_or hη up) (X := gap x dir pole p (rw' x v p θ w) t h up) (c := dir (x u))
    ((h1 p θ Γ w R up).le.trans (image_mono Ioo_subset_Icc_self))
  have b := le_vol (sg_or hη (!up)) (by linarith) (h1 p θ Γ w R (!up)).ge
  have a' : volume.real (gap x dir pole p (rw' x v p θ w) t h up) ≤ volume.real (gap x dir pole p (rw' x v p θ w) t h (!up)) :=
    a.trans (max_le measureReal_nonneg b)
  have dj : Disjoint (gap x dir pole p (rw' x v p θ w) t h up) (gap x dir pole p (rw' x v p θ w) t h (!up)) :=
    disjoint_left.2 fun y h h' => by have := half_disj h.2 h'.2; cases up <;> simp at this
  have mm : MeasurableSet (miss x dir p (rw' x v p θ w) t) :=
    (Finset.measurableSet_biUnion _ fun a _ => ActivePairs.arc_meas dir p _ a).compl
  have := measureReal_union (μ := (volume : Measure UnitAddCircle)) dj (mm.inter (half_meas _ _))
  have := vol_mono (union_subset inter_subset_left inter_subset_left : gap x dir pole p (rw' x v p θ w) t h up ∪
    gap x dir pole p (rw' x v p θ w) t h (!up) ⊆ miss x dir p (rw' x v p θ w) t)
  linarith

theorem D_lt {c d : ℝ} : 1 / 4 ≤ D c d / 2 ∧ D c d / 2 ≤ 1 / 2 := by
  have := D_ge_half c d; have := D_le_one c d; constructor <;> linarith

theorem pt_neg_sg (c : UnitAddCircle) (η : ℝ) (up : Bool) (s : ℝ) : pt c (sg η (!up)) s = pt c (sg η up) (-s) := by
  rw [sg_not, pt_neg]

/-- The end `a` is added: `b` is on the other side.  Extra cost with the arc of `b`. -/
theorem extra (R : Row p θ w Γ) (hx : IsRays x) (hd : Dirs x v dir pole) {t : Finset V} {a a' h b : V} (T : Trio x v t a a' h) {up : Bool}
    (ab : ⟪x a, x b⟫_ℝ = 0) (hb : ⟪x v, x b⟫_ℝ ≠ 0) (S : Side x v h (!up) b) :
    p * volume.real (gap x dir pole p (rw' x v p θ w) t h up ∩ ActivePairs.arc x dir p (rw' x v p θ w b) b) ≤
      if θ < cosSq (x v) (x a) ∧ θ < cosSq (x v) (x b) then
        max 0 ((w (cosSq (x v) (x b)) - p * D (cosSq (x v) (x a)) (cosSq (x v) (x b)) - w (cosSq (x v) (x a))) / 2) else 0 := by
  obtain ⟨η, hη, h1, h2⟩ := exists_coords hx hd T
  have hp := R.p_pos
  have cb := (cosSq_pos_iff hx b).2 hb
  have ca := (cosSq_pos_iff hx a).2 T.actu
  have hs := cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero v) ab
  obtain ⟨e, -⟩ := h2 b _ hb ab S
  rw [pt_neg_sg] at e
  rw [h1 p θ Γ w R up, gap_eq hx T]
  unfold rw'
  set c := cosSq (x v) (x a)
  set d := cosSq (x v) (x b)
  by_cases k1 : c ≤ θ
  · obtain ⟨z1, z2⟩ := R.wd_none ca k1
    rw [z1, z2, ite_eq_right (fun h => not_lt.2 k1 h.1), show 1 / 2 - p / (2 * p) = 0 by field_simp; ring, zero_div, Ioo_self]; simp
  by_cases k2 : d ≤ θ
  · rw [(R.wd_none cb k2).1, ite_eq_right (fun h => not_lt.2 k2 h.2)]
    unfold ActivePairs.arc; rw [ite_eq_right (lt_irrefl _)]; simp
  rw [not_le] at k1 k2
  obtain ⟨e1, e2⟩ := wd_mid (p := p) (w := w) k1 k2 hs
  obtain ⟨e3, -⟩ := wd_mid (p := p) (w := w) k2 k1 (by linarith)
  rw [ite_eq_left ⟨k1, k2⟩, e1, e2, e3]
  have sub : ActivePairs.arc x dir p (w d) b ⊆ closedBall (dir (x b)) (w d / (2 * p)) := by
    unfold ActivePairs.arc; split_ifs; exacts [le_rfl, empty_subset _]
  have cr := R.cross c d k1 k2 hs
  have := free_arc (sg_or hη up) (c := dir (x a)) (α := w c / (2 * p)) (α' := w (1 - c) / (2 * p)) (β := w d / (2 * p)) (δ := D c d / 2)
    (div_nonneg (R.w_nonneg _) (by linarith)) (div_nonneg (R.w_nonneg _) (by linarith)) (by linarith [(D_lt (c := c) (d := d)).1]) D_lt.2 e (by
      rw [← sub_div, div_le_iff₀ (by linarith)]
      calc w d - w (1 - c) ≤ p * (1 - D c d) := cr
        _ = _ := by ring)
  refine (mul_le_mul_of_nonneg_left ((vol_mono (inter_subset_inter_right _ sub)).trans this) hp.le).trans (le_of_eq ?_)
  rw [mul_max_of_nonneg _ _ hp.le, mul_zero]; congr 1; field_simp

theorem gap_symm (dir pole : E → UnitAddCircle) (p : ℝ) (ω : V → ℝ) (t : Finset V) (h : V) (up : Bool) (b : V) :
    ActivePairs.arc x dir p (ω b) b ∩ gap x dir pole p ω t h up = gap x dir pole p ω t h up ∩ ActivePairs.arc x dir p (ω b) b := inter_comm _ _

/-- The end `a` is not added, or it is added on a gap and `b` lies on the other side. -/
def Added (x : V → E) (v : V) (dir pole : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (a b : V) (X : Set UnitAddCircle) : Prop :=
  X = ∅ ∨ ∃ t a' h up, Trio x v t a a' h ∧ Side x v h (!up) b ∧ X = gap x dir pole p (rw' x v p θ w) t h up

/-- **The old bound (1) also pays for one added end.** -/
theorem clash (R : Row p θ w Γ) (hx : IsRays x) (hd : Dirs x v dir pole) {a b : V} (ab : ⟪x a, x b⟫_ℝ = 0) (ha : ⟪x v, x a⟫_ℝ ≠ 0)
    (hb : ⟪x v, x b⟫_ℝ ≠ 0) {X Y : Set UnitAddCircle} (hX : Added x v dir pole p θ w a b X) (hY : Added x v dir pole p θ w b a Y) :
    p * volume.real (ActivePairs.arc x dir p (rw' x v p θ w a) a ∩ ActivePairs.arc x dir p (rw' x v p θ w b) b) +
      p * volume.real (X ∩ ActivePairs.arc x dir p (rw' x v p θ w b) b) + p * volume.real (ActivePairs.arc x dir p (rw' x v p θ w a) a ∩ Y) ≤
      ovt p w (cosSq (x v) (x a)) (cosSq (x v) (x b)) := by
  have hp := R.p_pos
  have cb := (cosSq_pos_iff hx b).2 hb
  have ca := (cosSq_pos_iff hx a).2 ha
  have ba : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have hs := cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero v) ab
  have q1 := ActivePairs.arc_inter hd.good hx hp (α := rw' x v p θ w a) (β := rw' x v p θ w b) R.wd_le R.wd_le ab ca cb
  have m1 : p * volume.real (ActivePairs.arc x dir p (rw' x v p θ w a) a ∩ ActivePairs.arc x dir p (rw' x v p θ w b) b) ≤ rw' x v p θ w a :=
    (mul_le_mul_of_nonneg_left (vol_mono inter_subset_left) hp.le).trans (ActivePairs.arc_vol dir hp R.wd_nonneg R.wd_le a).le
  have m2 : p * volume.real (ActivePairs.arc x dir p (rw' x v p θ w a) a ∩ ActivePairs.arc x dir p (rw' x v p θ w b) b) ≤ rw' x v p θ w b :=
    (mul_le_mul_of_nonneg_left (vol_mono inter_subset_right) hp.le).trans (ActivePairs.arc_vol dir hp R.wd_nonneg R.wd_le b).le
  have q2 : p * volume.real (X ∩ ActivePairs.arc x dir p (rw' x v p θ w b) b) ≤ if θ < cosSq (x v) (x a) ∧ θ < cosSq (x v) (x b) then
      max 0 ((w (cosSq (x v) (x b)) - p * D (cosSq (x v) (x a)) (cosSq (x v) (x b)) - w (cosSq (x v) (x a))) / 2) else 0 := by
    rcases hX with rfl | ⟨t, a', h, up, T, S, rfl⟩
    · simp only [empty_inter, measureReal_empty, mul_zero]; split_ifs; exacts [le_max_left _ _, le_rfl]
    · exact extra R hx hd T ab hb S
  have q3 : p * volume.real (ActivePairs.arc x dir p (rw' x v p θ w a) a ∩ Y) ≤ if θ < cosSq (x v) (x b) ∧ θ < cosSq (x v) (x a) then
      max 0 ((w (cosSq (x v) (x a)) - p * D (cosSq (x v) (x b)) (cosSq (x v) (x a)) - w (cosSq (x v) (x b))) / 2) else 0 := by
    rcases hY with rfl | ⟨t, a', h, up, T, S, rfl⟩
    · simp only [inter_empty, measureReal_empty, mul_zero]; split_ifs; exacts [le_max_left _ _, le_rfl]
    · rw [gap_symm]; exact extra R hx hd T ba ha S
  have nn : 0 ≤ ovt p w (cosSq (x v) (x a)) (cosSq (x v) (x b)) := by
    unfold ovt; split_ifs; exacts [le_max_left _ _, le_rfl]
  rw [D_comm (cosSq (x v) (x b))] at q3
  unfold rw' at *
  set c := cosSq (x v) (x a)
  set d := cosSq (x v) (x b)
  by_cases k1 : c ≤ θ
  · rw [(R.wd_none ca k1).1] at m1
    rw [ite_eq_right (fun h => not_lt.2 k1 h.1)] at q2
    rw [ite_eq_right (fun h => not_lt.2 k1 h.2)] at q3
    rw [(R.wd_none ca k1).1] at *
    linarith
  by_cases k2 : d ≤ θ
  · rw [(R.wd_none cb k2).1] at m2
    rw [ite_eq_right (fun h => not_lt.2 k2 h.2)] at q2
    rw [ite_eq_right (fun h => not_lt.2 k2 h.1)] at q3
    rw [(R.wd_none cb k2).1] at *
    linarith
  rw [not_le] at k1 k2
  obtain ⟨e1, -⟩ := wd_mid (p := p) (w := w) k1 k2 hs
  obtain ⟨e3, -⟩ := wd_mid (p := p) (w := w) k2 k1 (by linarith)
  have p1 := R.pos c k1 (by linarith) fun h => by linarith [h.2]
  have p2 := R.pos d k2 (by linarith) fun h => by linarith [h.2]
  rw [e1] at m1 q1 ⊢
  rw [e3] at m2 q1 ⊢
  rw [e1] at m2 q3
  rw [e3] at m1 q2
  rw [ite_eq_left ⟨k1, k2⟩] at q2
  rw [ite_eq_left ⟨k2, k1⟩] at q3
  rw [ite_eq_left ⟨p1, p2⟩] at q1
  unfold ovt
  rw [ite_eq_left ⟨p1, p2⟩]
  have o1 : (w c + w d - p * D c d) / 2 ≤ ovl p (w c + w d) (D c d) := (le_max_left _ _).trans (le_max_right 0 _)
  have pD : 0 < p * D c d := mul_pos hp (by linarith [D_ge_half c d])
  rcases le_total 0 ((w d - p * D c d - w c) / 2) with h1 | h1
  · rw [max_eq_right h1] at q2
    rw [max_eq_left (by linarith)] at q3
    linarith
  · rw [max_eq_left h1] at q2
    rcases le_total 0 ((w c - p * D c d - w d) / 2) with h2 | h2
    · rw [max_eq_right h2] at q3; linarith
    · rw [max_eq_left h2] at q3; linarith

/-- The two free gaps of the ends of a contact lie in opposite directions. -/
theorem opp_dir {c d : UnitAddCircle} {ζ ζ' δ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) (hζ' : ζ' = 1 ∨ ζ' = -1) (h0 : 1 / 4 ≤ δ) (h1 : δ < 1 / 2)
    (h : d = pt c ζ (-δ)) (h' : c = pt d ζ' (-δ)) : ζ' = -ζ := by
  have key : ζ' ≠ ζ := by
    rintro rfl
    have e : ((ζ' * (2 * δ) : ℝ) : UnitAddCircle) = 0 := by
      have : c = c + ((ζ' * -δ : ℝ) : UnitAddCircle) + ((ζ' * -δ : ℝ) : UnitAddCircle) := by
        conv_lhs => rw [h', h]
        rfl
      have e2 : ((ζ' * (2 * δ) : ℝ) : UnitAddCircle) = -(((ζ' * -δ : ℝ) : UnitAddCircle) + ((ζ' * -δ : ℝ) : UnitAddCircle)) := by
        rw [← AddCircle.coe_add, ← AddCircle.coe_neg]; congr 1; ring
      rw [e2, neg_eq_zero]
      rw [add_assoc] at this
      exact (left_eq_add.1 this)
    have a : |2 * δ| = 2 * δ := abs_of_pos (by linarith)
    rw [← norm_eq_zero, nrm' (by rw [abs_sign hζ, a]; linarith) (by rw [abs_sign hζ, a]; linarith), abs_sign hζ, a] at e
    linarith
  rcases hζ with rfl | rfl <;> rcases hζ' with rfl | rfl <;> simp at key ⊢

/-- **Both ends added**: the free gaps meet in at most as much as the blocked ones, up to `Γ / 2`. -/
theorem free_blocked (R : Row p θ w Γ) (hx : IsRays x) (hd : Dirs x v dir pole) {t s : Finset V} {a a' h b b' k : V} {up up' : Bool}
    (T : Trio x v t a a' h) (S : Trio x v s b b' k) (ab : ⟪x a, x b⟫_ℝ = 0) (h1 : Side x v h (!up) b) (h2 : Side x v k (!up') a) :
    p * volume.real (gap x dir pole p (rw' x v p θ w) t h up ∩ gap x dir pole p (rw' x v p θ w) s k up') ≤
      p * volume.real (gap x dir pole p (rw' x v p θ w) t h (!up) ∩ gap x dir pole p (rw' x v p θ w) s k (!up')) + Γ / 2 := by
  obtain ⟨η, hη, g1, o1⟩ := exists_coords hx hd T
  obtain ⟨κ, hκ, g2, o2⟩ := exists_coords hx hd S
  have hp := R.p_pos
  have ha := T.actu
  have hb := S.actu
  have cb := (cosSq_pos_iff hx b).2 hb
  have ca := (cosSq_pos_iff hx a).2 ha
  have ba : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have hs := cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero v) ab
  obtain ⟨e, lt⟩ := o1 b _ hb ab h1
  obtain ⟨e', -⟩ := o2 a _ ha ba h2
  rw [pt_neg_sg] at e e'
  rw [D_comm] at e'
  have op := opp_dir (sg_or hη up) (sg_or hκ up') D_lt.1 (by linarith) e e'
  rw [g1 p θ Γ w R up, g2 p θ Γ w R up', g1 p θ Γ w R (!up), g2 p θ Γ w R (!up'), gap_eq hx T, gap_eq hx S, sg_not, sg_not, op, neg_neg]
  unfold rw'
  have nn : 0 ≤ p * volume.real (pt (dir (x a)) (-sg η up) '' Ioo (wd p θ w (cosSq (x v) (x a)) / (2 * p))
      (1 / 2 - wd p θ w (1 - cosSq (x v) (x a)) / (2 * p)) ∩ pt (dir (x b)) (sg η up) '' Ioo (wd p θ w (cosSq (x v) (x b)) / (2 * p))
      (1 / 2 - wd p θ w (1 - cosSq (x v) (x b)) / (2 * p))) := mul_nonneg hp.le measureReal_nonneg
  have g0 := R.Γ_nonneg
  set c := cosSq (x v) (x a)
  set d := cosSq (x v) (x b)
  have z0 : 1 / 2 - p / (2 * p) = 0 := by field_simp; ring
  by_cases k1 : c ≤ θ
  · obtain ⟨z1, z2⟩ := R.wd_none ca k1
    rw [z1, z2, z0, zero_div, Ioo_self] at nn ⊢
    simp; linarith
  by_cases k2 : d ≤ θ
  · obtain ⟨z1, z2⟩ := R.wd_none cb k2
    rw [z1, z2, z0, zero_div, Ioo_self] at nn ⊢
    simp; linarith
  rw [not_le] at k1 k2
  have P := fun c => div_nonneg (R.wd_nonneg (c := c)) (show 0 ≤ 2 * p by linarith)
  have := free_free (sg_or hη up) (c := dir (x a)) (d := dir (x b)) (P c) (P (1 - c)) (P d) (P (1 - d)) D_lt.1 D_lt.2 e
  refine (mul_le_mul_of_nonneg_left this hp.le).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  obtain ⟨e1, e2⟩ := wd_mid (p := p) (w := w) k1 k2 hs
  obtain ⟨e3, e4⟩ := wd_mid (p := p) (w := w) k2 k1 (by linarith)
  rw [e1, e2, e3, e4, mul_max_of_nonneg _ _ hp.le, mul_zero]
  have := R.turn c d k1 k2 hs
  refine max_le (by linarith) ?_
  have : p * (w c / (2 * p) - w (1 - c) / (2 * p) + w d / (2 * p) - w (1 - d) / (2 * p)) = (w c - w (1 - c) + (w d - w (1 - d))) / 2 := by
    field_simp; ring
  linarith

end TwoSidedRepairs
