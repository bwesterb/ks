import ActivatedGaps.Poles

/-!
# Clipped gaps (101zm, section 1, inequality (2), and the clashes of section 2)
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange Cutting ThreeSquares ActivePairs TwoSidedRepairs IndividualDescents
open NineRequired hiding arc arc_meas arc_vol arc_inter pt

namespace ActivatedGaps

variable {V : Type} {x : V → E} {v : V} {dir pole : E → UnitAddCircle} {p θ W : ℝ} {w : ℝ → ℝ}

/-- The points at which an anchor of width at most `W` could activate the horizontal of `t`. -/
def near (x : V → E) (v : V) (dir : E → UnitAddCircle) (p W : ℝ) (t : Finset V) : Set UnitAddCircle :=
  {y | ∃ u ∈ t, ¬Flat x v u ∧ y ∈ ActivePairs.arc x dir p W u}

theorem near_meas (t : Finset V) : MeasurableSet (near x v dir p W t) := by
  classical
  have : near x v dir p W t = ⋃ u ∈ t.filter fun u => ¬Flat x v u, ActivePairs.arc x dir p W u := by
    ext y; simp only [near, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, exists_prop, and_assoc]
  rw [this]; exact Finset.measurableSet_biUnion _ fun _ _ => ActivePairs.arc_meas _ _ _ _

/-- The antipode. -/
theorem pt_half (c : UnitAddCircle) {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) {z : UnitAddCircle} (h : ‖z - c‖ = 1 / 2) : z = pt c ζ (1 / 2) := by
  obtain ⟨r, -, e, n⟩ := exists_pt hζ c z
  rw [h] at n
  rcases abs_cases r with ⟨e', _⟩ | ⟨e', _⟩
  · rw [e]; congr 1; linarith
  · have hr : r = -(1 / 2) := by linarith
    rw [e, ← sub_eq_zero, pt_sub, hr]
    rcases hζ with rfl | rfl
    · rw [show (1 : ℝ) * (-(1 / 2) - 1 / 2) = -1 by norm_num, AddCircle.coe_neg, coe_one, neg_zero]
    · rw [show (-1 : ℝ) * (-(1 / 2) - 1 / 2) = 1 by norm_num, coe_one]

theorem trio_opp (hx : IsRays x) (hd : Dirs x v dir pole) {t : Finset V} {u w' h : V} (S : Trio x v t u w' h) {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) :
    dir (x w') = pt (dir (x u)) ζ (1 / 2) := by
  have cu := height_pos hx S.actu
  have cw := height_pos hx S.actw
  refine pt_half _ hζ ?_
  rw [hd.good (x u) (x w') (hx.ne_zero u) (hx.ne_zero w') S.orth cu cw S.sum.le, D_one S.sum cu cw]

/-- The clip in the coordinate along one gap. -/
theorem near_iff (hx : IsRays x) (hd : Dirs x v dir pole) (hW : 0 < W) {t : Finset V} {u w' h : V} (S : Trio x v t u w' h)
    {ζ s : ℝ} (hζ : ζ = 1 ∨ ζ = -1) (h0 : 0 < s) (h1 : s < 1 / 2) :
    pt (dir (x u)) ζ s ∈ near x v dir p W t ↔ s ≤ W / (2 * p) ∨ 1 / 2 - s ≤ W / (2 * p) := by
  have e1 : ‖pt (dir (x u)) ζ s - dir (x u)‖ = s := by rw [pt_norm hζ _ (by rw [abs_of_pos h0]; exact h1.le), abs_of_pos h0]
  have e2 : ‖pt (dir (x u)) ζ s - dir (x w')‖ = 1 / 2 - s := by
    rw [trio_opp hx hd S hζ, pt_sub, nrm (by rw [abs_sign hζ, abs_le]; constructor <;> linarith), abs_sign hζ, abs_of_neg (by linarith)]; ring
  have a : ∀ b, pt (dir (x u)) ζ s ∈ ActivePairs.arc x dir p W b ↔ ‖pt (dir (x u)) ζ s - dir (x b)‖ ≤ W / (2 * p) := fun b => by
    unfold ActivePairs.arc; rw [ite_eq_left hW, mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨b, hb, fb, hy⟩
    rw [a] at hy
    rcases S.only b hb with rfl | rfl | rfl
    · left; rwa [e1] at hy
    · right; rwa [e2] at hy
    · exact absurd S.h0 fb
  · rintro (k | k)
    · exact ⟨u, S.memu, S.actu, (a u).2 (by rwa [e1])⟩
    · exact ⟨w', S.memw, S.actw, (a w').2 (by rwa [e2])⟩

/-- The clipped gap. -/
def cgap (x : V → E) (v : V) (dir pole : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (t : Finset V) (h : V) (up : Bool) : Set UnitAddCircle :=
  gap x dir pole p (rw' x v p θ w) t h up ∩ near x v dir p (w 1) t

theorem cgap_meas (t : Finset V) (h : V) (up : Bool) : MeasurableSet (cgap x v dir pole p θ w t h up) :=
  ((miss_meas _ t).inter (half_meas _ _)).inter (near_meas t)

/-- A gap in coordinates. -/
theorem cgap_coords (R : Row p θ w 0) (hW : 0 < w 1) (hx : IsRays x) (hd : Dirs x v dir pole) {t : Finset V} {u w' h : V} (S : Trio x v t u w' h)
    {η : ℝ} (hη : η = 1 ∨ η = -1)
    (g : ∀ (p θ Γ : ℝ) (wt : ℝ → ℝ), Row p θ wt Γ → ∀ up, gap x dir pole p (rw' x v p θ wt) t h up =
      pt (dir (x u)) (sg η up) '' Ioo (rw' x v p θ wt u / (2 * p)) (1 / 2 - rw' x v p θ wt w' / (2 * p))) (up : Bool) :
    cgap x v dir pole p θ w t h up = pt (dir (x u)) (sg η up) '' {s | s ∈ Ioo (wd p θ w (cosSq (x v) (x u)) / (2 * p))
      (1 / 2 - wd p θ w (1 - cosSq (x v) (x u)) / (2 * p)) ∧ (s ≤ w 1 / (2 * p) ∨ 1 / 2 - s ≤ w 1 / (2 * p))} := by
  have hp := R.p_pos
  have P := fun c => div_nonneg (R.wd_nonneg (c := c)) (show 0 ≤ 2 * p by linarith)
  unfold cgap
  rw [g p θ 0 w R up, gap_eq hx S]
  ext y; constructor
  · rintro ⟨⟨s, hs, rfl⟩, hn⟩
    exact ⟨s, ⟨hs, (near_iff hx hd hW S (sg_or hη up) (lt_of_le_of_lt (P _) hs.1) (by linarith [hs.2, P (1 - cosSq (x v) (x u))])).1 hn⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hn⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, (near_iff hx hd hW S (sg_or hη up) (lt_of_le_of_lt (P _) hs.1) (by linarith [hs.2, P (1 - cosSq (x v) (x u))])).2 hn⟩

/-- **Inequality (2)**: a clipped gap costs at most half of `min (p, 2 w(1)) - w(c) - w(1-c)`. -/
theorem cgap_le (R : Row p θ w 0) (mo : Monotone w) (hz : ∀ c, 0 < c → c ≤ θ → w c = 0)
    (ap : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → 0 < w c → 0 < w d → w c + w d ≤ p * D c d) (q : p ≤ 4 * w 1) (hx : IsRays x)
    (hd : Dirs x v dir pole) {t : Finset V} {u w' h : V} (S : Trio x v t u w' h) (up : Bool) :
    p * volume.real (cgap x v dir pole p θ w t h up) ≤ (min p (2 * w 1) - w (cosSq (x v) (x u)) - w (1 - cosSq (x v) (x u))) / 2 := by
  obtain ⟨η, hη, g, -⟩ := exists_coords hx hd S
  have hp := R.p_pos
  have hW : 0 < w 1 := by linarith
  have cu := height_pos hx S.actu
  have cw := height_pos hx S.actw
  have hs := S.sum
  have l1 : w (cosSq (x v) (x u)) ≤ w 1 := mo (by linarith)
  have l2 : w (1 - cosSq (x v) (x u)) ≤ w 1 := mo (by linarith)
  rw [cgap_coords R hW hx hd S hη g up]
  set c := cosSq (x v) (x u)
  have c1 : 0 < 1 - c := by linarith
  have z0 : 1 / 2 - p / (2 * p) = 0 := by field_simp; ring
  have n1 := R.w_nonneg c
  have n2 := R.w_nonneg (1 - c)
  have m1 := R.w_le c
  have m2 := R.w_le (1 - c)
  by_cases k1 : c ≤ θ
  · obtain ⟨z1, z2⟩ := R.wd_none cu k1
    have : {s | s ∈ Ioo (wd p θ w c / (2 * p)) (1 / 2 - wd p θ w (1 - c) / (2 * p)) ∧ (s ≤ w 1 / (2 * p) ∨ 1 / 2 - s ≤ w 1 / (2 * p))} = ∅ := by
      rw [z1, z2, z0, zero_div, Ioo_self]; simp
    rw [this, image_empty, measureReal_empty, mul_zero, hz c cu k1]
    have := le_min m2 (by linarith : w (1 - c) ≤ 2 * w 1)
    linarith
  by_cases k2 : 1 - c ≤ θ
  · obtain ⟨z1, z2⟩ := R.wd_none c1 k2
    rw [show 1 - (1 - c) = c by ring] at z2
    have : {s | s ∈ Ioo (wd p θ w c / (2 * p)) (1 / 2 - wd p θ w (1 - c) / (2 * p)) ∧ (s ≤ w 1 / (2 * p) ∨ 1 / 2 - s ≤ w 1 / (2 * p))} = ∅ := by
      rw [z1, z2, zero_div, sub_zero, Ioo_eq_empty (by rw [not_lt]; linarith)]; simp
    rw [this, image_empty, measureReal_empty, mul_zero, hz _ c1 k2]
    have := le_min m1 (by linarith : w c ≤ 2 * w 1)
    linarith
  rw [not_le] at k1 k2
  obtain ⟨e1, e2⟩ := wd_mid (p := p) (w := w) k1 k2 (by linarith)
  rw [e1, e2]
  have hζ := sg_or hη up
  have s1 : w c + w (1 - c) ≤ p := by
    have := ap c (1 - c) cu c1 (by linarith) (R.pos c k1 (by linarith) fun h => by linarith [h.2]) (R.pos _ k2 (by linarith) fun h => by linarith [h.2])
    nlinarith [D_le_one c (1 - c)]
  rw [le_div_iff₀ (by norm_num), ← sub_nonneg]
  have b1 := vol_le hζ (c := dir (x u)) (image_mono (f := pt (dir (x u)) (sg η up)) (fun s (hs : s ∈ {s | s ∈ Ioo (w c / (2 * p)) (1 / 2 - w (1 - c) / (2 * p)) ∧
    (s ≤ w 1 / (2 * p) ∨ 1 / 2 - s ≤ w 1 / (2 * p))}) => Ioo_subset_Icc_self hs.1))
  have b2 := (vol_mono (image_mono (f := pt (dir (x u)) (sg η up)) (fun s (hs : s ∈ {s | s ∈ Ioo (w c / (2 * p)) (1 / 2 - w (1 - c) / (2 * p)) ∧
    (s ≤ w 1 / (2 * p) ∨ 1 / 2 - s ≤ w 1 / (2 * p))}) => (hs.2.elim (fun k => Or.inl ⟨hs.1.1.le, k⟩) fun k => Or.inr ⟨by linarith, hs.1.2.le⟩ :
      s ∈ Icc (w c / (2 * p)) (w 1 / (2 * p)) ∪ Icc (1 / 2 - w 1 / (2 * p)) (1 / 2 - w (1 - c) / (2 * p)))))).trans
    ((image_union _ _ _).le |> vol_mono |>.trans (vol_union _ _))
  have b3 := vol_le hζ (c := dir (x u)) (image_mono (f := pt (dir (x u)) (sg η up)) (le_refl (Icc (w c / (2 * p)) (w 1 / (2 * p)))))
  have b4 := vol_le hζ (c := dir (x u)) (image_mono (f := pt (dir (x u)) (sg η up)) (le_refl (Icc (1 / 2 - w 1 / (2 * p)) (1 / 2 - w (1 - c) / (2 * p)))))
  have d1 := div_le_div_of_nonneg_right l1 (show 0 ≤ 2 * p by linarith)
  have d2 := div_le_div_of_nonneg_right l2 (show 0 ≤ 2 * p by linarith)
  have d3 : w c / (2 * p) + w (1 - c) / (2 * p) ≤ 1 / 2 := by rw [← add_div, div_le_iff₀ (by linarith)]; linarith
  rw [max_eq_right (by linarith)] at b1 b3 b4
  have b2 := b2.trans (add_le_add b3 b4)
  generalize (volume : Measure UnitAddCircle).real _ = X at b1 b2 ⊢
  have f1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 2 * p by linarith)
  have f2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 * p by linarith)
  have r1 : 2 * p * (1 / 2 - w (1 - c) / (2 * p) - w c / (2 * p)) = p - w (1 - c) - w c := by field_simp
  have r2 : 2 * p * (w 1 / (2 * p) - w c / (2 * p) + (1 / 2 - w (1 - c) / (2 * p) - (1 / 2 - w 1 / (2 * p)))) = 2 * w 1 - w c - w (1 - c) := by
    field_simp; ring
  rw [r1] at f1
  rw [r2] at f2
  have := le_min (show 2 * p * X + w c + w (1 - c) ≤ p by linarith) (show 2 * p * X + w c + w (1 - c) ≤ 2 * w 1 by linarith)
  linarith

/-- A point on both free sides: the distances add to the long way round. -/
theorem free_sum {η : ℝ} (hη : η = 1 ∨ η = -1) {c d : UnitAddCircle} {s t δ : ℝ} (hs : 0 < s ∧ s < 1 / 2) (ht : 0 < t ∧ t < 1 / 2)
    (hδ : 1 / 4 ≤ δ) (hδ' : δ ≤ 1 / 2) (hd : d = pt c η (-δ)) (h : pt c η s = pt d (-η) t) : s + δ + t = 1 := by
  have e : ((η * (s + δ + t) : ℝ) : UnitAddCircle) = 0 := by
    have h' : pt c η s - pt d (-η) t = 0 := by rw [h, sub_self]
    rw [hd, ← pt_neg] at h'
    have : pt (pt c η (-δ)) η (-t) = pt c η (-δ - t) := by unfold pt; rw [mul_sub, AddCircle.coe_sub, mul_neg η t, AddCircle.coe_neg]; abel
    rw [this, pt_sub] at h'
    rw [← h']; congr 2; ring
  have e2 : |s + δ + t| = s + δ + t := abs_of_nonneg (by linarith)
  rcases le_or_gt (s + δ + t) (1 / 2) with h1 | h1
  · rw [← norm_eq_zero, nrm (by rw [abs_sign hη, e2]; exact h1), abs_sign hη, e2] at e; linarith
  · rcases le_or_gt (s + δ + t) 1 with h2 | h2
    · rw [← norm_eq_zero, nrm' (by rw [abs_sign hη, e2]; exact h1.le) (by rw [abs_sign hη, e2]; exact h2), abs_sign hη, e2] at e; linarith
    · exfalso
      have e3 : ((η * (s + δ + t - 1) : ℝ) : UnitAddCircle) = 0 := by
        rw [mul_sub, AddCircle.coe_sub, e, zero_sub, neg_eq_zero]
        rcases hη with rfl | rfl
        · rw [mul_one, coe_one]
        · rw [neg_one_mul, AddCircle.coe_neg, coe_one, neg_zero]
      have e4 : |s + δ + t - 1| = s + δ + t - 1 := abs_of_pos (by linarith)
      rw [← norm_eq_zero, nrm (by rw [abs_sign hη, e4]; linarith), abs_sign hη, e4] at e3; linarith

/-- **The translation of section 2**: with a common symmetric restriction `A`, and `α ≤ β'`, `β ≤ α'`, the free gaps meet in at most as much as
the blocked ones. -/
theorem free_clip {η : ℝ} (hη : η = 1 ∨ η = -1) {c d : UnitAddCircle} {α α' β β' δ : ℝ} {A : Set ℝ} (hA : ∀ s ∈ A, 1 / 2 - s ∈ A)
    (hα : 0 ≤ α) (hα' : 0 ≤ α') (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (h1 : α ≤ β') (h2 : β ≤ α')
    (hδ : 1 / 4 ≤ δ) (hδ' : δ ≤ 1 / 2) (hd : d = pt c η (-δ))
    (mB : MeasurableSet (pt c (-η) '' {s | s ∈ Ioo α (1 / 2 - α') ∧ s ∈ A} ∩ pt d η '' {s | s ∈ Ioo β (1 / 2 - β') ∧ s ∈ A})) :
    volume.real (pt c η '' {s | s ∈ Ioo α (1 / 2 - α') ∧ s ∈ A} ∩ pt d (-η) '' {s | s ∈ Ioo β (1 / 2 - β') ∧ s ∈ A}) ≤
      volume.real (pt c (-η) '' {s | s ∈ Ioo α (1 / 2 - α') ∧ s ∈ A} ∩ pt d η '' {s | s ∈ Ioo β (1 / 2 - β') ∧ s ∈ A}) := by
  set B := pt c (-η) '' {s | s ∈ Ioo α (1 / 2 - α') ∧ s ∈ A} ∩ pt d η '' {s | s ∈ Ioo β (1 / 2 - β') ∧ s ∈ A}
  let g : UnitAddCircle := c + c + ((η * (1 / 2 - δ) : ℝ) : UnitAddCircle)
  have mp : MeasurePreserving (fun z : UnitAddCircle => g - z) volume volume := Measure.measurePreserving_sub_left volume g
  have e := mp.measure_preimage mB.nullMeasurableSet
  have e' : volume.real ((fun z : UnitAddCircle => g - z) ⁻¹' B) = volume.real B := by rw [measureReal_def, measureReal_def, e]
  rw [← e']
  refine vol_mono ?_
  rintro y ⟨⟨s, ⟨hs, sA⟩, rfl⟩, t, ⟨ht, tA⟩, h⟩
  have key := free_sum hη ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ hδ hδ' hd h.symm
  have f1 : g - pt c η s = pt c (-η) (s - (1 / 2 - δ)) := by
    simp only [g, pt]
    rw [show -η * (s - (1 / 2 - δ)) = η * (1 / 2 - δ) - η * s by ring, AddCircle.coe_sub]; abel
  change g - pt c η s ∈ B
  rw [f1]
  refine ⟨⟨_, ⟨⟨by linarith [ht.2], by linarith [hs.2]⟩, ?_⟩, rfl⟩, 1 / 2 - s, ⟨⟨by linarith [hs.2], by linarith [ht.2, hs.1, ht.1]⟩, hA s sA⟩, ?_⟩
  · rw [show s - (1 / 2 - δ) = 1 / 2 - t by linarith]; exact hA t tA
  · rw [hd]; unfold pt
    rw [show η * (1 / 2 - s) = -(η * -δ) + -η * (s - (1 / 2 - δ)) by ring, AddCircle.coe_add, AddCircle.coe_neg]; abel

/-- **Clashes of repairs** cost at most the common part of the blocked gaps. -/
theorem free_blocked' (R : Row p θ w 0) (mo : Monotone w) (hW : 0 < w 1) (hx : IsRays x) (hd : Dirs x v dir pole) {t s : Finset V}
    {a a' h b b' k : V} {up up' : Bool} (S : Trio x v t a a' h) (S' : Trio x v s b b' k) (ab : ⟪x a, x b⟫_ℝ = 0) (h1 : Side x v h (!up) b)
    (h2 : Side x v k (!up') a) :
    volume.real (cgap x v dir pole p θ w t h up ∩ cgap x v dir pole p θ w s k up') ≤
      volume.real (cgap x v dir pole p θ w t h (!up) ∩ cgap x v dir pole p θ w s k (!up')) := by
  obtain ⟨η, hη, g1, o1⟩ := exists_coords hx hd S
  obtain ⟨κ, hκ, g2, o2⟩ := exists_coords hx hd S'
  have hp := R.p_pos
  have cb := height_pos hx S'.actu
  have ca := height_pos hx S.actu
  have ba : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have hs := cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero v) ab
  obtain ⟨e, lt⟩ := o1 b _ S'.actu ab h1
  obtain ⟨e', -⟩ := o2 a _ S.actu ba h2
  rw [pt_neg_sg] at e e'
  rw [D_comm] at e'
  have op := opp_dir (sg_or hη up) (sg_or hκ up') D_lt.1 (by linarith) e e'
  have mB := (cgap_meas (x := x) (v := v) (dir := dir) (pole := pole) (p := p) (θ := θ) (w := w) t h (!up)).inter
    (cgap_meas (x := x) (v := v) (dir := dir) (pole := pole) (p := p) (θ := θ) (w := w) s k (!up'))
  rw [cgap_coords R hW hx hd S hη g1, cgap_coords R hW hx hd S' hκ g2, cgap_coords R hW hx hd S hη g1, cgap_coords R hW hx hd S' hκ g2, sg_not, sg_not,
    op, neg_neg]
  rw [cgap_coords R hW hx hd S hη g1, cgap_coords R hW hx hd S' hκ g2, sg_not, sg_not, op, neg_neg] at mB
  set c := cosSq (x v) (x a)
  set d := cosSq (x v) (x b)
  have P := fun c => div_nonneg (R.wd_nonneg (c := c)) (show 0 ≤ 2 * p by linarith)
  have z0 : 1 / 2 - p / (2 * p) = 0 := by field_simp; ring
  by_cases k1 : c ≤ θ
  · obtain ⟨z1, z2⟩ := R.wd_none ca k1
    refine le_trans (le_of_eq ?_) measureReal_nonneg
    rw [z1, z2, z0, zero_div, Ioo_self]; simp
  by_cases k2 : d ≤ θ
  · obtain ⟨z1, z2⟩ := R.wd_none cb k2
    refine le_trans (le_of_eq ?_) measureReal_nonneg
    rw [z1, z2, z0, zero_div, Ioo_self]; simp
  rw [not_le] at k1 k2
  obtain ⟨e1, e2⟩ := wd_mid (p := p) (w := w) k1 k2 hs
  obtain ⟨e3, e4⟩ := wd_mid (p := p) (w := w) k2 k1 (by linarith)
  have m1 : wd p θ w c / (2 * p) ≤ wd p θ w (1 - d) / (2 * p) := by rw [e1, e4]; exact div_le_div_of_nonneg_right (mo (by linarith)) (by linarith)
  have m2 : wd p θ w d / (2 * p) ≤ wd p θ w (1 - c) / (2 * p) := by rw [e3, e2]; exact div_le_div_of_nonneg_right (mo (by linarith)) (by linarith)
  exact free_clip (sg_or hη up) (A := {s | s ≤ w 1 / (2 * p) ∨ 1 / 2 - s ≤ w 1 / (2 * p)})
    (fun s hs => hs.elim (fun h => Or.inr (by linarith)) fun h => Or.inl h) (P c) (P (1 - c)) (P d) (P (1 - d)) m1 m2 D_lt.1 D_lt.2 e mB

end ActivatedGaps
