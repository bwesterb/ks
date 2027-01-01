import IndividualDescents.Select

/-!
# The measures: one row, and the sum over the rows
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange Cutting ThreeSquares ActivePairs TwoSidedRepairs
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace IndividualDescents

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)} {dir pole : E → UnitAddCircle} {p θ : ℝ} {w : ℝ → ℝ}

/-! ### Null sets -/

theorem null_union {X Y : Set UnitAddCircle} (h1 : volume.real X = 0) (h2 : volume.real Y = 0) : volume.real (X ∪ Y) = 0 :=
  le_antisymm ((vol_union X Y).trans (by rw [h1, h2, add_zero])) measureReal_nonneg

theorem null_biUnion {α : Type} (s : Finset α) {f : α → Set UnitAddCircle} (h : ∀ a ∈ s, volume.real (f a) = 0) :
    volume.real (⋃ a ∈ s, f a) = 0 :=
  le_antisymm ((measureReal_biUnion_finset_le s f).trans (Finset.sum_eq_zero h).le) measureReal_nonneg

theorem null_if {P : Prop} {X : Set UnitAddCircle} (h : P → volume.real X = 0) : volume.real {y | P ∧ y ∈ X} = 0 := by
  by_cases k : P
  · simpa [k] using h k
  · simp [k]

theorem miss_meas (ω : V → ℝ) (t : Finset V) : MeasurableSet (miss x dir p ω t) :=
  (Finset.measurableSet_biUnion _ fun a _ => ActivePairs.arc_meas dir p _ a).compl

/-! ### One row -/

/-- **One row.**  The repaired sides cost half of what they miss. -/
theorem row_bound (F : Family x v T) (hd : Dirs x v dir pole) (R : Row p θ w 0) (hz : ∀ c, 0 < c → c ≤ θ → w c = 0)
    (ap : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → 0 < w c → 0 < w d → w c + w d ≤ p * D c d)
    (hov : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ovt p w c d = 0) [DecidableEq (Finset V)] {M : Finset (Finset V)} {u h : Finset V → V}
    {up : Finset V → Bool} (HM : Mends x v T M u h up) (h3 : M.card ≤ 3) :
    p ≤ ∑ t ∈ untouched x v T, p * volume.real (miss x dir p (w0 x v w) t) + ∑ t ∈ sides x v T \ M, p * volume.real (Bad x v T dir p θ w t) +
      ∑ t ∈ M, p * volume.real (miss x dir p (rw' x v p θ w) t) / 2 := by
  classical
  have hx := F.rays
  have hp := R.p_pos
  have sy : ∀ a b : V, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun a b h => by rw [real_inner_comm]; exact h
  let fr := free x v dir pole p θ w h up
  let bk := blocked x v dir pole p θ w h up
  obtain ⟨c, hc⟩ := HM.colour F hd
  let K : Finset (Finset V × Finset V) := (M ×ˢ M).filter fun k => ⟪x (u k.1), x (u k.2)⟫_ℝ = 0 ∧ c k.1 ∧ ¬c k.2
  have hK : ∀ k, k ∈ K ↔ (k.1 ∈ M ∧ k.2 ∈ M) ∧ ⟪x (u k.1), x (u k.2)⟫_ℝ = 0 ∧ c k.1 ∧ ¬c k.2 := fun k => by
    rw [Finset.mem_filter, Finset.mem_product]
  let Q : Finset V := T.biUnion id
  have hQ : ∀ t ∈ T, ∀ a ∈ t, a ∈ Q := fun t ht a ha => Finset.mem_biUnion.2 ⟨t, ht, ha⟩
  choose Zm z1 z2 using fun t => miss_sub (x := x) dir pole p (rw' x v p θ w) t (h t) (up t)
  let Z1 : Set UnitAddCircle := ⋃ t ∈ M, Zm t
  let Z2 : Set UnitAddCircle := ⋃ q ∈ Q ×ˢ Q, {y | (¬Flat x v q.1 ∧ ¬Flat x v q.2 ∧ ⟪x q.1, x q.2⟫_ℝ = 0) ∧
    y ∈ A1 x v dir p θ w q.1 ∩ A1 x v dir p θ w q.2}
  let Z3 : Set UnitAddCircle := ⋃ q ∈ M ×ˢ Q, {y | (q.1 ∈ M ∧ ¬Flat x v q.2 ∧ ⟪x (u q.1), x q.2⟫_ℝ = 0 ∧ Side x v (h q.1) (!up q.1) q.2) ∧
    y ∈ fr q.1 ∩ A1 x v dir p θ w q.2}
  have nZ : volume.real (Z1 ∪ Z2 ∪ Z3) = 0 := by
    refine null_union (null_union (null_biUnion _ fun t _ => ?_) (null_biUnion _ fun q _ => null_if fun k => ?_))
      (null_biUnion _ fun q _ => null_if fun k => ?_)
    · rw [measureReal_def, (z1 t).measure_zero]; rfl
    · exact null_arcs R hov hx hd k.1 k.2.1 k.2.2
    · obtain ⟨a, W⟩ := HM.trio F k.1
      exact null_gap R ap hx hd W k.2.2.1 k.2.1 k.2.2.2
  have cov : (univ : Set UnitAddCircle) ⊆ ((⋃ t ∈ untouched x v T, miss x dir p (w0 x v w) t) ∪ ⋃ t ∈ sides x v T \ M, Bad x v T dir p θ w t) ∪
      ((⋃ t ∈ M, bk t) ∪ ⋃ k ∈ K, fr k.1 ∩ fr k.2) ∪ (Z1 ∪ Z2 ∪ Z3) := by
    intro y _
    rcases cover (dir := dir) (pole := pole) F R hz HM y with ⟨t, ht, k⟩ | ⟨t, ht, tM, k⟩ | ⟨t, ht, k1, k2⟩ | ⟨t, ht, s, hs, o, k⟩ |
      ⟨t, ht, a, ha, s, hs, b, hb, fa, fb, o, k⟩ | ⟨t, ht, s, hs, b, hb, fb, o, S, k⟩
    · exact Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨t, ht, k⟩)))
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, tM⟩, k⟩)))
    · rcases z2 t k1 with (k3 | k3) | k3
      · exact absurd k3 k2
      · exact Or.inl (Or.inr (Or.inl (mem_iUnion₂.2 ⟨t, ht, k3⟩)))
      · exact Or.inr (Or.inl (Or.inl (mem_iUnion₂.2 ⟨t, ht, k3⟩)))
    · refine Or.inl (Or.inr (Or.inr ?_))
      have e := hc t ht s hs o
      by_cases ct : c t
      · exact mem_iUnion₂.2 ⟨(t, s), (hK _).2 ⟨⟨ht, hs⟩, o, ct, e.1 ct⟩, k⟩
      · exact mem_iUnion₂.2 ⟨(s, t), (hK _).2 ⟨⟨hs, ht⟩, sy _ _ o, by tauto, ct⟩, k.symm⟩
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨(a, b), Finset.mem_product.2 ⟨hQ t ht a ha, hQ s hs b hb⟩, ⟨fa, fb, o⟩, k⟩)))
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨(t, b), Finset.mem_product.2 ⟨ht, hQ s hs b hb⟩, ⟨ht, fb, o, S⟩, k⟩))
  -- the blocked gaps pay for the clashes of repairs
  have mb : ∀ t ∈ M, MeasurableSet (bk t) := fun t _ => (miss_meas _ t).inter (half_meas _ _)
  have thin := union_add_inter (M := M) (S := bk) mb (K := K) (f := Prod.fst) (g := Prod.snd) (fun k hk => ((hK k).1 hk).1.1)
    (fun k hk => ((hK k).1 hk).1.2) fun S hS hn => by
      have sub : (K.filter fun k => k.1 ∈ S ∧ k.2 ∈ S) ⊆ (S.filter c) ×ˢ (S.filter fun t => ¬c t) := by
        intro k hk
        obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hk
        obtain ⟨-, -, k4, k5⟩ := (hK k).1 k1
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨k2, k4⟩, Finset.mem_filter.2 ⟨k3, k5⟩⟩
      have c1 := Finset.card_le_card sub
      rw [Finset.card_product] at c1
      have c2 := Finset.card_filter_add_card_filter_not (s := S) c
      have c3 := (Finset.card_le_card hS).trans h3
      have c4 := hn.card_pos
      generalize (S.filter c).card = m at *
      generalize (S.filter fun t => ¬c t).card = n at *
      have : m ≤ 3 := by omega
      have : n ≤ 3 := by omega
      interval_cases m <;> interval_cases n <;> omega
  have fb : ∀ k ∈ K, p * volume.real (fr k.1 ∩ fr k.2) ≤ p * volume.real (bk k.1 ∩ bk k.2) := by
    intro k hk
    obtain ⟨⟨k1, k2⟩, o, -⟩ := (hK k).1 hk
    obtain ⟨a, W⟩ := HM.trio F k1
    obtain ⟨b, S⟩ := HM.trio F k2
    have := free_blocked R hx hd W S (up := up k.1) (up' := up k.2) o (HM.side F k1 (HM.notMem F k1 k2 o) (HM.actu _ k2) o)
      (HM.side F k2 (HM.notMem F k2 k1 (sy _ _ o)) (HM.actu _ k1) (sy _ _ o))
    rwa [zero_div, add_zero] at this
  have hf : ∑ t ∈ M, p * volume.real (bk t) ≤ ∑ t ∈ M, p * volume.real (miss x dir p (rw' x v p θ w) t) / 2 := by
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨a, W⟩ := HM.trio F ht
    have := mul_le_mul_of_nonneg_left (gap_half R hx hd W (!up t)) hp.le
    change p * volume.real (gap x dir pole p (rw' x v p θ w) t (h t) (!up t)) ≤ _
    linarith
  have c1 := (vol_mono cov).trans (vol_union _ _)
  rw [nZ, add_zero, vol_univ] at c1
  have c2 := c1.trans ((vol_union _ _).trans (add_le_add ((vol_union _ _).trans (add_le_add (measureReal_biUnion_finset_le _ _)
    (measureReal_biUnion_finset_le _ _))) ((vol_union _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))))
  have c3 := mul_le_mul_of_nonneg_left c2 hp.le
  have c4 := mul_le_mul_of_nonneg_left thin hp.le
  have c5 := Finset.sum_le_sum fb
  rw [← Finset.mul_sum] at hf c5
  rw [← Finset.mul_sum] at c5
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [mul_one, mul_add, mul_add, mul_add] at c3
  rw [mul_add] at c4
  linarith

/-! ### What a side costs by its height drops -/

theorem drop_nonneg (t : Finset V) (u : V) : 0 ≤ drop x v T t u := NNReal.coe_nonneg _

theorem le_drop {t : Finset V} {u y : V} (h : y ∈ triggers x v T t u) : cosSq (x v) (x y) - cosSq (x v) (x u) ≤ drop x v T t u := by
  have := Finset.le_sup (f := fun y => (cosSq (x v) (x y) - cosSq (x v) (x u)).toNNReal) h
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 this)

theorem drop_le {t : Finset V} {u : V} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ y ∈ triggers x v T t u, cosSq (x v) (x y) - cosSq (x v) (x u) ≤ c) :
    drop x v T t u ≤ c := by
  have : ((triggers x v T t u).sup fun y => (cosSq (x v) (x y) - cosSq (x v) (x u)).toNNReal) ≤ c.toNNReal :=
    Finset.sup_le fun y hy => Real.toNNReal_le_toNNReal (h y hy)
  exact (NNReal.coe_le_coe.2 this).trans (Real.coe_toNNReal c c0).le

theorem height_le (hx : IsRays x) (a : V) : cosSq (x v) (x a) ≤ 1 := by
  by_cases n : a = v
  · have h1 := norm_pos_iff.2 (hx.ne_zero v)
    rw [n]; unfold cosSq
    rw [real_inner_self_eq_norm_sq, div_le_one (by positivity)]
    exact le_of_eq (by ring)
  · exact (height_lt hx n).le

theorem add_drop_le (hx : IsRays x) (t : Finset V) (u : V) : cosSq (x v) (x u) + drop x v T t u ≤ 1 := by
  have := drop_le (x := x) (v := v) (T := T) (t := t) (u := u) (sub_nonneg.2 (height_le (v := v) hx u)) fun y _ => by linarith [height_le (v := v) hx y]
  linarith

open Classical in
/-- **One row**: a side needs attention at most as long as the widths grow over the height drops. -/
theorem bad_row (F : Family x v T) (hd : Dirs x v dir pole) (R : Row p θ w 0) (hz : ∀ c, 0 < c → c ≤ θ → w c = 0) (mo : Monotone w)
    {t : Finset V} (ht : t ∈ sides x v T) : p * volume.real (Bad x v T dir p θ w t) ≤
      ∑ u ∈ t.filter fun u => ¬Flat x v u, (w (cosSq (x v) (x u) + drop x v T t u) - w (cosSq (x v) (x u))) := by
  have hx := F.rays
  have hp := R.p_pos
  have tT := (mem_sides.1 ht).1
  let big := fun u => ActivePairs.arc x dir p (w (cosSq (x v) (x u) + drop x v T t u)) u
  let small := fun u => ActivePairs.arc x dir p (w (cosSq (x v) (x u))) u
  have mono : ∀ u, small u ⊆ big u := fun u => arc_mono dir hp (mo (by linarith [drop_nonneg (x := x) (v := v) (T := T) t u])) u
  have sub : Bad x v T dir p θ w t ⊆ ⋃ u ∈ t.filter fun u => ¬Flat x v u, big u \ small u := by
    rintro y ⟨ym, h, hh, fh, a, an, ha, ya⟩
    have fa := anchor_active an
    obtain ⟨s, hs, -, as⟩ := mem_anchors.1 an
    have av : a ≠ v := fun e => F.v_notMem hs (e ▸ as)
    obtain ⟨u, w', h', W⟩ := F.exists_side ht
    obtain rfl := F.flat_uniq tT hh W.memh fh W.h0
    have key : ∀ o ∈ t, ¬Flat x v o → dir (x a) = dir (x o) → y ∈ ⋃ u ∈ t.filter fun u => ¬Flat x v u, big u \ small u := by
      intro o ho fo e
      have n1 : y ∉ small o := by
        intro k
        refine ym (mem_iUnion₂.2 ⟨o, ho, arc_mono dir hp ?_ o k⟩)
        have := w0_le (x := x) (v := v) R hz o
        unfold w0 at this
        rwa [ite_eq_left (height_pos hx fo)] at this
      have ya' : y ∈ ActivePairs.arc x dir p (w (cosSq (x v) (x a))) o := by
        unfold A0 w0 at ya
        rw [ite_eq_left (height_pos hx fa)] at ya
        unfold ActivePairs.arc at ya ⊢
        rwa [e] at ya
      have lt : cosSq (x v) (x o) < cosSq (x v) (x a) := by
        by_contra k
        exact n1 (arc_mono dir hp (mo (not_lt.1 k)) o ya')
      have tr : a ∈ triggers x v T t o := by
        refine Finset.mem_filter.2 ⟨an, fun k hk fk => ?_, aligned_of_dir hx hd fo (fun e => F.v_notMem tT (e ▸ ho)) fa av e, lt⟩
        rw [F.flat_uniq tT hk hh fk fh]; exact ha
      exact mem_iUnion₂.2 ⟨o, Finset.mem_filter.2 ⟨ho, fo⟩, arc_mono dir hp (mo (by linarith [le_drop tr])) o ya', n1⟩
    rcases dir_or hx hd W av ha with e | e
    · exact key u W.memu W.actu e
    · exact key w' W.memw W.actw e
  refine (mul_le_mul_of_nonneg_left ((vol_mono sub).trans (measureReal_biUnion_finset_le _ _)) hp.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [measureReal_sdiff (mono u) (ActivePairs.arc_meas dir p _ u), mul_sub, ActivePairs.arc_vol dir hp (R.w_nonneg _) (R.w_le _),
    ActivePairs.arc_vol dir hp (R.w_nonneg _) (R.w_le _)]

/-! ### All rows -/

section
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {e : ι → ℝ} {L B P H : ℝ}

theorem Flanks.side_cost (FL : Flanks p w e L B P H) (F : Family x v T) (hd : Dirs x v dir pole) {t : Finset V} (ht : t ∈ sides x v T) :
    ∑ i, p i * volume.real (miss x dir (p i) (rw' x v (p i) (e i) (w i)) t) ≤ P - B := by
  classical
  have tT := mem_sides.1 ht
  have := miss_cost hd.good F.rays FL.isTable FL.isSided (F.bases t tT.1) (F.v_notMem tT.1)
  rwa [ite_eq_left tT.2, FL.total] at this

theorem Flanks.bad_cost (FL : Flanks p w e L B P H) (F : Family x v T) (hd : Dirs x v dir pole) {t : Finset V} (ht : t ∈ sides x v T) :
    ∑ i, p i * volume.real (Bad x v T dir (p i) (e i) (w i) t) ≤ cost B P H x v T t := by
  classical
  refine le_min ((Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (vol_mono inter_subset_left) (FL.p_pos i).le).trans
    (FL.side_cost F hd ht)) ?_
  refine (Finset.sum_le_sum fun i _ => bad_row F hd (FL.row i) (FL.zero i) (FL.mono i) ht).trans ?_
  rw [Finset.sum_comm]
  unfold delta
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun u _ => ?_).trans (le_of_eq (Finset.sum_congr (by ext; simp) fun _ _ => rfl))
  rw [Finset.sum_sub_distrib]
  have := FL.slope (cosSq (x v) (x u)) (cosSq (x v) (x u) + drop x v T t u) (CapCircles.cosSq_nonneg' (x v) _)
    (by linarith [drop_nonneg (x := x) (v := v) (T := T) t u]) (add_drop_le F.rays t u)
  rwa [add_sub_cancel_left] at this

theorem delta_nonneg (t : Finset V) : 0 ≤ delta x v T t := Finset.sum_nonneg fun u _ => drop_nonneg t u

theorem delta_zero {t : Finset V} (h : ¬Descends x v T t) : delta x v T t = 0 := by
  classical
  refine Finset.sum_eq_zero fun u hu => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  have : triggers x v T t u = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun n => h ⟨u, h1, h2, n⟩
  unfold drop; rw [this, Finset.sup_empty]; rfl

theorem bad_pair (FL : Flanks p w e L B P H) (F : Family x v T) {t : Finset V} (ht : t ∈ sides x v T) : 0 ≤ P - B := by
  obtain ⟨dir, pole, hd⟩ := exists_dirs F.rays v
  exact (Finset.sum_nonneg fun i _ => mul_nonneg (FL.p_pos i).le measureReal_nonneg).trans (FL.side_cost F hd ht)

/-- A side that does not descend costs nothing. -/
theorem cost_zero (FL : Flanks p w e L B P H) (F : Family x v T) {t : Finset V} (ht : t ∈ sides x v T) (h : ¬Descends x v T t) :
    cost B P H x v T t = 0 := by
  unfold cost
  rw [delta_zero h, mul_zero, min_eq_right (bad_pair FL F ht)]

open Classical in
/-- **The general inequality**, with the repairs given. -/
theorem sum_bound (FL : Flanks p w e L B P H) (F : Family x v T) {M : Finset (Finset V)} {u h : Finset V → V} {up : Finset V → Bool}
    (HM : Mends x v T M u h up) (h3 : M.card ≤ 3) :
    P ≤ (untouched x v T).card * (P - L) + ∑ t ∈ sides x v T \ M, cost B P H x v T t + M.card * ((P - B) / 2) := by
  obtain ⟨dir, pole, hd⟩ := exists_dirs F.rays v
  have row := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    row_bound F hd (FL.row i) (FL.zero i) (FL.apart i) (fun _ _ => FL.ovt i) HM h3
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := untouched x v T),
    Finset.sum_comm (s := Finset.univ) (t := sides x v T \ M), Finset.sum_comm (s := Finset.univ) (t := M), FL.total] at row
  have s1 : ∑ t ∈ untouched x v T, ∑ i, p i * volume.real (miss x dir (p i) (w0 x v (w i)) t) ≤ (untouched x v T).card * (P - L) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
    have tT := mem_untouched.1 ht
    have := miss_le hd.good F.rays FL.isTable (F.bases t tT.1) (F.v_notMem tT.1)
    rw [ite_eq_right tT.2, FL.total] at this
    exact this
  have s2 := Finset.sum_le_sum fun t (ht : t ∈ sides x v T \ M) => FL.bad_cost F hd (Finset.mem_sdiff.1 ht).1
  have s3 : ∑ t ∈ M, ∑ i, p i * volume.real (miss x dir (p i) (rw' x v (p i) (e i) (w i)) t) / 2 ≤ M.card * ((P - B) / 2) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
    have := FL.side_cost F hd (mem_sides.2 ⟨HM.mem t ht, h t, HM.memh t ht, HM.h0 t ht⟩)
    rw [← Finset.sum_div]
    linarith
  linarith

end

end IndividualDescents
