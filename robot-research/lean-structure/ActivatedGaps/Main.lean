import ActivatedGaps.Bound
import IndividualDescents.External

/-!
# The results of 101zm
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange ThreeSquares ActivePairs TwoSidedRepairs IndividualDescents
open Cutting hiding base_orth
open NineRequired hiding arc arc_meas arc_vol arc_inter pt

namespace ActivatedGaps

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)}

section
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {e : ι → ℝ} {L B P H R : ℝ}

/-- `Σ (min (p, 2 w(1)) - w(c) - w(1-c)) ≤ P - B - R`. -/
theorem Rows.pair_cost (FL : Rows p w e L B P H R) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∑ i, (min (p i) (2 * w i 1) - w i c - w i (1 - c)) ≤ P - B - R := by
  have m : ∀ i, min (p i) (2 * w i 1) = p i - max 0 (p i - 2 * w i 1) := fun i => by
    rcases le_total (p i) (2 * w i 1) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have b := FL.pair c (1 - c) h0 (by linarith) (by ring)
  unfold U at b
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => m i, Finset.sum_sub_distrib, FL.total, FL.rest]
  linarith

/-- **The cost of a side.** -/
theorem Rows.cmiss_cost (FL : Rows p w e L B P H R) (F : Fam x v T) {dir pole : E → UnitAddCircle} (hd : Dirs x v dir pole) {t : Finset V}
    (ht : t ∈ sds x v T) : ∑ i, p i * volume.real (cmiss x v dir (p i) (e i) (w i) t) ≤ P - B - R := by
  have hx := F.rays
  obtain ⟨a, b, h, S⟩ := F.exists_side ht
  have ca := height_pos hx S.actu
  have cb := height_pos hx S.actw
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (FL.pair_cost ca (by linarith [S.sum]))
  obtain ⟨Z, z1, z2⟩ := cmiss_sub (x := x) (v := v) (dir := dir) (pole := pole) (p := p i) (θ := e i) (w := w i) t h true
  have g := fun up => cgap_le (FL.row i) (FL.mono i) (FL.zero i) (FL.apart i) (FL.quarter i) hx hd S up
  have := mul_le_mul_of_nonneg_left ((vol_fin z1 z2).trans (vol_union _ _)) (FL.p_pos i).le
  rw [mul_add] at this
  linarith [g true, g (!true)]

theorem Rows.cost_nonneg (FL : Rows p w e L B P H R) (F : Fam x v T) {t : Finset V} (ht : t ∈ sds x v T) : 0 ≤ P - B - R := by
  obtain ⟨dir, pole, hd, -⟩ := exists_dirs' F.rays v
  exact (Finset.sum_nonneg fun i _ => mul_nonneg (FL.p_pos i).le measureReal_nonneg).trans (FL.cmiss_cost F hd ht)

theorem Rows.slope_nonneg (FL : Rows p w e L B P H R) : 0 ≤ H := by
  have := FL.slope 0 1 le_rfl zero_le_one le_rfl
  have m : U w 0 ≤ U w 1 := Finset.sum_le_sum fun i _ => FL.mono i zero_le_one
  linarith

open Classical in
/-- All rows of the nested intervals at one horizontal. -/
theorem Rows.label_cost (FL : Rows p w e L B P H R) (F : Fam x v T) {dir pole : E → UnitAddCircle} (hd : Dirs x v dir pole) {h : V}
    {Q : Finset (Finset V)} (hQ : Q ⊆ sds x v T) (ne : Q.Nonempty) (hh : ∀ t ∈ Q, h ∈ t) (fh : Flat x v h) :
    ∃ t₁ ∈ Q, ∃ u₁ ∈ t₁, ∃ t₂ ∈ Q, ∃ u₂ ∈ t₂, ¬Flat x v u₁ ∧ ¬Flat x v u₂ ∧ ¬Aligned x v u₁ u₂ ∧
      ∑ i, p i * volume.real (⋃ t ∈ Q, Bad x v T dir (p i) (e i) (w i) t) ≤ H * (drop x v T t₁ u₁ + drop x v T t₂ u₂) := by
  obtain ⟨t₁, a1, u₁, a2, t₂, a3, u₂, a4, a5, a6, a7, a8⟩ := bad_label F hd hQ ne hh fh
  refine ⟨t₁, a1, u₁, a2, t₂, a3, u₂, a4, a5, a6, a7, ?_⟩
  refine (Finset.sum_le_sum fun i _ => a8 (FL.row i) (FL.zero i) (FL.mono i)).trans ?_
  have s := fun t u => FL.slope (cosSq (x v) (x u)) (cosSq (x v) (x u) + drop x v T t u) (CapCircles.cosSq_nonneg' (x v) _)
    (by linarith [drop_nonneg (x := x) (v := v) (T := T) t u]) (add_drop_le F.rays t u)
  have s1 := s t₁ u₁
  have s2 := s t₂ u₂
  rw [add_sub_cancel_left] at s1 s2
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, mul_add]
  exact add_le_add s1 s2

open Classical in
/-- **The cost of a side that is not crowded.** -/
theorem Rows.bad_cost (FL : Rows p w e L B P H R) (F : Fam x v T) {dir pole : E → UnitAddCircle} (hd : Dirs x v dir pole) {t : Finset V}
    (ht : t ∈ sds x v T) : ∑ i, p i * volume.real (Bad x v T dir (p i) (e i) (w i) t) ≤ min (P - B - R) (H * delta x v T t) := by
  refine le_min ((Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (vol_mono ?_) (FL.p_pos i).le).trans (FL.cmiss_cost F hd ht)) ?_
  · rintro y ⟨ym, h, hh, fh, c⟩
    exact ⟨ym, near_of F hd (FL.row i) (FL.mono i) (FL.quarter i) ht hh fh (Or.inl c)⟩
  · obtain ⟨-, ⟨h, hh, fh⟩, -⟩ := mem_sds.1 ht
    obtain ⟨t₁, a1, u₁, a2, t₂, a3, u₂, a4, a5, a6, a7, a8⟩ := FL.label_cost F hd (Q := {t}) (by simpa using ht) (by simp) (by simpa using hh) fh
    rw [Finset.mem_singleton] at a1 a3
    subst a1 a3
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at a8
    refine a8.trans (mul_le_mul_of_nonneg_left ?_ FL.slope_nonneg)
    have n : u₁ ≠ u₂ := by
      rintro rfl
      exact a7 (aligned_of_dir F.rays hd a5 (fun e => (F.good _ ht).2 (e ▸ a2)) a5 (fun e => (F.good _ ht).2 (e ▸ a2)) rfl)
    unfold delta
    rw [← Finset.sum_pair n]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun u _ _ => drop_nonneg _ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [Finset.mem_filter.2 ⟨a2, a5⟩, Finset.mem_filter.2 ⟨a4, a6⟩]

/-- **The cost of section 4.** -/
theorem Rows.joint_cost (FL : Rows p w e L B P H R) (F : Fam x v T) {dir pole : E → UnitAddCircle} (hd : Dirs x v dir pole)
    (hq : Quarter x v pole) {t : Finset V} (ht : t ∈ wings v T) :
    ∑ i, p i * volume.real (both x v T dir (p i) (w i) t) ≤ joint p w x v T t := by
  classical
  unfold joint
  split_ifs with h
  · exact Finset.sum_le_sum fun i _ => both_row F hd hq (FL.row i) (FL.mono i) ht h
  · push Not at h
    obtain ⟨k, hk, fk, no⟩ := h
    refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
    have : both x v T dir (p i) (w i) t = ∅ := by
      ext y; simp only [mem_empty_iff_false, iff_false]
      intro hy
      obtain ⟨a, an, o, -⟩ := hy k hk fk
      exact no a an o
    rw [this, measureReal_empty, mul_zero]

theorem Rows.untouched_cost (FL : Rows p w e L B P H R) (F : Fam x v T) {dir pole : E → UnitAddCircle} (hd : Dirs x v dir pole) :
    ∑ t ∈ untouched x v T, ∑ i, p i * volume.real (miss x dir (p i) (w0 x v (w i)) t) ≤ (untouched x v T).card * (P - L) := by
  classical
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
  have tT := IndividualDescents.mem_untouched.1 ht
  have vt : v ∉ t := fun hv => by
    have tb := F.bases t tT.1
    obtain ⟨b, hb, hn⟩ : ∃ b ∈ t, b ≠ v := by
      by_contra k; push Not at k
      have c := Finset.card_le_card (fun u hu => Finset.mem_singleton.2 (k u hu) : t ⊆ {v})
      rw [tb.card_eq, Finset.card_singleton] at c; omega
    exact tT.2 ⟨b, hb, base_orth tb hv hb hn.symm⟩
  have := miss_le hd.good F.rays FL.isTable (F.bases t tT.1) vt
  rw [ite_eq_right tT.2, FL.total] at this
  exact this

open Classical in
/-- **The general inequality**, with the repairs given. -/
theorem Rows.sum_bound (FL : Rows p w e L B P H R) (F : Fam x v T) {M : Finset (Finset V)} {u h : Finset V → V} {up : Finset V → Bool}
    (HM : Mends x v (sds x v T) M u h up) (h5 : M.card ≤ 5) :
    P ≤ (untouched x v T).card * (P - L) + ∑ t ∈ sds x v T \ M, charge (P - B - R) H x v T t + M.card * ((P - B - R) / 2) +
      ∑ t ∈ wings v T, joint p w x v T t := by
  obtain ⟨dir, pole, hd, hq⟩ := exists_dirs' F.rays v
  have row := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    row_bound F hd hq (FL.row i) (FL.mono i) (FL.quarter i) (FL.zero i) (FL.apart i) (fun _ _ => FL.ovt i) HM h5
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (s := Finset.univ) (t := untouched x v T), Finset.sum_comm (s := Finset.univ) (t := (sds x v T \ M).filter (Crowded x v T)),
    Finset.sum_comm (s := Finset.univ) (t := M), Finset.sum_comm (s := Finset.univ) (t := wings v T), FL.total] at row
  have s1 := FL.untouched_cost F hd
  have s2 : ∑ i, p i * volume.real (⋃ t ∈ (sds x v T \ M).filter fun t => ¬Crowded x v T t, Bad x v T dir (p i) (e i) (w i) t) ≤
      ∑ t ∈ (sds x v T \ M).filter fun t => ¬Crowded x v T t, charge (P - B - R) H x v T t := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (FL.p_pos i).le).trans ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    unfold charge; rw [ite_eq_right h2]
    exact FL.bad_cost F hd (Finset.mem_sdiff.1 h1).1
  have s3 : ∑ t ∈ (sds x v T \ M).filter (Crowded x v T), ∑ i, p i * volume.real (cmiss x v dir (p i) (e i) (w i) t) ≤
      ∑ t ∈ (sds x v T \ M).filter (Crowded x v T), charge (P - B - R) H x v T t := by
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    unfold charge; rw [ite_eq_left h2]
    exact FL.cmiss_cost F hd (Finset.mem_sdiff.1 h1).1
  have s4 : ∑ t ∈ M, ∑ i, p i * volume.real (cgap x v dir pole (p i) (e i) (w i) t (h t) (!up t)) ≤ M.card * ((P - B - R) / 2) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
    obtain ⟨a, S⟩ := mtrio F HM ht
    have := FL.pair_cost (height_pos F.rays S.actu) (by linarith [S.sum, height_pos F.rays S.actw])
    refine (Finset.sum_le_sum fun i _ => cgap_le (FL.row i) (FL.mono i) (FL.zero i) (FL.apart i) (FL.quarter i) F.rays hd S (!up t)).trans ?_
    rw [← Finset.sum_div]; linarith
  have s5 := Finset.sum_le_sum fun t (ht : t ∈ wings v T) => FL.joint_cost F hd hq ht
  have s6 := Finset.sum_filter_add_sum_filter_not (sds x v T \ M) (Crowded x v T) fun t => charge (P - B - R) H x v T t
  linarith

end

/-- A side that is not strong has an option without blockers on one side. -/
theorem exists_mends {M : Finset (Finset V)} (hM : M ⊆ sds x v T) (ns : ∀ t ∈ M, ¬Strong x v t) : ∃ u h up, Mends x v (sds x v T) M u h up := by
  classical
  have : ∀ t, ∃ (u h : V) (up : Bool), t ∈ M → u ∈ t ∧ ¬Flat x v u ∧ h ∈ t ∧ Flat x v h ∧
      ∀ y, ¬Flat x v y → ⟪x u, x y⟫_ℝ = 0 → ¬Side x v h up y := by
    intro t
    by_cases ht : t ∈ M
    · have := ns t ht
      unfold Strong at this
      push Not at this
      obtain ⟨u, hu, fu, h, hh, fh, up, k⟩ := this
      refine ⟨u, h, up, fun _ => ⟨hu, fu, hh, fh, fun y fy o => k y (fun e => ?_) fy o⟩⟩
      exact fu (by unfold Flat; rw [← e, real_inner_comm]; exact o)
    · exact ⟨v, v, true, fun k => absurd k ht⟩
  choose u h up k using this
  exact ⟨u, h, up, fun t ht => hM ht, fun t ht => (k t ht).1, fun t ht => (k t ht).2.1, fun t ht => (k t ht).2.2.1,
    fun t ht => (k t ht).2.2.2.1, fun t ht => (k t ht).2.2.2.2⟩

theorem counted_sub : counted x v T ⊆ sds x v T := fun _ ht => (mem_counted.1 ht).1

theorem mainBound : MainBound := by
  classical
  intro V x v T F ι _ p w e L B P H R FL M hM h5 ns
  obtain ⟨u, h, up, HM⟩ := exists_mends (hM.trans counted_sub) ns
  have := FL.sum_bound F HM h5
  have e : ∑ t ∈ sds x v T \ M, charge (P - B - R) H x v T t = ∑ t ∈ counted x v T \ M, charge (P - B - R) H x v T t := by
    symm
    refine Finset.sum_subset (Finset.sdiff_subset_sdiff counted_sub le_rfl) fun t ht n => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
    have nc : ¬(Descends x v T t ∨ Crowded x v T t) := fun d => n (Finset.mem_sdiff.2 ⟨mem_counted.2 ⟨h1, d⟩, h2⟩)
    push Not at nc
    unfold charge; rw [ite_eq_right nc.2, delta_zero nc.1, mul_zero, min_eq_right (FL.cost_nonneg F h1)]
  rw [e] at this
  convert (show (untouched x v T).card * L - ((untouched x v T).card - 1) * P ≤ ∑ t ∈ counted x v T \ M, charge (P - B - R) H x v T t +
    M.card * ((P - B - R) / 2) + ∑ t ∈ wings v T, joint p w x v T t by linarith) using 1

theorem charge_le (C H : ℝ) (t : Finset V) : charge C H x v T t ≤ C := by
  unfold charge; split_ifs; exacts [le_rfl, min_le_left _ _]

theorem countBound : CountBound := by
  classical
  intro V x v T F ι _ p w e L B P H R FL j h5 hj
  have c := Finset.card_filter_add_card_filter_not (s := counted x v T) (Strong x v)
  have c' : (strongs x v T).card = ((counted x v T).filter (Strong x v)).card := by unfold strongs; congr
  obtain ⟨M, hM, cM⟩ := Finset.exists_subset_card_eq (s := (counted x v T).filter fun t => ¬Strong x v t) (n := j) (by omega)
  have sM : M ⊆ counted x v T := hM.trans (Finset.filter_subset _ _)
  have b := mainBound x v T F p w e L B P H R FL M sM (by omega) fun t ht => (Finset.mem_filter.1 (hM ht)).2
  have s := Finset.sum_le_card_nsmul (counted x v T \ M) (charge (P - B - R) H x v T) (P - B - R) fun t _ => charge_le _ _ t
  have cs : (counted x v T \ M).card = (counted x v T).card - j := by rw [Finset.card_sdiff_of_subset sM, cM]
  rw [nsmul_eq_mul, cs, Nat.cast_sub (by omega)] at s
  have b' : (untouched x v T).card * L - ((untouched x v T).card - 1) * P ≤ ∑ t ∈ counted x v T \ M, charge (P - B - R) H x v T t +
    M.card * ((P - B - R) / 2) + ∑ t ∈ wings v T, joint p w x v T t := by convert b
  rw [cM] at b'
  linarith

/-! ### Labels -/

/-- Without perpendicular horizontals no triple contains `v`, and no side is crowded. -/
theorem no_wings (F : Fam x v T) (N : NoPerp x v) : wings v T = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨tT, vt⟩ := mem_wings.1 ht
  have tb := F.bases t tT
  obtain ⟨h, k, hk, e⟩ : ∃ h k, h ≠ k ∧ t.erase v = {h, k} := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem vt, tb.card_eq])
  have h1 := Finset.mem_erase.1 (e ▸ Finset.mem_insert_self h {k} : h ∈ t.erase v)
  have k1 := Finset.mem_erase.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k) : k ∈ t.erase v)
  exact N h k (base_orth tb vt h1.2 h1.1.symm) (base_orth tb vt k1.2 k1.1.symm) (base_orth tb h1.2 k1.2 hk)

theorem not_crowded (N : NoPerp x v) (t : Finset V) : ¬Crowded x v T t := fun ⟨h, _, fh, k, fk, o, _⟩ => N h k fh fk o

theorem labelBound : LabelBound := by
  classical
  intro V x v T F N ι _ p w e L B P H R FL
  obtain ⟨dir, pole, hd, hq⟩ := exists_dirs' F.rays v
  have HM : Mends x v (sds x v T) ∅ (fun _ => v) (fun _ => v) (fun _ => true) := by
    constructor <;> intro t ht <;> exact absurd ht (Finset.notMem_empty t)
  have row := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    row_bound F hd hq (FL.row i) (FL.mono i) (FL.quarter i) (FL.zero i) (FL.apart i) (fun _ _ => FL.ovt i) HM (by simp)
  have f0 : (sds x v T \ ∅).filter (Crowded x v T) = ∅ := Finset.filter_eq_empty_iff.2 fun t _ => not_crowded N t
  simp only [f0, no_wings F N, Finset.sum_empty, add_zero] at row
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := untouched x v T), FL.total] at row
  have s1 := FL.untouched_cost F hd
  let Q := fun h => (sds x v T).filter fun t => h ∈ t
  have sub : ∀ i, (⋃ t ∈ (sds x v T \ ∅).filter fun t => ¬Crowded x v T t, Bad x v T dir (p i) (e i) (w i) t) ⊆
      ⋃ h ∈ labels x v T, ⋃ t ∈ Q h, Bad x v T dir (p i) (e i) (w i) t := by
    intro i y hy
    obtain ⟨t, ht, yt⟩ := mem_iUnion₂.1 hy
    have tS := (Finset.mem_sdiff.1 (Finset.mem_filter.1 ht).1).1
    obtain ⟨tT, ⟨h, hh, fh⟩, -⟩ := mem_sds.1 tS
    exact mem_iUnion₂.2 ⟨h, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, tT, hh⟩, fh, t, tS, hh⟩, mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨tS, hh⟩, yt⟩⟩
  have s2 : ∑ i, p i * volume.real (⋃ t ∈ (sds x v T \ ∅).filter fun t => ¬Crowded x v T t, Bad x v T dir (p i) (e i) (w i) t) ≤
      ∑ h ∈ labels x v T, H * label x v T h := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((vol_mono (sub i)).trans (measureReal_biUnion_finset_le _ _)) (FL.p_pos i).le).trans ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun h hh => ?_
    obtain ⟨-, fh, s, hs, hs'⟩ := Finset.mem_filter.1 hh
    obtain ⟨t₁, a1, u₁, a2, t₂, a3, u₂, a4, a5, a6, a7, a8⟩ := FL.label_cost F hd (Q := Q h) (Finset.filter_subset _ _) ⟨s, Finset.mem_filter.2 ⟨hs, hs'⟩⟩
      (fun t ht => (Finset.mem_filter.1 ht).2) fh
    refine a8.trans (mul_le_mul_of_nonneg_left ?_ FL.slope_nonneg)
    have o : ∀ t ∈ Q h, ∀ u ∈ t, ¬Flat x v u → (t, u) ∈ options x v T h := fun t ht u hu fu => by
      unfold options
      exact Finset.mem_biUnion.2 ⟨t, by convert ht, Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, fu⟩, rfl⟩⟩
    have := Finset.le_sup (s := (options x v T h ×ˢ options x v T h).filter fun q => ¬Aligned x v q.1.2 q.2.2)
      (f := fun q => (drop x v T q.1.1 q.1.2 + drop x v T q.2.1 q.2.2).toNNReal) (b := ((t₁, u₁), (t₂, u₂)))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨o t₁ a1 u₁ a2 a5, o t₂ a3 u₂ a4 a6⟩, a7⟩)
    refine (Real.le_coe_toNNReal _).trans ((NNReal.coe_le_coe.2 this).trans (le_of_eq ?_))
    unfold label; congr
  linarith

/-! ### The numbers -/

theorem count_numbers (TB : Table) (F : Fam x v T) (W : wings v T = ∅) (j : ℕ) (h5 : j ≤ 5) (hj : j + (strongs x v T).card ≤ (counted x v T).card) :
    (untouched x v T).card * (86472835657861 : ℝ) - ((untouched x v T).card - 1) * 100000000000012 ≤
      ((counted x v T).card - (j : ℝ) / 2) * 7502241237718 := by
  obtain ⟨ι, _, p, w, e, FL⟩ := TB
  have := countBound x v T F p w e _ _ _ _ _ FL j h5 hj
  rw [W, Finset.sum_empty, add_zero] at this
  norm_num at this ⊢
  exact this

theorem strongs_le : (strongs x v T).card ≤ (counted x v T).card := by
  classical
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem sixResult : SixResult := by
  intro TB V x v T F W h6
  by_contra h
  have sl := strongs_le (x := x) (v := v) (T := T)
  have := count_numbers TB F W ((counted x v T).card - (strongs x v T).card) (by omega) (by omega)
  rw [h6, Nat.cast_sub sl] at this
  have c : ((counted x v T).card : ℝ) + (strongs x v T).card ≤ 5 := by exact_mod_cast (by omega : (counted x v T).card + (strongs x v T).card ≤ 5)
  norm_num at this
  linarith

theorem sixCases : SixCases := by
  classical
  intro TB V x v T F W h6
  have h := sixResult TB x v T F W h6
  have sl := strongs_le (x := x) (v := v) (T := T)
  refine ⟨by omega, fun h3 t ht => ?_, fun h4 => by omega, fun h5 => by omega⟩
  have e : strongs x v T = counted x v T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  rw [← e] at ht
  exact (Finset.mem_filter.1 ht).2

/-- An option of a strong side has at least four perpendicular rays. -/
theorem strong_degree (F : Fam x v T) {t : Finset V} (ht : t ∈ sds x v T) (S : Strong x v t) {u : V} (hu : u ∈ t)
    (fu : ¬Flat x v u) : 4 ≤ {z | ⟪x u, x z⟫_ℝ = 0}.encard := by
  classical
  obtain ⟨h, hh, fh⟩ := (mem_sds.1 ht).2.1
  obtain ⟨w, W⟩ := exists_trio F.rays (F.good t ht).1 (F.good t ht).2 hu hh fu fh
  obtain ⟨a, -, fa, oa, sa⟩ := S u hu fu h hh fh true
  obtain ⟨b, -, fb, ob, sb⟩ := S u hu fu h hh fh false
  simp only [Side, ite_true, Bool.false_eq_true, ite_false] at sa sb
  have hw : w ≠ h := fun e => W.actw (e ▸ fh)
  have ha : h ≠ a := fun e => fa (e ▸ fh)
  have hb : h ≠ b := fun e => fb (e ▸ fh)
  have wa : w ≠ a := fun e => by rw [← e, W.orthw, zero_mul] at sa; exact lt_irrefl _ sa
  have wb : w ≠ b := fun e => by rw [← e, W.orthw, zero_mul] at sb; exact lt_irrefl _ sb
  have ab : a ≠ b := fun e => by rw [e] at sa; exact lt_asymm sa sb
  have c : ({w, h, a, b} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hw, wa, wb]), Finset.card_insert_of_notMem (by simp [ha, hb]), Finset.card_pair ab]
  have sub : ((({w, h, a, b} : Finset V)) : Set V) ⊆ {z | ⟪x u, x z⟫_ℝ = 0} := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact W.orth
    · change ⟪x u, x z⟫_ℝ = 0; rw [real_inner_comm]; exact W.orthu
    · exact oa
    · exact ob
  have := Set.encard_le_encard sub
  rw [Set.encard_coe_eq_coe_finsetCard, c] at this
  exact_mod_cast this

theorem degreeResult : DegreeResult := by
  classical
  intro TB V x v T F W h6 hyp
  have h := sixResult TB x v T F W h6
  have : strongs x v T = ∅ := Finset.filter_eq_empty_iff.2 fun t ht S => by
    obtain ⟨u, hu, fu, d⟩ := hyp t ht
    exact absurd ((strong_degree F (counted_sub ht) S hu fu).trans d) (by decide)
  rw [this, Finset.card_empty] at h; exact h

theorem fiveResult : FiveResult := by
  intro TB V x v T F W h5
  have sl := strongs_le (x := x) (v := v) (T := T)
  have key : ∀ j, j ≤ 5 → j + (strongs x v T).card ≤ (counted x v T).card → 9 ≤ 2 * (counted x v T).card - j := by
    intro j hj hs
    by_contra k
    have := count_numbers TB F W j hj hs
    rw [h5] at this
    have c : 2 * ((counted x v T).card : ℝ) ≤ 8 + j := by exact_mod_cast (by omega : 2 * (counted x v T).card ≤ 8 + j)
    norm_num at this
    linarith
  have a := key 0 (by omega) (by omega)
  refine ⟨by omega, fun h => ?_⟩
  have := key ((counted x v T).card - (strongs x v T).card) (by omega) (by omega)
  omega

theorem sevenResult : SevenResult := by
  intro TB V x v T F W h7
  by_contra h
  have sl := strongs_le (x := x) (v := v) (T := T)
  have := count_numbers TB F W ((counted x v T).card - (strongs x v T).card) (by omega) (by omega)
  rw [h7, Nat.cast_sub sl] at this
  have c : ((counted x v T).card : ℝ) + (strongs x v T).card ≤ 1 := by exact_mod_cast (by omega : (counted x v T).card + (strongs x v T).card ≤ 1)
  norm_num at this
  linarith

/-- Without perpendicular horizontals the counted sides are the descending sides of `IndividualDescents`. -/
theorem counted_eq (F : Fam x v T) (N : NoPerp x v) : counted x v T = descending x v T := by
  ext t
  rw [mem_counted, mem_descending, mem_sds, mem_sides]
  have w : t ∈ T → v ∉ t := fun h1 h2 => by
    have : t ∈ wings v T := mem_wings.2 ⟨h1, h2⟩
    rw [no_wings F N] at this; exact Finset.notMem_empty _ this
  have := not_crowded (T := T) N t
  tauto

theorem plainResult : PlainResult := by
  classical
  intro TB V x v T F N h6
  have W := no_wings F N
  rw [← counted_eq F N]
  obtain ⟨c3, -⟩ := sixCases TB x v T F W h6
  obtain ⟨ι, _, p, w, e, FL⟩ := TB
  refine ⟨c3, ?_, fun h3 t ht => ?_⟩
  · have := labelBound x v T F N p w e _ _ _ _ _ FL
    rw [h6, ← Finset.mul_sum] at this
    norm_num at this ⊢
    linarith
  · have := mainBound x v T F p w e _ _ _ _ _ FL ∅ (Finset.empty_subset _) (by simp) (by simp)
    rw [W, Finset.sum_empty, add_zero, h6, Finset.card_empty, Finset.sdiff_empty, ← Finset.add_sum_erase _ _ ht] at this
    have s := Finset.sum_le_card_nsmul ((counted x v T).erase t) (charge _ 74848515362352 x v T) _ fun t _ => charge_le
      (100000000000012 - 80448382994211 - 12049375768083) _ t
    rw [Finset.card_erase_of_mem ht, h3] at s
    have c : charge (100000000000012 - 80448382994211 - 12049375768083) 74848515362352 x v T t ≤ 74848515362352 * delta x v T t := by
      unfold charge; rw [ite_eq_right (not_crowded N t)]; exact min_le_right _ _
    have tot := this.trans (add_le_add (add_le_add c s) le_rfl)
    norm_num at tot ⊢
    linarith

/-! ### An external direction -/

section external
variable {W : Type}

/-- **An external direction of an uncolourable family**; perpendicular horizontals are allowed. -/
theorem external {y : W → E} {X : E} {T : Finset (Finset W)} (hy : IsRays y) (hT : ∀ t ∈ T, IsBase y t) (un : IndividualDescents.Uncolourable y T) (X0 : X ≠ 0)
    (ext : ∀ a, ∀ r : ℝ, y a ≠ r • X) : Fam (adj y X) none (lift T) where
  rays := by
    refine ⟨fun o => ?_, fun a b n r => ?_⟩
    · cases o
      exacts [X0, hy.ne_zero _]
    · rcases a with _ | a <;> rcases b with _ | b
      · exact absurd rfl n
      · exact ext b r
      · intro e
        have e : X = r • y a := e
        have r0 : r ≠ 0 := fun k => X0 (by rw [e, k, zero_smul])
        exact ext a r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
      · exact hy.not_parallel a b (fun e => n (e ▸ rfl)) r
  bases s hs := by
    obtain ⟨t, ht, rfl⟩ := mem_lift.1 hs
    have tb := hT t ht
    refine (SimpleGraph.isNClique_iff _).2 ⟨fun a ha b hb n => ?_, by rw [Finset.card_map, tb.card_eq]⟩
    obtain ⟨a, a1, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨b, b1, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact ⟨n, (tb.isClique (Finset.mem_coe.2 a1) (Finset.mem_coe.2 b1) fun e => n (congrArg _ e)).2⟩
  noZero := by
    rintro ⟨S, -, h1, h2⟩
    refine un ⟨{a | some a ∈ S}, fun a ha b hb n => h1 _ ha _ hb fun e => n (Option.some.inj e), fun t ht => ?_⟩
    obtain ⟨a, ha, aS⟩ := h2 _ (mem_lift.2 ⟨t, ht, rfl⟩)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, hb, aS⟩

theorem external_wings (T : Finset (Finset W)) : wings none (lift T) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨s1, s2⟩ := mem_wings.1 hs
  obtain ⟨t, -, rfl⟩ := mem_lift.1 s1
  obtain ⟨a, -, h⟩ := Finset.mem_map.1 s2
  exact Option.some_ne_none a h

open Classical in
/-- **101zm for an external direction** `X` of an uncolourable family with six triples without a ray at a right angle to `X`. -/
theorem sixExternal (TB : Table) {y : W → E} {X : E} {T : Finset (Finset W)} (hy : IsRays y) (hT : ∀ t ∈ T, IsBase y t) (un : IndividualDescents.Uncolourable y T)
    (X0 : X ≠ 0) (ext : ∀ a, ∀ r : ℝ, y a ≠ r • X) (h6 : (T.filter fun t => ∀ a ∈ t, ⟪X, y a⟫_ℝ ≠ 0).card = 6) :
    6 ≤ (counted (adj y X) none (lift T)).card + (strongs (adj y X) none (lift T)).card :=
  sixResult TB _ _ _ (external hy hT un X0 ext) (external_wings T) ((untouched_lift y X T).trans h6)

end external

end ActivatedGaps
