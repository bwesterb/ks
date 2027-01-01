import IndividualDescents.Bound

/-!
# The results of 101zl, sections 1 and 2
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange Cutting ThreeSquares ActivePairs TwoSidedRepairs
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace IndividualDescents

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)}

theorem mem_descending {t : Finset V} : t ∈ descending x v T ↔ t ∈ sides x v T ∧ Descends x v T t := by classical exact Finset.mem_filter

/-- A side that is not strong has an option without blockers on one side. -/
theorem exists_mends {M : Finset (Finset V)} (F : Family x v T) (hM : M ⊆ sides x v T) (ns : ∀ t ∈ M, ¬Strong x v t) :
    ∃ u h up, Mends x v T M u h up := by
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
  exact ⟨u, h, up, fun t ht => (mem_sides.1 (hM ht)).1, fun t ht => (k t ht).1, fun t ht => (k t ht).2.1, fun t ht => (k t ht).2.2.1,
    fun t ht => (k t ht).2.2.2.1, fun t ht => (k t ht).2.2.2.2⟩

theorem repairBound : RepairBound := by
  classical
  intro V x v T F ι _ p w e L B P H FL M hM h3 ns
  have sD : descending x v T ⊆ sides x v T := fun t ht => (mem_descending.1 ht).1
  obtain ⟨u, h, up, HM⟩ := exists_mends F (hM.trans sD) ns
  have := sum_bound FL F HM h3
  have e : ∑ t ∈ sides x v T \ M, cost B P H x v T t = ∑ t ∈ descending x v T \ M, cost B P H x v T t := by
    symm
    refine Finset.sum_subset (Finset.sdiff_subset_sdiff sD le_rfl) fun t ht n => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
    exact cost_zero FL F h1 fun d => n (Finset.mem_sdiff.2 ⟨mem_descending.2 ⟨h1, d⟩, h2⟩)
  rw [e] at this
  refine le_trans ?_ (le_trans (sub_le_sub_right (a := P) (b := _) this ((untouched x v T).card * (P - L))) (le_of_eq ?_))
  · linarith
  · rw [add_assoc, add_sub_cancel_left]

theorem sumBound : SumBound := by
  intro V x v T F ι _ p w e L B P H FL
  have := repairBound x v T F p w e L B P H FL ∅ (Finset.empty_subset _) (by simp) (by simp)
  simpa using this

/-! ### The numbers -/

theorem cost_le (B P H : ℝ) (t : Finset V) : cost B P H x v T t ≤ P - B := min_le_left _ _
theorem cost_le' (B P H : ℝ) (t : Finset V) : cost B P H x v T t ≤ H * delta x v T t := min_le_right _ _

theorem sixResult : SixResult := by
  classical
  rintro ⟨ι, _, p, w, e, FL⟩ V x v T F h6
  have S := sumBound x v T F p w e _ _ _ _ FL
  have R := repairBound x v T F p w e _ _ _ _ FL
  rw [h6] at S R
  refine ⟨?_, fun h2 t ht => ⟨?_, ?_⟩, fun h3 => ?_⟩
  · by_contra k
    have := S.trans (Finset.sum_le_card_nsmul _ _ _ fun t _ => cost_le _ _ _ t)
    have c : ((descending x v T).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (descending x v T).card ≤ 1)
    rw [nsmul_eq_mul] at this
    norm_num at this
    linarith
  · by_contra ns
    have := (R {t} (by simpa using ht) (by simp) (by simpa using ns)).trans
      (add_le_add (Finset.sum_le_card_nsmul _ _ _ fun t _ => cost_le _ _ _ t) le_rfl)
    rw [Finset.card_sdiff_of_subset (by simpa using ht), h2, Finset.card_singleton] at this
    norm_num at this
  · rw [← Finset.add_sum_erase _ _ ht] at S
    have := S.trans (add_le_add (cost_le' _ _ _ t) (Finset.sum_le_card_nsmul _ _ _ fun t _ => cost_le _ _ _ t))
    rw [Finset.card_erase_of_mem ht, h2] at this
    norm_num at this ⊢
    linarith
  · by_contra k
    push Not at k
    have := R _ le_rfl h3.le k
    rw [h3] at this
    norm_num at this

theorem sevenResult : SevenResult := by
  classical
  rintro ⟨ι, _, p, w, e, FL⟩ V x v T F h7
  have S := sumBound x v T F p w e _ _ _ _ FL
  have R := repairBound x v T F p w e _ _ _ _ FL
  rw [h7] at S R
  refine ⟨?_, fun h1 t ht => ?_⟩
  · by_contra k
    have : descending x v T = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [this] at S
    norm_num at S
  · by_contra ns
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h1
    rw [hs, Finset.mem_singleton] at ht
    have := R {t} (by rw [hs, ht]) (by simp) (by simpa using ns)
    rw [hs, ht] at this
    norm_num at this

theorem totalResult : TotalResult := by
  rintro ⟨ι, _, p, w, e, FL⟩ V x v T F h6
  have S := (sumBound x v T F p w e _ _ _ _ FL).trans (Finset.sum_le_sum fun t _ => cost_le' _ _ _ t)
  rw [h6, ← Finset.mul_sum] at S
  norm_num at S ⊢
  linarith

/-- An option of a strong side has at least four perpendicular rays. -/
theorem strong_degree (F : Family x v T) {t : Finset V} (ht : t ∈ T) (tt : Touched x v t) (S : Strong x v t) {u : V} (hu : u ∈ t)
    (fu : ¬Flat x v u) : 4 ≤ {z | ⟪x u, x z⟫_ℝ = 0}.encard := by
  classical
  obtain ⟨h, hh, fh⟩ := tt
  obtain ⟨w, W⟩ := F.trio ht hu hh fu fh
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
  intro TB V x v T F h6 hyp
  obtain ⟨r1, r2, r3⟩ := sixResult TB x v T F h6
  have ns : ∀ t ∈ descending x v T, ¬Strong x v t := fun t ht S => by
    obtain ⟨u, hu, fu, d⟩ := hyp t ht
    have tT := mem_sides.1 (mem_descending.1 ht).1
    have := (strong_degree F tT.1 tT.2 S hu fu).trans d
    exact absurd this (by decide)
  by_contra k
  have : (descending x v T).card = 2 ∨ (descending x v T).card = 3 := by omega
  rcases this with c | c
  · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (descending x v T).card)
    exact ns t ht (r2 c t ht).1
  · obtain ⟨t, ht, S⟩ := r3 c
    exact ns t ht S

/-! ### The example -/

/-- For a neighbour of the horizontal: aligned with an option means the same direction on the circle. -/
theorem aligned_iff (hx : IsRays x) {dir pole : E → UnitAddCircle} (hd : Dirs x v dir pole) {t : Finset V} {u w h y : V} (W : Trio x v t u w h)
    (vt : v ∉ t) (ny : y ≠ v) (fy : ¬Flat x v y) (hy : ⟪x h, x y⟫_ℝ = 0) : Aligned x v u y ↔ dir (x y) = dir (x u) := by
  have nu : u ≠ v := fun e => vt (e ▸ W.memu)
  refine ⟨fun k => ?_, aligned_of_dir hx hd W.actu nu fy ny⟩
  refine (dir_or hx hd W ny hy).resolve_right fun e => ?_
  obtain ⟨q, h1, h2⟩ := aligned_half hx hd W.actu nu
  have h3 := (h2 y ny fy).1 k
  have g := hd.good (x u) (x w) (hx.ne_zero u) (hx.ne_zero w) W.orth (height_pos hx W.actu) (height_pos hx W.actw) W.sum.le
  rw [D_one W.sum (height_pos hx W.actu) (height_pos hx W.actw)] at g
  rw [e] at h3
  have := norm_sub_le (dir (x w) - q) (dir (x u) - q)
  rw [sub_sub_sub_cancel_right, g] at this
  linarith

theorem dir_ne (hx : IsRays x) {dir pole : E → UnitAddCircle} (hd : Dirs x v dir pole) {t : Finset V} {u w h : V} (W : Trio x v t u w h) :
    dir (x w) ≠ dir (x u) := by
  intro e
  have g := hd.good (x u) (x w) (hx.ne_zero u) (hx.ne_zero w) W.orth (height_pos hx W.actu) (height_pos hx W.actw) W.sum.le
  rw [D_one W.sum (height_pos hx W.actu) (height_pos hx W.actw), e, sub_self, norm_zero] at g
  norm_num at g

/-- One side of the example: its option `a` and the other anchor `b`. -/
theorem example_side (F : Family x v T) {t : Finset V} (ht : t ∈ sides x v T) {h a b : V} (hh : h ∈ t) (fh : Flat x v h) (ha : a ∈ t)
    (fa : ¬Flat x v a) (hb : ∃ s ∈ T, b ∈ s) (fb : ¬Flat x v b) (ob : ⟪x h, x b⟫_ℝ = 0)
    (only : ∀ y ∈ anchors x v T, ⟪x h, x y⟫_ℝ = 0 → y = a ∨ y = b) :
    (Aligned x v a b → Descends x v T t → cosSq (x v) (x a) < cosSq (x v) (x b)) ∧
      (¬Aligned x v a b → delta x v T t ≤ max 0 (cosSq (x v) (x a) + cosSq (x v) (x b) - 1)) := by
  classical
  have hx := F.rays
  obtain ⟨dir, pole, hd⟩ := exists_dirs hx v
  have tT := (mem_sides.1 ht).1
  have vt := F.v_notMem tT
  obtain ⟨s, hs, bs⟩ := hb
  have nb : b ≠ v := fun e => F.v_notMem hs (e ▸ bs)
  have na : a ≠ v := fun e => vt (e ▸ ha)
  obtain ⟨a', W⟩ := F.trio tT ha hh fa fh
  have W' : Trio x v t a' a h := ⟨W.memw, W.memu, W.memh, fun z hz => by rcases W.only z hz with k | k | k <;> tauto, W.ne.symm,
    by rw [real_inner_comm]; exact W.orth, W.orthw, W.orthu, W.actw, W.actu, W.h0, by linarith [W.sum]⟩
  have iA := aligned_iff hx hd W vt nb fb ob
  have iA' := aligned_iff hx hd W' vt nb fb ob
  have iB' := aligned_iff hx hd W' vt na fa W.orthu
  have dn := dir_ne hx hd W
  have tr : ∀ o y, y ∈ triggers x v T t o → (y = a ∨ y = b) ∧ Aligned x v o y ∧ cosSq (x v) (x o) < cosSq (x v) (x y) := fun o y hy => by
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hy
    exact ⟨only y h1 (h2 h hh fh), h3, h4⟩
  have tr' : ∀ y, y ∈ triggers x v T t a' → y = b ∧ dir (x b) = dir (x a') := fun y hy => by
    obtain ⟨rfl | rfl, h2, -⟩ := tr _ _ hy
    · exact absurd (iB'.1 h2).symm dn
    · exact ⟨rfl, iA'.1 h2⟩
  have tra : ∀ y, y ∈ triggers x v T t a → y = b ∧ Aligned x v a b ∧ cosSq (x v) (x a) < cosSq (x v) (x b) := fun y hy => by
    obtain ⟨rfl | rfl, h2, h3⟩ := tr _ _ hy
    · exact absurd h3 (lt_irrefl _)
    · exact ⟨rfl, h2, h3⟩
  refine ⟨fun al ⟨o, ho, fo, y, hy⟩ => ?_, fun al => ?_⟩
  · rcases W.only o ho with rfl | rfl | rfl
    · exact (tra y hy).2.2
    · exact absurd ((tr' y hy).2.symm.trans (iA.1 al)) dn
    · exact absurd fh fo
  · have f : (t.filter fun u => ¬Flat x v u) = {a, a'} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases W.only z h1 with k | k | k
        exacts [Or.inl k, Or.inr k, absurd (k ▸ fh) h2]
      · rintro (rfl | rfl)
        exacts [⟨ha, fa⟩, ⟨W.memw, W.actw⟩]
    have d1 : drop x v T t a ≤ 0 := drop_le le_rfl fun y hy => absurd (tra y hy).2.1 al
    have d2 : drop x v T t a' ≤ max 0 (cosSq (x v) (x a) + cosSq (x v) (x b) - 1) := drop_le (le_max_left _ _) fun y hy => by
      rw [(tr' y hy).1]
      exact le_trans (by linarith [W.sum]) (le_max_right _ _)
    have : delta x v T t = drop x v T t a + drop x v T t a' := by
      unfold delta
      rw [← Finset.sum_pair W.ne]
      exact Finset.sum_congr (by rw [← f]) fun _ _ => rfl
    rw [this]; linarith

theorem exampleResult : ExampleResult := by
  classical
  intro TB V x v T F h6 s t h a b hD st hs ht fh ha fa hb fb only
  have sS : s ∈ descending x v T := by rw [hD]; simp
  have tS : t ∈ descending x v T := by rw [hD]; simp
  obtain ⟨s1, s2⟩ := mem_descending.1 sS
  obtain ⟨t1, t2⟩ := mem_descending.1 tS
  have sT := (mem_sides.1 s1).1
  have tT := (mem_sides.1 t1).1
  have oa : ⟪x h, x a⟫_ℝ = 0 := base_orth (F.bases s sT) hs ha fun e => fa (e ▸ fh)
  have ob : ⟪x h, x b⟫_ℝ = 0 := base_orth (F.bases t tT) ht hb fun e => fb (e ▸ fh)
  obtain ⟨S1, S2⟩ := example_side F s1 hs fh ha fa ⟨t, tT, hb⟩ fb ob only
  obtain ⟨T1, T2⟩ := example_side F t1 ht fh hb fb ⟨s, sT, ha⟩ fa oa fun y h1 h2 => (only y h1 h2).symm
  have sym : Aligned x v a b ↔ Aligned x v b a := by
    unfold Aligned
    rw [real_inner_comm (x a) (x b), mul_comm ⟪x v, x b⟫_ℝ ⟪x v, x a⟫_ℝ]
  have al : ¬Aligned x v a b := fun k => lt_asymm (S1 k s2) (T1 (sym.1 k) t2)
  refine ⟨al, ?_⟩
  have tot := totalResult TB x v T F h6
  rw [hD, Finset.sum_pair st] at tot
  have e1 := S2 al
  have e2 := T2 fun k => al (sym.2 k)
  rw [add_comm (cosSq (x v) (x b))] at e2
  rcases le_total 0 (cosSq (x v) (x a) + cosSq (x v) (x b) - 1) with k | k
  · rw [max_eq_right k] at e1 e2; norm_num at tot ⊢; linarith
  · rw [max_eq_left k] at e1 e2; norm_num at tot; linarith

end IndividualDescents
