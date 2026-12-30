import EndpointCaps.Three
import EndpointCaps.Statement

/-!
# Unequal degrees force more extra pairs (math-model 029b)

The cost of a shared ray with `a ≤ b` shared mates in its two bases and `m` extra neighbours is at most
`(m + a + b) A + 2 (2 - b) C` (`cost_pair`), instead of `(m + a + b) A + (4 - a - b) C` in 013.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace EndpointCaps

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open TakeOver PatternRule FlatBudget

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

omit [Fintype V] in
/-- One base: `A` for every blocker. -/
lemma lf_one (hx : TakeOver.Position G x) {v : V} {s : Finset V} (hs : G.IsNClique 3 s) (vs : v ∈ s)
    {U : Finset V} (hU : ∀ u ∈ U, G.Adj v u) :
    dir.real (LF x v {s} U) ≤ 155524 / 10 ^ 7 * U.card := by
  have hc : LF x v {s} U ⊆ ⋃ u ∈ U, LF x v {s} {u} := by
    rintro p ⟨h, u, hu, hb⟩
    simp only [Set.mem_iUnion]
    exact ⟨u, hu, h, u, Finset.mem_singleton_self u, hb⟩
  refine (measureReal_mono hc (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (155524 / 10 ^ 7) fun u hu => ?_).trans_eq
    (by rw [nsmul_eq_mul, mul_comm])
  refine lf_one_one hx ?_ ?_ (Finset.card_singleton _) (Finset.card_singleton _)
  · intro t h; rw [Finset.mem_singleton.1 h]; exact ⟨hs, vs⟩
  · intro w h; rw [Finset.mem_singleton.1 h]; exact hU u hu

/-- **(1) of 029b.**  `s`, `t` the bases of `v`, `a ≤ b` shared mates in them. -/
theorem cost_pair (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : FlatBudget.Linear T)
    {v : V} {s t : Finset V} (hst : s ≠ t) (h : through T v = {s, t})
    (hab : (mt T s v).card ≤ (mt T t v).card) :
    dir.real (Lo G T x v) ≤ 155524 / 10 ^ 7 * ((ext G T v).card + (mt T s v).card + (mt T t v).card) +
      39710 / 10 ^ 7 * (2 * (2 - (mt T t v).card)) := by
  have hv : (through T v).card = 2 := by rw [h, Finset.card_pair hst]
  have sh := shared_iff.2 hv.ge
  have hs : s ∈ through T v := by rw [h]; simp
  have ht : t ∈ through T v := by rw [h]; simp
  have hZ : Z T v = (mt T s v).card + (mt T t v).card := by unfold Z; rw [h, Finset.sum_pair hst]
  have b2 : (mt T t v).card ≤ 2 := by
    rw [card_mt ht sh]; have := card_sharedIn_le hT (mem_through.1 ht).1; omega
  have es : (through T v).erase t = {s} := by
    rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm)]
  have et : (through T v).erase s = {t} := by rw [h, Finset.erase_insert (by simpa using hst)]
  obtain ⟨sT, vs⟩ := mem_through.1 hs
  obtain ⟨tT, vt⟩ := mem_through.1 ht
  have adje : ∀ u ∈ ext G T v, G.Adj v u := fun u hu => (mem_ext.1 hu).1.1
  have adjs : ∀ u ∈ mt T s v, G.Adj v u := fun u hu =>
    (hT s sT).isClique vs (mem_mt.1 hu).2.1 (mem_mt.1 hu).1.symm
  have adjt : ∀ u ∈ mt T t v, G.Adj v u := fun u hu =>
    (hT t tT).isClique vt (mem_mt.1 hu).2.1 (mem_mt.1 hu).1.symm
  rcases hab.eq_or_lt with hab | hab
  · -- equal: 013
    have := cost_shared hx hT hL hv
    rw [hZ] at this; push_cast at this
    have e : ((mt T s v).card : ℝ) = (mt T t v).card := by exact_mod_cast hab
    rw [e] at this ⊢; linarith
  by_cases hb : (mt T t v).card = 2
  · -- two shared mates in `t`: they are all the mates in `t`
    have full : ∀ w ∈ t, w ≠ v → w ∈ mt T t v := by
      have : mt T t v = t.erase v := Finset.eq_of_subset_of_card_le
        (fun u hu => Finset.mem_erase.2 ⟨(mem_mt.1 hu).1, (mem_mt.1 hu).2.1⟩)
        (by rw [Finset.card_erase_of_mem vt, (hT t tT).card_eq, hb])
      intro w hw hwv; rw [this]; exact Finset.mem_erase.2 ⟨hwv, hw⟩
    have hc : Lo G T x v ⊆ (LF x v {s} (mt T t v) ∪ LF x v {t} (ext G T v ∪ mt T s v)) ∪
        ⋃ w ∈ mt T t v, {p | share p (x v) = share p (x w)} := by
      rintro p ⟨r, hr, hw, u, hu, hbt⟩
      have hu := (counts_mem hT hL hr).1 hu
      have tcase : WinsAt x p t v → (u ∈ ext G T v ∨ u ∈ mt T s v) → p ∈ LF x v {t} (ext G T v ∪ mt T s v) :=
        fun h1 h2 => ⟨⟨t, Finset.mem_singleton_self t, h1⟩, u, Finset.mem_union.2 h2, hbt⟩
      have hr' := hr
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
      rcases hr' with rfl | rfl
      · rw [et] at hu
        simp only [blk, Finset.singleton_biUnion, Finset.mem_union] at hu
        by_cases hwt : ∃ w ∈ mt T t v, share p (x v) ≤ share p (x w)
        · obtain ⟨w, hwm, hle⟩ := hwt
          rcases hle.eq_or_lt with e | e
          · right; simp only [Set.mem_iUnion]; exact ⟨w, hwm, e⟩
          · exact Or.inl (Or.inl ⟨⟨r, Finset.mem_singleton_self r, hw⟩, w, hwm, e⟩)
        · push Not at hwt
          rcases hu with hu | hu
          · exact Or.inl (Or.inr (tcase (fun w hw' hwv => hwt w (full w hw' hwv)) (Or.inl hu)))
          · exact absurd hbt (hwt u hu).le.not_gt
      · rw [es] at hu
        simp only [blk, Finset.singleton_biUnion, Finset.mem_union] at hu
        exact Or.inl (Or.inr (tcase hw hu))
    have n0 : dir.real (⋃ w ∈ mt T t v, {p | share p (x v) = share p (x w)}) ≤ 0 := by
      refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_nonpos fun w hw => le_of_eq ?_)
      rw [measureReal_def, dir_ac (ties_null (hx.ne_zero v) (hx.ne_zero w) (hx.orth _ _ (adjt w hw)))]; rfl
    have l1 := lf_one hx (hT s sT) vs adjt
    have l2 := lf_one hx (hT t tT) vt (U := ext G T v ∪ mt T s v) fun u hu => by
      rcases Finset.mem_union.1 hu with hu | hu
      exacts [adje u hu, adjs u hu]
    have cu : ((ext G T v ∪ mt T s v).card : ℝ) ≤ (ext G T v).card + (mt T s v).card := by
      exact_mod_cast Finset.card_union_le _ _
    have := (measureReal_mono hc (μ := dir)).trans (measureReal_union_le _ _)
    have := measureReal_union_le (μ := dir) (LF x v {s} (mt T t v)) (LF x v {t} (ext G T v ∪ mt T s v))
    rw [hb] at l1 ⊢
    push_cast at l1 ⊢
    linarith
  -- no shared mate in `s`, one in `t`
  have a0 : (mt T s v).card = 0 := by omega
  have b1 : (mt T t v).card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 b1
  have a1 := lo_all hT hL v (x := x)
  have a2 := lo_split hx hT hL v
  rw [h, Finset.sum_pair hst, ← h, es, et, Finset.sum_singleton, Finset.sum_singleton, a0, b1] at a2
  have hblk : blk G T v (through T v) = ext G T v ∪ {p} := by
    unfold blk
    rw [h, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.card_eq_zero.1 a0, hp, Finset.empty_union]
  have c := card_blk (G := G) hL (Finset.Subset.refl (through T v))
  rw [h, Finset.sum_pair hst, ← h, a0, b1] at c
  rw [a0, b1]
  have adjb : ∀ u ∈ blk G T v (through T v), G.Adj v u := fun u hu => adj_blk hT subset_rfl hu
  rcases le_or_gt 3 (ext G T v).card with m3 | m3
  · have := lf_two_many hx (cl hT) adjb hv (by omega)
    rw [c] at this; push_cast at this ⊢; linarith
  generalize hm : (ext G T v).card = m at *
  interval_cases m
  · rw [Finset.card_eq_zero.1 hm, lf_empty, measureReal_empty] at a2
    push_cast at a2 ⊢; linarith
  · have := lf_two_one hx (cl hT) adje hv hm
    push_cast at a2 ⊢; linarith
  · obtain ⟨u, w, -, huw⟩ := Finset.card_eq_two.1 hm
    have pt : p ∈ mt T t v := by rw [hp]; simp
    have := lf_mate hx (hT t tT) (hT s sT) vt vs (mem_mt.1 pt).2.1 (mem_mt.1 pt).1
      (adje u (by rw [huw]; simp)) (adje w (by rw [huw]; simp))
    rw [hblk, huw, h, Finset.pair_comm s t,
      show ({u, w} ∪ {p} : Finset V) = {p, u, w} by ext; simp; tauto] at a1
    push_cast; linarith

/-- The two bases of a shared ray differ by this much, counted twice. -/
noncomputable def dv (T : Finset (Finset V)) (v : V) : ℕ :=
  ∑ s ∈ through T v, ∑ t ∈ through T v,
    if s ≠ t then Nat.dist (sharedIn T s).card (sharedIn T t).card else 0

theorem cost_unequal (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
    (hL : FlatBudget.Linear T) {v : V} (hv : (through T v).card = 2) :
    dir.real (Lo G T x v) ≤ 155524 / 10 ^ 7 * ((ext G T v).card + Z T v) +
      39710 / 10 ^ 7 * (4 - Z T v) - 39710 / 10 ^ 7 * ((dv T v : ℝ) / 2) := by
  have sh := shared_iff.2 hv.ge
  obtain ⟨s, t, hst, h⟩ := Finset.card_eq_two.1 hv
  have main : ∀ s t : Finset V, s ≠ t → through T v = {s, t} → (mt T s v).card ≤ (mt T t v).card →
      dir.real (Lo G T x v) ≤ 155524 / 10 ^ 7 * ((ext G T v).card + Z T v) +
        39710 / 10 ^ 7 * (4 - Z T v) - 39710 / 10 ^ 7 * ((dv T v : ℝ) / 2) := by
    intro s t hst h hab
    have c := cost_pair hx hT hL hst h hab
    have e1 : Z T v = (mt T s v).card + (mt T t v).card := by unfold Z; rw [h, Finset.sum_pair hst]
    have hs : s ∈ through T v := by rw [h]; simp
    have ht : t ∈ through T v := by rw [h]; simp
    have p1 : 0 < (sharedIn T s).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 hs).2, sh⟩⟩
    have p2 : 0 < (sharedIn T t).card := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨(mem_through.1 ht).2, sh⟩⟩
    have e2 : dv T v + 2 * (mt T s v).card = 2 * (mt T t v).card := by
      unfold dv
      rw [h, Finset.sum_pair hst, Finset.sum_pair hst, Finset.sum_pair hst]
      simp only [ne_eq, not_true_eq_false, ite_false, hst, hst.symm, not_false_eq_true, ite_true]
      rw [card_mt hs sh, card_mt ht sh] at *
      unfold Nat.dist
      omega
    have e2' : (dv T v : ℝ) + 2 * (mt T s v).card = 2 * (mt T t v).card := by exact_mod_cast e2
    rw [e1]; push_cast
    linarith
  rcases le_total (mt T s v).card (mt T t v).card with g | g
  · exact main s t hst h g
  · exact main t s hst.symm (by rw [h, Finset.pair_comm]) g

/-- Every pair of bases with a common ray is seen from that ray. -/
theorem sum_dv : 2 * imbalance T ≤ ∑ v with Shared T v, dv T v := by
  unfold imbalance
  refine (Nat.mul_div_le _ 2).trans ?_
  unfold dv
  rw [sum_swap (T := T) (Shared T) fun v s => ∑ t ∈ through T v,
    if s ≠ t then Nat.dist (sharedIn T s).card (sharedIn T t).card else 0]
  refine Finset.sum_le_sum fun s hs => ?_
  have e : ∑ v ∈ s with Shared T v, ∑ t ∈ through T v,
      (if s ≠ t then Nat.dist (sharedIn T s).card (sharedIn T t).card else 0) =
      ∑ t ∈ T, ∑ v ∈ s with Shared T v ∧ v ∈ t,
        if s ≠ t then Nat.dist (sharedIn T s).card (sharedIn T t).card else 0 := by
    refine Finset.sum_comm' fun v t => ?_
    simp only [Finset.mem_filter, mem_through]; tauto
  rw [e]
  refine Finset.sum_le_sum fun t ht => ?_
  split_ifs with h1 h2 h2
  · obtain ⟨v, hv⟩ := h1.2
    obtain ⟨v1, v2⟩ := Finset.mem_inter.1 hv
    exact Finset.single_le_sum (f := fun _ => Nat.dist (sharedIn T s).card (sharedIn T t).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨v1, ⟨s, hs, t, ht, h1.1, v1, v2⟩, v2⟩)
  · exact absurd h1.1 h2
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- **math-model 029b.** -/
theorem unequal : UnequalTheorem := by
  intro V _ x G T hx hT hL hF hG
  have h := cover hx hT hG
  have key : ∀ v ∈ Finset.univ.filter (Covered T), dir.real (Lo G T x v) ≤
      155524 / 10 ^ 7 * (ext G T v).card + if Shared T v then
        155524 / 10 ^ 7 * (Z T v : ℝ) + 39710 / 10 ^ 7 * (4 - Z T v) - 39710 / 10 ^ 7 * ((dv T v : ℝ) / 2)
          else 0 := by
    intro v hv
    have h1 := covered_iff.1 (Finset.mem_filter.1 hv).2
    have h2 := hF v
    split_ifs with hs
    · have := cost_unequal hx hT hL (le_antisymm h2 (shared_iff.1 hs)); linarith
    · rw [shared_iff] at hs
      have := cost_private hx hT hL (x := x) (v := v) (by omega); linarith
  have h2 := h.trans (Finset.sum_le_sum key)
  have sub : (Finset.univ.filter (Covered T)).filter (Shared T) = Finset.univ.filter (Shared T) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hs => covered_iff.2 (by have := shared_iff.1 hs; omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have s1 : (∑ v with Covered T v, ((ext G T v).card : ℝ)) = 2 * numExtra G T := by
    exact_mod_cast sum_ext (G := G) (T := T)
  have s2 : (∑ v with Shared T v, (Z T v : ℝ)) = 2 * numPairs T := by
    exact_mod_cast sum_Z (T := T)
  have s3 : (2 * imbalance T : ℝ) ≤ ∑ v with Shared T v, (dv T v : ℝ) := by
    exact_mod_cast sum_dv (T := T)
  rw [s1, s2] at h2
  have : (10 ^ 7 + 39710 * imbalance T : ℝ) ≤
      311048 * numExtra G T + 231628 * numPairs T + 158840 * numShared T := by
    unfold numShared; linarith
  exact_mod_cast this

end EndpointCaps
