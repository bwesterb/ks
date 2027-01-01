import ActivatedGaps.Select

/-!
# The measures in one row
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange ThreeSquares ActivePairs TwoSidedRepairs IndividualDescents
open Cutting hiding base_orth
open NineRequired hiding arc arc_meas arc_vol arc_inter pt

namespace ActivatedGaps

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)} {dir pole : E → UnitAddCircle} {p θ : ℝ} {w : ℝ → ℝ}

theorem cmiss_sub (t : Finset V) (h : V) (up : Bool) : ∃ Z : Set UnitAddCircle, Z.Finite ∧
    cmiss x v dir p θ w t ⊆ (cgap x v dir pole p θ w t h up ∪ cgap x v dir pole p θ w t h (!up)) ∪ Z := by
  obtain ⟨Z, z1, z2⟩ := miss_sub (x := x) dir pole p (rw' x v p θ w) t h up
  refine ⟨Z, z1, ?_⟩
  rintro y ⟨y1, y2⟩
  rcases z2 y1 with (k | k) | k
  exacts [Or.inl (Or.inl ⟨k, y2⟩), Or.inl (Or.inr ⟨k, y2⟩), Or.inr k]

open Classical in
/-- **One row.** -/
theorem row_bound (F : Fam x v T) (hd : Dirs x v dir pole) (hq : Quarter x v pole) (R : Row p θ w 0) (mo : Monotone w) (q : p ≤ 4 * w 1)
    (hz : ∀ c, 0 < c → c ≤ θ → w c = 0) (ap : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → 0 < w c → 0 < w d → w c + w d ≤ p * D c d)
    (hov : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ovt p w c d = 0) {M : Finset (Finset V)} {u h : Finset V → V}
    {up : Finset V → Bool} (HM : Mends x v (sds x v T) M u h up) (h5 : M.card ≤ 5) :
    p ≤ ∑ t ∈ untouched x v T, p * volume.real (miss x dir p (w0 x v w) t) +
      p * volume.real (⋃ t ∈ (sds x v T \ M).filter fun t => ¬Crowded x v T t, Bad x v T dir p θ w t) +
      ∑ t ∈ (sds x v T \ M).filter (Crowded x v T), p * volume.real (cmiss x v dir p θ w t) +
      ∑ t ∈ M, p * volume.real (cgap x v dir pole p θ w t (h t) (!up t)) + ∑ t ∈ wings v T, p * volume.real (both x v T dir p w t) := by
  have hx := F.rays
  have hp := R.p_pos
  have hW : 0 < w 1 := by linarith
  let fr := fun t => cgap x v dir pole p θ w t (h t) (up t)
  let bk := fun t => cgap x v dir pole p θ w t (h t) (!up t)
  obtain ⟨c, hc⟩ := mcolour F HM hd
  let K : Finset (Finset V × Finset V) := (M ×ˢ M).filter fun k => ⟪x (u k.1), x (u k.2)⟫_ℝ = 0 ∧ c k.1 ∧ ¬c k.2
  have hK : ∀ k, k ∈ K ↔ (k.1 ∈ M ∧ k.2 ∈ M) ∧ ⟪x (u k.1), x (u k.2)⟫_ℝ = 0 ∧ c k.1 ∧ ¬c k.2 := fun k => by
    rw [Finset.mem_filter, Finset.mem_product]
  let Q : Finset V := T.biUnion id
  have hQ : ∀ t ∈ T, ∀ a ∈ t, a ∈ Q := fun t ht a ha => Finset.mem_biUnion.2 ⟨t, ht, ha⟩
  choose Zm z1 z2 using fun t => cmiss_sub (x := x) (v := v) (dir := dir) (pole := pole) (p := p) (θ := θ) (w := w) t (h t) (up t)
  let Z1 : Set UnitAddCircle := ⋃ t ∈ M, Zm t
  let Z2 : Set UnitAddCircle := ⋃ q ∈ Q ×ˢ Q, {y | (¬Flat x v q.1 ∧ ¬Flat x v q.2 ∧ ⟪x q.1, x q.2⟫_ℝ = 0) ∧
    y ∈ A1 x v dir p θ w q.1 ∩ A1 x v dir p θ w q.2}
  let Z3 : Set UnitAddCircle := ⋃ q ∈ M ×ˢ Q, {y | (q.1 ∈ M ∧ ¬Flat x v q.2 ∧ ⟪x (u q.1), x q.2⟫_ℝ = 0 ∧ Side x v (h q.1) (!up q.1) q.2) ∧
    y ∈ gap x dir pole p (rw' x v p θ w) q.1 (h q.1) (up q.1) ∩ A1 x v dir p θ w q.2}
  have nZ : volume.real (Z1 ∪ Z2 ∪ Z3) = 0 := by
    refine null_union (null_union (null_biUnion _ fun t _ => ?_) (null_biUnion _ fun q _ => null_if fun k => ?_))
      (null_biUnion _ fun q _ => null_if fun k => ?_)
    · rw [measureReal_def, (z1 t).measure_zero]; rfl
    · exact null_arcs R hov hx hd k.1 k.2.1 k.2.2
    · obtain ⟨a, W⟩ := mtrio F HM k.1
      exact null_gap R ap hx hd W k.2.2.1 k.2.1 k.2.2.2
  have cov : (univ : Set UnitAddCircle) ⊆ (((⋃ t ∈ untouched x v T, miss x dir p (w0 x v w) t) ∪
      ⋃ t ∈ (sds x v T \ M).filter fun t => ¬Crowded x v T t, Bad x v T dir p θ w t) ∪
      ⋃ t ∈ (sds x v T \ M).filter (Crowded x v T), cmiss x v dir p θ w t) ∪
      ((⋃ t ∈ M, bk t) ∪ ⋃ k ∈ K, fr k.1 ∩ fr k.2) ∪ (⋃ t ∈ wings v T, both x v T dir p w t) ∪ (Z1 ∪ Z2 ∪ Z3) := by
    intro y _
    rcases cover F hd hq R mo q hz HM y with ⟨t, ht, k⟩ | ⟨t, ht, tM, cr, k⟩ | ⟨t, ht, tM, cr, k⟩ | ⟨t, ht, k1, k2⟩ | ⟨t, ht, s, hs, o, k⟩ |
      ⟨t, ht, a, ha, s, hs, b, hb, fa, fb, o, k⟩ | ⟨t, ht, s, hs, b, hb, fb, o, S, k⟩ | ⟨t, ht, k⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨t, ht, k⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨ht, tM⟩, cr⟩, k⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨ht, tM⟩, cr⟩, k⟩))))
    · rcases z2 t k1 with (k3 | k3) | k3
      · exact absurd k3 k2
      · exact Or.inl (Or.inl (Or.inr (Or.inl (mem_iUnion₂.2 ⟨t, ht, k3⟩))))
      · exact Or.inr (Or.inl (Or.inl (mem_iUnion₂.2 ⟨t, ht, k3⟩)))
    · refine Or.inl (Or.inl (Or.inr (Or.inr ?_)))
      have e := hc t ht s hs o
      by_cases ct : c t
      · exact mem_iUnion₂.2 ⟨(t, s), (hK _).2 ⟨⟨ht, hs⟩, o, ct, e.1 ct⟩, k⟩
      · exact mem_iUnion₂.2 ⟨(s, t), (hK _).2 ⟨⟨hs, ht⟩, osymm o, by tauto, ct⟩, k.symm⟩
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨(a, b), Finset.mem_product.2 ⟨hQ t ht a ha, hQ s hs b hb⟩, ⟨fa, fb, o⟩, k⟩)))
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨(t, b), Finset.mem_product.2 ⟨ht, hQ s hs b hb⟩, ⟨ht, fb, o, S⟩, k.1.1, k.2⟩))
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨t, ht, k⟩))
  -- the blocked gaps pay for the clashes of repairs
  have thin := union_add_inter (M := M) (S := bk) (fun t _ => cgap_meas _ _ _) (K := K) (f := Prod.fst) (g := Prod.snd) (fun k hk => ((hK k).1 hk).1.1)
    (fun k hk => ((hK k).1 hk).1.2) fun S hS hn => by
      have c2 := Finset.card_filter_add_card_filter_not (s := S) c
      have c3 := (Finset.card_le_card hS).trans h5
      have c4 := hn.card_pos
      have four : ∀ a ∈ M, ∀ a' ∈ M, a ≠ a' → ∀ b ∈ M, ∀ b' ∈ M, ⟪x (u a), x (u b)⟫_ℝ = 0 → ⟪x (u a'), x (u b)⟫_ℝ = 0 →
          ⟪x (u a), x (u b')⟫_ℝ = 0 → ⟪x (u a'), x (u b')⟫_ℝ = 0 → b = b' := by
        intro a ha a' ha' n b hb b' hb' o1 o2 o3 o4
        by_contra n'
        exact BowTies.no_ring_of_four (bowRays hx) (a := u a) (b := u b) (c := u a') (d := u b') (fun e => n (minj F HM ha ha' e))
          (fun e => n' (minj F HM hb hb' e)) o1 (osymm o2) o4 (osymm o3)
      by_cases s2 : (S.filter c).card ≤ 2
      · refine (small_forest (A := S.filter c) (B := S.filter fun t => ¬c t) (fun k hk => ?_) s2 (by omega) ?_).trans c2.le
        · obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.1 hk
          obtain ⟨-, -, k4, k5⟩ := (hK k).1 k1
          exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨k2, k4⟩, Finset.mem_filter.2 ⟨k3, k5⟩⟩
        · intro a _ a' _ n b b' k1 k2 k3 k4
          have k1 := (hK _).1 (Finset.mem_filter.1 k1).1
          have k2 := (hK _).1 (Finset.mem_filter.1 k2).1
          have k3 := (hK _).1 (Finset.mem_filter.1 k3).1
          have k4 := (hK _).1 (Finset.mem_filter.1 k4).1
          exact four a k1.1.1 a' k2.1.1 n b k1.1.2 b' k3.1.2 k1.2.1 k2.2.1 k3.2.1 k4.2.1
      · let K' := (K.filter fun k => k.1 ∈ S ∧ k.2 ∈ S).image Prod.swap
        have e : K'.card = (K.filter fun k => k.1 ∈ S ∧ k.2 ∈ S).card := Finset.card_image_of_injective _ Prod.swap_injective
        have mem : ∀ a b, (a, b) ∈ K' → (b, a) ∈ K ∧ b ∈ S ∧ a ∈ S := fun a b hk => by
          obtain ⟨⟨a1, b1⟩, kk, e⟩ := Finset.mem_image.1 hk
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨(Finset.mem_filter.1 kk).1, (Finset.mem_filter.1 kk).2.1, (Finset.mem_filter.1 kk).2.2⟩
        rw [← e]
        refine (small_forest (A := S.filter fun t => ¬c t) (B := S.filter c) (K := K') (fun k hk => ?_) (by omega) (by omega) ?_).trans (by omega)
        · obtain ⟨a, b⟩ := k
          obtain ⟨k1, k2, k3⟩ := mem a b hk
          obtain ⟨-, -, k4, k5⟩ := (hK _).1 k1
          exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨k3, k5⟩, Finset.mem_filter.2 ⟨k2, k4⟩⟩
        · intro a _ a' _ n b b' k1 k2 k3 k4
          have k1 := (hK _).1 (mem _ _ k1).1
          have k2 := (hK _).1 (mem _ _ k2).1
          have k3 := (hK _).1 (mem _ _ k3).1
          have k4 := (hK _).1 (mem _ _ k4).1
          exact four a k1.1.2 a' k2.1.2 n b k1.1.1 b' k3.1.1 (osymm k1.2.1) (osymm k2.2.1) (osymm k3.2.1) (osymm k4.2.1)
  have fb : ∀ k ∈ K, volume.real (fr k.1 ∩ fr k.2) ≤ volume.real (bk k.1 ∩ bk k.2) := by
    intro k hk
    obtain ⟨⟨k1, k2⟩, o, -⟩ := (hK k).1 hk
    obtain ⟨a, W⟩ := mtrio F HM k1
    obtain ⟨b, S⟩ := mtrio F HM k2
    exact free_blocked' R mo hW hx hd W S (up := up k.1) (up' := up k.2) o (mside F HM k1 (mnotMem F HM k1 k2 o) (HM.actu _ k2) o)
      (mside F HM k2 (mnotMem F HM k2 k1 (osymm o)) (HM.actu _ k1) (osymm o))
  have c1 := (vol_mono cov).trans (vol_union _ _)
  rw [nZ, add_zero, vol_univ] at c1
  have bU : ∀ {α : Type} (s : Finset α) (f : α → Set UnitAddCircle), volume.real (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, volume.real (f a) :=
    fun s f => measureReal_biUnion_finset_le s f
  have c2 := c1.trans (vol_union _ _)
  have c3 := vol_union (((⋃ t ∈ untouched x v T, miss x dir p (w0 x v w) t) ∪
      ⋃ t ∈ (sds x v T \ M).filter fun t => ¬Crowded x v T t, Bad x v T dir p θ w t) ∪
      ⋃ t ∈ (sds x v T \ M).filter (Crowded x v T), cmiss x v dir p θ w t) ((⋃ t ∈ M, bk t) ∪ ⋃ k ∈ K, fr k.1 ∩ fr k.2)
  have c4 := vol_union ((⋃ t ∈ untouched x v T, miss x dir p (w0 x v w) t) ∪
      ⋃ t ∈ (sds x v T \ M).filter fun t => ¬Crowded x v T t, Bad x v T dir p θ w t) (⋃ t ∈ (sds x v T \ M).filter (Crowded x v T), cmiss x v dir p θ w t)
  have c5 := vol_union (⋃ t ∈ untouched x v T, miss x dir p (w0 x v w) t) (⋃ t ∈ (sds x v T \ M).filter fun t => ¬Crowded x v T t, Bad x v T dir p θ w t)
  have c6 := vol_union (⋃ t ∈ M, bk t) (⋃ k ∈ K, fr k.1 ∩ fr k.2)
  have d1 := bU (untouched x v T) fun t => miss x dir p (w0 x v w) t
  have d2 := bU ((sds x v T \ M).filter (Crowded x v T)) fun t => cmiss x v dir p θ w t
  have d3 := bU K fun k => fr k.1 ∩ fr k.2
  have d4 := bU (wings v T) fun t => both x v T dir p w t
  have d5 := Finset.sum_le_sum fb
  have tot : 1 ≤ ∑ t ∈ untouched x v T, volume.real (miss x dir p (w0 x v w) t) +
      volume.real (⋃ t ∈ (sds x v T \ M).filter fun t => ¬Crowded x v T t, Bad x v T dir p θ w t) +
      ∑ t ∈ (sds x v T \ M).filter (Crowded x v T), volume.real (cmiss x v dir p θ w t) +
      ∑ t ∈ M, volume.real (bk t) + ∑ t ∈ wings v T, volume.real (both x v T dir p w t) := by linarith
  have := mul_le_mul_of_nonneg_left tot hp.le
  rw [mul_one] at this
  simp only [← Finset.mul_sum]
  linarith

/-! ### Height drops at one horizontal -/

open Classical in
/-- **Nested intervals**: all sides of `Q`, at one horizontal `h`, need attention at most as long as the widths grow over the height drops at
two of their options, one in each direction. -/
theorem bad_label (F : Fam x v T) (hd : Dirs x v dir pole) {h : V} {Q : Finset (Finset V)} (hQ : Q ⊆ sds x v T) (ne : Q.Nonempty)
    (hh : ∀ t ∈ Q, h ∈ t) (fh : Flat x v h) : ∃ t₁ ∈ Q, ∃ u₁ ∈ t₁, ∃ t₂ ∈ Q, ∃ u₂ ∈ t₂, ¬Flat x v u₁ ∧ ¬Flat x v u₂ ∧ ¬Aligned x v u₁ u₂ ∧
      ∀ {p θ : ℝ} {w : ℝ → ℝ}, Row p θ w 0 → (∀ c, 0 < c → c ≤ θ → w c = 0) → Monotone w →
        p * volume.real (⋃ t ∈ Q, Bad x v T dir p θ w t) ≤
          (w (cosSq (x v) (x u₁) + drop x v T t₁ u₁) - w (cosSq (x v) (x u₁))) + (w (cosSq (x v) (x u₂) + drop x v T t₂ u₂) - w (cosSq (x v) (x u₂))) := by
  have hx := F.rays
  obtain ⟨t₀, ht₀⟩ := ne
  obtain ⟨a, b, h', W⟩ := F.exists_side (hQ ht₀)
  have vt := fun t (ht : t ∈ Q) => (F.good t (hQ ht)).2
  have tb := fun t (ht : t ∈ Q) => (F.good t (hQ ht)).1
  obtain rfl := flat_uniq hx (tb t₀ ht₀) (vt t₀ ht₀) (hh t₀ ht₀) W.memh fh W.h0
  have hne := fun t (ht : t ∈ Q) {o : V} (ho : o ∈ t) => (fun e => vt t ht (e ▸ ho) : o ≠ v)
  have ho := fun t (ht : t ∈ Q) {o : V} (ho : o ∈ t) (fo : ¬Flat x v o) => base_orth (tb t ht) (hh t ht) ho fun e => fo (e ▸ fh)
  have dn := dir_ne hx hd W
  -- in each of the two directions the lowest option
  have low : ∀ o ∈ t₀, ¬Flat x v o → ∃ q : Finset V × V, (q.1 ∈ Q ∧ q.2 ∈ q.1 ∧ ¬Flat x v q.2 ∧ dir (x q.2) = dir (x o)) ∧
      ∀ t ∈ Q, ∀ z ∈ t, ¬Flat x v z → dir (x z) = dir (x o) → cosSq (x v) (x q.2) ≤ cosSq (x v) (x z) := by
    intro o o1 o2
    let S := (Q ×ˢ Q.biUnion id).filter fun q => q.2 ∈ q.1 ∧ ¬Flat x v q.2 ∧ dir (x q.2) = dir (x o)
    have hS : ∀ q, q ∈ S ↔ q.1 ∈ Q ∧ q.2 ∈ q.1 ∧ ¬Flat x v q.2 ∧ dir (x q.2) = dir (x o) := fun q => by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, id]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, q.1, h.1, h.2.1⟩, h.2⟩⟩
    obtain ⟨q, q1, q2⟩ := S.exists_min_image (fun q => cosSq (x v) (x q.2)) ⟨(t₀, o), (hS _).2 ⟨ht₀, o1, o2, rfl⟩⟩
    exact ⟨q, (hS q).1 q1, fun t ht z hz fz e => q2 (t, z) ((hS _).2 ⟨ht, hz, fz, e⟩)⟩
  obtain ⟨⟨t₁, u₁⟩, ⟨q1, q2, q3, q4⟩, m1⟩ := low a W.memu W.actu
  obtain ⟨⟨t₂, u₂⟩, ⟨r1, r2, r3, r4⟩, m2⟩ := low b W.memw W.actw
  dsimp only at q1 q2 q3 q4 m1 r1 r2 r3 r4 m2
  have two : ∀ y, y ≠ v → ⟪x h, x y⟫_ℝ = 0 → dir (x y) = dir (x u₁) ∨ dir (x y) = dir (x u₂) := fun y ny o => by
    rw [q4, r4]; exact dir_or hx hd W ny o
  refine ⟨t₁, q1, u₁, q2, t₂, r1, u₂, r2, q3, r3, fun al => ?_, ?_⟩
  · obtain ⟨c, C⟩ := exists_trio hx (tb t₁ q1) (vt t₁ q1) q2 (hh t₁ q1) q3 fh
    have := (aligned_iff hx hd C (vt t₁ q1) (hne t₂ r1 r2) r3 (ho t₂ r1 r2 r3)).1 al
    rw [q4, r4] at this; exact dn this
  intro p θ w R hz mo
  have hp := R.p_pos
  let big := fun t u => ActivePairs.arc x dir p (w (cosSq (x v) (x u) + drop x v T t u)) u
  let small := fun u => ActivePairs.arc x dir p (w (cosSq (x v) (x u))) u
  have mono : ∀ t u, small u ⊆ big t u := fun t u => arc_mono dir hp (mo (by linarith [drop_nonneg (x := x) (v := v) (T := T) t u])) u
  have cong : ∀ {c : ℝ} {a b : V}, dir (x a) = dir (x b) → ActivePairs.arc x dir p c a = ActivePairs.arc x dir p c b := fun e => by
    unfold ActivePairs.arc; rw [e]
  have sub : (⋃ t ∈ Q, Bad x v T dir p θ w t) ⊆ (big t₁ u₁ \ small u₁) ∪ (big t₂ u₂ \ small u₂) := by
    intro y hy
    obtain ⟨t, ht, ym, k, hk, fk, c, cn, hc, yc⟩ := mem_iUnion₂.1 hy
    obtain rfl := flat_uniq hx (tb t ht) (vt t ht) hk (hh t ht) fk fh
    have fc := anchor_active cn
    have cv := anchor_ne hx F cn
    have key : ∀ t' ∈ Q, ∀ o ∈ t', ¬Flat x v o → dir (x c) = dir (x o) →
        (∀ z ∈ t, ¬Flat x v z → dir (x z) = dir (x o) → cosSq (x v) (x o) ≤ cosSq (x v) (x z)) → y ∈ big t' o \ small o := by
      intro t' ht' o o1 o2 e mi
      obtain ⟨z, zt, fz, ez⟩ : ∃ z ∈ t, ¬Flat x v z ∧ dir (x z) = dir (x o) := by
        obtain ⟨a', b', k', W'⟩ := F.exists_side (hQ ht)
        obtain rfl := flat_uniq hx (tb t ht) (vt t ht) (hh t ht) W'.memh fh W'.h0
        rcases dir_or hx hd W' (hne t' ht' o1) (ho t' ht' o1 o2) with e' | e'
        exacts [⟨a', W'.memu, W'.actu, e'.symm⟩, ⟨b', W'.memw, W'.actw, e'.symm⟩]
      have n1 : y ∉ small o := by
        intro k
        refine ym (mem_iUnion₂.2 ⟨z, zt, ?_⟩)
        rw [cong ez]
        refine arc_mono dir hp ((mo (mi z zt fz ez)).trans ?_) o k
        have := w0_le (x := x) (v := v) R hz z
        unfold w0 at this
        rwa [ite_eq_left (height_pos hx fz)] at this
      have ya' : y ∈ ActivePairs.arc x dir p (w (cosSq (x v) (x c))) o := by
        unfold A0 w0 at yc
        rw [ite_eq_left (height_pos hx fc), cong e] at yc; exact yc
      have lt : cosSq (x v) (x o) < cosSq (x v) (x c) := by
        by_contra k
        exact n1 (arc_mono dir hp (mo (not_lt.1 k)) o ya')
      have tr : c ∈ triggers x v T t' o := by
        refine Finset.mem_filter.2 ⟨cn, fun l hl fl => ?_, aligned_of_dir hx hd o2 (hne t' ht' o1) fc cv e, lt⟩
        rw [flat_uniq hx (tb t' ht') (vt t' ht') hl (hh t' ht') fl fh]; exact hc
      exact ⟨arc_mono dir hp (mo (by linarith [le_drop tr])) o ya', n1⟩
    rcases two c cv hc with e | e
    · exact Or.inl (key t₁ q1 u₁ q2 q3 e fun z hz fz ez => m1 t ht z hz fz (ez.trans q4))
    · exact Or.inr (key t₂ r1 u₂ r2 r3 e fun z hz fz ez => m2 t ht z hz fz (ez.trans r4))
  have one : ∀ t u, p * volume.real (big t u \ small u) = w (cosSq (x v) (x u) + drop x v T t u) - w (cosSq (x v) (x u)) := fun t u => by
    rw [measureReal_sdiff (mono t u) (ActivePairs.arc_meas dir p _ u), mul_sub, ActivePairs.arc_vol dir hp (R.w_nonneg _) (R.w_le _),
      ActivePairs.arc_vol dir hp (R.w_nonneg _) (R.w_le _)]
  refine (mul_le_mul_of_nonneg_left ((vol_mono sub).trans (vol_union _ _)) hp.le).trans ?_
  rw [mul_add, one, one]

/-! ### Both horizontals of a triple through `v` -/

theorem le_top {h a : V} (ha : a ∈ anchors x v T) (o : ⟪x h, x a⟫_ℝ = 0) : cosSq (x v) (x a) ≤ top x v T h := by
  classical
  have := Finset.le_sup (f := fun y => (cosSq (x v) (x y)).toNNReal) (Finset.mem_filter.2 ⟨ha, o⟩ : a ∈ (anchors x v T).filter fun y => ⟪x h, x y⟫_ℝ = 0)
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 this)

/-- **Section 4**: two intervals of the line modulo a half turn with opposite centres. -/
theorem two_intervals {α β : ℝ} (h0 : 0 ≤ α) (h0' : 0 ≤ β) {Pl Pk : UnitAddCircle} (hP : ‖Pk - Pl‖ = 1 / 4) :
    volume.real {y : UnitAddCircle | |‖y - Pl‖ - 1 / 4| ≤ α ∧ |‖y - Pk‖ - 1 / 4| ≤ β} ≤ max 0 (4 * min α (1 / 4) + 4 * min β (1 / 4) - 1) := by
  let l := 1 / 4 - min α (1 / 4)
  let m := min β (1 / 4)
  have one : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have l0 : 0 ≤ l := by have := min_le_right α (1 / 4); simp only [l]; linarith
  have sub : {y : UnitAddCircle | |‖y - Pl‖ - 1 / 4| ≤ α ∧ |‖y - Pk‖ - 1 / 4| ≤ β} ⊆
      ((pt Pl 1 '' Icc l m) ∪ (pt Pl 1 '' Icc (-m) (-l))) ∪ ((pt Pl 1 '' Icc (1 / 2 - m) (1 / 2 - l)) ∪ (pt Pl 1 '' Icc (-(1 / 2 - l)) (-(1 / 2 - m)))) := by
    rintro y ⟨h1, h2⟩
    obtain ⟨r, hr, e, n⟩ := exists_pt one Pl y
    rw [n] at h1
    have hr' := abs_le.1 hr
    have hk : |r| ≤ β ∨ 1 / 2 - |r| ≤ β := by
      have h2' := abs_le.1 h2
      have := abs_nonneg r
      rcases quarter hP with e' | e' <;> rw [e, e', pt_sub, one_mul] at h2'
      · rcases le_or_gt (-(1 / 4)) r with c | c
        · rw [nrm (by rw [abs_le]; constructor <;> linarith)] at h2'
          rcases abs_cases r with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (r - 1 / 4) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [b] at h2' <;> rw [a] <;>
            first | (left; linarith) | (right; linarith)
        · rw [nrm' (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (show r - 1 / 4 < 0 by linarith)] at h2'
          rw [abs_of_neg (by linarith)]; right; linarith
      · rcases le_or_gt r (1 / 4) with c | c
        · rw [nrm (by rw [abs_le]; constructor <;> linarith)] at h2'
          rcases abs_cases r with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (r - -(1 / 4)) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [b] at h2' <;> rw [a] <;>
            first | (left; linarith) | (right; linarith)
        · rw [nrm' (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (show 0 < r - -(1 / 4) by linarith)] at h2'
          rw [abs_of_pos (by linarith)]; right; linarith
    have h1' := abs_le.1 h1
    have r0 := abs_nonneg r
    have low : |r| ≤ 1 / 4 → l ≤ |r| ∧ |r| ≤ m := fun c => by
      refine ⟨?_, le_min (hk.elim id fun k => by linarith) c⟩
      have : 1 / 4 - |r| ≤ min α (1 / 4) := le_min (by linarith) (by linarith)
      simp only [l]; linarith
    have high : 1 / 4 ≤ |r| → 1 / 2 - m ≤ |r| ∧ |r| ≤ 1 / 2 - l := fun c => by
      have a1 : 1 / 2 - |r| ≤ m := le_min (hk.elim (fun k => by linarith) id) (by linarith)
      have a2 : |r| - 1 / 4 ≤ min α (1 / 4) := le_min (by linarith) (by linarith)
      simp only [l]; exact ⟨by linarith, by linarith⟩
    rcases le_total |r| (1 / 4) with c | c
    · have := low c
      rcases abs_cases r with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at this
      · exact Or.inl (Or.inl ⟨r, this, e.symm⟩)
      · exact Or.inl (Or.inr ⟨r, ⟨by linarith [this.2], by linarith [this.1]⟩, e.symm⟩)
    · have := high c
      rcases abs_cases r with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at this
      · exact Or.inr (Or.inl ⟨r, this, e.symm⟩)
      · exact Or.inr (Or.inr ⟨r, ⟨by linarith [this.2], by linarith [this.1]⟩, e.symm⟩)
  have v1 := vol_le one (c := Pl) (le_refl (pt Pl 1 '' Icc l m))
  have v2 := vol_le one (c := Pl) (le_refl (pt Pl 1 '' Icc (-m) (-l)))
  have v3 := vol_le one (c := Pl) (le_refl (pt Pl 1 '' Icc (1 / 2 - m) (1 / 2 - l)))
  have v4 := vol_le one (c := Pl) (le_refl (pt Pl 1 '' Icc (-(1 / 2 - l)) (-(1 / 2 - m))))
  rw [show -l - -m = m - l by ring] at v2
  rw [show 1 / 2 - l - (1 / 2 - m) = m - l by ring] at v3
  rw [show -(1 / 2 - m) - -(1 / 2 - l) = m - l by ring] at v4
  have t := (vol_mono sub).trans ((vol_union _ _).trans (add_le_add (vol_union _ _) (vol_union _ _)))
  have e : 4 * max 0 (m - l) = max 0 (4 * min α (1 / 4) + 4 * min β (1 / 4) - 1) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), mul_zero]; congr 1; simp only [m, l]; ring
  rw [← e]; linarith

open Classical in
theorem both_row (F : Fam x v T) (hd : Dirs x v dir pole) (hq : Quarter x v pole) (R : Row p θ w 0) (mo : Monotone w) {t : Finset V}
    (ht : t ∈ wings v T) (hw : ∀ h ∈ t, Flat x v h → ∃ y ∈ anchors x v T, ⟪x h, x y⟫_ℝ = 0) :
    p * volume.real (both x v T dir p w t) ≤ max 0 (∑ h ∈ t.filter (Flat x v), min p (2 * w (top x v T h)) - p) := by
  have hx := F.rays
  have hp := R.p_pos
  obtain ⟨tT, vt⟩ := mem_wings.1 ht
  have tb := F.bases t tT
  obtain ⟨h, k, hk, e⟩ : ∃ h k, h ≠ k ∧ t.erase v = {h, k} := Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem vt, tb.card_eq])
  have h1 := Finset.mem_erase.1 (e ▸ Finset.mem_insert_self h {k} : h ∈ t.erase v)
  have k1 := Finset.mem_erase.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k) : k ∈ t.erase v)
  have fh : Flat x v h := base_orth tb vt h1.2 h1.1.symm
  have fk : Flat x v k := base_orth tb vt k1.2 k1.1.symm
  have f : t.filter (Flat x v) = {h, k} := by
    ext z; rw [Finset.mem_filter, ← e, Finset.mem_erase]
    constructor
    · rintro ⟨z1, z2⟩; exact ⟨fun e => not_flat_self hx (e ▸ z2 : Flat x v v), z1⟩
    · rintro ⟨z1, z2⟩; exact ⟨z2, base_orth tb vt z2 (Ne.symm z1)⟩
  have hP := hq (x k) (x h) (hx.ne_zero k) (hx.ne_zero h) fk fh (base_orth tb k1.2 h1.2 hk.symm)
  have near1 : ∀ l, Flat x v l → ∀ y, Act x v T dir p w y l → |‖y - pole (x l)‖ - 1 / 4| ≤ w (top x v T l) / (2 * p) := by
    rintro l fl y ⟨a, an, o, ya⟩
    have q1 := (hd.side (x l) (x a) (hx.ne_zero l) fl (hx.ne_zero a) (height_lt hx (anchor_ne hx F an))).2.2 o
    have ya' : ‖y - dir (x a)‖ ≤ w (top x v T l) / (2 * p) := by
      unfold A0 w0 at ya
      rw [ite_eq_left (height_pos hx (anchor_active an))] at ya
      unfold ActivePairs.arc at ya
      split_ifs at ya with c
      · rw [mem_closedBall, dist_eq_norm] at ya
        exact ya.trans (div_le_div_of_nonneg_right (mo (le_top an o)) (by linarith))
      · exact absurd ya (notMem_empty _)
    have := abs_norm_sub_norm_le (y - pole (x l)) (dir (x a) - pole (x l))
    rw [sub_sub_sub_cancel_right, q1] at this
    exact this.trans ya'
  have sub : both x v T dir p w t ⊆ {y : UnitAddCircle | |‖y - pole (x h)‖ - 1 / 4| ≤ w (top x v T h) / (2 * p) ∧
      |‖y - pole (x k)‖ - 1 / 4| ≤ w (top x v T k) / (2 * p)} := fun y hy => ⟨near1 h fh y (hy h h1.2 fh), near1 k fk y (hy k k1.2 fk)⟩
  have P := fun c => div_nonneg (R.w_nonneg c) (show 0 ≤ 2 * p by linarith)
  have b := mul_le_mul_of_nonneg_left ((vol_mono sub).trans (two_intervals (P _) (P _) hP)) hp.le
  refine b.trans (le_of_eq ?_)
  rw [f, Finset.sum_pair hk, mul_max_of_nonneg _ _ hp.le, mul_zero]
  have m : ∀ c, p * (4 * min (w c / (2 * p)) (1 / 4)) = min p (2 * w c) := fun c => by
    rw [← mul_assoc, mul_min_of_nonneg _ _ (by linarith), min_comm]; congr 1 <;> field_simp <;> ring
  rw [mul_sub, mul_add, m, m, mul_one]

end ActivatedGaps
