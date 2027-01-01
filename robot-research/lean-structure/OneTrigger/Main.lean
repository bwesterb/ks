import OneTrigger.Geo
import IndividualDescents.Main

/-!
# One trigger for the four blockers (101zl section 3)
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange Cutting ThreeSquares ActivePairs TwoSidedRepairs IndividualDescents
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace OneTrigger

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)} {dir pole : E → UnitAddCircle} {p θ : ℝ} {w : ℝ → ℝ}

open Classical in
/-- The anchors perpendicular to `h` that are (`ok`) or are not (`¬ok`) admissible for `S`. -/
noncomputable def An (x : V → E) (v : V) (T : Finset (Finset V)) (S : Finset V) (h : V) (ok : Bool) : Finset V :=
  (anchors x v T).filter fun a => ⟪x h, x a⟫_ℝ = 0 ∧ (Admissible x v T S a ↔ ok = true)

theorem mem_An {S : Finset V} {h a : V} {ok : Bool} :
    a ∈ An x v T S h ok ↔ a ∈ anchors x v T ∧ ⟪x h, x a⟫_ℝ = 0 ∧ (Admissible x v T S a ↔ ok = true) := by classical exact Finset.mem_filter

/-- `S` is missed, and only admissible triggers are selected (at least one). -/
def Good (x : V → E) (v : V) (T : Finset (Finset V)) (dir : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (S : Finset V) (h : V) : Set UnitAddCircle :=
  miss x dir p (rw' x v p θ w) S ∩ ((⋃ a ∈ An x v T S h true, A0 x v dir p w a) \ ⋃ a ∈ An x v T S h false, A0 x v dir p w a)

open Classical in
/-- `S` is missed, and `a` is the first selected trigger that is not admissible. -/
def First (x : V → E) (v : V) (T : Finset (Finset V)) (dir : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (S : Finset V) (h : V) (idx : V → ℕ) (a : V) :
    Set UnitAddCircle :=
  miss x dir p (rw' x v p θ w) S ∩ (A0 x v dir p w a \ ⋃ b ∈ (An x v T S h false).filter fun b => idx b < idx a, A0 x v dir p w b)

/-- A free flank for each trigger that is not admissible. -/
def Flank (x : V → E) (v : V) (T : Finset (Finset V)) (S : Finset V) (h : V) (o : V → V) (up : V → Bool) : Prop :=
  ∀ a ∈ An x v T S h false, o a ∈ S ∧ ¬Flat x v (o a) ∧
    ∀ z, z ≠ v → ¬Flat x v z → ⟪x (o a), x z⟫_ℝ = 0 → Side x v h (up a) z → ¬Allowed x v T a z

theorem exists_flank (F : Family x v T) {S : Finset V} (hS : S ∈ T) {h : V} (hh : h ∈ S) (fh : Flat x v h) : ∃ o up, Flank x v T S h o up := by
  classical
  have : ∀ a, ∃ (o : V) (up : Bool), a ∈ An x v T S h false → o ∈ S ∧ ¬Flat x v o ∧
      ∀ z, z ≠ v → ¬Flat x v z → ⟪x o, x z⟫_ℝ = 0 → Side x v h up z → ¬Allowed x v T a z := by
    intro a
    by_cases ha : a ∈ An x v T S h false
    · have n : ¬Admissible x v T S a := fun k => by simpa using (mem_An.1 ha).2.2.1 k
      unfold Admissible at n
      push Not at n
      obtain ⟨u, hu, fu, k, hk, fk, up, H⟩ := n
      obtain rfl := F.flat_uniq hS hk hh fk fh
      exact ⟨u, up, fun _ => ⟨hu, fu, H⟩⟩
    · exact ⟨a, true, fun k => absurd k ha⟩
  choose o up H using this
  exact ⟨o, up, H⟩

/-- **The selection**, when only `S` is repaired. -/
theorem cover1 (F : Family x v T) (R : Row p θ w 0) (hz : ∀ c, 0 < c → c ≤ θ → w c = 0) {S : Finset V} (hS : S ∈ T) {h : V} (hh : h ∈ S)
    (fh : Flat x v h) {o : V → V} {up : V → Bool} (HF : Flank x v T S h o up) {idx : V → ℕ}
    (inj : InjOn idx (anchors x v T : Set V)) (y : UnitAddCircle) :
    (∃ t ∈ untouched x v T, y ∈ miss x dir p (w0 x v w) t) ∨ (∃ t ∈ sides x v T, t ≠ S ∧ y ∈ Bad x v T dir p θ w t) ∨
      y ∈ Good x v T dir p θ w S h ∨
      (∃ a ∈ An x v T S h false, y ∈ First x v T dir p θ w S h idx a \ gap x dir pole p (rw' x v p θ w) S h (up a)) ∨
      (∃ t ∈ T, ∃ a ∈ t, ∃ s ∈ T, ∃ b ∈ s, ¬Flat x v a ∧ ¬Flat x v b ∧ ¬Pos x v a b ∧ y ∈ A1 x v dir p θ w a ∩ A1 x v dir p θ w b) ∨
      (∃ a ∈ An x v T S h false, ∃ s ∈ T, ∃ b ∈ s, ¬Flat x v b ∧ ⟪x (o a), x b⟫_ℝ = 0 ∧ Side x v h (!up a) b ∧
        y ∈ gap x dir pole p (rw' x v p θ w) S h (up a) ∩ A1 x v dir p θ w b) := by
  classical
  by_contra no
  push Not at no
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := no
  have hx := F.rays
  have sy : ∀ a b : V, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun a b h => by rw [real_inner_comm]; exact h
  have hit : ∀ {ω : V → ℝ} {t : Finset V}, y ∉ miss x dir p ω t → ∃ a ∈ t, y ∈ ActivePairs.arc x dir p (ω a) a := by
    intro ω t h
    simpa [miss] using h
  have pos : ∀ {a b : V}, (∃ t ∈ T, a ∈ t) → (∃ t ∈ T, b ∈ t) → ¬Flat x v a → ¬Flat x v b → y ∈ A1 x v dir p θ w a → y ∈ A1 x v dir p θ w b →
      Pos x v a b := by
    rintro a b ⟨t, ht, at'⟩ ⟨s, hs, bs⟩ fa fb ya yb
    by_contra k
    exact n5 t ht a at' s hs b bs fa fb k ⟨ya, yb⟩
  have anT : ∀ {a}, a ∈ anchors x v T → ∃ t ∈ T, a ∈ t := fun h => by
    obtain ⟨t, h1, -, h2⟩ := mem_anchors.1 h; exact ⟨t, h1, h2⟩
  have posAB : ∀ {a b : V}, Pos x v a b → ⟪x a, x b⟫_ℝ ≠ 0 := fun h e => by unfold Pos at h; rw [e, mul_zero] at h; exact lt_irrefl _ h
  let K : V → Prop := Act x v T dir p w y
  -- the repaired option, if `S` needs attention
  let Rp : V → Prop := fun u => ∃ a ∈ An x v T S h false, u = o a ∧ y ∈ First x v T dir p θ w S h idx a ∧ y ∈ gap x dir pole p (rw' x v p θ w) S h (up a)
  let P : V → Prop := fun a => ¬Flat x v a ∧ (∃ t ∈ T, a ∈ t) ∧ (∀ k, Flat x v k → ⟪x k, x a⟫_ℝ = 0 → K k) ∧ (y ∈ A1 x v dir p θ w a ∨ Rp a)
  have optP : ∀ t ∈ T, ∀ k ∈ t, Flat x v k → K k → ∀ a ∈ t, ¬Flat x v a → ∀ l, Flat x v l → ⟪x l, x a⟫_ℝ = 0 → K l := by
    intro t ht k hk fk Kk a ha fa l fl o
    have : l = k := foot hx fl fk o (IndividualDescents.base_orth (F.bases t ht) hk ha fun e => fa (e ▸ fk)) fun e => F.v_notMem ht (e ▸ ha)
    exact this ▸ Kk
  refine F.noZero ⟨{a | (Flat x v a ∧ ¬K a) ∨ P a}, ?_, ?_, ?_⟩
  · rintro (⟨h1, -⟩ | ⟨-, ⟨t, ht, h1⟩, -⟩)
    · exact not_flat_self hx h1
    · exact F.v_notMem ht h1
  · have PP : ∀ a b, P a → P b → ⟪x a, x b⟫_ℝ = 0 → y ∈ A1 x v dir p θ w b → Rp a → False := by
      rintro _ b - ⟨fb, ⟨s, hs, bs⟩, Kb, -⟩ ob yb ⟨a, ha, rfl, yF, yg⟩
      obtain ⟨oS, fo, HH⟩ := HF a ha
      by_cases bt : b ∈ S
      · exact yF.1 (mem_iUnion₂.2 ⟨b, bt, yb⟩)
      have bv : b ≠ v := fun e => F.v_notMem hs (e ▸ bs)
      rcases side_or hx (F.bases S hS) oS hh (fun e => fo (e ▸ fh)) bt fb ob (up a) with sd | sd
      swap
      · exact n6 a ha s hs b bs fb ob sd ⟨yg, yb⟩
      -- a blocker on the free side contradicts the choice of the flank
      obtain ⟨an, -, -⟩ := mem_An.1 ha
      have ya := A0_sub (dir := dir) R hz a yF.2.1
      have pb := pos (anT an) ⟨s, hs, bs⟩ (anchor_active an) fb ya yb
      refine HH b bv fb ob sd ⟨pb, ?_⟩
      by_cases ts : Touched x v s
      swap
      · exact Or.inl (mem_anchors.2 ⟨s, hs, ts, bs⟩)
      right
      obtain ⟨k, ks, fk⟩ := id ts
      obtain ⟨y', an', oy', yy'⟩ := Kb k fk (IndividualDescents.base_orth (F.bases s hs) ks bs fun e => fb (e ▸ fk))
      have yy := A0_sub (dir := dir) R hz y' yy'
      exact ⟨s, mem_sides.2 ⟨hs, ts⟩, bs, k, ks, fk, y', an', oy', pos (anT an) (anT an') (anchor_active an) (anchor_active an') ya yy,
        pos ⟨s, hs, bs⟩ (anT an') fb (anchor_active an') yb yy⟩
    rintro a (⟨fa, na⟩ | Pa) b (⟨fb, nb⟩ | Pb) nab ob
    · exact F.noPerp a b fa fb ob
    · exact na (Pb.2.2.1 a fa ob)
    · exact nb (Pa.2.2.1 b fb (sy _ _ ob))
    · rcases Pa.2.2.2 with ya | ya <;> rcases Pb.2.2.2 with yb | yb
      · exact posAB (pos Pa.2.1 Pb.2.1 Pa.1 Pb.1 ya yb) ob
      · exact PP b a Pb Pa (sy _ _ ob) ya yb
      · exact PP a b Pa Pb ob yb ya
      · -- both repaired: it is the same option
        obtain ⟨a', ha', rfl, yF, yg⟩ := ya
        obtain ⟨b', hb', rfl, yF', yg'⟩ := yb
        obtain ⟨n, l⟩ : ¬idx a' < idx b' ∧ ¬idx b' < idx a' := ⟨fun k => yF'.2.2 (mem_iUnion₂.2 ⟨a', Finset.mem_filter.2 ⟨ha', k⟩, yF.2.1⟩),
          fun k => yF.2.2 (mem_iUnion₂.2 ⟨b', Finset.mem_filter.2 ⟨hb', k⟩, yF'.2.1⟩)⟩
        obtain rfl := inj (mem_An.1 ha').1 (mem_An.1 hb').1 (le_antisymm (not_lt.1 l) (not_lt.1 n))
        exact hx.ne_zero _ (inner_self_eq_zero.1 ob)
  · intro t ht
    by_cases tt : Touched x v t
    swap
    · obtain ⟨a, ha, ya⟩ := hit (n1 t (mem_untouched.2 ⟨ht, tt⟩))
      have an : a ∈ anchors x v T := mem_anchors.2 ⟨t, ht, tt, ha⟩
      exact ⟨a, ha, Or.inr ⟨anchor_active an, ⟨t, ht, ha⟩, fun k _ o => ⟨a, an, o, ya⟩, Or.inl (A0_sub R hz a ya)⟩⟩
    obtain ⟨k, hk, fk⟩ := id tt
    by_cases Kk : K k
    swap
    · exact ⟨k, hk, Or.inl ⟨fk, Kk⟩⟩
    have opt := optP t ht k hk fk Kk
    by_cases ym : y ∈ miss x dir p (rw' x v p θ w) t
    swap
    · obtain ⟨a, ha, ya⟩ := hit ym
      have fa : ¬Flat x v a := fun f => by
        have : y ∈ A1 x v dir p θ w a := ya
        rw [A1_flat R hx f] at this; exact this
      exact ⟨a, ha, Or.inr ⟨fa, ⟨t, ht, ha⟩, opt a ha fa, Or.inl ya⟩⟩
    by_cases tS : t = S
    swap
    · exact absurd ⟨ym, k, hk, fk, Kk⟩ (n2 t (mem_sides.2 ⟨ht, tt⟩) tS)
    subst tS
    obtain rfl := F.flat_uniq ht hk hh fk fh
    obtain ⟨b, bn, ob, yb⟩ := Kk
    -- some selected trigger is not admissible; take the first
    have ne : ∃ n, ∃ a ∈ An x v T t k false, y ∈ A0 x v dir p w a ∧ idx a = n := by
      by_contra none
      push Not at none
      have hb : b ∈ An x v T t k true := by
        refine mem_An.2 ⟨bn, ob, iff_of_true ?_ rfl⟩
        by_contra nb
        exact none (idx b) b (mem_An.2 ⟨bn, ob, iff_of_false nb (by simp)⟩) yb rfl
      refine n3 ⟨ym, mem_iUnion₂.2 ⟨b, hb, yb⟩, fun h => ?_⟩
      obtain ⟨a, ha, ya⟩ := mem_iUnion₂.1 h
      exact none (idx a) a ha ya rfl
    obtain ⟨a, ha, ya, ia⟩ := Nat.find_spec ne
    have yF : y ∈ First x v T dir p θ w t k idx a := by
      refine ⟨ym, ya, fun h => ?_⟩
      obtain ⟨c, hc, yc⟩ := mem_iUnion₂.1 h
      obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
      exact Nat.find_min ne (ia ▸ c2) ⟨c, c1, yc, rfl⟩
    have yg : y ∈ gap x dir pole p (rw' x v p θ w) t k (up a) := by
      by_contra h; exact n4 a ha ⟨yF, h⟩
    obtain ⟨oS, fo, -⟩ := HF a ha
    exact ⟨o a, oS, Or.inr ⟨fo, ⟨t, ht, oS⟩, opt _ oS fo, Or.inr ⟨a, ha, rfl, yF, yg⟩⟩⟩

theorem A0_meas (a : V) : MeasurableSet (A0 x v dir p w a) := ActivePairs.arc_meas dir p _ a

/-- **The repaired side in one row.** -/
theorem half_cost (F : Family x v T) (hd : Dirs x v dir pole) {S : Finset V} (hS : S ∈ T) {h : V} (hh : h ∈ S) (fh : Flat x v h)
    (R : Row p θ w 0) (up : V → Bool) {idx : V → ℕ} (inj : InjOn idx (anchors x v T : Set V)) :
    volume.real (Good x v T dir p θ w S h) + ∑ a ∈ An x v T S h false, volume.real (First x v T dir p θ w S h idx a \
      gap x dir pole p (rw' x v p θ w) S h (up a)) ≤ (volume.real (Bad x v T dir p θ w S) + volume.real (Good x v T dir p θ w S h)) / 2 := by
  classical
  have hx := F.rays
  have sy : ∀ a b : V, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun a b h => by rw [real_inner_comm]; exact h
  have mF : ∀ a, MeasurableSet (First x v T dir p θ w S h idx a) := fun a =>
    (miss_meas _ S).inter ((A0_meas a).diff (Finset.measurableSet_biUnion _ fun b _ => A0_meas b))
  have mG : MeasurableSet (Good x v T dir p θ w S h) :=
    (miss_meas _ S).inter ((Finset.measurableSet_biUnion _ fun b _ => A0_meas b).diff (Finset.measurableSet_biUnion _ fun b _ => A0_meas b))
  have nv : ∀ {ok a}, a ∈ An x v T S h ok → a ≠ v := fun ha e => by
    obtain ⟨t, ht, -, at'⟩ := mem_anchors.1 (mem_An.1 ha).1; exact F.v_notMem ht (e ▸ at')
  have ar : ∀ {ok a}, a ∈ An x v T S h ok → ∀ y, refl pole (x h) y ∈ A0 x v dir p w a ↔ y ∈ A0 x v dir p w a := fun ha y =>
    refl_arc hx hd fh (nv ha) (mem_An.1 ha).2.1 _ y
  have ms : ∀ y, refl pole (x h) y ∈ miss x dir p (rw' x v p θ w) S ↔ y ∈ miss x dir p (rw' x v p θ w) S := fun y => by
    unfold miss
    rw [mem_compl_iff, mem_compl_iff, mem_iUnion₂, mem_iUnion₂]
    refine not_congr (exists_congr fun a => exists_congr fun ha => ?_)
    by_cases fa : Flat x v a
    · have e := A1_flat (dir := dir) R hx fa
      unfold A1 at e; rw [e]; exact Iff.rfl
    · exact refl_arc hx hd fh (fun e => F.v_notMem hS (e ▸ ha)) (IndividualDescents.base_orth (F.bases S hS) hh ha fun e => fa (e ▸ fh)) _ y
  have inv : ∀ a ∈ An x v T S h false, ∀ y, refl pole (x h) y ∈ First x v T dir p θ w S h idx a ↔ y ∈ First x v T dir p θ w S h idx a := by
    intro a ha y
    refine and_congr (ms y) (and_congr (ar ha y) (not_congr ?_))
    rw [mem_iUnion₂, mem_iUnion₂]
    exact exists_congr fun b => exists_congr fun hb => ar (Finset.mem_filter.1 hb).1 y
  have h1 := Finset.sum_le_sum fun a (ha : a ∈ An x v T S h false) => half_left (mF a) inter_subset_left (inv a ha) (up a)
  rw [← Finset.sum_div] at h1
  -- disjoint parts of the event that `S` needs attention
  have dj : ((An x v T S h false : Finset V) : Set V).PairwiseDisjoint (First x v T dir p θ w S h idx) := by
    intro a ha b hb nab
    refine disjoint_left.2 fun y h1 h2 => ?_
    have ne : idx a ≠ idx b := fun e => nab (inj (mem_An.1 ha).1 (mem_An.1 hb).1 e)
    rcases lt_or_gt_of_ne ne with l | l
    · exact h2.2.2 (mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, l⟩, h1.2.1⟩)
    · exact h1.2.2 (mem_iUnion₂.2 ⟨b, Finset.mem_filter.2 ⟨hb, l⟩, h2.2.1⟩)
  have h2 : volume.real (⋃ a ∈ An x v T S h false, First x v T dir p θ w S h idx a) = ∑ a ∈ An x v T S h false, volume.real (First x v T dir p θ w S h idx a) :=
    measureReal_biUnion_finset dj fun a _ => mF a
  have d2 : Disjoint (Good x v T dir p θ w S h) (⋃ a ∈ An x v T S h false, First x v T dir p θ w S h idx a) := disjoint_left.2 fun y h1 h2 => by
    obtain ⟨a, ha, ya⟩ := mem_iUnion₂.1 h2
    exact h1.2.2 (mem_iUnion₂.2 ⟨a, ha, ya.2.1⟩)
  have sub : Good x v T dir p θ w S h ∪ (⋃ a ∈ An x v T S h false, First x v T dir p θ w S h idx a) ⊆ Bad x v T dir p θ w S := by
    rintro y (k | k)
    · obtain ⟨a, ha, ya⟩ := mem_iUnion₂.1 k.2.1
      exact ⟨k.1, h, hh, fh, a, (mem_An.1 ha).1, (mem_An.1 ha).2.1, ya⟩
    · obtain ⟨a, ha, ya⟩ := mem_iUnion₂.1 k
      exact ⟨ya.1, h, hh, fh, a, (mem_An.1 ha).1, (mem_An.1 ha).2.1, ya.2.1⟩
  have h3 := vol_mono sub
  rw [measureReal_union d2 (Finset.measurableSet_biUnion _ fun a _ => mF a) (measure_ne_top _ _) (measure_ne_top _ _), h2] at h3
  linarith

/-! ### What the admissible triggers cost -/

theorem dropA_nonneg (t : Finset V) (u : V) : 0 ≤ dropA x v T t u := NNReal.coe_nonneg _

theorem dropA_le (t : Finset V) (u : V) : dropA x v T t u ≤ drop x v T t u := by
  classical exact NNReal.coe_le_coe.2 (Finset.sup_mono (Finset.filter_subset _ _))

theorem le_dropA {t : Finset V} {u y : V} (h : y ∈ triggers x v T t u) (ad : Admissible x v T t y) :
    cosSq (x v) (x y) - cosSq (x v) (x u) ≤ dropA x v T t u := by
  classical
  have := Finset.le_sup (f := fun y => (cosSq (x v) (x y) - cosSq (x v) (x u)).toNNReal) (Finset.mem_filter.2 ⟨h, ad⟩)
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 this)

open Classical in
/-- **One row**, admissible triggers only. -/
theorem good_row (F : Family x v T) (hd : Dirs x v dir pole) (R : Row p θ w 0) (hz : ∀ c, 0 < c → c ≤ θ → w c = 0) (mo : Monotone w)
    {t : Finset V} (ht : t ∈ sides x v T) {h : V} (hh : h ∈ t) (fh : Flat x v h) : p * volume.real (Good x v T dir p θ w t h) ≤
      ∑ u ∈ t.filter fun u => ¬Flat x v u, (w (cosSq (x v) (x u) + dropA x v T t u) - w (cosSq (x v) (x u))) := by
  have hx := F.rays
  have hp := R.p_pos
  have tT := (mem_sides.1 ht).1
  let big := fun u => ActivePairs.arc x dir p (w (cosSq (x v) (x u) + dropA x v T t u)) u
  let small := fun u => ActivePairs.arc x dir p (w (cosSq (x v) (x u))) u
  have mono : ∀ u, small u ⊆ big u := fun u => arc_mono dir hp (mo (by linarith [dropA_nonneg (x := x) (v := v) (T := T) t u])) u
  have sub : Good x v T dir p θ w t h ⊆ ⋃ u ∈ t.filter fun u => ¬Flat x v u, big u \ small u := by
    rintro y ⟨ym, yy, -⟩
    obtain ⟨a, hA, ya⟩ := mem_iUnion₂.1 yy
    obtain ⟨an, ha, ad⟩ := mem_An.1 hA
    have ad := ad.2 rfl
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
      exact mem_iUnion₂.2 ⟨o, Finset.mem_filter.2 ⟨ho, fo⟩, arc_mono dir hp (mo (by linarith [le_dropA tr ad])) o ya', n1⟩
    rcases dir_or hx hd W av ha with e | e
    · exact key u W.memu W.actu e
    · exact key w' W.memw W.actw e
  refine (mul_le_mul_of_nonneg_left ((vol_mono sub).trans (measureReal_biUnion_finset_le _ _)) hp.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [measureReal_sdiff (mono u) (ActivePairs.arc_meas dir p _ u), mul_sub, ActivePairs.arc_vol dir hp (R.w_nonneg _) (R.w_le _),
    ActivePairs.arc_vol dir hp (R.w_nonneg _) (R.w_le _)]

/-! ### All rows -/

open Classical in
/-- **One row**, everything together. -/
theorem row_bound1 (F : Family x v T) (hd : Dirs x v dir pole) (R : Row p θ w 0) (hz : ∀ c, 0 < c → c ≤ θ → w c = 0)
    (ap : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → 0 < w c → 0 < w d → w c + w d ≤ p * D c d) {S : Finset V} (hS : S ∈ T) {h : V} (hh : h ∈ S)
    (fh : Flat x v h) {o : V → V} {up : V → Bool} (HF : Flank x v T S h o up) {idx : V → ℕ} (inj : InjOn idx (anchors x v T : Set V)) :
    p ≤ ∑ t ∈ untouched x v T, p * volume.real (miss x dir p (w0 x v w) t) + ∑ t ∈ sides x v T \ {S}, p * volume.real (Bad x v T dir p θ w t) +
      (p * volume.real (Bad x v T dir p θ w S) + p * volume.real (Good x v T dir p θ w S h)) / 2 := by
  have hx := F.rays
  have hp := R.p_pos
  let Q : Finset V := T.biUnion id
  have hQ : ∀ t ∈ T, ∀ a ∈ t, a ∈ Q := fun t ht a ha => Finset.mem_biUnion.2 ⟨t, ht, ha⟩
  have hQ' : ∀ a ∈ Q, a ≠ v := fun a ha e => by
    obtain ⟨t, ht, at'⟩ := Finset.mem_biUnion.1 ha; exact F.v_notMem ht (e ▸ at')
  let Z2 : Set UnitAddCircle := ⋃ q ∈ Q ×ˢ Q, {y | (¬Flat x v q.1 ∧ ¬Flat x v q.2 ∧ ¬Pos x v q.1 q.2) ∧
    y ∈ A1 x v dir p θ w q.1 ∩ A1 x v dir p θ w q.2}
  let Z3 : Set UnitAddCircle := ⋃ q ∈ An x v T S h false ×ˢ Q, {y | (¬Flat x v q.2 ∧ ⟪x (o q.1), x q.2⟫_ℝ = 0 ∧ Side x v h (!up q.1) q.2) ∧
    y ∈ gap x dir pole p (rw' x v p θ w) S h (up q.1) ∩ A1 x v dir p θ w q.2}
  have nZ : volume.real (Z2 ∪ Z3) = 0 := by
    refine null_union (null_biUnion _ fun q hq => null_if fun k => ?_) (null_biUnion _ fun q hq => null_if fun k => ?_)
    · obtain ⟨q1, q2⟩ := Finset.mem_product.1 hq
      exact null_neg R ap hx hd k.1 k.2.1 (hQ' _ q1) (hQ' _ q2) k.2.2
    · obtain ⟨q1, q2⟩ := Finset.mem_product.1 hq
      obtain ⟨oS, fo, -⟩ := HF q.1 q1
      obtain ⟨a, W⟩ := F.trio hS oS hh fo fh
      exact null_gap R ap hx hd W k.2.1 k.1 k.2.2
  have cov : (univ : Set UnitAddCircle) ⊆ ((⋃ t ∈ untouched x v T, miss x dir p (w0 x v w) t) ∪ ⋃ t ∈ sides x v T \ {S}, Bad x v T dir p θ w t) ∪
      (Good x v T dir p θ w S h ∪ ⋃ a ∈ An x v T S h false, First x v T dir p θ w S h idx a \ gap x dir pole p (rw' x v p θ w) S h (up a)) ∪ (Z2 ∪ Z3) := by
    intro y _
    rcases cover1 (dir := dir) (pole := pole) F R hz hS hh fh HF inj y with ⟨t, ht, k⟩ | ⟨t, ht, tS, k⟩ | k | ⟨a, ha, k⟩ |
      ⟨t, ht, a, ha, s, hs, b, hb, fa, fb, n, k⟩ | ⟨a, ha, s, hs, b, hb, fb, ob, sd, k⟩
    · exact Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨t, ht, k⟩)))
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, by simpa using tS⟩, k⟩)))
    · exact Or.inl (Or.inr (Or.inl k))
    · exact Or.inl (Or.inr (Or.inr (mem_iUnion₂.2 ⟨a, ha, k⟩)))
    · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨(a, b), Finset.mem_product.2 ⟨hQ t ht a ha, hQ s hs b hb⟩, ⟨fa, fb, n⟩, k⟩))
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hQ s hs b hb⟩, ⟨fb, ob, sd⟩, k⟩))
  have c1 := (vol_mono cov).trans (vol_union _ _)
  rw [nZ, add_zero, vol_univ] at c1
  have c2 := c1.trans ((vol_union _ _).trans (add_le_add ((vol_union _ _).trans (add_le_add (measureReal_biUnion_finset_le _ _)
    (measureReal_biUnion_finset_le _ _))) ((vol_union _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))))
  have c3 := c2.trans (add_le_add le_rfl (half_cost F hd hS hh fh R up inj))
  have c4 := mul_le_mul_of_nonneg_left c3 hp.le
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [mul_one, mul_add, mul_add] at c4
  linarith

theorem oneBound : OneBound := by
  classical
  intro V x v T F ι _ p w e L B P H FL S hS
  have sS := (mem_descending.1 hS).1
  have ST := (mem_sides.1 sS).1
  obtain ⟨h, hh, fh⟩ := (mem_sides.1 sS).2
  obtain ⟨dir, pole, hd⟩ := exists_dirs F.rays v
  obtain ⟨o, up, HF⟩ := exists_flank F ST hh fh
  obtain ⟨idx, inj⟩ := Set.countable_iff_exists_injOn.1 (anchors x v T).countable_toSet
  have row := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    row_bound1 F hd (FL.row i) (FL.zero i) (FL.apart i) ST hh fh HF inj
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := untouched x v T),
    Finset.sum_comm (s := Finset.univ) (t := sides x v T \ {S}), ← Finset.sum_div, Finset.sum_add_distrib, FL.total] at row
  have s1 : ∑ t ∈ untouched x v T, ∑ i, p i * volume.real (miss x dir (p i) (w0 x v (w i)) t) ≤ (untouched x v T).card * (P - L) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
    have tT := mem_untouched.1 ht
    have := miss_le hd.good F.rays FL.isTable (F.bases t tT.1) (F.v_notMem tT.1)
    rw [ite_eq_right tT.2, FL.total] at this
    exact this
  have s2 := Finset.sum_le_sum fun t (ht : t ∈ sides x v T \ {S}) => FL.bad_cost F hd (Finset.mem_sdiff.1 ht).1
  have s3 := FL.bad_cost F hd sS
  have s4 : ∑ i, p i * volume.real (Good x v T dir (p i) (e i) (w i) S h) ≤ H * deltaA x v T S := by
    refine (Finset.sum_le_sum fun i _ => good_row F hd (FL.row i) (FL.zero i) (FL.mono i) sS hh fh).trans ?_
    rw [Finset.sum_comm]
    unfold deltaA
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u _ => ?_).trans (le_of_eq (Finset.sum_congr (by ext; simp) fun _ _ => rfl))
    rw [Finset.sum_sub_distrib]
    have := FL.slope (cosSq (x v) (x u)) (cosSq (x v) (x u) + dropA x v T S u) (CapCircles.cosSq_nonneg' (x v) _)
      (by linarith [dropA_nonneg (x := x) (v := v) (T := T) S u]) (by linarith [add_drop_le (v := v) (T := T) F.rays S u, dropA_le (x := x) (v := v) (T := T) S u])
    rwa [add_sub_cancel_left] at this
  have s5 : ∑ t ∈ sides x v T \ {S}, cost B P H x v T t = ∑ t ∈ descending x v T \ {S}, cost B P H x v T t := by
    symm
    refine Finset.sum_subset (Finset.sdiff_subset_sdiff (fun t ht => (mem_descending.1 ht).1) le_rfl) fun t h1 h2 => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 h1
    exact cost_zero FL F a1 fun k => h2 (Finset.mem_sdiff.2 ⟨mem_descending.2 ⟨a1, k⟩, a2⟩)
  rw [← s5]
  linarith

theorem twoResult : TwoResult := by
  classical
  rintro ⟨ι, _, p, w, e, FL⟩ V x v T F h6 h2 t ht
  have B := oneBound x v T F p w e _ _ _ _ FL t ht
  rw [h6] at B
  have c : (descending x v T \ {t}).card = 1 := by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 ht), h2, Finset.card_singleton]
  have s := Finset.sum_le_card_nsmul (descending x v T \ {t}) (fun t => cost 86210633706120 100000000000012 85066184569716 x v T t) _
    fun t _ => cost_le _ _ _ t
  rw [c, one_smul] at s
  have s' := cost_le (x := x) (v := v) (T := T) 86210633706120 100000000000012 85066184569716 t
  norm_num at B s s' ⊢
  linarith

theorem triggerResult : TriggerResult := by
  classical
  intro TB V x v T F h6 h2 t ht
  have d := twoResult TB x v T F h6 h2 t ht
  by_contra no
  push Not at no
  have : deltaA x v T t = 0 := Finset.sum_eq_zero fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    have e : (triggers x v T t u).filter (Admissible x v T t) = ∅ := Finset.filter_eq_empty_iff.2 fun y hy => no u h1 h2 y hy
    unfold dropA; rw [e, Finset.sup_empty]; rfl
  rw [this] at d; norm_num at d

end OneTrigger
