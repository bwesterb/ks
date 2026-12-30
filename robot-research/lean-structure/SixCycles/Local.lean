import SixCycles.Turn
import SixCycles.Shadow
import SinksCandidates.Save

/-!
# The new cost of a centre (046c, section 1)

`raw_two`, `raw_one`: the raw event of a centre of type `2 j` and `1 1`, with the turn.  `requestS`: what a base with one private ray may ask for;
the reflection for sinks, with `shadow_estimate`.  `centre_new`: the winner of a base without a sink, together with the requests, costs at most `U′`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace SixCycles

open Classical TriangleRules ReflectedRepairs SinksCandidates
open NoFourfold (Covered Shared through Extra)
open FlatBudget TakeOver PatternRule

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

omit [Fintype V] in
lemma lf_union (v : V) (S : Finset (Finset V)) (U U' : Finset V) : mass (LF x v S (U ∪ U')) ≤ mass (LF x v S U) + mass (LF x v S U') := by
  refine (mass_mono ?_).trans (mass_union _ _)
  rintro p ⟨h, u, hu, hb⟩
  rcases Finset.mem_union.1 hu with hu | hu
  · exact Or.inl ⟨h, u, hu, hb⟩
  · exact Or.inr ⟨h, u, hu, hb⟩

omit [Fintype V] in
lemma lf_sum (v : V) (S : Finset (Finset V)) (U : Finset V) {k : ℝ} (h : ∀ u ∈ U, mass (LF x v S {u}) ≤ k) : mass (LF x v S U) ≤ U.card * k := by
  have sub : LF x v S U ⊆ ⋃ u ∈ U, LF x v S {u} := by
    rintro p ⟨h, u, hu, hb⟩
    simp only [Set.mem_iUnion]; exact ⟨u, hu, h, u, by simp, hb⟩
  have := (measureReal_mono (μ := dir) sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  unfold mass at *
  refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans ?_
  rw [Finset.mul_sum, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ h

section
variable (hx : Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
include hx hT

/-- The extra neighbours, one base. -/
lemma lf_ext {v : V} {t : Finset V} (ht : t ∈ through T v) : mass (LF x v {t} (ext G T v)) ≤ 155524 * (ext G T v).card := by
  refine (lf_sum v {t} _ (k := 155524) fun u hu => ?_).trans (le_of_eq (mul_comm _ _))
  have := lf_one_one (x := x) (S := {t}) (U := {u}) hx (fun r hr => by rw [Finset.mem_singleton] at hr; subst hr; exact cl hT r ht)
    (fun w hw => by rw [Finset.mem_singleton] at hw; subst hw; exact (mem_ext.1 hu).1.1) (by simp) (by simp)
  unfold mass; linarith

/-- The centre mates in the other base. -/
lemma lf_mt {v : V} {s t : Finset V} (c2 : (through T v).card = 2) (hs : s ∈ through T v) (ht : t ∈ through T v) (st : s ≠ t) :
    mass (LF x v {t} (mt T s v)) ≤ (mt T s v).card * ww (turn T x v) :=
  lf_sum v {t} _ fun _ hu => blocker_turn hx hT c2 hs ht st (mem_mt.1 hu).2.1 (mem_mt.1 hu).1

/-- Winning `s`, beaten by an extra neighbour or a centre mate in `t`. -/
lemma lf_blk {v : V} {s t : Finset V} (c2 : (through T v).card = 2) (hs : s ∈ through T v) (ht : t ∈ through T v) (st : s ≠ t) :
    mass (LF x v {s} (blk G T v {t})) ≤ 155524 * (ext G T v).card + (mt T t v).card * ww (turn T x v) := by
  unfold blk; rw [Finset.singleton_biUnion]
  exact (lf_union v {s} _ _).trans (add_le_add (lf_ext hx hT hs) (lf_mt hx hT c2 ht hs st.symm))

omit hx in
include hL in
/-- What a beaten winner of the base `s` is beaten by. -/
lemma beaten {v : V} {s t : Finset V} (st : s ≠ t) (h : through T v = {s, t}) {p : E} (w : WinsAt x p s v) {u : V}
    (hu : Counts G T s v u) (hb : share p (x v) < share p (x u)) : p ∈ LF x v {s} (blk G T v {t}) := by
  have hs : s ∈ through T v := by rw [h]; simp
  have := (counts_mem hT hL hs).1 hu
  rw [h, Finset.erase_insert (by simpa using st)] at this
  exact ⟨⟨s, by simp, w⟩, u, this, hb⟩

include hL in
/-- **Type `2 j`**: `s` the base with two centre mates. -/
lemma raw_two {v : V} {s t : Finset V} (st : s ≠ t) (h : through T v = {s, t}) (c : (mt T s v).card = 2) :
    mass (Lo G T x v) ≤ 155524 * (ext G T v).card + (2 + (mt T t v).card) * ww (turn T x v) := by
  have hs : s ∈ through T v := by rw [h]; simp
  have ht : t ∈ through T v := by rw [h]; simp
  have c2 : (through T v).card = 2 := by rw [h, Finset.card_pair st]
  obtain ⟨sT, vs⟩ := mem_through.1 hs
  -- both mates in `s` are centres
  have all : mt T s v = s.erase v := Finset.eq_of_subset_of_card_le (fun u hu => Finset.mem_erase.2 ⟨(mem_mt.1 hu).1, (mem_mt.1 hu).2.1⟩)
    (by rw [Finset.card_erase_of_mem vs, (hT s sT).card_eq, c])
  have sub : ∀ᵐ p ∂dir, p ∈ Lo G T x v → p ∈ LF x v {t} (mt T s v) ∪ LF x v {s} (blk G T v {t}) := by
    filter_upwards [ties_ae hx] with p tie hp
    obtain ⟨r, hr, w, u, hu, hb⟩ := hp
    have hr' := hr
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · exact Or.inr (beaten hT hL st h w hu hb)
    · by_cases ex : ∃ y ∈ mt T s v, share p (x v) < share p (x y)
      · obtain ⟨y, hy, hb'⟩ := ex; exact Or.inl ⟨⟨r, by simp, w⟩, y, hy, hb'⟩
      push Not at ex
      right
      have ws : WinsAt x p s v := fun y hy hyv =>
        (ex y (by rw [all]; exact Finset.mem_erase.2 ⟨hyv, hy⟩)).lt_of_ne (tie y v ((hT s sT).isClique hy vs hyv))
      have hu' := (counts_mem hT hL hr).1 hu
      rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using st.symm)] at hu'
      rcases Finset.mem_union.1 hu' with g | g
      · exact ⟨⟨s, by simp, ws⟩, u, Finset.mem_union_left _ g, hb⟩
      · rw [Finset.singleton_biUnion] at g
        exact absurd hb (not_lt.2 (ex u g))
  have m : mass (Lo G T x v) ≤ mass (LF x v {t} (mt T s v) ∪ LF x v {s} (blk G T v {t})) := by
    unfold mass
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  have a := lf_mt hx hT c2 hs ht st
  have b := lf_blk hx hT c2 hs ht st
  rw [c] at a
  have := m.trans (mass_union _ _)
  push_cast at a; linarith

include hL in
/-- **Type `1 1`** with at most one extra neighbour. -/
lemma raw_one {v : V} {s t : Finset V} (st : s ≠ t) (h : through T v = {s, t}) (c : (mt T s v).card = 1) (c' : (mt T t v).card = 1)
    (hm : (ext G T v).card ≤ 1) : mass (Lo G T x v) ≤ 234938 * (ext G T v).card + 2 * ww (turn T x v) := by
  have hs : s ∈ through T v := by rw [h]; simp
  have ht : t ∈ through T v := by rw [h]; simp
  have c2 : (through T v).card = 2 := by rw [h, Finset.card_pair st]
  have sub : Lo G T x v ⊆ LF x v (through T v) (ext G T v) ∪ (LF x v {t} (mt T s v) ∪ LF x v {s} (mt T t v)) := by
    rintro p ⟨r, hr, w, u, hu, hb⟩
    have hu' := (counts_mem hT hL hr).1 hu
    have hr' := hr
    rcases Finset.mem_union.1 hu' with g | g
    · exact Or.inl ⟨⟨r, hr, w⟩, u, g, hb⟩
    right
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · rw [h, Finset.erase_insert (by simpa using st), Finset.singleton_biUnion] at g
      exact Or.inr ⟨⟨r, by simp, w⟩, u, g, hb⟩
    · rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using st.symm), Finset.singleton_biUnion] at g
      exact Or.inl ⟨⟨r, by simp, w⟩, u, g, hb⟩
  have e : mass (LF x v (through T v) (ext G T v)) ≤ 234938 * (ext G T v).card := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with e0 | e0
    · rw [Finset.card_eq_zero.1 e0, lf_empty]; simp [mass]
    · obtain ⟨B, ar, hs'⟩ := lf_around hx (cl hT) (U := ext G T v) (fun u hu => (mem_ext.1 hu).1.1)
      have ne : Nonempty (through T v) := ⟨⟨s, hs⟩⟩
      have := (Fintype.card_eq_one_iff_nonempty_unique (α := ext G T v)).1 (by simpa using e0)
      have := this.some
      have := (measureReal_mono (μ := dir) hs').trans (two_one' ar (by simpa using c2))
      rw [e0]; unfold mass; push_cast; linarith
  have a := lf_mt hx hT c2 hs ht st
  have b := lf_mt hx hT c2 ht hs st.symm
  rw [c] at a; rw [c'] at b
  have m := (mass_mono sub).trans ((mass_union _ _).trans (add_le_add le_rfl (mass_union _ _)))
  push_cast at a b; linarith

/-! ### The requests -/

/-- The saving at `a` when it wins only `t`, for bases without a sink. -/
noncomputable def savS (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a : V) (t : Finset V) : ℝ :=
  mass (On G T x a t) - mass (StarS G T x a ∩ On G T x a t)

omit hx hT in
lemma savS_nonneg (a : V) (t : Finset V) : 0 ≤ savS G T x a t := sub_nonneg.2 (mass_mono Set.inter_subset_right)

omit hx in
include hL in
lemma star_savS {a : V} {s t : Finset V} (hst : s ≠ t) (hs : s ∈ through T a) :
    mass (StarS G T x a) + savS G T x a s + savS G T x a t ≤ mass (Lo G T x a) := by
  have e : ∀ t, mass (On G T x a t \ StarS G T x a) = savS G T x a t := by
    intro t
    have := measureReal_sdiff_add_inter (μ := dir) (s := On G T x a t) (m_starS (G := G) (T := T) (x := x) a)
    unfold savS mass; rw [Set.inter_comm (StarS G T x a)]; linarith
  have d1 : Disjoint (On G T x a s \ StarS G T x a) (On G T x a t \ StarS G T x a) := Set.disjoint_left.2
    fun p h h' => hst (h'.1.2.2 s hs h.1.2.1)
  have d2 : Disjoint (StarS G T x a) (On G T x a s \ StarS G T x a ∪ On G T x a t \ StarS G T x a) := Set.disjoint_left.2
    fun p h h' => h'.elim (fun h' => h'.2 h) fun h' => h'.2 h
  have m1 := (m_on (G := G) (T := T) (x := x) a s).diff (m_starS (G := G) (T := T) (x := x) a)
  have m2 := (m_on (G := G) (T := T) (x := x) a t).diff (m_starS (G := G) (T := T) (x := x) a)
  have := mass_mono (S := StarS G T x a ∪ (On G T x a s \ StarS G T x a ∪ On G T x a t \ StarS G T x a))
    (S' := Lo G T x a) (by rintro p (h | h | h); exacts [(star_sub hT hL a h).1, h.1.1, h.1.1])
  rw [← e s, ← e t]
  refine le_trans (le_of_eq ?_) this
  unfold mass; rw [measureReal_union d2 (m1.union m2), measureReal_union d1 m2]; ring

include hL in
/-- **A request of the base `t`**: `n = 71000 - d`; the reflection saves half of what is not in the shadow. -/
theorem requestS {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t}) :
    need G T x t = 0 ∨ ∃ d, 0 ≤ d ∧ d ≤ 71000 ∧ need G T x t = 71000 - d ∧ (mt T t a).card = 1 ∧
      mass (Lo G T x a) - (155524 * (ext G T a).card + ww (turn T x a)) - (d + 105000) ≤ 2 * savS G T x a t ∧
      mass (Lo G T x a) - (155524 * (ext G T a).card + ww (turn T x a)) - ((ext G T a).card + (mt T s a).card) * (d + 400) ≤
        2 * savS G T x a t := by
  have hs : s ∈ through T a := by rw [h]; simp
  have ht : t ∈ through T a := by rw [h]; simp
  have ca : (through T a).card = 2 := by rw [h, Finset.card_pair hst]
  obtain ⟨tT, hat⟩ := mem_through.1 ht
  by_cases hl : lone G T t = ∅
  · left; simp [need, hl]
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hl
  obtain ⟨vt, pv, ev, uv'⟩ := Finset.mem_filter.1 hv
  have hva : v ≠ a := by rintro rfl; omega
  have e : lone G T t = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun u hu => by
    by_contra huv
    exact uv' u (Finset.mem_filter.1 hu).1 huv (Finset.mem_filter.1 hu).2.1⟩
  have en : need G T x t = max (71000 - dl G T x v) 0 := by simp [need, e]
  rcases le_or_gt 71000 (dl G T x v) with hd | hd
  · left; rw [en]; exact max_eq_right (by linarith)
  right
  obtain ⟨w, h1, h2, et⟩ := TakeOver.third (hT t tT) hat vt hva.symm
  have wt : w ∈ t := by rw [et]; simp
  have sw : Shared T w := by
    have := uv' w wt h2.ne'
    have c : 1 ≤ (through T w).card := covered_iff.1 ⟨t, tT, wt⟩
    exact shared_iff.2 (by omega)
  have mt1 : mt T t a = {w} := by
    ext u; rw [mem_mt, Finset.mem_singleton]
    constructor
    · rintro ⟨g1, g2, g3⟩
      rw [et] at g2; simp only [Finset.mem_insert, Finset.mem_singleton] at g2
      rcases g2 with rfl | rfl | rfl
      · exact absurd rfl g1
      · have := shared_iff.1 g3; omega
      · rfl
    · rintro rfl; exact ⟨h1.ne', wt, sw⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 ev
  have stp := stepS hx hT ht vt pv hz
  have bp := ((bad_part reflection_estimates hx hT hL ht vt hva pv hz).2 hd).1
  -- the shadow
  have av : G.Adj a v := (hT t tT).isClique hat vt hva.symm
  have fr := frame_of hx av h1 h2
  have vz : G.Adj v z := (mem_ext.1 (show z ∈ ext G T v by rw [hz]; simp)).1.1
  have edd := dl_eq hT hL (x := x) (mem_through.2 ⟨tT, vt⟩) (by rw [et]; ext; simp; tauto) hva.symm h2.ne' pv hz
  have sh : 10 ^ 7 * dir.real (Shadow (uv x a) (uv x v) (uv x w) (uv x z)) ≤ dd (uv x a) (uv x v) (uv x w) (uv x z) + 105000 :=
    shadow_estimate fr (StarBases.norm_un (hx.ne_zero z)) (StarBases.inner_un (hx.orth _ _ vz)) (by rw [edd]; exact hd)
  have j1 : mass (On G T x a t ∩ Blocked (uv x a) (uv x v) (uv x z)) ≤ dl G T x v + 105000 := by
    rw [← edd]
    refine (mass_mono ?_).trans sh
    rintro p ⟨hp, hB⟩
    obtain ⟨⟨r, hr, hw, u, hu, hb⟩, -, h⟩ := hp
    obtain rfl := h r hr hw
    refine ⟨?_, hB⟩
    have au : G.Adj a u := hu.1
    simp only [uv, Set.mem_ofPred_eq, share_unit]
    refine ⟨⟨hw v vt hva, hw w wt h1.ne'⟩, ?_⟩
    have := share_two_le (hx.ne_zero a) (hx.ne_zero u) (hx.orth _ _ au) p
    linarith
  have j2 : mass (On G T x a t ∩ Blocked (uv x a) (uv x v) (uv x z)) ≤
      mass (On G T x a t ∩ BadDir (uv x a) (uv x v) (uv x z)) :=
    mass_mono (Set.inter_subset_inter_right _ fun p hp => ⟨fun h => hp.1 h.2, fun h => hp.2 h.2⟩)
  have et' : (through T a).erase t = {s} := by
    rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm)]
  have cb : (blk G T a ((through T a).erase t)).card = (ext G T a).card + (mt T s a).card := by
    rw [card_blk hL (Finset.erase_subset _ _), et', Finset.sum_singleton]
  rw [cb] at bp
  push_cast at bp
  -- winning the other base
  have sub : Lo G T x a ⊆ On G T x a t ∪ LF x a {s} (blk G T a {t}) := by
    rintro p ⟨r, hr, hw, u, hu, hb⟩
    by_cases ws : WinsAt x p s a
    · right
      have hr' := hr
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
      rcases hr' with rfl | rfl
      · exact beaten hT hL hst h ws hu hb
      · have hu' := (counts_mem hT hL hr).1 hu
        rw [et'] at hu'
        rcases Finset.mem_union.1 hu' with g | g
        · exact ⟨⟨s, by simp, ws⟩, u, Finset.mem_union_left _ g, hb⟩
        · rw [Finset.singleton_biUnion] at g
          obtain ⟨g1, g2, -⟩ := mem_mt.1 g
          exact absurd hb (ws u g2 g1).le.not_gt
    · left
      have hr' := hr
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
      have : r = t := hr'.resolve_left fun e => ws (e ▸ hw)
      subst this
      refine ⟨⟨r, hr, hw, u, hu, hb⟩, hw, fun q hq hqw => ?_⟩
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hq
      exact hq.resolve_left fun e => ws (e ▸ hqw)
  have m1 := (mass_mono sub).trans (mass_union _ _)
  have m2 := lf_blk hx hT ca hs ht hst
  have c1 : (mt T t a).card = 1 := by rw [mt1]; simp
  rw [c1, Nat.cast_one, one_mul] at m2
  refine ⟨dl G T x v, dl_nonneg hx hT hL pv ev, hd.le, by rw [en]; exact max_eq_left (by linarith), c1, ?_, ?_⟩ <;>
    (unfold savS; linarith)

include hL in
/-- **`U′` pays for the centre and for half of the requests of its two bases.** -/
theorem centre_new {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t})
    (el : Elig (max (mt T s a).card (mt T t a).card) (min (mt T s a).card (mt T t a).card) (ext G T a).card) :
    mass (StarS G T x a) + need G T x s / 2 + need G T x t / 2 ≤
      uprime (max (mt T s a).card (mt T t a).card) (min (mt T s a).card (mt T t a).card) (ext G T a).card (turn T x a) := by
  -- the larger number first
  have main : ∀ s t : Finset V, s ≠ t → through T a = {s, t} → (mt T t a).card ≤ (mt T s a).card →
      Elig (mt T s a).card (mt T t a).card (ext G T a).card →
      mass (StarS G T x a) + need G T x s / 2 + need G T x t / 2 ≤ uprime (mt T s a).card (mt T t a).card (ext G T a).card (turn T x a) := by
    intro s t hst h le el
    have hs : s ∈ through T a := by rw [h]; simp
    have q1 := requestS hx hT hL hst h
    have q2 := requestS hx hT hL hst.symm (h.trans (Finset.pair_comm _ _))
    have sv := star_savS (x := x) hT hL hst hs
    have s1 := savS_nonneg (G := G) (T := T) (x := x) a s
    have s2 := savS_nonneg (G := G) (T := T) (x := x) a t
    have r2 := raw_two hx hT hL hst h
    have r1 := raw_one hx hT hL hst h
    obtain ⟨f0, f1⟩ := turn_mem (T := T) (x := x) a
    have w1 := ww_le f1
    have w2 : 0.97 ≤ turn T x a → ww (turn T x a) = 69124 := fun h => by unfold ww; rw [ite_eq_left h]
    generalize ww (turn T x a) = w at *
    generalize turn T x a = F at *
    generalize (mt T s a).card = i at *
    generalize (mt T t a).card = j at *
    generalize (ext G T a).card = m at *
    generalize mass (Lo G T x a) = P at *
    have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    rcases el with rfl | ⟨rfl, rfl, hm⟩
    · have r2 := r2 rfl
      have q2 : need G T x s = 0 := q2.resolve_right (by rintro ⟨d, -, -, -, c, -⟩; omega)
      rw [q2]
      unfold uprime
      rw [ite_eq_right (by norm_num)]
      have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
      have jw := mul_le_mul_of_nonneg_left w1 j0
      push_cast
      rcases q1 with q1 | ⟨d, d0, d1, e, rfl, q1, -⟩
      · rw [q1]; linarith
      · rw [e]; push_cast at r2 jw ⊢; linarith
    · have r1 := r1 rfl rfl hm
      unfold uprime
      rw [ite_eq_left rfl]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
      · push_cast at r1 q1 q2 ⊢
        rcases q1 with q1 | ⟨d, d0, d1, e, -, -, q1⟩ <;> rcases q2 with q2 | ⟨d', d0', d1', e', -, -, q2⟩
        · rw [q1, q2]; linarith
        · rw [q1, e']; linarith
        · rw [q2, e]; linarith
        · rw [e, e']; linarith
      · push_cast at r1 q1 q2 ⊢
        have key : 3 * w + 96574 ≤ 4 * (155524 - 60000 * F) := by
          rcases le_or_gt 0.97 F with g | g
          · rw [w2 g]; linarith
          · linarith
        have key' : w + 96580 ≤ 2 * (155524 - 60000 * F) := by
          rcases le_or_gt 0.97 F with g | g
          · rw [w2 g]; linarith
          · linarith
        rcases q1 with q1 | ⟨d, d0, d1, e, -, q1, -⟩ <;> rcases q2 with q2 | ⟨d', d0', d1', e', -, q2, -⟩
        · rw [q1, q2]; linarith
        · rw [q1, e']; linarith
        · rw [q2, e]; linarith
        · rw [e, e']; linarith
  rcases le_total (mt T t a).card (mt T s a).card with g | g
  · rw [max_eq_left g, min_eq_right g] at el ⊢; exact main s t hst h g el
  · rw [max_eq_right g, min_eq_left g] at el ⊢
    have := main t s hst.symm (h.trans (Finset.pair_comm _ _)) g el
    linarith

end

end SixCycles
