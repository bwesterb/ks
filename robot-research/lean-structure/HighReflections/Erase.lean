import HighReflections.Statement

/-!
# The reflection saving at a high ray (048e, section 2, in another form)

A ray `a` in three or more bases, one of them, `t`, with one private ray and two shared rays.  Where `a` wins only `t`, it can be replaced by the private ray.
The part of the sphere where `a` wins another base is bounded by the cost of `a` for the list without `t`, in which the shared mate in `t` is an extra
neighbour.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace HighReflections

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open FlatBudget TakeOver PatternRule HighMultiplicity
open ReflectedRepairs (mass mass_mono mass_union cm ex need lone Star On sav sav_nonneg dl dl_nonneg step bad_part m_on m_star vv us uu)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

omit [Fintype V] in
lemma through_erase (t : Finset V) (a : V) : through (T.erase t) a = (through T a).erase t := by
  ext s; simp only [mem_through, Finset.mem_erase]; tauto

omit [Fintype V] in
lemma linear_erase (hL : Linear T) (t : Finset V) : Linear (T.erase t) := fun _ hs _ ht =>
  hL _ (Finset.mem_of_mem_erase hs) _ (Finset.mem_of_mem_erase ht)

omit [Fintype V] in
/-- Removing `t` does not change which mates in the other bases are shared. -/
lemma mt_erase (hL : Linear T) {t s : Finset V} {a : V} (ht : t ∈ through T a) (hs : s ∈ through T a) (hst : s ≠ t) :
    mt (T.erase t) s a = mt T s a := by
  obtain ⟨tT, at'⟩ := mem_through.1 ht
  obtain ⟨sT, as⟩ := mem_through.1 hs
  ext u; rw [mem_mt, mem_mt]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ⟨?_, ?_⟩
  · rintro ⟨p, hp, q, hq, h⟩; exact ⟨p, Finset.mem_of_mem_erase hp, q, Finset.mem_of_mem_erase hq, h⟩
  · intro h
    have ut : u ∉ t := fun ut => hst (hL.eq sT tT h1 h2 as ut at')
    obtain ⟨p, hp, q, hq, hpq, up, uq⟩ := h
    exact ⟨p, Finset.mem_erase.2 ⟨fun e => ut (e ▸ up), hp⟩, q, Finset.mem_erase.2 ⟨fun e => ut (e ▸ uq), hq⟩, hpq, up, uq⟩

/-- The extra neighbours after removing `t`: also the shared mates in `t`. -/
lemma ext_erase {t : Finset V} {a : V} (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (ht : t ∈ through T a) (h2 : 2 ≤ mult T a) :
    ext G (T.erase t) a = ext G T a ∪ mt T t a := by
  obtain ⟨tT, at'⟩ := mem_through.1 ht
  obtain ⟨r, hr, hrt⟩ := Finset.exists_mem_ne (show 1 < (through T a).card from h2) t
  obtain ⟨rT, ar⟩ := mem_through.1 hr
  ext u; rw [Finset.mem_union, mem_ext, mem_ext, mem_mt]
  constructor
  · rintro ⟨⟨g, h⟩, -, s, hs, us⟩
    have hs' := Finset.mem_erase.1 hs
    by_cases ut : u ∈ t
    · exact Or.inr ⟨g.ne', ut, s, hs'.2, t, tT, hs'.1, us, ut⟩
    · refine Or.inl ⟨⟨g, fun q hq aq uq => ?_⟩, ⟨t, tT, at'⟩, s, hs'.2, us⟩
      by_cases e : q = t
      · exact ut (e ▸ uq)
      · exact h q (Finset.mem_erase.2 ⟨e, hq⟩) aq uq
  · rintro (⟨⟨g, h⟩, -, s, hs, us⟩ | ⟨n, ut, p, hp, q, hq, hpq, up, uq⟩)
    · exact ⟨⟨g, fun q hq => h q (Finset.mem_of_mem_erase hq)⟩, ⟨r, Finset.mem_erase.2 ⟨hrt, rT⟩, ar⟩,
        s, Finset.mem_erase.2 ⟨fun e => h t tT at' (e ▸ us), hs⟩, us⟩
    · refine ⟨⟨(hT t tT).isClique at' ut n.symm, fun q hq aq uq => ?_⟩, ⟨r, Finset.mem_erase.2 ⟨hrt, rT⟩, ar⟩, ?_⟩
      · obtain ⟨n', hq⟩ := Finset.mem_erase.1 hq
        exact n' (hL.eq hq tT n uq aq ut at')
      · by_cases e : p = t
        · exact ⟨q, Finset.mem_erase.2 ⟨fun e' => hpq (e.trans e'.symm), hq⟩, uq⟩
        · exact ⟨p, Finset.mem_erase.2 ⟨e, hp⟩, up⟩

lemma ex_erase {t : Finset V} {a : V} (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (ht : t ∈ through T a) (h2 : 2 ≤ mult T a) :
    ex G (T.erase t) a = ex G T a + cm T t a := by
  change (ext G _ a).card = (ext G T a).card + (mt T t a).card
  rw [ext_erase hT hL ht h2, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.2 fun u h1 h3 => ?_
  exact (mem_ext.1 h1).1.2 t (mem_through.1 ht).1 (mem_through.1 ht).2 (mem_mt.1 h3).2.1

omit [Fintype V] in
lemma mult_erase {t : Finset V} {a : V} (ht : t ∈ through T a) : mult (T.erase t) a = mult T a - 1 := by
  unfold mult; rw [through_erase, Finset.card_erase_of_mem ht]

omit [Fintype V] in
lemma zz_erase (hL : Linear T) {t : Finset V} {a : V} (ht : t ∈ through T a) : zz (T.erase t) a + cm T t a = zz T a := by
  unfold zz
  rw [through_erase, ← Finset.sum_erase_add _ _ ht]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨n, hs⟩ := Finset.mem_erase.1 hs
  change (mt _ s a).card = (mt _ s a).card
  rw [mt_erase hL ht hs n]

/-- **Where `a` wins and is beaten, it wins only `t`, or it is beaten as a ray of the list without `t`.** -/
lemma lo_sub (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {a : V} {t : Finset V} (ht : t ∈ through T a) (h2 : 2 ≤ mult T a) :
    Lo G T x a ⊆ On G T x a t ∪ Lo G (T.erase t) x a := by
  rintro p ⟨r, hr, hw, u, hu, hb⟩
  by_cases h : ∃ s ∈ through T a, s ≠ t ∧ WinsAt x p s a
  · obtain ⟨s, hs, hst, ws⟩ := h
    have hs' : s ∈ through (T.erase t) a := by rw [through_erase]; exact Finset.mem_erase.2 ⟨hst, hs⟩
    refine Or.inr ⟨s, hs', ws, u, (counts_mem (fun q hq => hT q (Finset.mem_of_mem_erase hq)) (linear_erase hL t) hs').2 ?_, hb⟩
    have hu := (counts_mem hT hL hr).1 hu
    unfold blk at hu ⊢
    rw [ext_erase hT hL ht h2, through_erase]
    rcases Finset.mem_union.1 hu with g | g
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ g)
    · obtain ⟨q, hq, g⟩ := Finset.mem_biUnion.1 g
      have hq := (Finset.mem_erase.1 hq).2
      by_cases e : q = t
      · subst e; exact Finset.mem_union_left _ (Finset.mem_union_right _ g)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨fun e' => ?_, Finset.mem_erase.2 ⟨e, hq⟩⟩, ?_⟩)
        · subst e'
          obtain ⟨g1, g2, -⟩ := mem_mt.1 g
          exact absurd hb (ws u g2 g1).le.not_gt
        · rwa [mt_erase hL ht hq e]
  · push Not at h
    have e : r = t := by by_contra e; exact h r hr e hw
    subst e
    exact Or.inl ⟨⟨r, hr, hw, u, hu, hb⟩, hw, fun q hq hqw => by by_contra e; exact h q hq e hqw⟩

/-- **The saving at a ray in two or more bases** when it wins only `t`. -/
theorem request_many (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {a : V} {t : Finset V}
    (ht : t ∈ through T a) (h2 : 2 ≤ mult T a) :
    need G T x t = 0 ∨ ∃ d, 0 ≤ d ∧ d ≤ 71000 ∧ need G T x t = 71000 - d ∧ (sharedIn T t).card = 2 ∧
      mass (Lo G T x a) - mass (Lo G (T.erase t) x a) - ((ex G T a : ℝ) + (zz T a - 1 : ℕ)) * (d + 400) ≤ 2 * sav G T x a t := by
  have hR := ReflectedRepairs.reflection_estimates
  obtain ⟨tT, hat⟩ := mem_through.1 ht
  by_cases hl : lone G T t = ∅
  · left; simp [need, hl]
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hl
  obtain ⟨vt, pv, ev, uv'⟩ := Finset.mem_filter.1 hv
  have hva : v ≠ a := by rintro rfl; unfold mult at h2; omega
  have e : lone G T t = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun u hu => by
    by_contra huv
    exact uv' u (Finset.mem_filter.1 hu).1 huv (Finset.mem_filter.1 hu).2.1⟩
  have en : need G T x t = max (71000 - dl G T x v) 0 := by simp [need, e]
  rcases le_or_gt 71000 (dl G T x v) with hd | hd
  · left; rw [en]; exact max_eq_right (by linarith)
  right
  obtain ⟨w, h1, h2', et⟩ := TakeOver.third (hT t tT) hat vt hva.symm
  have wt : w ∈ t := by rw [et]; simp
  have sw : Shared T w := by
    have := uv' w wt h2'.ne'
    have c : 1 ≤ (through T w).card := covered_iff.1 ⟨t, tT, wt⟩
    exact shared_iff.2 (by omega)
  have sa : Shared T a := shared_iff.2 h2
  have two : sharedIn T t = {a, w} := by
    ext u; unfold sharedIn; rw [Finset.mem_filter, et]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, g⟩
      · exact Or.inl rfl
      · have := shared_iff.1 g; omega
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, sa⟩
      · exact ⟨Or.inr (Or.inr rfl), sw⟩
  have c2 : (sharedIn T t).card = 2 := by rw [two, Finset.card_pair h1.ne]
  have cm1 : cm T t a = 1 := by have : cm T t a = _ := card_mt ht sa; omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 ev
  have st := step hx hT ht vt hva pv hz
  have bp := ((bad_part hR hx hT hL ht vt hva pv hz).2 hd).1
  have cb : (blk G T a ((through T a).erase t)).card = ex G T a + (zz T a - 1) := by
    rw [card_blk hL (Finset.erase_subset _ _)]
    have := zz_erase hL ht
    have e : zz (T.erase t) a = ∑ s ∈ (through T a).erase t, (mt T s a).card := by
      unfold zz; rw [through_erase]
      exact Finset.sum_congr rfl fun s hs => by
        change (mt _ s a).card = _
        rw [mt_erase hL ht (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs)]
    rw [← e]; change ex G T a + _ = _; omega
  rw [cb] at bp
  refine ⟨dl G T x v, dl_nonneg hx hT hL pv ev, hd.le, by rw [en]; exact max_eq_left (by linarith), c2, ?_⟩
  have m1 := (mass_mono (lo_sub (x := x) hT hL ht h2)).trans (mass_union _ _)
  push_cast at bp
  unfold sav; linarith

/-- The savings in different bases are disjoint. -/
lemma star_savs {a : V} {S : Finset (Finset V)} (hS : S ⊆ through T a) :
    mass (Star G T x a) + ∑ t ∈ S, sav G T x a t ≤ mass (Lo G T x a) := by
  have e : ∀ t, mass (On G T x a t \ Star G T x a) = sav G T x a t := by
    intro t
    have := measureReal_sdiff_add_inter (μ := dir) (s := On G T x a t) (m_star (G := G) (T := T) (x := x) a)
    unfold sav mass; rw [Set.inter_comm (Star G T x a)]; linarith
  have d1 : (S : Set (Finset V)).PairwiseDisjoint fun t => On G T x a t \ Star G T x a := fun s hs t ht hst =>
    Set.disjoint_left.2 fun p h h' => hst (h'.1.2.2 s (hS hs) h.1.2.1)
  have d2 : Disjoint (Star G T x a) (⋃ t ∈ S, On G T x a t \ Star G T x a) := Set.disjoint_left.2 fun p h h' => by
    simp only [Set.mem_iUnion] at h'
    obtain ⟨t, -, h'⟩ := h'; exact h'.2 h
  have m : ∀ t ∈ S, MeasurableSet (On G T x a t \ Star G T x a) := fun t _ => (m_on (G := G) (T := T) (x := x) a t).diff (m_star a)
  have := mass_mono (S := Star G T x a ∪ ⋃ t ∈ S, On G T x a t \ Star G T x a) (S' := Lo G T x a) (by
    rintro p (h | h)
    · exact h.1
    · simp only [Set.mem_iUnion] at h
      obtain ⟨t, -, h⟩ := h; exact h.1.1)
  refine le_trans (le_of_eq ?_) this
  simp only [← e]
  unfold mass; rw [measureReal_union d2 (Finset.measurableSet_biUnion S m) (measure_ne_top _ _) (measure_ne_top _ _), measureReal_biUnion_finset d1 m, mul_add, Finset.mul_sum]

end HighReflections
