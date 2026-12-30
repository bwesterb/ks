import SinksCandidates.Statement
import ReflectedRepairs.Count

/-!
# The orientation rule and the winners in bases without a sink

`StarS G T x v`: the directions at which `v` wins a base without a sink, for arrows towards the stronger ray.  These sets cover the sphere
(`cover_sink`) and are contained in the sets `ReflectedRepairs.Star` of 046 (`star_sub`), so all savings of 046 hold for them.  `stepS`: the
reflection, where a private mate only has to be above its extra neighbour.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace SinksCandidates

open Classical TriangleRules ReflectedRepairs
open NoFourfold (Covered Shared through MayBeat Extra)
open FlatBudget TakeOver PatternRule
open StarBases (refl un)

/-- **The orientation rule.** -/
theorem orientation_rule : OrientationRule := by
  intro V G T A hT hA unc
  by_contra hc
  push Not at hc
  -- the sinks of a base: a centre if there is one
  let pick : Finset V → V := fun t => if h : ∃ v ∈ t, IsSink G T A v then h.choose else (unc ∅ (by simp)).choose.toList.head?.getD
    (Classical.choice (by
      obtain ⟨t, ht, -⟩ := unc ∅ (by simp)
      obtain ⟨v, -, -⟩ := hc t ht; exact ⟨v⟩))
  have pick_spec : ∀ t ∈ T, pick t ∈ t ∧ IsSink G T A (pick t) := fun t ht => by
    simp only [pick, dite_eq_left (hc t ht)]; exact (hc t ht).choose_spec
  let S : Set V := {v | IsSink G T A v ∧ (Shared T v ∨ ∃ t ∈ T, v = pick t ∧ ∀ u ∈ t, IsSink G T A u → ¬Shared T u)}
  obtain ⟨t, ht, miss⟩ := unc S (by
    rintro a ⟨sa, ha⟩ b ⟨sb, hb⟩ hab
    have no : ¬MayBeat G T a b := fun h => (hA a b h).elim (sa.2 b h) fun h' => sb.2 a ⟨h.1.symm, sa.1, h.2.2.elim
      (fun e => Or.inl fun t ht bt at' => e t ht at' bt) fun e => Or.inr e.symm⟩ h'
    -- the two rays lie in a common base and are not both centres
    have com : ∃ t ∈ T, a ∈ t ∧ b ∈ t := by
      by_contra h; push Not at h; exact no ⟨hab, sb.1, Or.inl h⟩
    have ns : ¬(Shared T a ∧ Shared T b) := fun h => no ⟨hab, sb.1, Or.inr h⟩
    obtain ⟨t, ht, at', bt⟩ := com
    have priv : ∀ {v s}, ¬Shared T v → v ∈ t → s ∈ T → v ∈ s → s = t := fun {v s} h vt hs vs => by
      by_contra ne; exact h ⟨s, hs, t, ht, ne, vs, vt⟩
    by_cases s1 : Shared T a
    · obtain ⟨s, hs, e, h⟩ := hb.resolve_left fun h => ns ⟨s1, h⟩
      have := priv (fun h => ns ⟨s1, h⟩) bt hs (e ▸ (pick_spec s hs).1)
      exact h a (this ▸ at') sa s1
    · obtain ⟨s, hs, e, h⟩ := ha.resolve_left s1
      have es := priv s1 at' hs (e ▸ (pick_spec s hs).1)
      by_cases s2 : Shared T b
      · exact h b (es ▸ bt) sb s2
      · obtain ⟨s', hs', e', -⟩ := hb.resolve_left s2
        have es' := priv s2 bt hs' (e' ▸ (pick_spec s' hs').1)
        exact hab.ne (by rw [e, e', es, es']))
  by_cases h : ∃ u ∈ t, IsSink G T A u ∧ Shared T u
  · obtain ⟨u, ut, su, sh⟩ := h
    exact miss u ut ⟨su, Or.inl sh⟩
  · push Not at h
    exact miss _ (pick_spec t ht).1 ⟨(pick_spec t ht).2, Or.inr ⟨t, ht, rfl, h⟩⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- Arrows towards the stronger ray. -/
def Arrow (x : V → E) (p : E) (v u : V) : Prop := share p (x v) < share p (x u)

/-- The directions at which `v` wins a base without a sink. -/
def StarS (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) : Set E :=
  {p | ∃ t ∈ through T v, WinsAt x p t v ∧ ∀ y ∈ t, ¬IsSink G T (Arrow x p) y}

/-- **The winners of bases without a sink cover the sphere.** -/
theorem cover_sink (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hG : GraphUncolourable G T) :
    1 ≤ ∑ v with Covered T v, dir.real (StarS G T x v) := by
  have h : ∀ᵐ p ∂dir, p ∈ ⋃ v ∈ Finset.univ.filter (Covered T), StarS G T x v := by
    filter_upwards [ties_ae hx] with p tie
    obtain ⟨t, ht, hs⟩ := orientation_rule G T (Arrow x p) (fun t ht => (hT t ht).isClique)
      (fun v u h => lt_or_gt_of_ne (tie v u h.1)) hG
    obtain ⟨v, hv, hm⟩ := t.exists_max_image (fun v => share p (x v)) (Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num))
    exact Set.mem_biUnion (x := v) (by simpa using ⟨t, ht, hv⟩)
      ⟨t, mem_through.2 ⟨ht, hv⟩, fun w hw hwv => (hm w hw).lt_of_ne (tie w v ((hT t ht).isClique hw hv hwv)), hs⟩
  have h1 : dir.real (⋃ v ∈ Finset.univ.filter (Covered T), StarS G T x v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact h1.symm.le.trans (measureReal_biUnion_finset_le _ _)

/-- The blockers of a private ray are its extra neighbours. -/
lemma beat_private {v u : V} (hv : (through T v).card = 1) : MayBeat G T v u ↔ u ∈ ext G T v := by
  have ns : ¬Shared T v := fun h => by have := shared_iff.1 h; omega
  rw [mem_ext]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact ⟨⟨h1, h3⟩, covered_iff.2 hv.ge, h2⟩
    · exact absurd h3.1 ns
  · rintro ⟨h1, -, h2⟩; exact ⟨h1.1, h2, Or.inl h1.2⟩

lemma sink_private {v : V} {p : E} (hv : (through T v).card = 1) (h : ∀ z ∈ ext G T v, share p (x z) < share p (x v)) :
    IsSink G T (Arrow x p) v := ⟨covered_iff.2 hv.ge, fun u hu => (h u ((beat_private hv).1 hu)).not_gt⟩

/-- **A winner of a base without a sink is beaten and not replaced.** -/
theorem star_sub (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (v : V) : StarS G T x v ⊆ Star G T x v := by
  rintro p ⟨t, ht, w, ns⟩
  obtain ⟨tT, vt⟩ := mem_through.1 ht
  refine ⟨?_, ?_⟩
  · have := ns v vt
    unfold IsSink at this
    push Not at this
    obtain ⟨u, hu, a⟩ := this ⟨t, tT, vt⟩
    have a : share p (x v) < share p (x u) := a
    have ut : u ∉ t := fun h => (w u h hu.1.ne').not_gt a
    refine ⟨t, ht, w, u, (counts_mem hT hL ht).2 ?_, a⟩
    obtain ⟨h1, h2, h3⟩ := hu
    by_cases c : ∃ s ∈ T, v ∈ s ∧ u ∈ s
    · obtain ⟨s, hs, vs, us⟩ := c
      have sh := (h3.resolve_left fun h => h s hs vs us).2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, Finset.mem_erase.2 ⟨fun e => ut (e ▸ us), mem_through.2 ⟨hs, vs⟩⟩,
        mem_mt.2 ⟨h1.ne', us, sh⟩⟩)
    · push Not at c
      exact Finset.mem_union_left _ (mem_ext.2 ⟨⟨h1, c⟩, ⟨t, tT, vt⟩, h2⟩)
  · rintro ⟨s, -, -, only, y, ys, -, av⟩
    obtain rfl := only t tT ⟨vt, w⟩
    exact ns y ys (sink_private av.1 fun z hz => (av.2 z hz).2)

lemma m_sink (v : V) : Measurable fun p => IsSink G T (Arrow x p) v := by
  unfold IsSink Arrow
  exact measurable_const.and (Measurable.forall fun u => measurable_const.imp (m_lt _ _).not)

lemma m_starS (v : V) : MeasurableSet (StarS G T x v) := by
  refine measurableSet_setOfPred.2 (Measurable.exists fun t => measurable_const.and ((m_wins x t v).and
    (Measurable.forall fun y => measurable_const.imp (m_sink y).not)))

/-- **The reflection step.** -/
theorem stepS (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {a v z : V} {t : Finset V}
    (ht : t ∈ through T a) (hv : v ∈ t) (pv : (through T v).card = 1) (hz : ext G T v = {z}) :
    2 * mass (StarS G T x a ∩ On G T x a t) ≤
      mass (On G T x a t) + mass (On G T x a t ∩ Blocked (uv x a) (uv x v) (uv x z)) := by
  have := half (a := uv x a) (S := StarS G T x a ∩ On G T x a t) (B := Blocked (uv x a) (uv x v) (uv x z))
    ((m_starS a).inter (m_on a t)) Set.inter_subset_right (on_refl hx hT ht) (by
      intro p hp hB hS hS'
      have av : ∀ q, q ∈ On G T x a t → share q (uv x z) < share q (uv x v) → q ∉ StarS G T x a := by
        rintro q ⟨-, h1, h2⟩ hc ⟨s, hs, ws, ns⟩
        obtain rfl := h2 s hs ws
        refine ns v hv (sink_private pv fun z' hz' => ?_)
        rw [hz, Finset.mem_singleton] at hz'; subst hz'
        unfold uv at hc; rwa [share_unit, share_unit] at hc
      by_cases h1 : share p (uv x z) < share p (uv x v)
      · exact av p hp h1 hS.1
      · by_cases h2 : share (refl (uv x a) p) (uv x z) < share (refl (uv x a) p) (uv x v)
        · exact av _ (on_refl hx hT ht p hp) h2 hS'.1
        · exact hB ⟨h1, h2⟩)
  unfold mass; linarith

/-- The blocked part of the raw event of a private ray `a` with the private mate `v`. -/
theorem blocked_part (hM : MirrorEstimate) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {a v z : V} {t : Finset V} (ht : t ∈ through T a) (hv : v ∈ t) (hva : v ≠ a) (pv : (through T v).card = 1) (hz : ext G T v = {z}) :
    (155524 - 101200 ≤ dl G T x v ∧ ∃ w ∈ t, w ≠ v ∧ 0.07252 ≤ dir.real {p | TwoAverages.Cand p (uv x v) ∧
      (TwoAverages.Cand p (uv x a) ∨ TwoAverages.Cand p (uv x w)) ∧ TwoAverages.Cand p (uv x z)}) ∨
    mass (On G T x a t ∩ Blocked (uv x a) (uv x v) (uv x z)) ≤ 2 * dl G T x v + 17000 := by
  obtain ⟨tT, hat⟩ := mem_through.1 ht
  obtain ⟨w, h1, h2, e⟩ := TakeOver.third (hT t tT) hat hv hva.symm
  have h3 : G.Adj a v := (hT t tT).isClique hat hv hva.symm
  have fr := frame_of hx h3 h1 h2
  have vz : G.Adj v z := (mem_ext.1 (show z ∈ ext G T v by rw [hz]; simp)).1.1
  have R := hM _ _ _ (uv x z) fr (StarBases.norm_un (hx.ne_zero _)) (StarBases.inner_un (hx.orth _ _ vz))
  rw [dl_eq hT hL (x := x) (mem_through.2 ⟨tT, hv⟩) (by rw [e]; ext; simp; tauto) hva.symm h2.ne' pv hz] at R
  rcases R with ⟨r1, r2⟩ | R
  · exact Or.inl ⟨r1, w, by rw [e]; simp, h2.ne', r2⟩
  right
  refine (mass_mono ?_).trans R
  rintro p ⟨hp, hB⟩
  obtain ⟨⟨s, hs, hw, u, hu, hb⟩, -, h⟩ := hp
  obtain rfl := h s hs hw
  refine ⟨?_, hB⟩
  have au : G.Adj a u := hu.1
  simp only [uv, Set.mem_ofPred_eq, share_unit]
  refine ⟨⟨hw v hv hva, hw w (by rw [e]; simp) h1.ne'⟩, ?_⟩
  have := share_two_le (hx.ne_zero a) (hx.ne_zero u) (hx.orth _ _ au) p
  linarith

end SinksCandidates
