import BlockedCandidates.Angle

/-!
# What a private ray with one extra neighbour offers to the other two rays of its base (046f, section 5)

`Offer a t J`: among the directions at which `a` wins only `t` and is beaten, all but `J` are halved by the reflection, and all but `J/2` if only one ray can beat `a`
there.  `offers`: a private ray `v` with `m = 1` has an angle `θ`; `LL θ` is its raw cost, `CC θ` its candidate cost, and it offers `JJ θ` and `JJ (π/2 - θ)` to the
two others.  `centre_ok`: a centre takes one offer in each of its bases and still pays only its price.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules ReflectedRepairs SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule
open Mates (at')
open SixCycles (savS savS_nonneg star_savS)
open TwoAverages (Cand)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- All but `J` of the directions at which `a` wins only `t` are halved. -/
def Offer (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a : V) (t : Finset V) (J : ℝ) : Prop :=
  mass (On G T x a t) - J ≤ 2 * savS G T x a t ∧
    ((blk G T a ((through T a).erase t)).card ≤ 1 → mass (On G T x a t) - J / 2 ≤ 2 * savS G T x a t)

section
variable (hx : Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
include hx hT hL

lemma offer_bad {a v w z : V} {t : Finset V} (ht : t ∈ T) (e : t = {v, a, w}) (va : v ≠ a) (vw : v ≠ w) (aw : a ≠ w)
    (pv : (through T v).card = 1) (hz : ext G T v = {z}) :
    Offer G T x a t (10 ^ 7 * dir.real (BadS (uv x a) (uv x v) (uv x w) (uv x z))) := by
  have vt : v ∈ t := by rw [e]; simp
  have at' : a ∈ t := by rw [e]; simp
  have wt : w ∈ t := by rw [e]; simp
  have ta := mem_through.2 ⟨ht, at'⟩
  have cl := (hT t ht).isClique
  have fr := frame_of hx (cl at' vt va.symm) (cl at' wt aw) (cl vt wt vw)
  have vz : G.Adj v z := (mem_ext.1 (show z ∈ ext G T v by rw [hz]; simp)).1.1
  have st := stepS hx hT ta vt pv hz
  have half := fun y (ny : ‖y‖ = 1) (ay : ⟪uv x a, y⟫_ℝ = 0) =>
    half_bad fr (z := uv x z) (StarBases.norm_un (hx.ne_zero z)) (StarBases.inner_un (hx.orth _ _ vz)) ny ay
  -- a beaten winner that wins only `t`
  have sub : ∀ p ∈ On G T x a t ∩ Blocked (uv x a) (uv x v) (uv x z), p ∈ BadS (uv x a) (uv x v) (uv x w) (uv x z) ∧
      ∃ u ∈ blk G T a ((through T a).erase t), share p (uv x a) < share p (uv x u) := by
    rintro p ⟨⟨⟨s, hs, hw, u, hu, hb⟩, -, h⟩, hB⟩
    obtain rfl := h s hs hw
    have s2 := share_two_le (hx.ne_zero a) (hx.ne_zero u) (hx.orth _ _ hu.1) p
    refine ⟨⟨?_, hB⟩, u, (counts_mem hT hL hs).1 hu, by unfold uv; rw [share_unit, share_unit]; exact hb⟩
    simp only [uv, Set.mem_ofPred_eq, share_unit]
    exact ⟨⟨hw v vt va, hw w wt aw.symm⟩, by linarith⟩
  unfold Offer savS
  constructor
  · have := mass_mono fun p hp => (sub p hp).1
    unfold mass at *; linarith
  · intro h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
    · have := mass_mono (S' := ∅) fun p hp => by
        obtain ⟨-, u, hu, -⟩ := sub p hp
        rw [Finset.card_eq_zero.1 h] at hu; simp at hu
      have p0 : 0 ≤ dir.real (BadS (uv x a) (uv x v) (uv x w) (uv x z)) := measureReal_nonneg
      have m0 : mass (∅ : Set E) = 0 := by simp [mass]
      linarith
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h
      have ya : G.Adj a y := adj_blk hT (Finset.erase_subset _ _) (show y ∈ blk G T a ((through T a).erase t) by rw [hy]; simp)
      have := mass_mono (S' := BadS (uv x a) (uv x v) (uv x w) (uv x z) ∩ {p | share p (uv x a) < share p (uv x y)}) fun p hp => by
        obtain ⟨h, u, hu, hb⟩ := sub p hp
        rw [hy, Finset.mem_singleton] at hu; subst hu
        exact ⟨h, hb⟩
      have hh := half (uv x y) (StarBases.norm_un (hx.ne_zero y)) (StarBases.inner_un (hx.orth _ _ ya))
      unfold mass at *; linarith

lemma on_ge {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t}) :
    mass (Lo G T x a) - vv (ex G T a + cm T t a) ≤ mass (On G T x a t) := by
  have hs : s ∈ through T a := by rw [h]; simp
  have ht : t ∈ through T a := by rw [h]; simp
  have et' : (through T a).erase t = {s} := by
    rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm)]
  have sub : Lo G T x a ⊆ On G T x a t ∪ LF x a {s} (blk G T a {t}) := by
    rintro p ⟨r, hr, hw, u, hu, hb⟩
    by_cases ws : WinsAt x p s a
    · refine Or.inr ⟨⟨s, by simp, ws⟩, u, ?_, hb⟩
      have hr' := hr
      have hu' := (counts_mem hT hL hr).1 hu
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
      rcases hr' with rfl | rfl
      · rwa [h, Finset.erase_insert (by simpa using hst)] at hu'
      · rw [et'] at hu'
        rcases Finset.mem_union.1 hu' with g | g
        · exact Finset.mem_union_left _ g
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
  have cc : (blk G T a {t}).card = ex G T a + cm T t a := by
    rw [card_blk hL (Finset.singleton_subset_iff.2 ht), Finset.sum_singleton]; rfl
  have lv := lf_vv hx (cl hT s hs).1 (cl hT s hs).2 (U := blk G T a {t})
    fun u hu => adj_blk hT (Finset.singleton_subset_iff.2 ht) hu
  rw [cc] at lv
  have m1 := (mass_mono sub).trans (mass_union _ _)
  have m2 : mass (LF x a {s} (blk G T a {t})) ≤ vv (ex G T a + cm T t a) := by unfold mass; linarith
  linarith

lemma lo_price {a : V} {i j : ℕ} (h : OfType T a i j) (hij : j ≤ i) : mass (Lo G T x a) ≤ price i j (ex G T a) := by
  obtain ⟨s, t, hst, e, e1, e2⟩ := h
  unfold price
  split_ifs with h2
  · have m2 : HighMultiplicity.mult T a = 2 := by unfold HighMultiplicity.mult; rw [e, Finset.card_pair hst]
    have := HighMultiplicity.lo_two hx hT hL m2
    have z : HighMultiplicity.zz T a = i + j := by unfold HighMultiplicity.zz; rw [e, Finset.sum_pair hst, e1, e2]
    have m : HighMultiplicity.most T a = i := by
      unfold HighMultiplicity.most; rw [e, Finset.sup_insert, Finset.sup_singleton, e1, e2]; exact sup_eq_left.2 hij
    rw [z, m, Nat.add_sub_cancel_left] at this
    unfold HighMultiplicity.costTwo at this
    rw [if_pos h2] at this
    refine this.trans ?_
    unfold HighMultiplicity.capped
    push_cast
    have := min_le_right (404402 : ℝ) (vv (ex G T a + j))
    linarith
  · have := table two_centre_bounds hx hT hL hst e
    change _ ≤ ((us (cm T s a) (cm T t a) (ex G T a) : ℕ) : ℝ) at this
    rw [e1, e2] at this
    unfold us at this
    rwa [max_eq_left hij, min_eq_right hij] at this
end

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hx hT

/-- **A private ray with one extra neighbour.** -/
theorem offers {a v w z : V} {t : Finset V} (ht : t ∈ T) (e : t = {v, a, w}) (va : v ≠ a) (vw : v ≠ w) (aw : a ≠ w)
    (pv : (through T v).card = 1) (hz : ext G T v = {z}) :
    ∃ θ ∈ Set.Icc 0 (Real.pi / 2), mass (Lo G T x v) = LL θ ∧ cc G T x v = CC θ ∧ Offer G T x a t (JJ θ) ∧
      Offer G T x w t (JJ (Real.pi / 2 - θ)) := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have vt : v ∈ t := by rw [e]; simp
  have at' : a ∈ t := by rw [e]; simp
  have wt : w ∈ t := by rw [e]; simp
  have cl := (hT t ht).isClique
  have vz : G.Adj v z := (mem_ext.1 (show z ∈ ext G T v by rw [hz]; simp)).1.1
  have fr := frame_of hP (cl vt at' va) (cl vt wt vw) (cl at' wt aw)
  have fr' := frame_rot fr
  obtain ⟨w', hw, θ, hθ, zz⟩ := quarter fr (StarBases.norm_un (hP.ne_zero z)) (StarBases.inner_un (hP.orth _ _ vz))
  change uv x z = _ ∨ uv x z = _ at zz
  have o1 := offer_bad hP hT hL ht e va vw aw pv hz (x := x)
  have o2 := offer_bad hP hT hL ht (a := w) (w := a) (by rw [e]; ext; simp; tauto) vw va aw.symm pv hz (x := x)
  rw [bad_eq fr' hw zz] at o1
  -- the other mate
  have flip : ∃ a', (a' = uv x a ∨ a' = -uv x a) ∧ (uv x z = Mates.at' (uv x w) a' (Real.pi / 2 - θ) ∨
      uv x z = -Mates.at' (uv x w) a' (Real.pi / 2 - θ)) := by
    rcases hw with rfl | rfl
    · exact ⟨_, Or.inl rfl, by rw [at_comp]; exact zz⟩
    · refine ⟨_, Or.inr rfl, ?_⟩
      have : Mates.at' (uv x a) (-uv x w) θ = -Mates.at' (uv x w) (-uv x a) (Real.pi / 2 - θ) := by
        rw [at_comp]; unfold Mates.at'; module
      rw [this, neg_neg] at zz; exact zz.symm
  obtain ⟨a', ha', zz'⟩ := flip
  rw [bad_eq (frame_rot (frame_swap fr)) ha' zz'] at o2
  refine ⟨θ, hθ, ?_, ?_, o1, o2⟩
  · have d := dl_eq hT hL (x := x) (mem_through.2 ⟨ht, vt⟩) e va.symm vw.symm pv hz
    unfold dd dl at d
    rw [lost_eq fr' hw zz] at d
    linarith
  · have c := cc_eq hx hT (x := x) pv
    have h0 := SharedOnce.pr_mean hx hT (priv_of pv).1 (show z ∈ ext G T v by rw [hz]; simp)
    rw [hz, Finset.card_singleton, Nat.cast_one, one_mul] at c
    rw [c, ← mark_eq fr' hw zz, ← h0]
    have m := measureReal_inter_add_sdiff (μ := dir) (s := SharedOnce.Pr x v z)
      ((TwoAverages.measurable_cand (uv x a)).union (TwoAverages.measurable_cand (uv x w)))
    have e1 : SharedOnce.Pr x v z ∩ ({p | Cand p (uv x a)} ∪ {p | Cand p (uv x w)}) = SharedOnce.Bo G T x v := by
      ext p
      simp only [SharedOnce.Pr, SharedOnce.Bo, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, hz, Finset.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
        · exact ⟨h1, ⟨t, ht, vt, a, at', va.symm, h3⟩, h2⟩
        · exact ⟨h1, ⟨t, ht, vt, w, wt, vw.symm, h3⟩, h2⟩
      · rintro ⟨h1, ⟨B, hB, vB, u, uB, uv', hu⟩, h2⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        have : B = t := Finset.card_le_one.1 pv.le _ (mem_through.2 ⟨hB, vB⟩) _ (mem_through.2 ⟨ht, vt⟩)
        subst this
        rw [e] at uB; simp only [Finset.mem_insert, Finset.mem_singleton] at uB
        rcases uB with rfl | rfl | rfl
        exacts [absurd rfl uv', Or.inl hu, Or.inr hu]
    have e2 : SharedOnce.Pr x v z \ ({p | Cand p (uv x a)} ∪ {p | Cand p (uv x w)}) =
        {p | (Cand p (uv x v) ∧ Cand p (uv x z)) ∧ ¬(Cand p (uv x a) ∨ Cand p (uv x w))} := rfl
    rw [e1, e2] at m
    rw [← m]; ring
end

end BlockedCandidates
