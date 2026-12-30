import ReflectedRepairs.Cover

/-!
# The reflection step (math-model 046, section 2)

`On G T x a t`: the directions at which `a` is a beaten winner and wins only the base `t`.  `v` is another ray of `t`,
private, with the only extra neighbour `z`.  `step`: at least half of the directions of `On` that are not bad are saved.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace ReflectedRepairs

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open FlatBudget TakeOver PatternRule
open TwoWinners (Winner)
open Polygon (Frame)
open StarBases (refl un)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- `a` is a beaten winner and wins only the base `t`. -/
def On (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a : V) (t : Finset V) : Set E :=
  {p | p ∈ Lo G T x a ∧ WinsAt x p t a ∧ ∀ s ∈ through T a, WinsAt x p s a → s = t}

lemma m_on (a : V) (t : Finset V) : MeasurableSet (On G T x a t) :=
  (m_lo a).inter (measurableSet_setOfPred.2 ((m_wins x t a).and
    (Measurable.forall fun s => measurable_const.imp ((m_wins x s a).imp measurable_const))))

/-- The mass, in units of `10⁻⁷`. -/
noncomputable def mass (S : Set E) : ℝ := 10 ^ 7 * dir.real S

lemma mass_nonneg (S : Set E) : 0 ≤ mass S := by unfold mass; positivity
lemma mass_mono {S S' : Set E} (h : S ⊆ S') : mass S ≤ mass S' := by
  unfold mass; gcongr; exact measure_ne_top _ _
lemma mass_union (S S' : Set E) : mass (S ∪ S') ≤ mass S + mass S' := by
  have := measureReal_union_le (μ := dir) S S'; unfold mass; linarith

/-- Two orthogonal rays have together at most the whole. -/
lemma share_two_le {a u : E} (ha : a ≠ 0) (hu : u ≠ 0) (h : ⟪a, u⟫_ℝ = 0) (p : E) :
    share p a + share p u ≤ ‖p‖ ^ 2 := by
  rw [Polygon.share_un, Polygon.share_un]
  have n1 := StarBases.norm_un ha
  have n2 := StarBases.norm_un hu
  have h12 : ⟪un a, un u⟫_ℝ = 0 := StarBases.inner_un h
  have := sq_nonneg ‖p - ⟪p, un a⟫_ℝ • un a - ⟪p, un u⟫_ℝ • un u‖
  rw [← real_inner_self_eq_norm_sq] at this ⊢
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h12, real_inner_comm (un a) (un u), real_inner_comm p] at this ⊢
  simp only [norm_smul, n1, n2, mul_one, Real.norm_eq_abs, sq_abs] at this
  nlinarith [this]

/-- The unit vector on the ray `v`. -/
noncomputable def uv (x : V → E) (v : V) : E := un (x v)

/-- The raw loss `d = A - P` of a private ray with one extra neighbour. -/
noncomputable def dl (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) : ℝ := 155524 - mass (Lo G T x v)

omit [Fintype V] in
lemma clear_un {v z : V} {p : E} : Clear (uv x v) (uv x z) p ↔ Clear (x v) (x z) p := by
  unfold Clear uv; rw [share_unit, share_unit]

omit [Fintype V] in
lemma lost_un {a b c y : V} {p : E} : p ∈ Lost (uv x a) (uv x b) (uv x c) (uv x y) ↔
    (share p (x b) < share p (x a) ∧ share p (x c) < share p (x a)) ∧ share p (x a) < share p (x y) := by
  unfold uv Lost; simp only [Set.mem_ofPred_eq, share_unit]

omit [Fintype V] in
lemma frame_of (hx : TakeOver.Position G x) {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) :
    Frame (uv x a) (uv x b) (uv x c) :=
  ⟨StarBases.norm_un (hx.ne_zero _), StarBases.norm_un (hx.ne_zero _), StarBases.norm_un (hx.ne_zero _),
    StarBases.inner_un (hx.orth _ _ h1), StarBases.inner_un (hx.orth _ _ h2), StarBases.inner_un (hx.orth _ _ h3)⟩

omit [Fintype V] in
lemma through_one {v : V} (h : (through T v).card = 1) {t : Finset V} (ht : t ∈ through T v) : through T v = {t} := by
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h
  rw [hs, Finset.mem_singleton] at ht; rw [hs, ht]

omit [Fintype V] in
/-- The comparisons of `a` with the rays orthogonal to it are those at the mirror image. -/
lemma refl_lt (hx : TakeOver.Position G x) {a u : V} (h : G.Adj a u) (p : E) :
    (share (refl (uv x a) p) (x u) = share p (x u)) ∧ share (refl (uv x a) p) (x a) = share p (x a) :=
  ⟨share_refl_orth (hx.orth _ _ h) p, share_refl_self _ p⟩

omit [Fintype V] in
lemma wins_refl (hx : TakeOver.Position G x) {a : V} {t : Finset V} (ht : G.IsNClique 3 t) (ha : a ∈ t) (p : E) :
    WinsAt x (refl (uv x a) p) t a ↔ WinsAt x p t a := by
  unfold WinsAt
  refine forall₂_congr fun w hw => forall_congr' fun hwa => ?_
  obtain ⟨h1, h2⟩ := refl_lt hx (ht.isClique ha hw hwa.symm) p
  rw [h1, h2]

omit [Fintype V] in
lemma on_refl (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {a : V} {t : Finset V}
    (ht : t ∈ through T a) (p : E) (hp : p ∈ On G T x a t) : refl (uv x a) p ∈ On G T x a t := by
  obtain ⟨⟨s, hs, hw, u, hu, hb⟩, h2, h3⟩ := hp
  have w : ∀ s ∈ through T a, (WinsAt x (refl (uv x a) p) s a ↔ WinsAt x p s a) := fun s hs =>
    wins_refl hx (cl hT s hs).1 (cl hT s hs).2 p
  refine ⟨⟨s, hs, (w s hs).2 hw, u, hu, ?_⟩, (w t ht).2 h2, fun r hr h => h3 r hr ((w r hr).1 h)⟩
  obtain ⟨h1, h2⟩ := refl_lt hx hu.1 p
  rw [h1, h2]; exact hb

/-- **The reflection step.** -/
theorem step (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {a v z : V} {t : Finset V}
    (ht : t ∈ through T a) (hv : v ∈ t) (hva : v ≠ a) (pv : (through T v).card = 1) (hz : ext G T v = {z}) :
    2 * mass (Star G T x a ∩ On G T x a t) ≤
      mass (On G T x a t) + mass (On G T x a t ∩ BadDir (uv x a) (uv x v) (uv x z)) := by
  have := half (a := uv x a) (S := Star G T x a ∩ On G T x a t) (B := BadDir (uv x a) (uv x v) (uv x z))
    ((m_star a).inter (m_on a t)) Set.inter_subset_right (on_refl hx hT ht) (by
      intro p hp hB hS hS'
      have av : ∀ q, q ∈ On G T x a t → Clear (uv x v) (uv x z) q → q ∉ Star G T x a := by
        rintro q ⟨-, h1, h2⟩ hc ⟨-, hr⟩
        refine hr ⟨t, (mem_through.1 ht).1, ⟨(mem_through.1 ht).2, h1⟩,
          fun s hs h => h2 s (mem_through.2 ⟨hs, h.1⟩) h.2, v, hv, hva, pv, fun z' hz' => ?_⟩
        rw [hz, Finset.mem_singleton] at hz'; subst hz'
        exact clear_un.1 hc
      by_cases h1 : Clear (uv x v) (uv x z) p
      · exact av p hp h1 hS.1
      · by_cases h2 : Clear (uv x v) (uv x z) (refl (uv x a) p)
        · exact av _ (on_refl hx hT ht p hp) h2 hS'.1
        · exact hB ⟨h1, h2⟩)
  unfold mass; linarith

/-- The raw event of a private ray with one extra neighbour is the event for its base and this neighbour. -/
lemma dl_eq (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {a v w z : V} {t : Finset V}
    (ht : t ∈ through T v) (e : t = {v, a, w}) (av : a ≠ v) (wv : w ≠ v)
    (pv : (through T v).card = 1) (hz : ext G T v = {z}) :
    dd (uv x a) (uv x v) (uv x w) (uv x z) = dl G T x v := by
  unfold dd dl mass
  congr 3
  ext p
  rw [lost_un]
  have th := through_one pv ht
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨t, ht, ?_, z, (counts_mem hT hL ht).2 (by rw [th]; simp [blk, hz]), h3⟩
    intro u hu huv
    rw [e] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [absurd rfl huv, h1, h2]
  · rintro ⟨s, hs, hw, u, hu, hb⟩
    rw [th, Finset.mem_singleton] at hs; subst hs
    have := (counts_mem hT hL ht).1 hu
    rw [th] at this; simp [blk, hz] at this; subst this
    exact ⟨⟨hw a (by rw [e]; simp) av, hw w (by rw [e]; simp) wv⟩, hb⟩

/-- **The estimates (6) in the system**: `a` and `v` two rays of the base `t`, `v` private with one extra neighbour. -/
theorem bad_part (hR : ReflectionBounds) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {a v z : V} {t : Finset V} (ht : t ∈ through T a) (hv : v ∈ t) (hva : v ≠ a) (pv : (through T v).card = 1)
    (hz : ext G T v = {z}) :
    mass (On G T x a t ∩ BadDir (uv x a) (uv x v) (uv x z)) ≤
      (blk G T a ((through T a).erase t)).card * (dl G T x v + 25000) ∧
    (dl G T x v < 71000 →
      mass (On G T x a t ∩ BadDir (uv x a) (uv x v) (uv x z)) ≤
        (blk G T a ((through T a).erase t)).card * (dl G T x v + 400) ∧
      mass (On G T x a t ∩ BadDir (uv x a) (uv x v) (uv x z)) ≤ 2 * dl G T x v + 160000) := by
  obtain ⟨tT, hat⟩ := mem_through.1 ht
  obtain ⟨w, h1, h2, e⟩ := TakeOver.third (hT t tT) hat hv hva.symm
  have h3 : G.Adj a v := (hT t tT).isClique hat hv hva.symm
  have fr := frame_of hx h3 h1 h2
  have vz : G.Adj v z := (mem_ext.1 (show z ∈ ext G T v by rw [hz]; simp)).1.1
  have R := hR _ _ _ (uv x z) fr (StarBases.norm_un (hx.ne_zero _)) (StarBases.inner_un (hx.orth _ _ vz))
  rw [dl_eq hT hL (x := x) (mem_through.2 ⟨tT, hv⟩) (by rw [e]; ext; simp; tauto) hva.symm h2.ne' pv hz] at R
  have sub : On G T x a t ∩ BadDir (uv x a) (uv x v) (uv x z) ⊆ ⋃ u ∈ blk G T a ((through T a).erase t),
      (Lost (uv x a) (uv x v) (uv x w) (uv x u) ∩ BadDir (uv x a) (uv x v) (uv x z)) := by
    rintro p ⟨⟨⟨s, hs, hw, u, hu, hb⟩, -, h⟩, hB⟩
    obtain rfl := h s hs hw
    simp only [Set.mem_iUnion]
    exact ⟨u, (counts_mem hT hL hs).1 hu, lost_un.2 ⟨⟨hw v hv hva, hw w (by rw [e]; simp) h1.ne'⟩, hb⟩, hB⟩
  have cnt : ∀ K : ℝ, (∀ y, ‖y‖ = 1 → ⟪uv x a, y⟫_ℝ = 0 → 10 ^ 7 * dir.real
      (Lost (uv x a) (uv x v) (uv x w) y ∩ BadDir (uv x a) (uv x v) (uv x z)) ≤ K) →
      mass (On G T x a t ∩ BadDir (uv x a) (uv x v) (uv x z)) ≤ (blk G T a ((through T a).erase t)).card * K := by
    intro K hK
    have := (measureReal_mono (μ := dir) sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    unfold mass
    refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans ?_
    rw [Finset.mul_sum, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun u hu => hK _ (StarBases.norm_un (hx.ne_zero _))
      (StarBases.inner_un (hx.orth _ _ (adj_blk hT (Finset.erase_subset _ _) hu)))
  refine ⟨cnt _ fun y h1 h2 => (R.1 y h1 h2).1, fun hd => ⟨cnt _ fun y h1 h2 => (R.1 y h1 h2).2 hd, ?_⟩⟩
  refine (mass_mono ?_).trans (R.2 hd)
  rintro p ⟨hp, hB⟩
  obtain ⟨⟨s, hs, hw, u, hu, hb⟩, -, h⟩ := hp
  obtain rfl := h s hs hw
  refine ⟨?_, hB⟩
  have au : G.Adj a u := hu.1
  simp only [uv, Set.mem_ofPred_eq, share_unit]
  refine ⟨⟨hw v hv hva, hw w (by rw [e]; simp) h1.ne'⟩, ?_⟩
  have := share_two_le (hx.ne_zero a) (hx.ne_zero u) (hx.orth _ _ au) p
  linarith

/-- An always available mate: a private ray without extra neighbours. -/
theorem always {a v : V} {t : Finset V}
    (ht : t ∈ through T a) (hv : v ∈ t) (hva : v ≠ a) (pa : (through T a).card = 1) (pv : (through T v).card = 1)
    (hz : ext G T v = ∅) : Star G T x a = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro p ⟨⟨s, hs, hw, -⟩, hr⟩
  have th := through_one pa ht
  rw [th, Finset.mem_singleton] at hs; subst hs
  exact hr ⟨s, (mem_through.1 ht).1, ⟨(mem_through.1 ht).2, hw⟩, fun r hr h => by
    have : r ∈ through T a := mem_through.2 ⟨hr, h.1⟩
    rwa [th, Finset.mem_singleton] at this, v, hv, hva, pv, by simp [hz]⟩

omit [Fintype V] in
/-- For a private ray the raw event is `On`. -/
lemma on_private {a : V} {t : Finset V} (ht : t ∈ through T a) (pa : (through T a).card = 1) :
    On G T x a t = Lo G T x a := by
  have th := through_one pa ht
  ext p; constructor
  · exact fun h => h.1
  · rintro ⟨s, hs, hw, h⟩
    rw [th, Finset.mem_singleton] at hs; subst hs
    exact ⟨⟨s, ht, hw, h⟩, hw, fun r hr _ => by rwa [th, Finset.mem_singleton] at hr⟩

end ReflectedRepairs
