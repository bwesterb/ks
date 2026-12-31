import TwoThreefold.Place
import TwoThreefold.Graph

/-!
# A base of multiplicities `(3,3,1)` among twelve bases gives a form (math-model 056n, sections 1 to 4)
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult
open TwelveInterior hiding pos
open SevenApart30

namespace TwoThreefold

open Place

variable {V : Type} [Fintype V] {x : V → E}

lemma bases_eq : bases (orthGraph x) = SixResidual.allBases x := rfl

/-- The same finite set with any decision procedures. -/
lemma bases_clique {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableEq W] [DecidableRel G.Adj] : bases G = G.cliqueFinset 3 := by
  ext t; simp only [bases, SimpleGraph.mem_cliqueFinset_iff]

/-! ### Bounds for any system on at most thirty rays -/

section Any
variable (h : IsKS x)
include h

lemma unc : GraphUncolourable (orthGraph x) (bases (orthGraph x)) := fun c hc =>
  (ks_system h).2 c fun v hv w hw hvw o => hc v hv w hw ⟨hvw, o⟩

lemma noSquare : NoSquare (orthGraph x) := fun _ _ _ _ ac bd h1 h2 h3 h4 =>
  BowTies.no_ring_of_four ⟨h.ne_zero, h.not_parallel⟩ ac bd h1.2 h2.2 h3.2 h4.2

/-- 024d in terms of the graph: at least five bases untouched by a ray. -/
lemma five_free (h30 : Fintype.card V ≤ 30) (v : V) : 5 ≤ (free (orthGraph x) v).card := by
  refine (FiveUntouched.fiveUntouched30 x h h30 v).trans (Finset.card_le_card fun s hs => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  exact mem_free.2 ⟨h1, fun u hu a => h2 u hu a.2⟩

/-- **`k(x) + r(x) ≤ T - 5`** on at most thirty rays, any number `T` of bases. -/
theorem load_bound (h30 : Fintype.card V ≤ 30) (v : V) :
    load (orthGraph x) v + mul (orthGraph x) v + 5 ≤ (bases (orthGraph x)).card := by
  have a := touched_card (noSquare h) v
  have b := free_add_touched (G := orthGraph x) v
  have c := five_free h h30 v
  omega

/-- **`k(x) + k(y) ≤ T - 4`** for an extra pair, any number of rays (rule 2 of round 22). -/
theorem pair_load_bound {v w : V} (hvw : (orthGraph x).Adj v w) (hn : ¬Together (orthGraph x) v w) :
    load (orthGraph x) v + load (orthGraph x) w + 4 ≤ (bases (orthGraph x)).card := by
  have a := touched_pair (noSquare h) hvw hn
  have b := TriangleRules.rule2 (orthGraph x) x ⟨h.ne_zero, h.not_parallel, fun _ _ h => h.2⟩ (unc h) v w hvw
    (by rintro ⟨u, h1, h2⟩; exact hn ⟨_, triangle hvw h1 h2, by simp, by simp⟩)
  have c := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => ∀ u ∈ t, ¬(orthGraph x).Adj v u ∧ ¬(orthGraph x).Adj w u)
  have d : (bases (orthGraph x)).filter (fun t => ¬∀ u ∈ t, ¬(orthGraph x).Adj v u ∧ ¬(orthGraph x).Adj w u) =
      touched (orthGraph x) v ∪ touched (orthGraph x) w := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_union, mem_touched]
    constructor
    · rintro ⟨h1, h2⟩
      push Not at h2
      obtain ⟨u, hu, h2⟩ := h2
      by_cases h3 : (orthGraph x).Adj v u
      exacts [Or.inl ⟨h1, u, hu, h3⟩, Or.inr ⟨h1, u, hu, h2 h3⟩]
    · rintro (⟨h1, u, hu, h3⟩ | ⟨h1, u, hu, h3⟩)
      exacts [⟨h1, fun h => (h u hu).1 h3⟩, ⟨h1, fun h => (h u hu).2 h3⟩]
  rw [d, a] at c
  have b' : 4 ≤ ((bases (orthGraph x)).filter fun t => ∀ u ∈ t, ¬(orthGraph x).Adj v u ∧ ¬(orthGraph x).Adj w u).card := by
    rw [bases_clique (G := orthGraph x)]; convert b
  omega

end Any

/-! ### A frame of rays -/

section Frame
variable {e : Fin 3 → E} {p : Fin 3 → V} (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) (hp : ∀ i, OnLine x (e i) (p i))
include hx hp

lemma adj_axis (i : Fin 3) (v : V) : (orthGraph x).Adj (p i) v ↔ ⟪e i, x v⟫_ℝ = 0 := by
  obtain ⟨r, hr⟩ := hp i
  have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero (p i) (by rw [hr, zero_smul])
  constructor
  · intro h
    have := h.2
    rw [hr, real_inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left r0
  · intro h
    refine ⟨?_, by rw [hr, real_inner_smul_left, h, mul_zero]⟩
    rintro rfl
    have h0 : ⟪x (p i), x (p i)⟫_ℝ = 0 := by
      conv_lhs => rw [show x (p i) = r • e i from hr]
      rw [real_inner_smul_left, real_inner_smul_right]
      rw [hr, real_inner_smul_right] at h
      rw [h, mul_zero]
    exact hx.ne_zero _ (inner_self_eq_zero.1 h0)

lemma free_eq (i : Fin 3) : free (orthGraph x) (p i) = QuadrantSwitches.untouched x (SixResidual.allBases x) (e i) := by
  ext t
  rw [mem_free, QuadrantSwitches.mem_untouched]
  exact and_congr_right' (forall₂_congr fun v _ => not_congr (adj_axis hx hp i v))

lemma mem_residual_iff {t : Finset V} : t ∈ residual x (SixResidual.allBases x) e ↔ t ∈ bases (orthGraph x) ∧ ∀ j, p j ∉ t := by
  rw [mem_residual]
  exact and_congr_right' ⟨fun h j hj => h _ hj j (hp j), fun h v hv i hi => h i (onLine_unique hx (hp i) hi ▸ hv)⟩

include he

/-- **The remaining bases are the untouched bases and the sides**, for every label. -/
lemma sides_add_free (hT : Realizes x (SixResidual.allBases x)) (i : Fin 3) :
    (sides (orthGraph x) (placeOf x e) p i).card + (free (orthGraph x) (p i)).card = (residual x (SixResidual.allBases x) e).card := by
  have P := placed_of hx he hp
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext t
    rw [Finset.mem_union, mem_residual_iff hx hp, mem_free, sides, Finset.mem_filter]
    constructor
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · refine ⟨h1, fun j hj => ?_⟩
        by_cases hij : j = i
        · subst hij
          obtain ⟨y, hy, h3⟩ := (mem_touched.1 (touched_of_mem h1 hj)).2
          exact h2 y hy h3
        · exact h2 _ hj ((P.axis_adj i _).2 (Or.inl ⟨j, hij, rfl⟩))
    · rintro ⟨h1, h2⟩
      by_cases h3 : ∀ v ∈ t, ¬(orthGraph x).Adj (p i) v
      · exact Or.inr ⟨h1, h3⟩
      · push Not at h3
        obtain ⟨v, hv, h3⟩ := h3
        rcases (P.axis_adj i v).1 h3 with ⟨j, -, rfl⟩ | hs
        · exact absurd hv (h2 j)
        · exact Or.inl ⟨h1, h2, v, hv, hs⟩
  · rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨-, -, v, hv, hs⟩ := Finset.mem_filter.1 h1
    exact (mem_free.1 h2).2 v hv ((P.axis_adj i v).2 (Or.inr hs))

/-- **051l for the groups**, in terms of places, for every system with at least five untouched bases at the axis. -/
theorem groups_of (h : IsKS x) (i : Fin 3) (h5 : 5 ≤ (free (orthGraph x) (p i)).card) : Groups (orthGraph x) (placeOf x e) p i := by
  have hT := (ks_system h).1
  have hK := (ks_system h).2
  have P := placed_of hx he hp
  have n0 : ∀ v, at_ x e v ≠ 0 := fun v => coords_ne he (hx.ne_zero v)
  obtain ⟨b, B⟩ := exists_listing hT (e := e) rfl
  have W := weights_of hx hT hK he B i
  have fe := free_eq hx hp i
  have cf := card_far hx hT he B i
  rw [← fe] at cf
  have pl : ∀ {v s}, placeOf x e v = plane i s → Pl i (at_ x e v) := fun h => ((place_plane (n0 _)).1 h).1
  have nr : ∀ {v s}, placeOf x e v = plane i s → at_ x e v ∈ planeRays x e i := fun h => mem_planeRays.2 ⟨_, pl h, rfl⟩
  have adj : ∀ {v w}, (orthGraph x).Adj v w ↔ dot (at_ x e v) (at_ x e w) = 0 := fun {v w} =>
    ⟨fun h => (orth_iff he).1 h.2, fun h => ⟨by rintro rfl; exact EssentialBases.dot_self_ne (n0 _) h, (orth_iff he).2 h⟩⟩
  -- a ray of the plane, given by a vector
  have back : ∀ {g}, g ∈ planeRays x e i → ∃ v s, placeOf x e v = plane i s ∧ at_ x e v = g := fun hg => by
    obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hg; exact ⟨v, _, place_of_pl hv, rfl⟩
  have img : ∀ (k : Fin _) (Q : V → Prop), (∃ u ∈ Finset.univ.image (b k), Q u) ↔ ∃ j, Q (b k j) := fun k Q => by simp
  have we : ∀ v v' q, weight (orthGraph x) (placeOf x e) (p i) v v' q = SevenApart30.load (fam x e b) i (at_ x e v) (at_ x e v') q := by
    intro v v' q
    unfold weight SevenApart30.load
    rw [fe]
    refine (count_far hx hT he B i fun m _ => ?_).symm
    rw [img m fun u => placeOf x e u = inner q ∧ ((orthGraph x).Adj v u ∨ (orthGraph x).Adj v' u)]
    exact exists_congr fun j => and_congr (place_inner (n0 _)).symm (or_congr adj.symm adj.symm)
  have key : ∀ h h' s s', placeOf x e h = plane i s → placeOf x e h' = plane i s' → (orthGraph x).Adj h h' →
      ∑ q, weight (orthGraph x) (placeOf x e) (p i) h h' q ≤ (free (orthGraph x) (p i)).card ∧
      ∀ q q', weight (orthGraph x) (placeOf x e) (p i) h h' q + 4 ≤ weight (orthGraph x) (placeOf x e) (p i) h h' q' + (free (orthGraph x) (p i)).card := by
    intro h h' s s' hh hh' o
    simp only [we]
    rw [← cf]
    exact ⟨W.sum _ (nr hh) _ (nr hh') (adj.1 o), W.range _ (nr hh) _ (nr hh') (adj.1 o)⟩
  refine ⟨?_, fun h h' s s' hh hh' o => (key h h' s s' hh hh' o).1, ?_, ?_, ?_⟩
  · rintro v ⟨⟨s, hs⟩, hv⟩
    have := W.single _ (nr hs) fun g hg o => by
      obtain ⟨w, s', hw, rfl⟩ := back hg
      exact hv w s' (adj.2 o) hw
    rw [cf] at this
    refine le_trans (le_of_eq ?_) this
    rw [fe]
    congr 1
    refine (count_far hx hT he B i fun m _ => ?_).symm
    rw [img m fun u => (orthGraph x).Adj v u]
    exact exists_congr fun j => adj.symm
  · intro h h' s s' hh hh' o q
    obtain ⟨h1, h2⟩ := key h h' s s' hh hh' o
    rw [Fin.sum_univ_four] at h1
    have a0 := h2 q 0; have a1 := h2 q 1; have a2 := h2 q 2; have a3 := h2 q 3
    fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at a0 a1 a2 a3 ⊢ <;> omega
  · intro h h' s s' hh hh' o q q' e1 e2
    obtain ⟨h1, h2⟩ := key h h' s s' hh hh' o
    rw [Fin.sum_univ_four] at h1
    have a0 := h2 q 0; have a1 := h2 q 1; have a2 := h2 q 2; have a3 := h2 q 3
    by_contra hqq
    fin_cases q <;> fin_cases q' <;> first
      | exact hqq rfl
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at a0 a1 a2 a3 e1 e2; omega)
  · intro v q hv hn
    by_cases hin : ∃ t ∈ free (orthGraph x) (p i), v ∈ t
    · obtain ⟨t, ht, hvt⟩ := hin
      obtain ⟨k, rfl⟩ := B.all t (untouched_residual hx hT he (fe ▸ ht))
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hvt
      have := W.alone k j ((place_inner (n0 _)).1 hv).ne fun g hg o => by
        obtain ⟨w, s', hw, rfl⟩ := back hg
        exact hn w s' (adj.2 (by rw [dot_comm]; exact o)) hw
      rw [cf] at this
      refine le_trans (le_of_eq ?_) this
      rw [fe]
      congr 1
      refine (count_far hx hT he B i fun m _ => ?_).symm
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact exists_congr fun j' => ⟨fun h => at_inj hx he h, fun h => by simp only [fam, h]⟩
    · push Not at hin
      rw [Finset.filter_eq_empty_iff.2 fun t ht => hin t ht, Finset.card_empty]; omega

end Frame

/-! ### Ray-criticality -/

lemma private_extra (h : ∀ v, Needed (orthGraph x) v) (hK : IsKS x) {v : V} (h1 : mul (orthGraph x) v = 1) :
    ∃ w, (orthGraph x).Adj v w ∧ ¬Together (orthGraph x) v w := by
  have C : Critical (orthGraph x) := ⟨bases_clique (G := orthGraph x) ▸ unc hK, h⟩
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
  have mt : ∀ s, s ∈ bases (orthGraph x) ∧ v ∈ s ↔ s = t := fun s => by
    rw [← Finset.mem_filter (p := fun s => v ∈ s), ht, Finset.mem_singleton]
  obtain ⟨tT, vt⟩ := (mt t).2 rfl
  obtain ⟨a, b, va, vb, ab, rfl⟩ := tri_mem (SimpleGraph.mem_cliqueFinset_iff.1 tT) vt
  obtain ⟨y, hy, ya, yb⟩ := C.third va vb ab
  refine ⟨y, hy, ?_⟩
  rintro ⟨s, hs, vs, ys⟩
  obtain rfl := (mt s).1 ⟨hs, vs⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ys
  rcases ys with rfl | rfl | rfl
  exacts [hy.ne rfl, ya rfl, yb rfl]

/-- A base with a private ray is essential. -/
lemma essential_of_private (h : ∀ v, Needed (orthGraph x) v) {v : V} (h1 : mul (orthGraph x) v = 1) {t : Finset V}
    (ht : t ∈ bases (orthGraph x)) (hv : v ∈ t) : EssentialBases.Essential x (SixResidual.allBases x) t := by
  obtain ⟨c, -, hc, hit⟩ := h v
  refine ⟨c, fun a ha b hb hab o => hc a ha b hb ⟨hab, o⟩, fun s hs hst => hit s (bases_clique (G := orthGraph x) ▸ hs) fun hvs => hst ?_⟩
  exact Finset.card_le_one.1 (le_of_eq h1) s (Finset.mem_filter.2 ⟨hs, hvs⟩) t (Finset.mem_filter.2 ⟨ht, hv⟩)

/-- **Section 3**: the extra neighbour of an unpaired normal `v` of the plane `i`.  `a` is an axis with `a ≠ i` in three bases, and
there are twelve bases.  Either `v` is in one base only, or all its mates are in one base only. -/
theorem normal_extra (h : IsKS x) {e : Fin 3 → E} {p : Fin 3 → V} (he : Orthonormal ℝ e) (hp : ∀ i, OnLine x (e i) (p i))
    {a : Fin 3} (h12 : (bases (orthGraph x)).card ≤ 9 + mul (orthGraph x) (p a)) {i : Fin 3} (hai : a ≠ i) {v : V}
    (hv : Unpaired (orthGraph x) (placeOf x e) i v) (h1 : 1 ≤ mul (orthGraph x) v)
    (hm : mul (orthGraph x) v = 1 ∨ ∀ w, (orthGraph x).Adj v w → Together (orthGraph x) v w → mul (orthGraph x) w = 1) :
    ∃ w q, placeOf x e w = inner q ∧ (orthGraph x).Adj v w ∧ ¬Together (orthGraph x) v w := by
  by_contra hno
  push Not at hno
  have hx := ks_rays h
  have P := placed_of hx he hp
  set G := orthGraph x
  obtain ⟨⟨s, hs⟩, hv⟩ := hv
  -- the only extra neighbour is the axis `i`
  have only : ∀ w, G.Adj v w → ¬Together G v w → w = p i := by
    intro w hw ht
    rcases hpl : placeOf x e w with j | ⟨j, s'⟩ | q
    · obtain rfl := (P.axis_iff j w).1 hpl
      rcases (P.axis_adj j v).1 hw.symm with ⟨j', -, rfl⟩ | ⟨s', hs'⟩
      · rw [(P.axis_iff j' _).2 rfl] at hs; cases hs
      · rw [hs] at hs'; cases hs'; rfl
    · obtain ⟨rfl, -⟩ := P.plane_adj v w i j s s' hw hs hpl
      exact absurd hpl (hv w s' hw)
    · exact absurd (hno w q hpl hw) ht
  have nav : ¬G.Adj v (p a) := fun hw => by
    rcases (P.axis_adj a v).1 hw.symm with ⟨j', -, rfl⟩ | ⟨s', hs'⟩
    · rw [(P.axis_iff j' _).2 rfl] at hs; cases hs
    · rw [hs] at hs'; cases hs'; exact hai rfl
  have vpa : v ≠ p a := by rintro rfl; rw [(P.axis_iff a _).2 rfl] at hs; cases hs
  have apart : ∀ t ∈ bases G, v ∈ t → p a ∉ t := fun t ht h1 h2 => nav ((mem_bases.1 ht).1 v h1 _ h2 vpa)
  let F := (bases G).filter fun t => p a ∉ t ∧ v ∉ t
  have cF : F.card ≤ 8 := by
    have c1 := Finset.card_filter_add_card_filter_not (s := bases G) (fun t => p a ∈ t)
    have c2 := Finset.card_filter_add_card_filter_not (s := (bases G).filter fun t => p a ∉ t) (fun t => v ∈ t)
    rw [Finset.filter_filter, Finset.filter_filter] at c2
    have c3 : (bases G).filter (fun t => p a ∉ t ∧ v ∈ t) = (bases G).filter fun t => v ∈ t :=
      Finset.filter_congr fun t ht => ⟨fun h => h.2, fun h => ⟨apart t ht h, h⟩⟩
    rw [c3] at c2
    unfold mul times at h12 h1
    change F.card ≤ 8
    have c4 : F.card = ((bases G).filter fun t => p a ∉ t ∧ v ∉ t).card := rfl
    omega
  obtain ⟨c, hc, ha, hit⟩ := NineRequired.exists_choice hx (v := p a) (F := F) (fun t ht => by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 ht
    exact ⟨SixResidual.isBase_of (ks_system h).1 t h1, h2⟩) cF
  have ind : ∀ u ∈ c, ∀ w ∈ c, ¬G.Adj u w := fun u hu w hw o => hc u hu w hw o.1 o.2
  have pic : p i ∉ c := fun hi => ind _ hi _ ha ((P.axis_adj i _).2 (Or.inl ⟨a, hai, rfl⟩))
  obtain ⟨t, ht, miss⟩ := unc h {w | w ∈ c ∧ ¬G.Adj v w ∨ w = v} (by
    rintro u (⟨hu, hu'⟩ | rfl) w (⟨hw, hw'⟩ | rfl)
    · exact ind u hu w hw
    · exact fun o => hu' o.symm
    · exact hw'
    · exact G.loopless.irrefl _)
  have vt : v ∉ t := fun h => miss v h (Or.inr rfl)
  have at' : p a ∉ t := fun h => miss _ h (Or.inl ⟨ha, nav⟩)
  obtain ⟨u, hu, huc⟩ := hit t (Finset.mem_filter.2 ⟨ht, at', vt⟩)
  have vu : G.Adj v u := by by_contra h; exact miss u hu (Or.inl ⟨huc, h⟩)
  have tog : Together G v u := by by_contra h; exact pic (only u vu h ▸ huc)
  rcases hm with hm | hm
  · -- the base of `v` is met already
    obtain ⟨q, hq, hvq, huq⟩ := tog
    obtain ⟨t', ht', miss'⟩ := unc h c ind
    by_cases h2 : p a ∈ t'
    · exact miss' _ h2 ha
    by_cases h3 : v ∈ t'
    · obtain rfl : t' = q := Finset.card_le_one.1 (le_of_eq hm) t' (Finset.mem_filter.2 ⟨ht', h3⟩) q (Finset.mem_filter.2 ⟨hq, hvq⟩)
      exact miss' u huq huc
    · obtain ⟨w, hw, hwc⟩ := hit t' (Finset.mem_filter.2 ⟨ht', h2, h3⟩)
      exact miss' w hw hwc
  · obtain ⟨q, hq, hvq, huq⟩ := tog
    obtain rfl : t = q := Finset.card_le_one.1 (le_of_eq (hm u vu ⟨q, hq, hvq, huq⟩)) t (Finset.mem_filter.2 ⟨ht, hu⟩) q
      (Finset.mem_filter.2 ⟨hq, huq⟩)
    exact vt hvq

end TwoThreefold
