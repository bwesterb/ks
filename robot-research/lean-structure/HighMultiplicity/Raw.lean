import HighMultiplicity.Circle
import ReflectedRepairs.Main

/-!
# The raw event of a shared ray (046f, section 2), and inequality (1) without savings

`Lo G T x v`: the directions at which `v` wins a base and one of its blockers (extra neighbours, shared mates in the other bases) beats it.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open PatternRule TakeOver FlatBudget
open NoFourfold (Covered Shared through)
open ReflectedRepairs (mass mass_mono mass_union mass_nonneg vv cm ex priv)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {Φ : ℕ → ℕ → ℝ}

/-- (4) of 046f for any circle bound. -/
noncomputable def high (Φ : ℕ → ℕ → ℝ) (r z j m : ℕ) : ℝ :=
  let c := min (Φ r (m + z)) ((m * Φ r 2 + z * Φ (r - 1) 2) / 2)
  if j = 2 then min c (Φ (r - 1) 2 + capped (m + z - 2)) else c

lemma high_circ (r z j m : ℕ) : high circ r z j m = costHigh r z j m := rfl

omit [Fintype V] in
lemma cm_eq (t : Finset V) (v : V) : cm T t v = (mt T t v).card := rfl

omit [Fintype V] in
lemma cm_le_two (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (hv : Shared T v) {t : Finset V} (ht : t ∈ through T v) : cm T t v ≤ 2 := by
  rw [cm_eq, card_mt ht hv]; have := card_sharedIn_le hT (mem_through.1 ht).1; omega

lemma card_all (hL : Linear T) (v : V) : (blk G T v (through T v)).card = ex G T v + zz T v := by
  rw [card_blk hL subset_rfl]; rfl

omit [Fintype V] in
lemma mass_empty : mass (∅ : Set E) = 0 := by simp [mass]

/-- All blockers together. -/
theorem lo_circle (hΦ : CircleBound Φ) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V}
    (hv : Covered T v) : mass (Lo G T x v) ≤ Φ (mult T v) (ex G T v + zz T v) := by
  have h := lo_all hT hL v (x := x)
  have b := lf_bound hΦ hx (cl hT) (U := blk G T v (through T v)) (fun u hu => adj_blk hT subset_rfl hu)
    (Finset.card_pos.1 (covered_iff.1 hv))
  rw [card_all hL] at b
  refine le_trans ?_ b
  unfold mass; linarith

omit [Fintype V] in
lemma mass_biUnion {ι : Type} (s : Finset ι) (f : ι → Set E) {c : ℝ} (h : ∀ i ∈ s, mass (f i) ≤ c) :
    mass (⋃ i ∈ s, f i) ≤ s.card * c := by
  have := measureReal_biUnion_finset_le (μ := dir) s f
  have e : mass (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := by unfold mass; rw [← Finset.mul_sum]; linarith
  refine e.trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

/-- One blocker at a time; a shared mate only against the other bases. -/
theorem lo_single (hΦ : CircleBound Φ) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V}
    (hv : Shared T v) : mass (Lo G T x v) ≤ (ex G T v * Φ (mult T v) 2 + zz T v * Φ (mult T v - 1) 2) / 2 := by
  have hr : 2 ≤ (through T v).card := shared_iff.1 hv
  have sub : Lo G T x v ⊆ (⋃ u ∈ ext G T v, LF x v (through T v) {u}) ∪
      ⋃ s ∈ through T v, ⋃ u ∈ mt T s v, LF x v ((through T v).erase s) {u} := by
    rintro p ⟨t, ht, hw, u, hu, hb⟩
    rcases Finset.mem_union.1 ((counts_mem hT hL ht).1 hu) with h | h
    · exact Or.inl (mem_biUnion (Finset.mem_coe.2 h) ⟨⟨t, ht, hw⟩, u, by simp, hb⟩)
    · obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hs
      refine Or.inr (mem_biUnion (Finset.mem_coe.2 h2) (mem_biUnion (Finset.mem_coe.2 h) ⟨⟨t, ?_, hw⟩, u, by simp, hb⟩))
      exact Finset.mem_erase.2 ⟨h1.symm, ht⟩
  have b1 := mass_biUnion (ext G T v) (fun u => LF x v (through T v) {u}) fun u hu =>
    lf_single hΦ hx (cl hT) (mem_ext.1 hu).1.1 (Finset.card_pos.1 (by omega))
  have b2 : mass (⋃ s ∈ through T v, ⋃ u ∈ mt T s v, LF x v ((through T v).erase s) {u}) ≤
      ∑ s ∈ through T v, ((mt T s v).card : ℝ) * (Φ (mult T v - 1) 2 / 2) := by
    have := measureReal_biUnion_finset_le (μ := dir) (through T v) fun s => ⋃ u ∈ mt T s v, LF x v ((through T v).erase s) {u}
    have e : mass (⋃ s ∈ through T v, ⋃ u ∈ mt T s v, LF x v ((through T v).erase s) {u}) ≤
        ∑ s ∈ through T v, mass (⋃ u ∈ mt T s v, LF x v ((through T v).erase s) {u}) := by
      unfold mass; rw [← Finset.mul_sum]; linarith
    refine e.trans (Finset.sum_le_sum fun s hs => mass_biUnion _ _ fun u hu => ?_)
    obtain ⟨h1, h2, -⟩ := mem_mt.1 hu
    have hc := Finset.card_erase_of_mem hs
    have := lf_single hΦ hx (v := v) (u := u) (S := (through T v).erase s) (fun t ht => cl hT t (Finset.mem_erase.1 ht).2)
      ((hT s (mem_through.1 hs).1).isClique (mem_through.1 hs).2 h2 h1.symm) (Finset.card_pos.1 (by omega))
    rwa [hc] at this
  have e : (zz T v : ℝ) = ∑ s ∈ through T v, ((mt T s v).card : ℝ) := by unfold zz; push_cast; rfl
  rw [← Finset.sum_mul, ← e] at b2
  have := (mass_mono sub).trans (mass_union _ _)
  change _ ≤ (ex G T v : ℝ) * _ at b1
  unfold mult at *
  linarith

/-- A wholly shared base `t`: a loss to one of its two mates needs a win elsewhere; otherwise `v` wins `t`.  `K`: any bound for the first. -/
theorem lo_top (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V}
    {t : Finset V} (ht : t ∈ through T v) (h2 : cm T t v = 2) {K : ℝ}
    (hK : mass (LF x v ((through T v).erase t) (mt T t v)) ≤ K) :
    mass (Lo G T x v) ≤ K + capped (ex G T v + zz T v - 2) := by
  set N : Set E := {p | ¬∀ v u, G.Adj v u → ReflectedRepairs.str x p v ≠ ReflectedRepairs.str x p u} with hN
  have N0 : mass N = 0 := by
    have := ae_iff.1 (ReflectedRepairs.ties_ae hx)
    unfold mass Measure.real; rw [this]; simp
  obtain ⟨tT, vt⟩ := mem_through.1 ht
  -- the two mates are all other rays of `t`
  have all : ∀ w ∈ t, w ≠ v → w ∈ mt T t v := by
    have h : mt T t v ⊆ t.erase v := fun w hw => by
      obtain ⟨h1, h3, -⟩ := mem_mt.1 hw; exact Finset.mem_erase.2 ⟨h1, h3⟩
    have e := Finset.eq_of_subset_of_card_le h (by
      rw [Finset.card_erase_of_mem vt, (hT t tT).card_eq]; exact h2.ge)
    intro w hw hwv; rw [e]; exact Finset.mem_erase.2 ⟨hwv, hw⟩
  have sub : Lo G T x v ⊆ (LF x v ((through T v).erase t) (mt T t v) ∪
      LF x v {t} (blk G T v (through T v) \ mt T t v)) ∪ N := by
    intro p hp
    by_cases hpN : p ∈ N
    · exact Or.inr hpN
    have tie : ∀ v u, G.Adj v u → ReflectedRepairs.str x p v ≠ ReflectedRepairs.str x p u := by
      by_contra h; exact hpN h
    left
    obtain ⟨s, hs, hw, u, hu, hb⟩ := hp
    by_cases h : ∃ y ∈ mt T t v, share p (x v) < share p (x y)
    · obtain ⟨y, hy, hby⟩ := h
      refine Or.inl ⟨⟨s, Finset.mem_erase.2 ⟨?_, hs⟩, hw⟩, y, hy, hby⟩
      rintro rfl
      obtain ⟨h1, h3, -⟩ := mem_mt.1 hy
      exact lt_asymm hby (hw y h3 h1)
    · push Not at h
      refine Or.inr ⟨⟨t, by simp, fun w hwt hwv => (h w (all w hwt hwv)).lt_of_ne ?_⟩, u, ?_, hb⟩
      · exact tie w v ((hT t tT).isClique hwt vt hwv)
      · refine Finset.mem_sdiff.2 ⟨?_, fun h' => (h u h').not_gt hb⟩
        exact Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _))
          ((counts_mem hT hL hs).1 hu)
  have cd : (blk G T v (through T v) \ mt T t v).card = ex G T v + zz T v - 2 := by
    rw [Finset.card_sdiff_of_subset, card_all hL, ← cm_eq, h2]
    exact (Finset.subset_biUnion_of_mem (fun s => mt T s v) ht).trans Finset.subset_union_right
  have b := lf_capped hx (cl hT t ht).1 vt (U := blk G T v (through T v) \ mt T t v)
    fun u hu => adj_blk hT subset_rfl (Finset.mem_sdiff.1 hu).1
  rw [cd] at b
  have m1 := (mass_mono sub).trans (mass_union _ _)
  have m2 := mass_union (LF x v ((through T v).erase t) (mt T t v)) (LF x v {t} (blk G T v (through T v) \ mt T t v))
  linarith

omit [Fintype V] in
lemma most_mem {v : V} (hv : Covered T v) : ∃ t ∈ through T v, cm T t v = most T v := by
  obtain ⟨t, ht, h⟩ := Finset.exists_mem_eq_sup _ (Finset.card_pos.1 (covered_iff.1 hv)) fun t => cm T t v
  exact ⟨t, ht, h.symm⟩

/-- **The cost of a high ray**, for any circle bound. -/
theorem lo_high (hΦ : CircleBound Φ) (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V}
    (hv : Shared T v) : mass (Lo G T x v) ≤ high Φ (mult T v) (zz T v) (most T v) (ex G T v) := by
  have hr : 2 ≤ (through T v).card := shared_iff.1 hv
  have cv : Covered T v := covered_iff.2 (by omega)
  have h12 := le_min (lo_circle hΦ hx hT hL cv) (lo_single hΦ hx hT hL hv)
  unfold high
  split_ifs with h
  · refine le_min h12 ?_
    obtain ⟨t, ht, e⟩ := most_mem cv
    rw [h] at e
    have hc := Finset.card_erase_of_mem ht
    have := lf_bound hΦ hx (v := v) (S := (through T v).erase t) (U := mt T t v) (fun s hs => cl hT s (Finset.mem_erase.1 hs).2)
      (fun u hu => adj_blk hT subset_rfl (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, ht, hu⟩))) (Finset.card_pos.1 (by omega))
    rw [hc, ← cm_eq, e] at this
    exact lo_top hx hT hL ht e this
  · exact h12

omit [Fintype V] in
/-- A ray in two bases: `most` is the larger number of shared mates, `zz - most` the smaller. -/
lemma two_type {v : V} (h : mult T v = 2) : ∃ s t, s ≠ t ∧ through T v = {s, t} ∧ cm T s v = most T v ∧
    cm T t v = zz T v - most T v ∧ cm T t v ≤ cm T s v := by
  obtain ⟨s, t, hst, e⟩ := Finset.card_eq_two.1 h
  have z : zz T v = cm T s v + cm T t v := by unfold zz; rw [e, Finset.sum_pair hst]
  have m : most T v = max (cm T s v) (cm T t v) := by unfold most; rw [e]; simp
  rcases le_total (cm T t v) (cm T s v) with g | g
  · rw [max_eq_left g] at m; exact ⟨s, t, hst, e, m.symm, by omega, g⟩
  · rw [max_eq_right g] at m; exact ⟨t, s, hst.symm, e.trans (Finset.pair_comm _ _), m.symm, by omega, g⟩

/-- **The cost of a ray in two bases.** -/
theorem lo_two (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V}
    (h : mult T v = 2) : mass (Lo G T x v) ≤ costTwo (most T v) (zz T v - most T v) (ex G T v) := by
  obtain ⟨s, t, hst, e, e1, e2, hle⟩ := two_type h
  have hs : s ∈ through T v := by rw [e]; simp
  have ht : t ∈ through T v := by rw [e]; simp
  have sh : Shared T v := shared_iff.2 h.ge
  have tb := ReflectedRepairs.table ReflectedRepairs.two_centre_bounds hx hT hL hst e
  change mass _ ≤ ((ReflectedRepairs.us (cm T s v) (cm T t v) (ex G T v) : ℕ) : ℝ) at tb
  unfold ReflectedRepairs.us at tb
  rw [max_eq_left hle, min_eq_right hle, e1, e2] at tb
  have z : zz T v = most T v + (zz T v - most T v) := by
    have : zz T v = cm T s v + cm T t v := by unfold zz; rw [e, Finset.sum_pair hst]
    omega
  unfold costTwo
  split_ifs with h2 h4
  · rw [h2] at e1
    have es : (through T v).erase s = {t} := by rw [e, Finset.erase_insert (by simpa using hst)]
    have b := ReflectedRepairs.lf_vv hx (cl hT t ht).1 (cl hT t ht).2 (U := mt T s v)
      (fun u hu => adj_blk hT subset_rfl (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, hs, hu⟩)))
    rw [← cm_eq, e1] at b
    have := lo_top hx hT hL hs e1 (K := 2 * 155524) (by rw [es]; unfold mass; norm_num [vv] at b ⊢; linarith)
    rwa [show ex G T v + zz T v - 2 = ex G T v + (zz T v - most T v) by omega] at this
  · exact tb
  · refine le_min ?_ ?_
    · rw [ReflectedRepairs.uu_big (by omega)] at tb; push_cast at tb ⊢; exact tb
    · have := lo_circle circ_bound hx hT hL (covered_iff.2 (by unfold mult at h; omega)) (v := v)
      rwa [h, z, ← add_assoc] at this

/-- **The raw cost of a shared ray.** -/
theorem lo_cost (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V}
    (hv : Shared T v) : mass (Lo G T x v) ≤ cost (mult T v) (zz T v) (most T v) (ex G T v) := by
  unfold cost
  split_ifs with h
  · exact lo_two hx hT hL h
  · exact lo_high circ_bound hx hT hL hv

lemma sum_vv : ∑ v ∈ priv T, (vv (ex G T v) : ℝ) = 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) - 129284 * ReflectedRepairs.surplus G T := by
  rw [Finset.sum_congr rfl fun v _ => ReflectedRepairs.vv_lin _, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold ReflectedRepairs.surplus; push_cast; rfl

/-- **Inequality (1) of 046f without savings.** -/
theorem raw : RawInequality := by
  intro V _ x G T hx hT hL hG
  have h := cover hx hT hG
  have h1 : (10 : ℝ) ^ 7 ≤ ∑ v with Covered T v, mass (Lo G T x v) := by unfold mass; rw [← Finset.mul_sum]; linarith
  rw [ReflectedRepairs.sum_split] at h1
  have p1 := Finset.sum_le_sum fun v (hv : v ∈ priv T) => ReflectedRepairs.lo_private hx hT hL (ReflectedRepairs.mem_priv.1 hv)
  have p2 := Finset.sum_le_sum fun v (hv : v ∈ Finset.univ.filter (Shared T)) => lo_cost hx hT hL (Finset.mem_filter.1 hv).2
  have p3 := sum_vv (G := G) (T := T)
  unfold ReflectedRepairs.ex at *
  change _ ≤ ∑ v ∈ priv T, (vv ((ext G T v).card) : ℝ) at p1
  change ∑ v ∈ priv T, (vv ((ext G T v).card) : ℝ) = _ at p3
  linarith

end HighMultiplicity
