import FlatBudget.Share
import FlatBudget.Statement
import BowTies.Main
import TakeOver.Numbers

/-!
# Winners that are beaten

`Lo G T x v`: the directions at which `v` wins a base and is beaten by a neighbour that counts for this
base.  These sets cover almost all directions (`cover`).  The text gets this from its selection rule
(shared winners first, then private ones); here it is read off the take-over theorem: at almost every
direction all three rays of some base are beaten by neighbours that count, so its winner is.

`mt T s v`: the shared mates of `v` in the base `s`; `ext G T v`: its extra neighbours.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace FlatBudget

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open TakeOver PatternRule

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

/-- `v` wins the base `t` at `p`. -/
def WinsAt (x : V → E) (p : E) (t : Finset V) (v : V) : Prop :=
  ∀ w ∈ t, w ≠ v → share p (x w) < share p (x v)

/-- The directions at which `v` wins a base and is beaten by a neighbour that counts for it. -/
def Lo (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) : Set E :=
  {p | ∃ t ∈ through T v, WinsAt x p t v ∧ ∃ u, Counts G T t v u ∧ share p (x v) < share p (x u)}

/-- `v` wins one of the bases in `S` and is beaten by one of the rays in `U`. -/
def LF (x : V → E) (v : V) (S : Finset (Finset V)) (U : Finset V) : Set E :=
  {p | (∃ t ∈ S, WinsAt x p t v) ∧ ∃ u ∈ U, share p (x v) < share p (x u)}

omit [Fintype V] in
lemma mem_through {v : V} {t : Finset V} : t ∈ through T v ↔ t ∈ T ∧ v ∈ t := Finset.mem_filter

/-- **The beaten winners cover the sphere.** -/
theorem cover (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
    (hG : GraphUncolourable G T) :
    1 ≤ ∑ v with Covered T v, dir.real (Lo G T x v) := by
  have ties : ∀ᵐ p ∂(volume : Measure E), ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u) := by
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : G.Adj v u
    · have := ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  have h : ∀ᵐ p ∂dir, p ∈ ⋃ v ∈ Finset.univ.filter (Covered T), Lo G T x v := by
    filter_upwards [dir_ac.ae_le ties, dir_ac.ae_le (take_over_ae hx T hG)] with p h1 ⟨t, ht, hp⟩
    have hne : t.Nonempty := Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num)
    obtain ⟨v, hv, hm⟩ := t.exists_max_image (fun v => share p (x v)) hne
    refine Set.mem_biUnion (x := v) (by simpa using ⟨t, ht, hv⟩) ⟨t, mem_through.2 ⟨ht, hv⟩, ?_, ?_⟩
    · exact fun w hw hwv => lt_of_le_of_ne (hm w hw) (h1 _ _ ((hT t ht).isClique hw hv hwv))
    · exact (hp v hv).2
  have h1 : dir.real (⋃ v ∈ Finset.univ.filter (Covered T), Lo G T x v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact h1.symm.le.trans (measureReal_biUnion_finset_le _ _)

/-! ### Bounds for `LF` -/

omit [Fintype V] in
lemma lf_around (hx : TakeOver.Position G x) {v : V} {S : Finset (Finset V)} {U : Finset V}
    (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t) (hU : ∀ u ∈ U, G.Adj v u) :
    ∃ B : S → E × E, Around (x v) B (fun u : U => x u) ∧
      LF x v S U ⊆ LS (x v) B (fun u : U => x u) := by
  choose q r h1 h2 h3 h4 using fun t : S => TakeOver.others (hS t t.2).1 (hS t t.2).2
  refine ⟨fun t => (x (q t), x (r t)), ⟨hx.ne_zero v, fun t => hx.ne_zero _, fun t => hx.ne_zero _,
    fun t => hx.orth _ _ (h1 t), fun t => hx.orth _ _ (h2 t), fun t => hx.orth _ _ (h3 t),
    fun u => hx.ne_zero _, fun u => hx.orth _ _ (hU u u.2)⟩, ?_⟩
  rintro p ⟨⟨t, ht, hw⟩, u, hu, hb⟩
  have e := h4 ⟨t, ht⟩
  refine ⟨⟨⟨t, ht⟩, hw _ ?_ (h1 ⟨t, ht⟩).ne', hw _ ?_ (h2 ⟨t, ht⟩).ne'⟩, ⟨u, hu⟩, hb⟩
  · show q ⟨t, ht⟩ ∈ t
    have : q ⟨t, ht⟩ ∈ ((⟨t, ht⟩ : S) : Finset V) := by rw [e]; simp
    exact this
  · show r ⟨t, ht⟩ ∈ t
    have : r ⟨t, ht⟩ ∈ ((⟨t, ht⟩ : S) : Finset V) := by rw [e]; simp
    exact this

section Bounds
variable {v : V} {S : Finset (Finset V)} {U : Finset V}
omit [Fintype V]

lemma lf_one_one (hx : TakeOver.Position G x) (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t)
    (hU : ∀ u ∈ U, G.Adj v u) (cS : S.card = 1) (cU : U.card = 1) :
    dir.real (LF x v S U) ≤ 155524 / 10 ^ 7 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
  have := (Fintype.card_eq_one_iff_nonempty_unique (α := U)).1 (by simpa using cU)
  have := this.some
  exact (measureReal_mono hs).trans (one_one h (by simpa using cS))

lemma lf_two_one (hx : TakeOver.Position G x) (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t)
    (hU : ∀ u ∈ U, G.Adj v u) (cS : S.card = 2) (cU : U.card = 1) :
    dir.real (LF x v S U) ≤ 234944 / 10 ^ 7 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
  have := (Fintype.card_eq_one_iff_nonempty_unique (α := U)).1 (by simpa using cU)
  have := this.some
  exact (measureReal_mono hs).trans (two_one h (by simpa using cS))

lemma lf_two_two (hx : TakeOver.Position G x) (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t)
    (hU : ∀ u ∈ U, G.Adj v u) (cS : S.card = 2) (cU : U.card ≤ 2) :
    dir.real (LF x v S U) ≤ 469888 / 10 ^ 7 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
  exact (measureReal_mono hs).trans (two_two h (by simpa using cS) (by simpa using cU))

lemma lf_two_three (hx : TakeOver.Position G x) (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t)
    (hU : ∀ u ∈ U, G.Adj v u) (cS : S.card = 2) (cU : U.card ≤ 3) :
    dir.real (LF x v S U) ≤ 585702 / 10 ^ 7 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
  exact (measureReal_mono hs).trans (two_three h (by simpa using cS) (by simpa using cU))

lemma lf_two_many (hx : TakeOver.Position G x) (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t)
    (hU : ∀ u ∈ U, G.Adj v u) (cS : S.card = 2) (cU : 4 ≤ U.card) :
    dir.real (LF x v S U) ≤ U.card * (155524 / 10 ^ 7) := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
  have := (measureReal_mono hs).trans (two_many h (by simpa using cS) (by simpa using cU))
  simpa using this

lemma lf_three_two (hx : TakeOver.Position G x) (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t)
    (hU : ∀ u ∈ U, G.Adj v u) (cS : S.card = 3) (cU : U.card ≤ 2) :
    dir.real (LF x v S U) ≤ 586400 / 10 ^ 7 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
  exact (measureReal_mono hs).trans (three_two h (by simpa using cS) (by simpa using cU))

lemma lf_three_three (hx : TakeOver.Position G x) (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t)
    (hU : ∀ u ∈ U, G.Adj v u) (cS : S.card = 3) (cU : U.card ≤ 3) :
    dir.real (LF x v S U) ≤ 704812 / 10 ^ 7 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
  exact (measureReal_mono hs).trans (three_three h (by simpa using cS) (by simpa using cU))

lemma lf_any_two (hx : TakeOver.Position G x) (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t)
    (hU : ∀ u ∈ U, G.Adj v u) (cS : S.Nonempty) (cU : U.card ≤ 2) :
    dir.real (LF x v S U) ≤ 900000 / 10 ^ 7 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := cS.to_subtype
  exact (measureReal_mono hs).trans (any_two h (by simpa using cU))

lemma lf_empty : LF x v S ∅ = ∅ := by
  ext p; simp [LF]

end Bounds

/-! ### Which neighbours count -/

/-- The shared mates of `v` in the base `s`. -/
noncomputable def mt (T : Finset (Finset V)) (s : Finset V) (v : V) : Finset V := (sharedIn T s).erase v

/-- The extra neighbours of `v`. -/
noncomputable def ext (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) : Finset V :=
  Finset.univ.filter ((extraGraph G T).Adj v)

/-- Extra neighbours, and shared mates in the bases `R`. -/
noncomputable def blk (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) (R : Finset (Finset V)) :
    Finset V := ext G T v ∪ R.biUnion fun s => mt T s v

omit [Fintype V] in
lemma mem_mt {s : Finset V} {v u : V} : u ∈ mt T s v ↔ u ≠ v ∧ u ∈ s ∧ Shared T u := by
  simp [mt, sharedIn]

lemma mem_ext {v u : V} : u ∈ ext G T v ↔ Extra G T v u ∧ Covered T v ∧ Covered T u := by
  unfold ext; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ u)

omit [Fintype V] in
lemma Linear.eq (hL : Linear T) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) {u v : V} (huv : u ≠ v)
    (us : u ∈ s) (vs : v ∈ s) (ut : u ∈ t) (vt : v ∈ t) : s = t := by
  by_contra h
  have := hL s hs t ht h
  have h2 : ({u, v} : Finset V) ⊆ s ∩ t := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [*]
  have := Finset.card_le_card h2
  rw [Finset.card_pair huv] at this; omega

lemma counts_mem (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {t : Finset V} {v u : V}
    (ht : t ∈ through T v) :
    Counts G T t v u ↔ u ∈ blk G T v ((through T v).erase t) := by
  obtain ⟨htT, hvt⟩ := mem_through.1 ht
  simp only [blk, Finset.mem_union, mem_ext, Finset.mem_biUnion, mem_mt, Finset.mem_erase, mem_through]
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [Private, not_forall] at h3
    obtain ⟨r, hr, hur, hvr⟩ := h3
    by_cases h : ∃ s ∈ T, v ∈ s ∧ u ∈ s
    · obtain ⟨s, hs, hvs, hus⟩ := h
      exact Or.inr ⟨s, ⟨fun e => h2 (e ▸ hus), hs, hvs⟩, h1.ne', hus,
        s, hs, r, hr, fun e => hvr (e ▸ hvs), hus, hur⟩
    · push Not at h
      exact Or.inl ⟨⟨h1, fun s hs hvs => h s hs hvs⟩, ⟨t, htT, hvt⟩, r, hr, hur⟩
  · rintro (⟨h1, -, r, hr, hur⟩ | ⟨s, ⟨hst, hs, hvs⟩, huv, hus, a, ha, b, hb, hab, hua, hub⟩)
    · exact ⟨h1.1, h1.2 t htT hvt, fun h => h1.2 r hr (h r hr hur) hur⟩
    · refine ⟨(hT s hs).isClique hvs hus huv.symm, fun hut => hst (hL.eq hs htT huv hus hvs hut hvt),
        fun h => hab ?_⟩
      exact hL.eq ha hb huv hua (h a ha hua) hub (h b hb hub)

lemma card_blk (hL : Linear T) {v : V} {R : Finset (Finset V)} (hR : R ⊆ through T v) :
    (blk G T v R).card = (ext G T v).card + ∑ s ∈ R, (mt T s v).card := by
  unfold blk
  rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
  · intro s hs t ht hst
    refine Finset.disjoint_left.2 fun u h1 h2 => hst ?_
    obtain ⟨h3, h4, -⟩ := mem_mt.1 h1
    obtain ⟨-, h5, -⟩ := mem_mt.1 h2
    exact hL.eq (mem_through.1 (hR hs)).1 (mem_through.1 (hR ht)).1 h3 h4 (mem_through.1 (hR hs)).2 h5
      (mem_through.1 (hR ht)).2
  · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    obtain ⟨s, hs, h3⟩ := Finset.mem_biUnion.1 h2
    exact (mem_ext.1 h1).1.2 s (mem_through.1 (hR hs)).1 (mem_through.1 (hR hs)).2 (mem_mt.1 h3).2.1

/-- `d_t(v)` = extra neighbours + shared mates in the other bases. -/
lemma deg_eq (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {t : Finset V} {v : V}
    (ht : t ∈ through T v) :
    deg G T t v = (ext G T v).card + ∑ s ∈ (through T v).erase t, (mt T s v).card := by
  rw [← card_blk hL (Finset.erase_subset _ _), deg, Fintype.card_subtype]
  congr 1; ext u; simp [counts_mem hT hL ht]

lemma adj_blk (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} {R : Finset (Finset V)} (hR : R ⊆ through T v)
    {u : V} (hu : u ∈ blk G T v R) : G.Adj v u := by
  rcases Finset.mem_union.1 hu with h | h
  · exact (mem_ext.1 h).1.1
  · obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨h1, h2, -⟩ := mem_mt.1 h
    have := mem_through.1 (hR hs)
    exact (hT s this.1).isClique this.2 h2 h1.symm

omit [Fintype V] in
lemma cl {v : V} (hT : ∀ t ∈ T, G.IsNClique 3 t) : ∀ t ∈ through T v, G.IsNClique 3 t ∧ v ∈ t :=
  fun t ht => ⟨hT t (mem_through.1 ht).1, (mem_through.1 ht).2⟩

/-- Counting the winner once, against all rays that may beat it. -/
lemma lo_all (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (v : V) :
    dir.real (Lo G T x v) ≤ dir.real (LF x v (through T v) (blk G T v (through T v))) := by
  refine measureReal_mono ?_
  rintro p ⟨t, ht, hw, u, hu, hb⟩
  refine ⟨⟨t, ht, hw⟩, u, ?_, hb⟩
  exact Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _
    (Finset.erase_subset _ _)) ((counts_mem hT hL ht).1 hu)

/-- Extra neighbours together; every shared mate only against the other bases. -/
lemma lo_split (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) (v : V) :
    dir.real (Lo G T x v) ≤ dir.real (LF x v (through T v) (ext G T v)) +
      155524 / 10 ^ 7 * ∑ t ∈ through T v, ∑ s ∈ (through T v).erase t, ((mt T s v).card : ℝ) := by
  have hc : Lo G T x v ⊆ LF x v (through T v) (ext G T v) ∪ ⋃ t ∈ through T v,
      ⋃ s ∈ (through T v).erase t, ⋃ u ∈ mt T s v, LF x v {t} {u} := by
    rintro p ⟨t, ht, hw, u, hu, hb⟩
    rcases Finset.mem_union.1 ((counts_mem hT hL ht).1 hu) with h | h
    · exact Or.inl ⟨⟨t, ht, hw⟩, u, h, hb⟩
    · obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 h
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨t, ht, s, hs, u, h, ⟨t, Finset.mem_singleton_self t, hw⟩, u, Finset.mem_singleton_self u, hb⟩
  refine (measureReal_mono hc).trans ((measureReal_union_le _ _).trans ?_)
  gcongr
  rw [Finset.mul_sum]
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [Finset.mul_sum]
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (155524 / 10 ^ 7) fun u hu => ?_).trans_eq
    (by rw [nsmul_eq_mul, mul_comm])
  refine lf_one_one hx ?_ ?_ (Finset.card_singleton _) (Finset.card_singleton _)
  · intro t' h; rw [Finset.mem_singleton.1 h]; exact cl hT t ht
  · intro u' h; rw [Finset.mem_singleton.1 h]
    exact adj_blk hT (Finset.erase_subset t _)
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, hs, hu⟩))

/-- Every base by itself: `A` for each neighbour that counts (the polygon bound for at most two). -/
lemma lo_deg (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (v : V) :
    dir.real (Lo G T x v) ≤ 155524 / 10 ^ 7 * ∑ t ∈ through T v, (deg G T t v : ℝ) := by
  have hc : Lo G T x v ⊆ ⋃ t ∈ through T v, ⋃ u ∈ Finset.univ.filter (Counts G T t v),
      LF x v {t} {u} := by
    rintro p ⟨t, ht, hw, u, hu, hb⟩
    simp only [Set.mem_iUnion]
    exact ⟨t, ht, u, by simpa using hu, ⟨t, Finset.mem_singleton_self t, hw⟩, u,
      Finset.mem_singleton_self u, hb⟩
  refine (measureReal_mono hc (measure_ne_top _ _)).trans ?_
  rw [Finset.mul_sum]
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (155524 / 10 ^ 7) fun u hu => ?_).trans_eq
    (by rw [nsmul_eq_mul, mul_comm, deg, Fintype.card_subtype])
  refine lf_one_one hx ?_ ?_ (Finset.card_singleton _) (Finset.card_singleton _)
  · intro t' h; rw [Finset.mem_singleton.1 h]; exact cl hT t ht
  · intro u' h; rw [Finset.mem_singleton.1 h]; exact (Finset.mem_filter.1 hu).2.1

/-! ### Different rays in space -/

omit [Fintype V] in
lemma rays_of (h : IsEmbedding G x) : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩

omit [Fintype V] in
/-- Two rays that are both orthogonal to `a` and to `c`, `a ≠ c`, are equal. -/
lemma square (h : IsEmbedding G x) {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : a ≠ c) : b = d := by
  by_contra hbd
  exact BowTies.no_ring_of_four (rays_of h) ac hbd (h.orth _ _ ab) (h.orth _ _ bc) (h.orth _ _ cd)
    (h.orth _ _ da)

omit [Fintype V] in
theorem linear_of_embedding (h : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) : Linear T := by
  intro s hs t ht hst
  by_contra hc
  push Not at hc
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hc
  obtain ⟨us, ut⟩ := Finset.mem_inter.1 hu
  obtain ⟨vs, vt⟩ := Finset.mem_inter.1 hv
  obtain ⟨y, h1, h2, rfl⟩ := TakeOver.third (hT s hs) us vs huv
  obtain ⟨z, h3, h4, rfl⟩ := TakeOver.third (hT t ht) ut vt huv
  exact hst (by rw [square h h1 h2.symm h4 h3.symm huv])

omit [Fintype V] in
lemma pos_of (h : IsEmbedding G x) : TakeOver.Position G x := ⟨h.ne_zero, h.orth⟩

end FlatBudget
