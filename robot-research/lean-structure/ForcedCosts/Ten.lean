import ForcedCosts.Nine

/-! # 056bk sections 2 and 3: ten bases that force a ray to 1 have at least 24 rays

`Ten x F u`: `F` is the list of all bases on its rays, ten in number, `u` is 1 in every colouring, and there are at most 23 rays.  To be refuted. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical
open ClosedNeighbourhood (OneDegree degIn)

set_option linter.unusedSectionVars false

namespace ForcedCosts

variable {V : Type} {x : V → E} {F P : Finset (Finset V)} {A B t : Finset V} {S c : Set V} {a b p q u v v' w z : V}

/-- **The conclusion of 056bk sections 2 and 3**: `tenRays` below; `tenRays_variant` (`Variant.lean`) from other hypotheses. -/
def TenRays : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)) (u : V), Geometric x F → F.card = 10 →
  (∀ c, Colours (orthGraph x) F c → u ∈ c) → 24 ≤ (cover F).ncard

structure Ten (x : V → E) (F : Finset (Finset V)) (u : V) : Prop where
  geo : Geometric x F
  ten : F.card = 10
  one : ∀ c, Colours (orthGraph x) F c → u ∈ c
  few : (cover F).ncard ≤ 23

/-- The *mates* of `u`. -/
noncomputable def mates (F : Finset (Finset V)) (u : V) : Finset V := (F.filter fun t => u ∈ t).biUnion fun t => t.erase u

theorem mem_mates : v ∈ mates F u ↔ ∃ t ∈ F, u ∈ t ∧ v ∈ t ∧ v ≠ u := by
  unfold mates; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨t, ⟨h1, h2⟩, h3, h4⟩ => ⟨t, h1, h2, h4, h3⟩, fun ⟨t, h1, h2, h4, h3⟩ => ⟨t, ⟨h1, h2⟩, h3, h4⟩⟩

/-- `D(v)`: the neighbours of `v` in the bases, outside the base `t` of `v`. -/
noncomputable def far (x : V → E) (F : Finset (Finset V)) (t : Finset V) (v : V) : Finset V := nb x F v \ t

theorem mem_far : z ∈ far x F t v ↔ z ∈ cover F ∧ (orthGraph x).Adj v z ∧ z ∉ t := by unfold far; rw [Finset.mem_sdiff, mem_nb, and_assoc]

theorem card_rayset : (rayset F).card = (cover F).ncard := by unfold rayset; rw [cover_eq, Set.ncard_coe_finset]

theorem sum_rayset (hF : ∀ t ∈ F, IsBase x t) : ∑ z ∈ rayset F, mult F z = 3 * F.card := by
  rw [sum_mult, Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.inter_eq_left.2 fun a ha => mem_rayset.2 ⟨t, ht, ha⟩, (hF t ht).card_eq]

theorem mult_erase_mem (ht : t ∈ F) (hv : v ∈ t) : mult (F.erase t) v + 1 = mult F v := by
  unfold mult
  rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, hv⟩), Nat.sub_add_cancel]
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩

namespace Ten
variable (h : Ten x F u)
include h

theorem forces : ForcesOne (orthGraph x) F u := ⟨exists_colouring h.geo.rays h.geo.base h.ten.le, h.one⟩

theorem mem : u ∈ cover F := (one_ten h.geo.rays h.geo.base h.forces).1

/-- Every neighbour of `u` is forced to 0, so it is in at most one base (027c). -/
theorem nb_mult (k : (orthGraph x).Adj u v) : mult F v ≤ 1 := by
  have := never_mult h.geo.rays h.geo.base (u := v) fun c hc hv => hc.indep u (h.one c hc) v hv k
  have := h.ten; omega

theorem mate_mult (hv : v ∈ mates F u) : mult F v = 1 := by
  obtain ⟨t, ht, h1, h2, h3⟩ := mem_mates.1 hv
  have := h.nb_mult (adj_in (h.geo.base t ht) h1 h2 h3.symm)
  have := mult_pos.2 ⟨t, ht, h2⟩; omega

theorem card_mates : (mates F u).card = 2 * mult F u := by
  unfold mates
  rw [Finset.card_biUnion, Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  · rfl
  · rw [Finset.mem_filter] at ht
    rw [Finset.card_erase_of_mem ht.2, (h.geo.base t ht.1).card_eq]
  · intro t ht s hs hts
    rw [Finset.mem_coe, Finset.mem_filter] at ht hs
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    rw [Finset.mem_erase] at h1 h2
    exact hts (only_of_le (h.nb_mult (adj_in (h.geo.base t ht.1) ht.2 h1.2 (Ne.symm h1.1))) hs.1 h2.2 ht.1 h1.2)

/-- `u` and its mates have total multiplicity `3 r`. -/
theorem sum_star : ∑ z ∈ insert u (mates F u), mult F z = 3 * mult F u := by
  rw [Finset.sum_insert fun k => by obtain ⟨_, _, _, _, k⟩ := mem_mates.1 k; exact k rfl, Finset.sum_congr rfl fun z hz => h.mate_mult hz,
    Finset.sum_const, smul_eq_mul, h.card_mates]
  omega

theorem star_sub : insert u (mates F u) ⊆ rayset F := by
  intro z hz
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact mem_rayset.2 h.mem
  · obtain ⟨t, ht, -, k, -⟩ := mem_mates.1 hz; exact mem_rayset.2 ⟨t, ht, k⟩

section mate
variable (ht : t ∈ F) (hut : u ∈ t) (hvt : v ∈ t) (hvu : v ≠ u)
include ht hut hvt hvu

theorem gone : v ∉ cover (F.erase t) := by
  rw [not_cover]
  have := mult_erase_mem ht hvt
  have := h.mate_mult (mem_mates.2 ⟨t, ht, hut, hvt, hvu⟩)
  omega

/-- Without the base of `v` the list is again the list of all bases on its rays. -/
theorem geo_erase : Geometric x (F.erase t) := by
  refine ⟨h.geo.rays, fun s hs => h.geo.base s (Finset.mem_of_mem_erase hs), fun s hs hc => Finset.mem_erase.2 ⟨?_, h.geo.full s hs fun a ha => ?_⟩⟩
  · rintro rfl; exact h.gone ht hut hvt hvu (hc v hvt)
  · obtain ⟨r, hr, k⟩ := hc a ha; exact ⟨r, Finset.mem_of_mem_erase hr, k⟩

theorem card_erase : (F.erase t).card = 9 := by rw [Finset.card_erase_of_mem ht, h.ten]

/-- The rays that disappear with the base of `v`: the two mates, and `u` if this is its only base. -/
theorem ncard_erase : (cover (F.erase t)).ncard + (if mult F u = 1 then 3 else 2) = (cover F).ncard := by
  have hb := h.geo.base t ht
  have e : cover F = cover (F.erase t) ∪ ↑(if mult F u = 1 then t else t.erase u) := by
    ext z; constructor
    · rintro ⟨s, hs, hz⟩
      by_cases k : z ∈ cover (F.erase t)
      · exact Or.inl k
      · have hzt : z ∈ t := by
          by_contra n; exact k ⟨s, Finset.mem_erase.2 ⟨fun e => n (e ▸ hz), hs⟩, hz⟩
        right
        split_ifs with h1
        · exact hzt
        · refine Finset.mem_erase.2 ⟨?_, hzt⟩
          rintro rfl
          rw [not_cover] at k
          have := mult_erase_mem ht hut; omega
    · rintro (⟨s, hs, hz⟩ | hz)
      · exact ⟨s, Finset.mem_of_mem_erase hs, hz⟩
      · refine ⟨t, ht, ?_⟩
        split_ifs at hz
        · exact hz
        · exact Finset.mem_of_mem_erase hz
  conv_rhs => rw [e]
  rw [Set.ncard_union_eq ?_ cover_finite (Finset.finite_toSet _), Set.ncard_coe_finset]
  · congr 1
    split_ifs
    · rw [hb.card_eq]
    · rw [Finset.card_erase_of_mem hut, hb.card_eq]
  · rw [Set.disjoint_right]
    intro z hz
    have hzt : z ∈ t := by
      split_ifs at hz
      · exact hz
      · exact Finset.mem_of_mem_erase hz
    by_cases e : z = u
    · subst e
      split_ifs at hz with h1
      · rw [not_cover]; have := mult_erase_mem ht hut; omega
      · simp at hz
    · exact h.gone ht hut hzt e

theorem far_mult (hz : z ∈ far x F t v) : mult (F.erase t) z = mult F z := mult_erase (mem_far.1 hz).2.2

/-- **The nine other bases forbid 0 on all of `u` and `D(v)`**: otherwise `v` could be selected. -/
theorem forbids (hc : Colours (orthGraph x) (F.erase t) c) : ∃ z ∈ insert u (far x F t v), z ∈ c ∧ z ∈ cover (F.erase t) := by
  by_contra hno
  push Not at hno
  have k := add_ray (u := v) hc fun z hz hvz hzc => by
    refine hno z ?_ hzc hz
    by_cases e : z = u
    · exact e ▸ Finset.mem_insert_self _ _
    · obtain ⟨s, hs, hzs⟩ := hz
      exact Finset.mem_insert_of_mem (mem_far.2 ⟨⟨s, Finset.mem_of_mem_erase hs, hzs⟩, hvz, fun hzt => h.gone ht hut hzt e ⟨s, hs, hzs⟩⟩)
  have k' : Colours (orthGraph x) F (insert v (c ∩ cover (F.erase t))) := ⟨k.indep, fun s hs => by
    by_cases e : s = t
    · exact ⟨v, e ▸ hvt, Or.inl rfl⟩
    · exact k.meets s (Finset.mem_erase.2 ⟨e, hs⟩)⟩
  rcases h.one _ k' with e | e
  · exact hvu e.symm
  · exact hno u (Finset.mem_insert_self _ _) e.1 e.2

/-- **`D(v)` has at most two rays** (037). -/
theorem far_card (h19 : OneDegree 19) : (far x F t v).card ≤ 2 := by
  have hb := h.geo.base t ht
  have k := one_deg h19 h.geo.rays cover_finite (allOne_of h.geo.base subset_rfl h.one) h.mem ⟨t, ht, hvt⟩ (adj_in hb hut hvt hvu.symm)
  have k2 := le_degIn (x := x) (w := v) (S := cover F) cover_finite (Z := t.erase v ∪ far x F t v) (by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · rw [Finset.mem_erase] at hz; exact ⟨⟨t, ht, hz.2⟩, adj_in hb hvt hz.2 hz.1.symm⟩
    · rw [mem_far] at hz; exact ⟨hz.1, hz.2.1⟩)
  rw [Finset.card_union_of_disjoint, Finset.card_erase_of_mem hvt, hb.card_eq] at k2
  · have := h.few; omega
  · rw [Finset.disjoint_left]; intro z h1 h2; exact (mem_far.1 h2).2.2 (Finset.mem_of_mem_erase h1)

/-- `D(v)` contains neither `u` nor a mate. -/
theorem far_out (hz : z ∈ far x F t v) : z ∈ rayset F \ insert u (mates F u) := by
  rw [mem_far] at hz
  refine Finset.mem_sdiff.2 ⟨mem_rayset.2 hz.1, fun k => ?_⟩
  rcases Finset.mem_insert.1 k with rfl | k
  · exact hz.2.2 hut
  · obtain ⟨s, hs, h1, h2, h3⟩ := mem_mates.1 k
    exact hz.2.2 (third_in h.geo.rays (h.geo.base t ht) hut hvt hvu.symm (adj_in (h.geo.base s hs) h1 h2 h3.symm) hz.2.1)

end mate

/-- The sets `D(v)` of different mates are disjoint: `u` is their only common neighbour. -/
theorem far_disjoint {s : Finset V} (ht : t ∈ F) (hut : u ∈ t) (hvt : v ∈ t) (hvu : v ≠ u) (hs : s ∈ F) (hus : u ∈ s) (hws : w ∈ s) (hwu : w ≠ u)
    (hvw : v ≠ w) : Disjoint (far x F t v) (far x F s w) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  rw [mem_far] at h1 h2
  have := common_unique (ns h.geo.rays) hvw h1.2.1 h2.2.1 (adj_in (h.geo.base t ht) hvt hut hvu) (adj_in (h.geo.base s hs) hws hus hwu)
  exact h1.2.2 (this ▸ hut)

/-- The rays that are neither `u` nor a mate. -/
theorem rest_card (h23 : (cover F).ncard = 23) : (rayset F \ insert u (mates F u)).card + (2 * mult F u + 1) = 23 := by
  have hne : u ∉ mates F u := fun hv => by obtain ⟨_, _, _, _, k⟩ := mem_mates.1 hv; exact k rfl
  have := Finset.card_sdiff_add_card_eq_card h.star_sub
  rw [card_rayset, h23, Finset.card_insert_of_notMem hne, h.card_mates] at this; exact this

theorem rest_sum : ∑ z ∈ rayset F \ insert u (mates F u), mult F z + 3 * mult F u = 30 := by
  have := Finset.sum_sdiff (f := mult F) h.star_sub
  rw [sum_rayset h.geo.base, h.ten, h.sum_star] at this; exact this

/-- The sets `D(v)` are disjoint parts of the rest. -/
theorem sum_far (g : V → ℕ) {β : V → Finset V} (hβ : ∀ v ∈ mates F u, β v ∈ F ∧ u ∈ β v ∧ v ∈ β v) {T : Finset V} (hT : T ⊆ mates F u) :
    ∑ v ∈ T, ∑ z ∈ far x F (β v) v, g z ≤ ∑ z ∈ rayset F \ insert u (mates F u), g z := by
  have hne : ∀ v ∈ mates F u, v ≠ u := fun v hv => by obtain ⟨_, _, _, _, k⟩ := mem_mates.1 hv; exact k
  rw [← Finset.sum_biUnion fun v hv w hw hvw =>
    h.far_disjoint (hβ v (hT hv)).1 (hβ v (hT hv)).2.1 (hβ v (hT hv)).2.2 (hne v (hT hv)) (hβ w (hT hw)).1 (hβ w (hT hw)).2.1 (hβ w (hT hw)).2.2
      (hne w (hT hw)) hvw]
  refine Finset.sum_le_sum_of_subset fun z hz => ?_
  obtain ⟨v, hv, k⟩ := Finset.mem_biUnion.1 hz
  exact h.far_out (hβ v (hT hv)).1 (hβ v (hT hv)).2.1 (hβ v (hT hv)).2.2 (hne v (hT hv)) k

/-- **`r ≤ 3`** if at most one ray is missing from two in every `D(v)`. -/
theorem le_three (h23 : (cover F).ncard = 23) {β : V → Finset V} (hβ : ∀ v ∈ mates F u, β v ∈ F ∧ u ∈ β v ∧ v ∈ β v)
    (size : 4 * mult F u ≤ ∑ v ∈ mates F u, (far x F (β v) v).card + 1) : mult F u ≤ 3 := by
  have k := h.sum_far (fun _ => 1) hβ subset_rfl
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at k
  have := h.rest_card h23
  omega

/-- **Section 3, the count.**  Give each mate a base; suppose that `∑ (r(z) - 1) ≥ 4 - r` over each `D(v)`.  This is impossible if `r = 2` or `3` and
there are 23 rays. -/
theorem count (h23 : (cover F).ncard = 23) (h2 : 2 ≤ mult F u) (r3 : mult F u ≤ 3) {β : V → Finset V}
    (hβ : ∀ v ∈ mates F u, β v ∈ F ∧ u ∈ β v ∧ v ∈ β v)
    (est : ∀ v ∈ mates F u, 4 + (far x F (β v) v).card ≤ ∑ z ∈ far x F (β v) v, mult F z + mult F u) : False := by
  have pos : ∀ z ∈ rayset F \ insert u (mates F u), mult F z - 1 + 1 = mult F z := fun z hz =>
    Nat.sub_add_cancel (mult_pos.2 (mem_rayset.1 (Finset.mem_sdiff.1 hz).1))
  have hne : ∀ v ∈ mates F u, v ≠ u := fun v hv => by obtain ⟨_, _, _, _, k⟩ := mem_mates.1 hv; exact k
  have k := h.sum_far (fun z => mult F z - 1) hβ subset_rfl
  have e1 : ∑ z ∈ rayset F \ insert u (mates F u), (mult F z - 1 + 1) = ∑ z ∈ rayset F \ insert u (mates F u), mult F z := Finset.sum_congr rfl pos
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at e1
  have k2 : ∑ v ∈ mates F u, (4 - mult F u) ≤ ∑ v ∈ mates F u, ∑ z ∈ far x F (β v) v, (mult F z - 1) := Finset.sum_le_sum fun v hv => by
    have e2 : ∑ z ∈ far x F (β v) v, (mult F z - 1 + 1) = ∑ z ∈ far x F (β v) v, mult F z := Finset.sum_congr rfl fun z (hz : z ∈ far x F (β v) v) => pos z (h.far_out (hβ v hv).1 (hβ v hv).2.1 (hβ v hv).2.2 (hne v hv) hz)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at e2
    have := est v hv; omega
  rw [Finset.sum_const, smul_eq_mul, h.card_mates] at k2
  have c1 := h.rest_card h23
  have c2 := h.rest_sum
  obtain e | e : mult F u = 2 ∨ mult F u = 3 := by omega
  all_goals rw [e] at c1 c2 k2; omega

/-- **`r = 1` is impossible**, if two rays can always be 0 on at most twenty rays with nine bases. -/
theorem one_base (h19 : OneDegree 19) (h1 : mult F u = 1) (free : ∀ G : Finset (Finset V), Geometric x G → G.card = 9 → (cover G).ncard ≤ 20 →
    ∀ Z : Finset V, Z.card ≤ 2 → ∃ c, Colours (orthGraph x) G c ∧ ∀ z ∈ Z, z ∉ c) : False := by
  obtain ⟨t, ht, hut⟩ := h.mem
  obtain ⟨p, q, hp, hq, hpq, hm⟩ := triple_at (h.geo.base t ht) hut
  have hpt : p ∈ t := (hm p).2 (by simp)
  have k := h.ncard_erase ht hut hpt hp.symm
  rw [ite_eq_left h1] at k
  obtain ⟨c, hc, h0⟩ := free _ (h.geo_erase ht hut hpt hp.symm) (h.card_erase ht hut hpt hp.symm) (by have := h.few; omega) _ (h.far_card ht hut hpt hp.symm h19)
  obtain ⟨z, hz, h2, h3⟩ := h.forbids ht hut hpt hp.symm hc
  rcases Finset.mem_insert.1 hz with rfl | hz
  · rw [mem_cover] at h3; have := mult_erase_mem ht hut; omega
  · exact h0 z hz h2

end Ten

/-- **056bk sections 2 and 3.**  `F` is a list of ten bases, all bases on its rays; the ray `u` is 1 in every colouring.  Then the ten bases have **at
least 24 rays**. -/
theorem ten_one (hj : NineBases) (h5 : CoplanarFive) (h19 : OneDegree 19) (h23 : ForcedOne.OneNeeds 23) (hG : Geometric x F) (h10 : F.card = 10)
    (h1 : ∀ c, Colours (orthGraph x) F c → u ∈ c) : 24 ≤ (cover F).ncard := by
  by_contra hlt
  have h : Ten x F u := ⟨hG, h10, h1, by omega⟩
  have h23' : (cover F).ncard = 23 := by
    have := one_card h23 hG.rays cover_finite (allOne_of hG.base subset_rfl h1) h.mem; omega
  have hr : 0 < mult F u := mem_cover.1 h.mem
  by_cases r1 : mult F u = 1
  · exact h.one_base h19 r1 fun G hG' h9 h20 Z h2 => small_free hG' (hj.upTo _) h9 (by omega) h2 le_rfl
  choose! β hβ using fun v (hv : v ∈ mates F u) => (mem_mates.1 hv)
  have two : ∀ v ∈ mates F u, (far x F (β v) v).card = 2 ∧ 6 ≤ ∑ z ∈ far x F (β v) v, mult F z + mult F u := by
    intro v hv
    obtain ⟨ht, hut, hvt, hvu⟩ := hβ v hv
    have g := h.geo_erase ht hut hvt hvu
    have c9 := h.card_erase ht hut hvt hvu
    have c21 := h.ncard_erase ht hut hvt hvu
    rw [ite_eq_right r1] at c21
    have d2 := h.far_card ht hut hvt hvu h19
    have hu : u ∉ far x F (β v) v := fun k => (mem_far.1 k).2.2 hut
    have ci := Finset.card_insert_of_notMem hu
    have e2 : (far x F (β v) v).card = 2 := by
      by_contra hne
      obtain ⟨c, hc, h0⟩ := small_free g (hj.upTo _) c9 (by omega) (Z := insert u (far x F (β v) v)) (by omega) le_rfl
      obtain ⟨z, hz, k, -⟩ := h.forbids ht hut hvt hvu hc
      exact h0 z hz k
    refine ⟨e2, ?_⟩
    have := three_five g h5 c9 (by omega) (Z := insert u (far x F (β v) v)) (v := v) (by omega) (fun z hz => ?_) (fun z hz => ?_) fun c hc => by
      obtain ⟨z, hz, k, -⟩ := h.forbids ht hut hvt hvu hc; exact ⟨z, hz, k⟩
    · rw [Finset.sum_insert hu, Finset.sum_congr rfl fun z hz => h.far_mult ht hut hvt hvu hz] at this
      have := mult_erase_mem ht hut; omega
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [mem_cover]; have := mult_erase_mem ht hut; omega
      · rw [mem_cover, h.far_mult ht hut hvt hvu hz]; exact mem_cover.1 (mem_far.1 hz).1
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact adj_in (h.geo.base _ ht) hvt hut hvu
      · exact (mem_far.1 hz).2.1
  have hβ' : ∀ v ∈ mates F u, β v ∈ F ∧ u ∈ β v ∧ v ∈ β v := fun v hv => ⟨(hβ v hv).1, (hβ v hv).2.1, (hβ v hv).2.2.1⟩
  refine h.count h23' (by omega) (h.le_three h23' hβ' ?_) hβ' fun v hv => ?_
  · rw [Finset.sum_congr rfl fun v hv => (two v hv).1, Finset.sum_const, h.card_mates, smul_eq_mul]; omega
  · have := two v hv; omega

theorem tenRays (hj : NineBases) (h5 : CoplanarFive) (h19 : OneDegree 19) (h23 : ForcedOne.OneNeeds 23) : TenRays :=
  fun _ _ _ _ hG h10 h1 => ten_one hj h5 h19 h23 hG h10 h1

end ForcedCosts
