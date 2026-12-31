import ForcedCosts.Contacts
import ForcedCosts.Twenty

/-! # 056bk section 5: ten bases that force a one, from 056bj with `k ≤ 4` only

Instead of 056bj without restriction: the uniqueness theorem of 056bi (for `r = 1`) and the table of 056ae (a theorem). -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical
open ClosedNeighbourhood (OneDegree)
open TwoSidedRepairs (Blocker Opposite Side exceptional)

set_option linter.unusedSectionVars false

namespace ForcedCosts

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {t : Finset V} {a b p q u v : V}

namespace Ten
variable (h : Ten x F u)
include h

/-- An **eligible pole** gives at least seven pair contexts: `∑ (r(z) - 1) ≥ 6 - r` over `D(v)`. -/
theorem eligible (h23 : (cover F).ncard = 23) (h19 : OneDegree 19) (h4 : 4 ≤ mult F u) (h5 : mult F u ≤ 5) {β : V → Finset V}
    (hβ : ∀ v ∈ mates F u, β v ∈ F ∧ u ∈ β v ∧ v ∈ β v) (ha : a ∈ mates F u) (hb : b ∈ mates F u) (hab : a ≠ b)
    (hp : far x F (β a) a = {p}) (hq : far x F (β b) b = {q}) (hv : v ∈ mates F u) (hav : β a ≠ β v) (hbv : β b ≠ β v)
    (hopp : β a = β b → (⟪x u, x p⟫_ℝ * ⟪x v, x p⟫_ℝ) * (⟪x u, x q⟫_ℝ * ⟪x v, x q⟫_ℝ) ≤ 0) : 8 ≤ mult F u + ∑ z ∈ far x F (β v) v, mult F z := by
  have hne : ∀ v ∈ mates F u, v ≠ u := fun v hv => by obtain ⟨_, _, _, _, k⟩ := mem_mates.1 hv; exact k
  obtain ⟨ht, hut, hvt⟩ := hβ v hv
  obtain ⟨ha1, ha2, ha3⟩ := hβ a ha
  obtain ⟨hb1, hb2, hb3⟩ := hβ b hb
  have hvu := hne v hv
  have k1 := h.pole_pairs ht hut hvt hvu
  by_contra hlt
  -- the lower bound for the contacts
  have low := contacts_23 h.geo.rays (h.pole_base ht hut hvt hvu) (h.pole_forbids ht hut hvt hvu) (h.card_erase ht hut hvt hvu) (by omega) (by
    by_cases e : β a = β b
    · right
      have act := h.mate_active ht hut hvt hvu ha1 hav ha2 ha3 (hne a ha)
      have act' := h.mate_active ht hut hvt hvu ha1 hav ha2 (e ▸ hb3) (hne b hb)
      have la := fun up => h.lacks (up := up) ht hut hvt hvu ha1 hav ha2 ha3 (hne a ha) hp.subset
      have lb := fun up => h.lacks (up := up) ht hut hvt hvu ha1 hav ha2 (e ▸ hb3) (hne b hb) (by rw [e]; exact hq.subset)
      refine ⟨β a, h.mate_pair ht hut hvt hvu ha1 hav ha2 ha3 (hne a ha), ?_⟩
      have o := hopp e
      by_cases kp : 0 < ⟪x u, x p⟫_ℝ * ⟪x v, x p⟫_ℝ
      · have kq := nonpos_of_mul_nonpos_right o kp
        exact ⟨⟨b, e ▸ hb3, act', lb true (by simp only [Side, ite_true]; exact not_lt.2 kq)⟩,
          a, ha3, act, la false (by simp only [Side, Bool.false_eq_true, ite_false]; exact not_lt.2 kp.le)⟩
      · by_cases kq : 0 ≤ ⟪x u, x q⟫_ℝ * ⟪x v, x q⟫_ℝ
        · exact ⟨⟨a, ha3, act, la true (by simp only [Side, ite_true]; exact kp)⟩,
            b, e ▸ hb3, act', lb false (by simp only [Side, Bool.false_eq_true, ite_false]; exact not_lt.2 kq)⟩
        · push Not at kq kp
          have p0 : ⟪x u, x p⟫_ℝ * ⟪x v, x p⟫_ℝ = 0 := le_antisymm kp (by
            by_contra n; push Not at n; exact absurd (mul_pos_of_neg_of_neg n kq) (not_lt.2 o))
          exact ⟨⟨b, e ▸ hb3, act', lb true (by simp only [Side, ite_true]; exact not_lt.2 kq.le)⟩,
            a, ha3, act, la false (by simp only [Side, Bool.false_eq_true, ite_false]; exact not_lt.2 p0.ge)⟩
    · left
      refine Finset.one_lt_card.2 ⟨β a, h.exceptional_of ht hut hvt hvu ha1 hav ha2 ha3 (hne a ha) hp.subset,
        β b, h.exceptional_of ht hut hvt hvu hb1 hbv hb2 hb3 (hne b hb) hq.subset, e⟩)
  -- the upper bound
  have up := h.pole_contacts ht hut hvt hvu hβ
  have hat : a ∈ mates F u \ β v := Finset.mem_sdiff.2 ⟨ha, fun k => hav (only_of_le (h.mate_mult ha).le ht k ha1 ha3)⟩
  have hbt : b ∈ mates F u \ β v := Finset.mem_sdiff.2 ⟨hb, fun k => hbv (only_of_le (h.mate_mult hb).le ht k hb1 hb3)⟩
  have s1 : ∑ a ∈ mates F u \ β v, (far x F (β a) a).card + 2 ≤ 2 * (mates F u \ β v).card := by
    have k : ∑ c ∈ mates F u \ β v, ((far x F (β c) c).card + if c = a ∨ c = b then 1 else 0) ≤ ∑ c ∈ mates F u \ β v, 2 :=
      Finset.sum_le_sum fun c hc => by
        have hc := (Finset.mem_sdiff.1 hc).1
        have := h.far_card (hβ c hc).1 (hβ c hc).2.1 (hβ c hc).2.2 (hne c hc) h19
        split_ifs with e
        · rcases e with rfl | rfl <;> simp [hp, hq]
        · exact this
    rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul] at k
    have : ({a, b} : Finset V) ⊆ (mates F u \ β v).filter fun c => c = a ∨ c = b := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp only [Finset.mem_filter, true_or, or_true, and_true] <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair hab] at this
    omega
  have s2 : (mates F u \ β v).card + 2 = 2 * mult F u := by
    have e : (β v).erase u ⊆ mates F u := fun w hw => by
      rw [Finset.mem_erase] at hw; exact mem_mates.2 ⟨β v, ht, hut, hw.2, hw.1⟩
    have e2 : mates F u \ β v = mates F u \ (β v).erase u := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨fun ⟨k1, k2⟩ => ⟨k1, fun k => k2 k.2⟩, fun ⟨k1, k2⟩ => ⟨k1, fun k => k2 ⟨hne w k1, k⟩⟩⟩
    have := Finset.card_sdiff_add_card_eq_card e
    rw [Finset.card_erase_of_mem hut, (h.geo.base _ ht).card_eq, h.card_mates] at this
    rw [e2]; exact this
  have s3 : (F.filter fun s => u ∉ s).card + mult F u = 10 := by
    have := Finset.card_filter_add_card_filter_not (s := F) (fun s => u ∈ s)
    rw [h.ten] at this; unfold mult; omega
  have s4 := excess_le (W := F.filter fun s => u ∉ s) h.geo.rays (fun s hs => h.geo.base s (Finset.mem_filter.1 hs).1) (rayset F \ insert u (mates F u))
  have s5 : ∑ z ∈ rayset F \ insert u (mates F u), (mult (F.filter fun s => u ∉ s) z - 1) + (rayset F \ insert u (mates F u)).card =
      ∑ z ∈ rayset F \ insert u (mates F u), mult F z := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hz, hn⟩ := Finset.mem_sdiff.1 hz
    have e : mult (F.filter fun s => u ∉ s) z = mult F z := by
      unfold mult
      rw [Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun s hs => ⟨fun k => k.2, fun k => ⟨fun hu => hn ?_, k⟩⟩
      by_cases e : z = u
      · exact e ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_mates.2 ⟨s, hs, hu, k, e⟩)
    rw [e]; exact Nat.sub_add_cancel (mult_pos.2 (mem_rayset.1 hz))
  have s6 := h.rest_card h23
  have s7 := h.rest_sum
  obtain e | e : mult F u = 4 ∨ mult F u = 5 := by omega
  · have e' : (F.filter fun s => u ∉ s).card = 6 := by omega
    rw [e', show Nat.choose 6 2 = 15 from rfl] at up; omega
  · have e' : (F.filter fun s => u ∉ s).card = 5 := by omega
    rw [e', show Nat.choose 5 2 = 10 from rfl] at up; omega

/-- **For `r ≥ 4` at most one `D(v)` is a singleton.** -/
theorem one_single (h23 : (cover F).ncard = 23) (h19 : OneDegree 19) (h4 : 4 ≤ mult F u) {β : V → Finset V}
    (hβ : ∀ v ∈ mates F u, β v ∈ F ∧ u ∈ β v ∧ v ∈ β v) (pos : ∀ v ∈ mates F u, 1 ≤ (far x F (β v) v).card)
    (ha : a ∈ mates F u) (hb : b ∈ mates F u) (hab : a ≠ b) (h1 : (far x F (β a) a).card = 1) (h2 : (far x F (β b) b).card = 1) : False := by
  have hne : ∀ v ∈ mates F u, v ≠ u := fun v hv => by obtain ⟨_, _, _, _, k⟩ := mem_mates.1 hv; exact k
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h2
  obtain ⟨ha1, ha2, ha3⟩ := hβ a ha
  obtain ⟨hb1, hb2, hb3⟩ := hβ b hb
  have c1 := h.rest_card h23
  have c2 := h.rest_sum
  have h5 : mult F u ≤ 5 := by
    have k := h.sum_far (fun _ => 1) hβ subset_rfl
    have k' := Finset.sum_le_sum pos
    simp only [Finset.sum_const, smul_eq_mul, mul_one, h.card_mates] at k k'
    omega
  have own : ∀ {s v}, s ∈ F → v ∈ mates F u → v ∈ s → β v = s := fun hs hv hvs =>
    only_of_le (h.mate_mult hv).le hs hvs (hβ _ hv).1 (hβ _ hv).2.2
  -- `r - 1` eligible poles
  obtain ⟨P, hP, hPc, hPe⟩ : ∃ P ⊆ mates F u, mult F u ≤ P.card + 1 ∧ ∀ v ∈ P, β a ≠ β v ∧ β b ≠ β v ∧
      (β a = β b → (⟪x u, x p⟫_ℝ * ⟪x v, x p⟫_ℝ) * (⟪x u, x q⟫_ℝ * ⟪x v, x q⟫_ℝ) ≤ 0) := by
    by_cases e : β a = β b
    · have hbs : b ∈ β a := e ▸ hb3
      have hsb := h.geo.base _ ha1
      have es : β a = {u, a, b} := (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha2, ha3, hbs]) (by
        rw [hsb.card_eq, Finset.card_eq_three.2 ⟨u, a, b, (hne a ha).symm, (hne b hb).symm, hab, rfl⟩])).symm
      have key : ∀ s ∈ (F.filter fun s => u ∈ s).erase (β a), ∃ v ∈ s, v ∈ mates F u ∧
          (⟪x u, x p⟫_ℝ * ⟪x v, x p⟫_ℝ) * (⟪x u, x q⟫_ℝ * ⟪x v, x q⟫_ℝ) ≤ 0 := by
        intro s hs
        obtain ⟨-, hs⟩ := Finset.mem_erase.1 hs
        obtain ⟨hs, hus⟩ := Finset.mem_filter.1 hs
        obtain ⟨v, w, uv, uw, vw, hm⟩ := triple_at (h.geo.base s hs) hus
        have ap : ⟪x a, x p⟫_ℝ = 0 := (mem_far.1 (hp ▸ Finset.mem_singleton_self p)).2.1.2
        have bq : ⟪x b, x q⟫_ℝ = 0 := (mem_far.1 (hq ▸ Finset.mem_singleton_self q)).2.1.2
        have hv := (hm v).2 (by simp)
        have hw := (hm w).2 (by simp)
        rcases one_pole h.geo.rays (h.geo.base s hs) (by ext z; rw [hm]; simp) uv uw vw hsb es (hne a ha).symm (hne b hb).symm hab ap bq with k | k
        exacts [⟨v, hv, mem_mates.2 ⟨s, hs, hus, hv, uv.symm⟩, k⟩, ⟨w, hw, mem_mates.2 ⟨s, hs, hus, hw, uw.symm⟩, k⟩]
      have : Nonempty V := ⟨u⟩
      choose! g g1 g2 g3 using key
      have mF : ∀ s ∈ (F.filter fun s => u ∈ s).erase (β a), s ∈ F := fun s hs => (Finset.mem_filter.1 (Finset.mem_of_mem_erase hs)).1
      refine ⟨((F.filter fun s => u ∈ s).erase (β a)).image g, ?_, ?_, ?_⟩
      · intro v hv; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv; exact g2 s hs
      · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ha1, ha2⟩)]
        · unfold mult; omega
        · intro s hs s' hs' k
          have k : g s = g s' := k
          rw [← own (mF s hs) (g2 s hs) (g1 s hs), k, own (mF s' hs') (g2 s' hs') (g1 s' hs')]
      · intro v hv
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
        rw [own (mF s hs) (g2 s hs) (g1 s hs), ← e]
        have := (Finset.mem_erase.1 hs).1.symm
        exact ⟨this, this, fun _ => g3 s hs⟩
    · refine ⟨mates F u \ ((β a).erase u ∪ (β b).erase u), Finset.sdiff_subset, ?_, fun v hv => ?_⟩
      · have k1 := Finset.card_le_card_sdiff_add_card (s := mates F u) (t := (β a).erase u ∪ (β b).erase u)
        have k2 := Finset.card_union_le ((β a).erase u) ((β b).erase u)
        rw [Finset.card_erase_of_mem ha2, Finset.card_erase_of_mem hb2, (h.geo.base _ ha1).card_eq, (h.geo.base _ hb1).card_eq] at k2
        rw [h.card_mates] at k1; omega
      · obtain ⟨hv, hn⟩ := Finset.mem_sdiff.1 hv
        have hvs := (hβ v hv).2.2
        exact ⟨fun k => hn (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne v hv, k ▸ hvs⟩)),
          fun k => hn (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne v hv, k ▸ hvs⟩)), fun k => absurd k e⟩
  -- each needs `6 - r` repetitions, all in different rays
  have posR : ∀ z ∈ rayset F \ insert u (mates F u), mult F z - 1 + 1 = mult F z := fun z hz =>
    Nat.sub_add_cancel (mult_pos.2 (mem_rayset.1 (Finset.mem_sdiff.1 hz).1))
  have k := h.sum_far (fun z => mult F z - 1) hβ hP
  have e1 : ∑ z ∈ rayset F \ insert u (mates F u), (mult F z - 1 + 1) = ∑ z ∈ rayset F \ insert u (mates F u), mult F z := Finset.sum_congr rfl posR
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at e1
  have k2 : ∑ v ∈ P, (6 - mult F u) ≤ ∑ v ∈ P, ∑ z ∈ far x F (β v) v, (mult F z - 1) := Finset.sum_le_sum fun v hv => by
    have hv' := hP hv
    obtain ⟨q1, q2, q3⟩ := hPe v hv
    have e2 : ∑ z ∈ far x F (β v) v, (mult F z - 1 + 1) = ∑ z ∈ far x F (β v) v, mult F z := Finset.sum_congr rfl fun z (hz : z ∈ far x F (β v) v) =>
      posR z (h.far_out (hβ v hv').1 (hβ v hv').2.1 (hβ v hv').2.2 (hne v hv') hz)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at e2
    have := h.eligible h23 h19 h4 h5 hβ ha hb hab hp hq hv' q1 q2 q3
    have := h.far_card (hβ v hv').1 (hβ v hv').2.1 (hβ v hv').2.2 (hne v hv') h19
    omega
  rw [Finset.sum_const, smul_eq_mul] at k2
  obtain e | e : mult F u = 4 ∨ mult F u = 5 := by omega
  all_goals rw [e] at c1 c2 k2 hPc; omega

end Ten

/-- **056bk section 5.**  The theorem `ten_one` from 056bj with `k ≤ 4` only and the uniqueness theorem of 056bi. -/
theorem ten_one_variant (h4 : NineBasesUpTo 4) (hU : UniqueTwenty) (h5 : CoplanarFive) (h19 : OneDegree 19) (h23 : ForcedOne.OneNeeds 23)
    (hG : Geometric x F) (h10 : F.card = 10) (h1 : ∀ c, Colours (orthGraph x) F c → u ∈ c) : 24 ≤ (cover F).ncard := by
  by_contra hlt
  have h : Ten x F u := ⟨hG, h10, h1, by omega⟩
  have h23' : (cover F).ncard = 23 := by
    have := one_card h23 hG.rays cover_finite (allOne_of hG.base subset_rfl h1) h.mem; omega
  have hr : 0 < mult F u := mem_cover.1 h.mem
  by_cases r1 : mult F u = 1
  · exact h.one_base h19 r1 fun G hG' h9 h20 Z h2 => small_free_ten hU hG'.rays hG'.base (by omega) h20 h2
  choose! β hβ using fun v (hv : v ∈ mates F u) => (mem_mates.1 hv)
  have hβ' : ∀ v ∈ mates F u, β v ∈ F ∧ u ∈ β v ∧ v ∈ β v := fun v hv => ⟨(hβ v hv).1, (hβ v hv).2.1, (hβ v hv).2.2.1⟩
  have two : ∀ v ∈ mates F u, 1 ≤ (far x F (β v) v).card ∧ 4 + (far x F (β v) v).card ≤ ∑ z ∈ far x F (β v) v, mult F z + mult F u := by
    intro v hv
    obtain ⟨ht, hut, hvt, hvu⟩ := hβ v hv
    have g := h.geo_erase ht hut hvt hvu
    have c9 := h.card_erase ht hut hvt hvu
    have c21 := h.ncard_erase ht hut hvt hvu
    rw [ite_eq_right r1] at c21
    have d2 := h.far_card ht hut hvt hvu h19
    have hu : u ∉ far x F (β v) v := fun k => (mem_far.1 k).2.2 hut
    have ci := Finset.card_insert_of_notMem hu
    have mu := mult_erase_mem ht hut
    have sm : ∑ z ∈ insert u (far x F (β v) v), mult (F.erase (β v)) z + 1 = ∑ z ∈ far x F (β v) v, mult F z + mult F u := by
      rw [Finset.sum_insert hu, Finset.sum_congr rfl fun z hz => h.far_mult ht hut hvt hvu hz]; omega
    have c1 : 1 ≤ (far x F (β v) v).card := by
      by_contra hne
      obtain ⟨c, hc, h0⟩ := zero_possible g.rays g.base c9.le u
      obtain ⟨z, hz, k, -⟩ := h.forbids ht hut hvt hvu hc
      have e0 : far x F (β v) v = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [e0] at hz
      simp only [insert_empty_eq, Finset.mem_singleton] at hz
      exact h0 (hz ▸ k)
    refine ⟨c1, ?_⟩
    obtain e2 | e2 : (far x F (β v) v).card = 1 ∨ (far x F (β v) v).card = 2 := by omega
    · by_contra hne
      obtain ⟨c, hc, h0⟩ := small_free g h4 c9 (by omega) (Z := insert u (far x F (β v) v)) (by omega) (by omega)
      obtain ⟨z, hz, k, -⟩ := h.forbids ht hut hvt hvu hc
      exact h0 z hz k
    · have := three_five g h5 c9 (by omega) (Z := insert u (far x F (β v) v)) (v := v) (by omega) (fun z hz => ?_) (fun z hz => ?_) fun c hc => by
        obtain ⟨z, hz, k, -⟩ := h.forbids ht hut hvt hvu hc; exact ⟨z, hz, k⟩
      · omega
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [mem_cover]; omega
        · rw [mem_cover, h.far_mult ht hut hvt hvu hz]; exact mem_cover.1 (mem_far.1 hz).1
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · exact adj_in (h.geo.base _ ht) hvt hut hvu
        · exact (mem_far.1 hz).2.1
  have r3 : mult F u ≤ 3 := by
    by_contra r4
    refine r4 (h.le_three h23' hβ' ?_)
    have key : ((mates F u).filter fun v => (far x F (β v) v).card = 1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      exact h.one_single h23' h19 (by omega) hβ' (fun v hv => (two v hv).1) ha.1 hb.1 hab ha.2 hb.2
    have k : ∑ v ∈ mates F u, 2 ≤ ∑ v ∈ mates F u, ((far x F (β v) v).card + if (far x F (β v) v).card = 1 then 1 else 0) :=
      Finset.sum_le_sum fun v hv => by have := (two v hv).1; split_ifs <;> omega
    rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, h.card_mates] at k
    omega
  exact h.count h23' (by omega) r3 hβ' fun v hv => (two v hv).2

theorem tenRays_variant (h4 : NineBasesUpTo 4) (hU : UniqueTwenty) (h5 : CoplanarFive) (h19 : OneDegree 19) (h23 : ForcedOne.OneNeeds 23) : TenRays :=
  fun _ _ _ _ hG h10 h1 => ten_one_variant h4 hU h5 h19 h23 hG h10 h1

end ForcedCosts
