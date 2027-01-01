import ExternalFourteen.Sweep

/-!
# Fourteen bases at an external pole (101zk, 101zo)
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched ExternalSeven ExternalFifteen
open Classical Finset
namespace ExternalFourteen

variable {V : Type} [Fintype V] {x : V → E} {p : E}

theorem exists_start (S : Six x p) {kind : Finset V → Kind} (T : Tabled x p kind) : ∃ u₀, Start x p u₀ := by
  by_cases h : doubles x p = ∅
  · obtain ⟨-, h4, hu⟩ := T.none h
    obtain ⟨g, hg⟩ := card_pos.1 (by omega : 0 < (groups x p).card)
    have R := T.row g hg
    rw [(hu g hg).1] at R
    obtain ⟨k, hl, -, sh⟩ := row_u R
    have U := (typeU_shape S).2 sh
    obtain ⟨u, v, -, e, -⟩ := id U
    exact ⟨u, Or.inr ⟨h, k, hl, U, e ▸ mem_insert_self u {v}⟩⟩
  · obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 h
    exact ⟨u, Or.inl hu⟩

/-- **The hand parts of 101zk and 101zo.** -/
theorem reduction (P : EveryPlane) (Z : AnyTwo) (F : NineOff.ForcedZero) (Q : ExtraPairs) : Reduction := by
  intro V _ x p hc S h30 h14
  obtain ⟨h27, kind, T⟩ := tabled P Z F Q S hc h30 h14
  exact ⟨h27, ⟨kind, T⟩, exists_start S T, fun u₀ h => ⟨exists_sweep S h, fun C hC no => exists_even S h hC no⟩⟩

/-- Not six at fourteen bases and at most 29 rays. -/
theorem not_six29 (D : Reduction) (R : Runs29) (hc : OneCut.RayCritical x) (S : Six x p) (h29 : Fintype.card V ≤ 29)
    (h14 : (allBases x).card = 14) : False := by
  obtain ⟨h27, ⟨kind, T⟩, -, sw⟩ := D V x p hc S (by omega) h14
  have hd : doubles x p ≠ ∅ := fun h => by have := (T.none h).1; omega
  obtain ⟨u₀, h, no⟩ := R V x p kind hc S h27 h29 h14 hd T
  obtain ⟨q, r, L⟩ := (sw u₀ h).1
  exact no q r L

theorem not_six30 (D : Reduction) (R : Runs30) (hc : OneCut.RayCritical x) (S : Six x p) (h30 : Fintype.card V = 30)
    (h14 : (allBases x).card = 14) : False := by
  obtain ⟨-, ⟨kind, T⟩, -, sw⟩ := D V x p hc S (by omega) h14
  obtain ⟨u₀, h, C, hC, no, hR⟩ := R V x p kind hc S h30 h14 T
  obtain ⟨q, r, L, e⟩ := (sw u₀ h).2 C hC no
  exact hR q r L e

/-- **101zk** (at `T ≥ 15` by 101zj). -/
theorem throughTwentyNine (P : EveryPlane) (H : LooseFull.ThirteenBases) (Z : AnyTwo) (F : NineOff.ForcedZero) (Q : ExtraPairs)
    (R15 : Runs) (R29 : Runs29) : ThroughTwentyNine := by
  intro V _ x hc h29 hT p hp no
  rcases (by omega : (allBases x).card = 14 ∨ 15 ≤ (allBases x).card) with h14 | h15
  · by_contra hlt
    have h6 := P x hc.ks (by omega) p hp
    exact not_six29 (reduction P Z F Q) R29 hc ⟨hc.ks, hp, no, by omega⟩ h29 h14
  · exact fifteenBases P H Z F R15 V x hc (by omega) h15 p hp no

/-- **101zo.** -/
theorem fourteenBases (P : EveryPlane) (H : LooseFull.ThirteenBases) (Z : AnyTwo) (F : NineOff.ForcedZero) (Q : ExtraPairs)
    (R15 : Runs) (R29 : Runs29) (R30 : Runs30) : FourteenBases := by
  intro V _ x hc h30 hT p hp no
  rcases (by omega : Fintype.card V ≤ 29 ∨ Fintype.card V = 30) with h29 | h30'
  · exact throughTwentyNine P H Z F Q R15 R29 V x hc h29 hT p hp no
  rcases (by omega : (allBases x).card = 14 ∨ 15 ≤ (allBases x).card) with h14 | h15
  · by_contra hlt
    have h6 := P x hc.ks h30 p hp
    exact not_six30 (reduction P Z F Q) R30 hc ⟨hc.ks, hp, no, by omega⟩ h30' h14
  · exact fifteenBases P H Z F R15 V x hc h30 h15 p hp no

/-- Two horizontal rays of a base: the third is on the line of `p`. -/
theorem one_horizontal (hx : IsRays x) (hp : p ≠ 0) (no : Absent x p) {t : Finset V} (ht : t ∈ allBases x) {h k : V} (hh : h ∈ t) (hk : k ∈ t)
    (h1 : Horizontal x p h) (h2 : Horizontal x p k) : h = k := by
  by_contra n
  have b := bas x t ht
  obtain ⟨z, hz, hne⟩ := exists_mem_notMem_of_card_lt_card (s := {h, k}) (t := t) (by rw [card_pair n, b.2]; norm_num)
  simp only [mem_insert, mem_singleton, not_or] at hne
  have o := base_orth b hh hk n
  have oz := base_orth b hh hz (Ne.symm hne.1)
  by_cases hz0 : Horizontal x p z
  · exact hne.2 (mate_unique hx hp h1 hz0 h2 oz o)
  · exact n (foot_unique hx hp ⟨hz0, fun r => no z r⟩ h1 h2 oz (base_orth b hk hz (Ne.symm hne.2)))

theorem planeMeets (A : FourteenBases) : PlaneMeets := by
  intro V _ x hc h30 hT p hp no
  have h7 := A V x hc h30 hT p hp no
  have e1 : ((allBases x).filter fun t => ∃ h ∈ t, Horizontal x p h).card + (untouched x (allBases x) p).card = (allBases x).card := by
    rw [← card_filter_add_card_filter_not (s := allBases x) fun t => ∃ h ∈ t, Horizontal x p h]
    congr 2
    unfold untouched
    ext t; simp only [mem_filter, Horizontal, not_exists, not_and, ne_eq]
  have e2 : ∑ h with Horizontal x p h, rr x h = ((allBases x).filter fun t => ∃ h ∈ t, Horizontal x p h).card := by
    have e : ((allBases x).filter fun t => ∃ h ∈ t, Horizontal x p h) =
        (univ.filter fun h => Horizontal x p h).biUnion fun h => (allBases x).filter fun t => h ∈ t := by
      ext t; simp only [mem_filter, mem_biUnion, mem_univ, true_and]; tauto
    rw [e, card_biUnion]; · rfl
    intro h hh k hk n
    change Disjoint _ _
    rw [disjoint_left]; intro t h1 h2
    obtain ⟨t1, h1⟩ := mem_filter.1 h1
    exact n (one_horizontal hc.ks.isRays hp no t1 h1 (mem_filter.1 h2).2 (mem_filter.1 hh).2 (mem_filter.1 hk).2)
  rw [e2]; omega

/-- **The consequences at fourteen bases.** -/
theorem normalPresent (A : FourteenBases) : NormalPresent := by
  intro V _ x hc h30 hT p hp h
  by_contra no
  push Not at no
  have := (planeMeets A V x hc h30 (by omega) p hp no).2
  rcases h with ⟨u, v, w, uv, uw, vw, hu, hv, hw, ru, rv, rw'⟩ | ⟨S, c, h⟩
  · have h1 : ∑ z ∈ ({u, v, w} : Finset V), rr x z ≤ ∑ h with Horizontal x p h, rr x h := sum_le_sum_of_subset fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩
    rw [sum_insert (by simp [uv, uw]), sum_pair vw] at h1
    omega
  · have h1 : ∑ z ∈ S, rr x z ≤ ∑ h with Horizontal x p h, rr x h := sum_le_sum_of_subset fun z hz => mem_filter.2 ⟨mem_univ _, (h z hz).1⟩
    have h2 : ∑ z ∈ S, 2 ≤ ∑ z ∈ S, rr x z := sum_le_sum fun z hz => (h z hz).2
    rw [sum_const, c, smul_eq_mul] at h2
    omega

end ExternalFourteen
