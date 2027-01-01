import ExternalFifteen.Table

/-!
# Fifteen bases at an external pole (101zj)
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched ExternalSeven
open Classical Finset
namespace ExternalFifteen

variable {V : Type} [Fintype V] {x : V → E} {p a b : E}

/-- At least three horizontal rays, from 057zk. -/
theorem three_labels (Z : AnyTwo) (S : Six x p) (h30 : Fintype.card V ≤ 30) (h15 : (allBases x).card = 15) : 3 ≤ (hors x p).card := by
  by_contra hlt
  have cs : (sds x p).card ≤ ∑ h ∈ hors x p, ((allBases x).filter fun t => h ∈ t).card := by
    refine (card_le_card (t := (hors x p).biUnion fun h => (allBases x).filter fun t => h ∈ t) fun t ht => ?_).trans card_biUnion_le
    obtain ⟨t1, h, ht, hh⟩ := mem_filter.1 ht
    exact mem_biUnion.2 ⟨h, mem_hors.2 hh, mem_filter.2 ⟨t1, ht⟩⟩
  have c6 := S.card_sds
  have c18 : 2 ≤ Fintype.card V := by
    have := S.rays; omega
  obtain ⟨D, sD, -, cD⟩ := exists_subsuperset_card_eq (subset_univ (hors x p)) (by omega : (hors x p).card ≤ 2) (by rw [card_univ]; omega)
  obtain ⟨u, v, n, rfl⟩ := card_eq_two.1 cD
  have := cs.trans (sum_le_sum_of_subset sD)
  rw [sum_pair n] at this
  have := Z V x S.ks h30 u v n
  omega

/-- Two neighbours for each base. -/
theorem two_mul_le (hx : IsRays x) (h : V) : 2 * ((allBases x).filter fun t => h ∈ t).card ≤ (orthGraph x).degree h := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have e : (((allBases x).filter fun t => h ∈ t).biUnion fun t => t.erase h).card = 2 * ((allBases x).filter fun t => h ∈ t).card := by
    rw [card_biUnion]
    · rw [sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
      intro t ht
      obtain ⟨t1, t2⟩ := mem_filter.1 ht
      rw [card_erase_of_mem t2, (bas x t t1).2]
    · intro t ht s hs n
      obtain ⟨t1, t2⟩ := mem_filter.1 ht
      obtain ⟨s1, s2⟩ := mem_filter.1 hs
      change Disjoint _ _
      rw [disjoint_left]; intro u h1 h2
      rw [mem_erase] at h1 h2
      exact n (base_ext hx (bas x t t1) (bas x s s1) h1.1 h1.2 t2 h2.2 s2)
  rw [← e]
  refine card_le_card fun u hu => ?_
  obtain ⟨t, ht, hu⟩ := mem_biUnion.1 hu
  obtain ⟨t1, t2⟩ := mem_filter.1 ht
  rw [mem_erase] at hu
  rw [SimpleGraph.mem_neighborFinset]
  exact ⟨hu.1.symm, base_orth (bas x t t1) t2 hu.2 hu.1.symm⟩

/-- **At fifteen bases no ray is in five of them**, from 091m and 057zh. -/
theorem at_most_four (P : EveryPlane) (F : NineOff.ForcedZero) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) (h15 : (allBases x).card = 15) (h : V) :
    ((allBases x).filter fun t => h ∈ t).card ≤ 4 := by
  by_contra hlt
  have hx := hK.isRays
  have h6 := P x hK h30 (x h) (hK.ne_zero h)
  have eb : TwoThreefold.bases (orthGraph x) = allBases x := (allBases_eq x).symm
  have em : TwoThreefold.mul (orthGraph x) h = ((allBases x).filter fun t => h ∈ t).card := by
    change ((TwoThreefold.bases (orthGraph x)).filter fun t => h ∈ t).card = _; rw [eb]
  obtain ⟨f1, -⟩ := F x hK h30 h (by unfold NineOff.numB; rw [eb, em]; omega)
  have d2 := two_mul_le hx h
  have hk : ((allBases x).filter fun t => h ∉ t ∧ ∃ k ∈ t, (orthGraph x).Adj h k).card ≤ 4 := by
    have s1 : Disjoint ((allBases x).filter fun t => h ∈ t) ((allBases x).filter fun t => h ∉ t ∧ ∃ k ∈ t, (orthGraph x).Adj h k) := by
      rw [disjoint_left]; intro t h1 h2; exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2
    have s2 : Disjoint (((allBases x).filter fun t => h ∈ t) ∪ ((allBases x).filter fun t => h ∉ t ∧ ∃ k ∈ t, (orthGraph x).Adj h k))
        (untouched x (allBases x) (x h)) := by
      rw [disjoint_left]; intro t h1 h2
      obtain ⟨t1, t2⟩ := mem_untouched.1 h2
      rcases mem_union.1 h1 with h1 | h1
      · obtain ⟨-, ht⟩ := mem_filter.1 h1
        obtain ⟨k, hk, n⟩ := exists_mem_ne (by rw [(bas x t t1).2]; norm_num : 1 < t.card) h
        exact t2 k hk (base_orth (bas x t t1) ht hk n.symm)
      · obtain ⟨-, -, k, hk, o⟩ := mem_filter.1 h1
        exact t2 k hk o.2
    have := card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (fun t ht => (mem_untouched.1 ht).1) :
      (((allBases x).filter fun t => h ∈ t) ∪ ((allBases x).filter fun t => h ∉ t ∧ ∃ k ∈ t, (orthGraph x).Adj h k)) ∪
        untouched x (allBases x) (x h) ⊆ allBases x)
    rw [card_union_of_disjoint s2, card_union_of_disjoint s1, h15] at this
    omega
  have f1 := f1 (by rw [eb]; exact hk)
  have d3 : (orthGraph x).degree h + 21 ≤ Fintype.card V := by convert f1
  omega

/-- **The reduction of 101zj**: sections 1 to 4 without the runs. -/
theorem reduction (P : EveryPlane) (H : LooseFull.ThirteenBases) (Z : AnyTwo) (F : NineOff.ForcedZero) : Reduction := by
  intro V _ x p hc S h30 h15
  have hx := S.ks.isRays
  obtain ⟨⟨u₀, hu₀⟩, hN⟩ := atFifteen H V x p S h30 h15
  have m2 : M x p u₀ = 2 := by have := S.le_two u₀; have : 2 ≤ M x p u₀ := hu₀; omega
  have a0 : Active x p u₀ := anc_act S (show M x p u₀ ≠ 0 by omega)
  obtain ⟨a, b, X, q0, t0⟩ := axes_first S a0
  obtain ⟨r, r1, r2, r3⟩ := exists_rank S X u₀ fun u => by rw [t0]; exact angle_nonneg S X u
  have h4 := four_lone S.ks S.pole S.absent S.six X (u₀ := u₀) (hu₀.trans (le_weight (SameGroup.refl a0)))
  obtain ⟨tb, l6⟩ := table S hc h15 h30 X h4
  refine ⟨by omega, fun u => quadrant p a b (x u), r, ?_⟩
  exact
    { table := tb
      count := count S hc h15
      pairs_le := (labels_P S X).trans l6
      labels := three_labels Z S h30 h15
      sides := fun h _ => ⟨by
        obtain ⟨t, ht, a⟩ := not_bare hc S.pole h
        exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, a⟩⟩, at_most_four P F S.ks h30 h15 h⟩
      repeats := S.doubles_le
      apart1 := fun h u v hh hu hv n A hA B hB uA vB => apart_one S hh hu hv n hA hB uA vB
      apart2 := fun s hs hs' u us v vs n A hA B hB uA vB AB C hC CA CB => apart_two S hs hs' us vs n hA hB uA vB AB hC CA CB
      apart3 := fun h k u v P hu hv A hA => apart_three S P hu hv hA
      rank_hor := fun h u hh o => (r2 h u).2 (lab_eq_hor S hh o)
      rank_act := fun u w hu hw e => lab_aa S hu hw ((r2 u w).1 e)
      rank_act_hor := fun h u hh hu e => lab_ha S hh hu ((r2 h u).1 e)
      rank_hor_hor := fun h k hh hk e => lab_hh hh hk ((r2 h k).1 e)
      quad_hor := fun h u hh o => (geo_right hx S.pole X hh (S.act_or u) o).1
      quad_side := fun h u v hh o o' o2 => by
        have hu : Active x p u := (S.act_or u).resolve_left fun hu => by
          rcases S.act_or v with hv | hv
          · exact orth_ne hx o2 (mate_unique hx S.pole hh hu hv o o')
          · exact orth_ne hx o (foot_unique hx S.pole hv hh hu o' o2)
        have hv : Active x p v := (S.act_or v).resolve_left fun hv =>
          orth_ne hx o' (foot_unique hx S.pole hu hh hv o (osymm o2))
        have q1 := (geo_right hx S.pole X hh (Or.inr hu) o).1
        have q2 := (geo_right hx S.pole X hh (Or.inr hv) o').1
        have q3 := (geo_obtuse S.pole X hu hv o2).1
        revert q1 q2 q3
        generalize quadrant p a b (x u) = z1
        generalize quadrant p a b (x v) = z2
        generalize quadrant p a b (x h) = z3
        revert z1 z2 z3; decide
      cross := fun t ht u hu => crossing S X r1 r2 ht hu
      missed := fun s j => missed hx (bas x) S.pole (ks_blocks S.ks p) (state_ok S X r1 r2 s).1 ((state_ok S X r1 r2 s).2.free j)
      start := ⟨u₀, mem_filter.2 ⟨mem_univ _, m2⟩, r3, q0⟩
      sign_act := fun u w hu hw d => by
        rw [planar_dot S X]
        have h1 := (reading S X r1 u w).2.2 d
        have h2 : 0 < (‖p‖⁻¹) ^ 2 := by have := norm_pos_iff.2 S.pole; positivity
        have := mul_pos h2 (mul_pos (up_pos hu) (up_pos hw))
        linarith
      sign_hor := fun h w hh no => by
        have e := planar_dot S X h w
        have h0 : ⟪p, up x p h⟫_ℝ = 0 := by
          have hh : ⟪p, x h⟫_ℝ = 0 := hh
          unfold up; rw [real_inner_smul_right, hh, mul_zero]
        rw [h0, zero_mul, mul_zero, add_zero] at e
        have n0 : ⟪up x p h, up x p w⟫_ℝ ≠ 0 := fun h => no (orth_of_up h)
        rw [e] at n0 ⊢
        exact (reading S X r1 h w).2.1 n0
      sign_path := fun u y z w hy hz o1 o2 o3 n1 n2 => by
        have d1 := area_ne hx S.pole S.absent X hy o1 o2 n1
        have d2 := area_ne hx S.pole S.absent X hz o2 o3 n2.symm
        have s1 := (reading S X r1 u z).1 d1
        have s2 := (reading S X r1 y w).1 d2
        rw [path_sign S.pole X hy hz o1 o2 o3, s1, s2]
        exact ⟨rfl, by rw [← s1]; exact sign_ne_zero.2 d1, by rw [← s2]; exact sign_ne_zero.2 d2⟩ }

/-- **101zj**: through thirty rays, in a ray-critical family with at least fifteen bases, every external
direction leaves at least seven bases untouched. -/
theorem fifteenBases (P : EveryPlane) (H : LooseFull.ThirteenBases) (Z : AnyTwo) (F : NineOff.ForcedZero) (R : Runs) : FifteenBases := by
  intro V _ x hc h30 hT p hp no
  rcases (by omega : (allBases x).card = 15 ∨ 16 ≤ (allBases x).card) with h15 | h16
  · by_contra hlt
    have h6 := P x hc.ks h30 p hp
    have S : Six x p := ⟨hc.ks, hp, no, by omega⟩
    obtain ⟨hN, q, r, L⟩ := reduction P H Z F V x p hc S h30 h15
    exact R V x p q r hc S hN h15 L
  · exact sevenUntouched P H V x hc.ks h30 h16 p hp no

end ExternalFifteen
