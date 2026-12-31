import ProjectedSigns.Five
import TenRequired.Main

/-! 057zd: eleven bases, no two with a common ray.  The search enters as the hypothesis `LocalConclusion`. -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open Classical

namespace ProjectedSigns

variable {V : Type} [Fintype V] {x : V → E} {v U W : V}

/-- No two bases have a common ray. -/
def ApartBases (x : V → E) : Prop := ∀ t ∈ allBases x, ∀ t' ∈ allBases x, t ≠ t' → Disjoint t t'

theorem ApartBases.eq (D : ApartBases x) {t t' : Finset V} (h : t ∈ allBases x) (h' : t' ∈ allBases x) {u : V} (hu : u ∈ t) (hu' : u ∈ t') :
    t = t' := by
  by_contra n; exact Finset.disjoint_left.1 (D t h t' h' n) hu hu'

theorem base_of (hx : IsRays x) {a b c : V} (ab : Orth x a b) (ac : Orth x a c) (bc : Orth x b c) : {a, b, c} ∈ allBases x :=
  mem_allBases.2 (SimpleGraph.is3Clique_iff.2 ⟨a, b, c, ⟨orth_ne hx ab, ab⟩, ⟨orth_ne hx ac, ac⟩, ⟨orth_ne hx bc, bc⟩, rfl⟩)

/-- The two mates of a covered ray. -/
theorem mates_exist {t : Finset V} (ht : t ∈ allBases x) (hv : v ∈ t) : ∃ U W, t = {v, U, W} ∧ v ≠ U ∧ v ≠ W ∧ Orth x v U ∧ Orth x v W ∧ Orth x U W := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_allBases.1 ht)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨b, c, rfl, ab.1, ac.1, ab.2, ac.2, bc.2⟩
  · exact ⟨a, c, Finset.insert_comm _ _ _, ab.1.symm, bc.1, osymm ab.2, bc.2, ac.2⟩
  · refine ⟨a, b, ?_, ac.1.symm, bc.1.symm, osymm ac.2, osymm bc.2, ab.2⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **The hypotheses of section 1 hold** for a ray `v` that cannot be zero, if no two bases have a common ray, `v` leaves five bases untouched and
both mates have a neighbour outside their base. -/
theorem fiveSetting (hx : IsRays x) (D : ApartBases x) (hB : {v, U, W} ∈ allBases x) (vU : v ≠ U) (vW : v ≠ W) (eU : extra x U ≠ 0) (eW : extra x W ≠ 0)
    (h5 : (untouched x (allBases x) (x v)).card = 5) (hc : CannotBeZero x v) : FiveSetting x (allBases x) (x v) U W := by
  have hT := allBases_bases x
  have hp := hx.ne_zero v
  have cl := mem_allBases.1 hB
  have UW : U ≠ W := by
    rintro rfl
    have := cl.2; rw [Finset.pair_eq_singleton, Finset.card_pair vU] at this; exact absurd this (by norm_num)
  have oU : Orth x v U := base_orth cl (by simp) (by simp) vU
  have oW : Orth x v W := base_orth cl (by simp) (by simp) vW
  have oUW : Orth x U W := base_orth cl (by simp) (by simp) UW
  have only : ∀ h h', Orth x v h → Orth x v h' → Orth x h h' → h = U ∨ h = W := by
    intro h h' o1 o2 o3
    have := D.eq (base_of hx o1 o2 o3) hB (u := v) (by simp) (by simp)
    have m : h ∈ ({v, U, W} : Finset V) := by rw [← this]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    exact m.resolve_left (orth_ne hx o1).symm
  have pos : ∀ Z, Z ∈ ({v, U, W} : Finset V) → Orth x v Z → extra x Z ≠ 0 → meeting x (allBases x) (x v) Z ≠ 0 := by
    intro Z hZ o e
    obtain ⟨w, hw⟩ := Finset.card_ne_zero.1 e
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hw
    obtain ⟨Zw, ⟨t, ht, wt⟩, no⟩ := hw
    have wv : w ≠ v := by rintro rfl; exact no _ hB ⟨hZ, by simp⟩
    have nh : ¬Orth x v w := fun h => no _ (base_of hx o h Zw) ⟨by simp, by simp⟩
    have aw : Active x (x v) w := ⟨nh, fun r e => hx.not_parallel v w wv.symm r e⟩
    refine Finset.card_ne_zero.2 ⟨t, Finset.mem_filter.2 ⟨mem_untouched.2 ⟨ht, fun z hz hzv => ?_⟩, w, wt, Zw⟩⟩
    have zw : z ≠ w := by rintro rfl; exact nh hzv
    have := foot_unique hx hp aw o hzv Zw (base_orth (hT t ht) hz wt zw)
    exact no t ht ⟨this ▸ hz, wt⟩
  exact ⟨hx, hT, hp, hc.blocks, h5, fun t ht t' ht' => D t (mem_untouched.1 ht).1 t' (mem_untouched.1 ht').1, oU, oW, oUW, only,
    pos U (by simp) oU eU, pos W (by simp) oW eW⟩

/-- **With eleven bases every covered ray has a neighbour outside its base** (by the theorem on ten bases, math-model 036). -/
theorem extra_pos (hK : IsKS x) (D : ApartBases x) (h11 : (allBases x).card = 11) {u : V} (hu : Covered x u) : extra x u ≠ 0 := by
  intro e
  obtain ⟨B, hB, uB⟩ := hu
  have h := TenRequired.ten_graph (orthGraph x) x ((allBases x).erase B) hK.ne_zero (fun _ _ h => h.2)
    (fun t ht => mem_allBases.1 (Finset.mem_erase.1 ht).2) (by rw [Finset.card_erase_of_mem hB, h11])
  unfold GraphUncolourable at h
  push Not at h
  obtain ⟨c, ci, cm⟩ := h
  have hx : IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have far : ∀ w, w ∈ c → Covered x w → w ∉ B → ¬Orth x u w := by
    intro w _ hw wB o
    have : w ∈ ({w | Orth x u w ∧ Covered x w ∧ ∀ t ∈ allBases x, ¬(u ∈ t ∧ w ∈ t)} : Set V).toFinset := by
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨o, hw, fun t ht h => wB (D.eq ht hB h.1 uB ▸ h.2)⟩
    unfold extra at e
    rw [Finset.card_eq_zero] at e
    rw [e] at this; exact absurd this (Finset.notMem_empty _)
  obtain ⟨a, b, d, ab, ad, bd, o1, o2, o3, n1, n2, n3⟩ := hK.uncolourable ({w | w ∈ c ∧ Covered x w ∧ w ∉ B} ∪ {u}) (by
    rintro w (⟨wc, wC, wB⟩ | hw) z (⟨zc, zC, zB⟩ | hz) n o
    · exact ci w wc z zc ⟨n, o⟩
    · rw [Set.mem_singleton_iff] at hz; subst hz; exact far w wc wC wB (osymm o)
    · rw [Set.mem_singleton_iff] at hw; subst hw; exact far z zc zC zB o
    · rw [Set.mem_singleton_iff] at hw hz; exact n (hw.trans hz.symm))
  have ht := base_of hx o1 o2 o3
  have none : ∀ z ∈ ({a, b, d} : Finset V), ¬(z ∈ ({w | w ∈ c ∧ Covered x w ∧ w ∉ B} ∪ {u} : Set V)) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  by_cases eB : ({a, b, d} : Finset V) = B
  · exact none u (eB ▸ uB) (Or.inr rfl)
  · obtain ⟨z, hz, zc⟩ := cm _ (Finset.mem_erase.2 ⟨eB, ht⟩)
    exact none z hz (Or.inl ⟨zc, ⟨_, ht, hz⟩, fun zB => eB (D.eq ht hB hz zB)⟩)

/-- **The bases without `v` and its neighbours**: their number is that of all bases, less one, less `m(v)`. -/
theorem untouched_count (hx : IsRays x) (D : ApartBases x) (hv : Covered x v) :
    (untouched x (allBases x) (x v)).card + extra x v + 1 = (allBases x).card := by
  obtain ⟨B, hB, vB⟩ := hv
  have h1 : {t ∈ allBases x | v ∈ t} = {B} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => D.eq h.1 hB h.2 vB, fun h => h ▸ ⟨hB, vB⟩⟩
  have h2 : extra x v = {t ∈ allBases x | v ∉ t ∧ ∃ w ∈ t, Orth x v w}.card := by
    unfold extra
    have ex : ∀ w : V, Covered x w → ∃ t, t ∈ allBases x ∧ w ∈ t := fun w h => h
    choose! f f1 f2 using ex
    refine Finset.card_bij (fun w _ => f w) (fun w hw => ?_) (fun w hw w' hw' e => ?_) fun t ht => ?_
    · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hw
      exact Finset.mem_filter.2 ⟨f1 w hw.2.1, fun h => hw.2.2 _ (f1 w hw.2.1) ⟨h, f2 w hw.2.1⟩, w, f2 w hw.2.1, hw.1⟩
    · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hw hw'
      by_contra n
      have h1 := f2 w hw.2.1
      have h2 : w' ∈ f w := by rw [e]; exact f2 w' hw'.2.1
      have h3 := f1 w hw.2.1
      exact hw.2.2 _ h3 ⟨third_mem hx (mem_allBases.1 h3) h1 h2 n hw.1 hw'.1, h1⟩
    · obtain ⟨h1, h2, w, h3, h4⟩ := Finset.mem_filter.1 ht
      have wC : Covered x w := ⟨t, h1, h3⟩
      have e : f w = t := D.eq (f1 w wC) h1 (f2 w wC) h3
      refine ⟨w, ?_, e⟩
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨h4, wC, fun t' ht' h => h2 (D.eq ht' h1 h.2 h3 ▸ h.1)⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := allBases x) (fun t => v ∈ t)
  have h4 := Finset.card_filter_add_card_filter_not (s := {t ∈ allBases x | v ∉ t}) (fun t => ∃ w ∈ t, Orth x v w)
  rw [Finset.filter_filter, Finset.filter_filter, ← h2] at h4
  have h5 : {t ∈ allBases x | v ∉ t ∧ ¬∃ w ∈ t, Orth x v w} = untouched x (allBases x) (x v) := by
    ext t; rw [mem_untouched, Finset.mem_filter]
    refine and_congr_right fun ht => ⟨fun h u hu o => h.2 ⟨u, hu, o⟩, fun h => ⟨fun vt => ?_, fun ⟨w, hw, o⟩ => h w hw o⟩⟩
    obtain ⟨w, hw, n⟩ := Finset.exists_mem_ne (by rw [(mem_allBases.1 ht).2]; norm_num) v
    exact h w hw (base_orth (mem_allBases.1 ht) vt hw n.symm)
  rw [h1, Finset.card_singleton] at h3
  rw [h5] at h4
  omega

/-- **Four untouched bases are impossible** if no two bases have a common ray (any number of bases; no search). -/
theorem not_four (hx : IsRays x) (D : ApartBases x) (hc : CannotBeZero x v) (h4 : (untouched x (allBases x) (x v)).card = 4) : False := by
  have hT := allBases_bases x
  have hp := hx.ne_zero v
  obtain ⟨t, ht⟩ := Finset.card_ne_zero.1 (by rw [h4]; norm_num : (untouched x (allBases x) (x v)).card ≠ 0)
  have one : ∀ u ∈ t, mult x (allBases x) (x v) u + 3 = (untouched x (allBases x) (x v)).card := by
    intro u hu
    have h1 := multiplicity hx hc u
    have h2 := mem_used.1 (Finset.mem_biUnion.2 ⟨t, ht, hu⟩ : u ∈ usedRays x (allBases x) (x v))
    omega
  have bt := hT t (mem_untouched.1 ht).1
  obtain ⟨u, hu⟩ : t.Nonempty := Finset.card_pos.1 (by rw [bt.2]; norm_num)
  obtain ⟨w, hw, n⟩ := Finset.exists_mem_ne (by rw [bt.2]; norm_num : 1 < t.card) u
  obtain ⟨h, h', hh, hh', o, hu', -⟩ := (own_pair hx hc).1 u (one u hu)
  obtain ⟨k, k', hk, hk', o', kw, -⟩ := (own_pair hx hc).1 w (one w hw)
  have e := D.eq (base_of hx hh hh' o) (base_of hx hk hk' o') (u := v) (by simp) (by simp)
  have km : k ∈ ({v, h, h'} : Finset V) := by rw [e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at km
  have m : Mates x (x v) h k := by
    rcases km with rfl | rfl | rfl
    · exact absurd (orth_ne hx hk) (fun h => h rfl)
    · exact Mates.refl hh
    · exact ⟨hh, hh', Or.inr o⟩
  exact n (one_per_base hx hT hp ht hu hw
    ⟨active_of_untouched hx hT ht hu, active_of_untouched hx hT ht hw, Or.inr ⟨h, k, m, hu', kw⟩⟩).symm

/-- **math-model 057zd**, with its search as the hypothesis.  An uncolourable set of rays with exactly eleven bases, no two of them with a common
ray: every ray `v` of a base has at most four neighbours in the other bases, and at least six bases contain neither `v` nor a neighbour of `v`. -/
theorem at_most_four (L : LocalConclusion) (hK : IsKS x) (D : ApartBases x) (h11 : (allBases x).card = 11) (hv : Covered x v) :
    extra x v ≤ 4 ∧ 6 ≤ {t ∈ allBases x | v ∉ t ∧ ∀ w ∈ t, ¬Orth x v w}.card := by
  obtain ⟨hx, hc⟩ := ks_cannotBeZero hK v
  have cnt := untouched_count hx D hv
  have h4 := four_le hx (allBases_bases x) (hx.ne_zero v) hc.blocks
  have n4 : (untouched x (allBases x) (x v)).card ≠ 4 := fun h => not_four hx D hc h
  have n5 : (untouched x (allBases x) (x v)).card ≠ 5 := by
    intro h5
    obtain ⟨B, hB, vB⟩ := hv
    obtain ⟨U, W, rfl, vU, vW, oU, oW, oUW⟩ := mates_exist hB vB
    refine L x v U W hx D vU vW hB (extra_pos hK D h11 ⟨_, hB, by simp⟩) (extra_pos hK D h11 ⟨_, hB, by simp⟩) h5 ?_ hc
    have : (attached x v U W).card ≤ extra x v := by
      refine Finset.card_le_card fun h hh => ?_
      simp only [attached, Set.mem_toFinset, Set.mem_ofPred_eq] at hh ⊢
      obtain ⟨h1, h2, h3, h4, -⟩ := hh
      refine ⟨h2, h1, fun t ht k => ?_⟩
      rw [D.eq ht hB k.1 vB] at k
      have := k.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e | e
      · exact orth_ne hx h2 e.symm
      · exact h3 e
      · exact h4 e
    omega
  have h6 : 6 ≤ (untouched x (allBases x) (x v)).card := by omega
  refine ⟨by omega, h6.trans (Finset.card_le_card fun t ht => ?_)⟩
  obtain ⟨h1, h2⟩ := mem_untouched.1 ht
  refine Finset.mem_filter.2 ⟨h1, fun vt => ?_, h2⟩
  obtain ⟨w, hw, n⟩ := Finset.exists_mem_ne (by rw [(mem_allBases.1 h1).2]; norm_num) v
  exact h2 w hw (base_orth (mem_allBases.1 h1) vt hw n.symm)

end ProjectedSigns
