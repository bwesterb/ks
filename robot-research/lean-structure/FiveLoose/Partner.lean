import FiveLoose.Statement
import OneException.Main

/-!
# Two private rays with `h` unselected

`p₁` is a private ray of a base `B₁` through `h`.  Here: the other private rays `p` that can be selected together with `p₁` (all
bases of `Y` can still be matched) have squared cosines to `p₁` with sum at least 1 (`partners`), so one of them is close to `p₁`.
This replaces the enumerations of 041c and 041d that use the shape of the graph.
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree OneException
open scoped InnerProductSpace

namespace OneException.Indep
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {h : V} (S : Indep x T h)
include S

/-- The neighbours of a set `s` of bases among `Z` without `B₁`. -/
noncomputable def _root_.FiveLoose.nbZ (T : Finset (Finset V)) (h : V) (B₁ : Finset V) (s : Finset (Finset V)) : Finset (Finset V) :=
  ((sideZ T h).erase B₁).filter fun B => ∃ A ∈ s, (ordGraph h).Adj A B

open FiveLoose (nbZ Pick)

omit S in
theorem mem_nbZ {B₁ B : Finset V} {s : Finset (Finset V)} : B ∈ nbZ T h B₁ s ↔ (B ≠ B₁ ∧ B ∈ sideZ T h) ∧ ∃ A ∈ s, (ordGraph h).Adj A B := by
  simp [nbZ]

theorem hall {B₁ : Finset V} (hB : B₁ ∈ sideZ T h) {s : Finset (Finset V)} (hs : s ⊆ sideY T h) : s.card ≤ (nbZ T h B₁ s).card := by
  obtain ⟨-, M, hM, hBM⟩ := S.Z_exposed hB
  obtain ⟨m, hm⟩ := hM.2.1
  refine Finset.card_le_card_of_injOn m (fun A hA => ?_) fun A hA B hB' e => ?_
  · have hA := Finset.mem_coe.1 hA
    obtain ⟨h1, h2, -⟩ := hm A (S.Y_M hM (hs hA))
    exact Finset.mem_coe.2 (mem_nbZ.2 ⟨⟨fun e => hBM (e ▸ h1), S.free_nbr (Y_sub (hs hA)) (hM.1 h1) h2⟩, A, hA, h2⟩)
  · rw [← (hm A (S.Y_M hM (hs (Finset.mem_coe.1 hA)))).2.2, e, (hm B (S.Y_M hM (hs (Finset.mem_coe.1 hB')))).2.2]

/-- A largest tight set: all tight sets are inside. -/
theorem tight_max {B₁ : Finset V} (hB : B₁ ∈ sideZ T h) : ∃ s ⊆ sideY T h, (nbZ T h B₁ s).card = s.card ∧
    ∀ r ⊆ sideY T h, (nbZ T h B₁ r).card = r.card → r ⊆ s := by
  obtain ⟨s, h1, h2⟩ := ((sideY T h).powerset.filter fun s => (nbZ T h B₁ s).card = s.card).exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨by simp, by simp [nbZ]⟩⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at h1 h2
  refine ⟨s, h1.1, h1.2, fun r hr hr' => ?_⟩
  have e1 : nbZ T h B₁ (s ∪ r) = nbZ T h B₁ s ∪ nbZ T h B₁ r := by
    ext B; simp only [mem_nbZ, Finset.mem_union]
    constructor
    · rintro ⟨h3, A, h4 | h4, h5⟩
      exacts [Or.inl ⟨h3, A, h4, h5⟩, Or.inr ⟨h3, A, h4, h5⟩]
    · rintro (⟨h3, A, h4, h5⟩ | ⟨h3, A, h4, h5⟩)
      exacts [⟨h3, A, Or.inl h4, h5⟩, ⟨h3, A, Or.inr h4, h5⟩]
  have e2 : nbZ T h B₁ (s ∩ r) ⊆ nbZ T h B₁ s ∩ nbZ T h B₁ r := fun B hB => by
    obtain ⟨h3, A, h4, h5⟩ := mem_nbZ.1 hB
    obtain ⟨h4, h4'⟩ := Finset.mem_inter.1 h4
    exact Finset.mem_inter.2 ⟨mem_nbZ.2 ⟨h3, A, h4, h5⟩, mem_nbZ.2 ⟨h3, A, h4', h5⟩⟩
  have h3 := Finset.card_le_card e2
  have h4 := S.hall hB (s := s ∩ r) (Finset.inter_subset_left.trans h1.1)
  have h5 := S.hall hB (s := s ∪ r) (Finset.union_subset h1.1 hr)
  have h6 := Finset.card_union_add_card_inter (nbZ T h B₁ s) (nbZ T h B₁ r)
  have h7 := Finset.card_union_add_card_inter s r
  rw [← e1] at h6
  have h8 := h2 (s ∪ r) ⟨Finset.union_subset h1.1 hr, by omega⟩
  have h9 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := s) (s₂ := r)) h8
  rw [h9]; exact Finset.subset_union_right

/-- If `B₂` is no neighbour of the largest tight set, `Y` can be matched into `Z` without `B₁`, `B₂`. -/
theorem match_two (hn : (Partial.raysOf T).card ≤ 30) {B₁ B₂ : Finset V} (hB : B₁ ∈ sideZ T h) (hB₂ : B₂ ∈ sideZ T h) (hne : B₂ ≠ B₁)
    {s : Finset (Finset V)} (hs : ∀ r ⊆ sideY T h, (nbZ T h B₁ r).card = r.card → r ⊆ s) (h2 : B₂ ∉ nbZ T h B₁ s) :
    ∃ M ⊆ T, Matchable (ordGraph h) M ∧ ∀ A ∈ T, (A ∉ M ↔ A = B₁ ∨ A = B₂ ∨ A ∈ loose T h) := by
  obtain ⟨-, -, -, -, h3, -, -⟩ := S.numbers hn
  set X := ((sideZ T h).erase B₁).erase B₂ with hX
  have hXc : X.card = (sideY T h).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hB₂⟩), Finset.card_erase_of_mem hB]; omega
  have hall' : ∀ r ⊆ sideY T h, r.card ≤ (X.filter fun B => ∃ A ∈ r, (ordGraph h).Adj A B).card := fun r hr => by
    have e : (X.filter fun B => ∃ A ∈ r, (ordGraph h).Adj A B) = (nbZ T h B₁ r).erase B₂ := by
      ext B; simp only [hX, nbZ, Finset.mem_filter, Finset.mem_erase]; tauto
    rw [e]
    by_cases ht : (nbZ T h B₁ r).card = r.card
    · rw [Finset.erase_eq_of_notMem fun h4 => h2 ?_, ht]
      obtain ⟨h5, A, h6, h7⟩ := mem_nbZ.1 h4
      exact mem_nbZ.2 ⟨h5, A, hs r hr ht h6, h7⟩
    · have h4 := S.hall hB hr
      have := Finset.pred_card_le_card_erase (s := nbZ T h B₁ r) (a := B₂)
      omega
  obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun A : (sideY T h : Finset (Finset V)) => X.filter fun B => (ordGraph h).Adj A B)).1 fun s => by
      have := hall' (s.map ⟨Subtype.val, Subtype.val_injective⟩) fun A hA => by
        obtain ⟨A', -, e'⟩ := Finset.mem_map.1 hA; exact e' ▸ A'.2
      rw [Finset.card_map] at this
      refine this.trans (Finset.card_le_card fun B hB => ?_)
      obtain ⟨h5, A, hA, e⟩ := Finset.mem_filter.1 hB
      obtain ⟨A', hA', e'⟩ := Finset.mem_map.1 hA
      subst e'
      exact Finset.mem_biUnion.2 ⟨A', hA', Finset.mem_filter.2 ⟨h5, e⟩⟩
  have hgX : ∀ A : (sideY T h : Finset (Finset V)), g A ∈ X := fun A => (Finset.mem_filter.1 (hgt A)).1
  have hgA : ∀ A : (sideY T h : Finset (Finset V)), (ordGraph h).Adj A (g A) := fun A => (Finset.mem_filter.1 (hgt A)).2
  have hsurj : Finset.univ.image g = X := Finset.eq_of_subset_of_card_le (fun B hB => by
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 hB; exact hgX A) (by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_coe, hXc])
  have XZ : ∀ {A}, A ∈ X → A ∈ sideZ T h := fun hA => (Finset.mem_erase.1 (Finset.mem_erase.1 hA).2).2
  have hdisj : ∀ A ∈ sideY T h, A ∉ X := fun A hA hA' => (mem_Z.1 (XZ hA')).2 (Y_sub hA)
  have hm := matchable_biUnion (H := ordGraph h) (I := (Finset.univ : Finset (sideY T h : Finset (Finset V)))) (f := fun A => {A.1, g A}) (fun A _ B _ C h5 h6 => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5 h6
    rcases h5 with rfl | rfl <;> rcases h6 with h6 | h6
    · exact Subtype.ext h6
    · exact absurd (h6 ▸ hgX B) (hdisj _ A.2)
    · exact absurd (h6 ▸ hgX A) (hdisj _ B.2)
    · exact hg h6) fun A _ => by
      have := matchable_add (matchable_empty (H := ordGraph h)) (by simp) (by simp) (hgA A)
      convert this using 1
      ext; simp
  have e : (Finset.univ.biUnion fun A : (sideY T h : Finset (Finset V)) => ({A.1, g A} : Finset (Finset V))) = sideY T h ∪ X := by
    ext C
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨A, rfl | rfl⟩
      · exact Or.inl A.2
      · exact Or.inr (hgX A)
    · rintro (h5 | h5)
      · exact ⟨⟨C, h5⟩, Or.inl rfl⟩
      · rw [← hsurj] at h5
        obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 h5
        exact ⟨A, Or.inr rfl⟩
  rw [e] at hm
  refine ⟨_, ?_, hm, fun A hA => ?_⟩
  · refine Finset.union_subset (fun A hA => (mem_free.1 (Y_sub hA)).1) fun A hA => (mem_Z.1 (XZ hA)).1
  · rw [loose_eq, Finset.mem_union, Finset.mem_sdiff, hX, Finset.mem_erase, Finset.mem_erase, mem_Z]
    have : A ∈ sideY T h → A ∈ free T h := fun h => Y_sub h
    have h5 := (mem_Z.1 hB).2
    have h6 := (mem_Z.1 hB₂).2
    by_cases e1 : A = B₁
    · subst e1; simp [h5]; exact fun h => h5 (this h)
    by_cases e2 : A = B₂
    · subst e2; simp [h6]; exact fun h => h6 (this h)
    simp only [e1, e2, hA]; tauto

/-- **The partners of `p₁`.**  `B₁` a base through `h` with the private ray `p₁`, `s` a tight set.  The private rays in no base of
`nbZ s` (and different from `p₁`) have squared cosines to `p₁` with sum at least 1. -/
theorem partners (hn : (Partial.raysOf T).card ≤ 30) {B₁ : Finset V} (hB : B₁ ∈ marked T h) {p₁ : V} (hp : p₁ ∈ sideP T h) (hpB : p₁ ∈ B₁)
    {s : Finset (Finset V)} (hs : s ⊆ sideY T h) (ht : (nbZ T h B₁ s).card = s.card) :
    1 ≤ ∑ p ∈ (sideP T h).filter fun p => p ≠ p₁ ∧ p ∉ Partial.raysOf (nbZ T h B₁ s), cosSq x p₁ p := by
  obtain ⟨-, -, -, -, h3, -, -⟩ := S.numbers hn
  obtain ⟨hBT, hhB⟩ := mem_marked.1 hB
  have hph := (mem_P.1 hp).1
  have h0 : cosSq x p₁ h = 0 := (cosSq_eq_zero S.rays).2 (S.adj hBT hpB hhB hph).2
  have nT : ∀ A ∈ nbZ T h B₁ s, A ∈ T := fun A hA => (mem_Z.1 (mem_nbZ.1 hA).1.2).1
  have sT : ∀ A ∈ s, A ∈ T := fun A hA => (mem_free.1 (Y_sub (hs hA))).1
  have hyh : ∀ A ∈ sideY T h, h ∉ A := fun A hA => (mem_unmarked.1 (free_unmarked (Y_sub hA))).2
  -- all private rays
  have total := sum_diff S.Z_away S.Y_away hyh (cosSq x p₁)
  rw [h0, mul_zero, add_zero, Finset.sum_congr rfl fun A hA => cosSq_base S.rays (S.base A (mem_Z.1 hA).1),
    Finset.sum_congr rfl fun A hA => cosSq_base S.rays (S.base A (mem_free.1 (Y_sub hA)).1)] at total
  change ∑ v ∈ sideP T h, _ - ∑ v ∈ sideQ T h, _ = _ at total
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, h3] at total
  push_cast at total
  -- the private rays next to `s`
  have t1 := sum_away (fun A hA B hB => S.Y_away A (hs hA) B (hs hB)) (cosSq x p₁)
  have t2 := sum_away (fun A hA B hB => S.Z_away A (mem_nbZ.1 hA).1.2 B (mem_nbZ.1 hB).1.2) (cosSq x p₁) (F := nbZ T h B₁ s)
  rw [h0, mul_zero, add_zero, Finset.sum_congr rfl fun A hA => cosSq_base S.rays (S.base A (sT A hA))] at t1
  rw [h0, mul_zero, add_zero, Finset.sum_congr rfl fun A hA => cosSq_base S.rays (S.base A (nT A hA))] at t2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ht] at t1 t2
  set N := (Partial.raysOf (nbZ T h B₁ s)).erase h with hN
  have sub : ((Partial.raysOf s).erase h).filter (fun v => cosSq x p₁ v ≠ 0) ⊆ sideQ T h ∪ (N \ sideP T h) := fun v hv => by
    obtain ⟨hv, h5⟩ := Finset.mem_filter.1 hv
    obtain ⟨hvh, hv⟩ := Finset.mem_erase.1 hv
    obtain ⟨A, hA, hvA⟩ := mem_rays.1 hv
    by_cases hvQ : v ∈ sideQ T h
    · exact Finset.mem_union_left _ hvQ
    obtain ⟨B, hBZ, hvB⟩ : ∃ B ∈ sideZ T h, v ∈ B := by
      by_contra! hcon; exact hvQ (mem_Q.2 ⟨⟨A, hs hA, hvA⟩, hcon⟩)
    have hvP : v ∉ sideP T h := fun e => (mem_P.1 e).2.2 A (hs hA) hvA
    have hB1 : B ≠ B₁ := fun e => by
      subst e
      exact h5 ((cosSq_eq_zero S.rays).2 (S.adj hBT hpB hvB fun e => hvP (e ▸ hp)).2)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hvh, mem_rays.2 ⟨B, mem_nbZ.2 ⟨⟨hB1, hBZ⟩, A, hA,
      fun e => (mem_Z.1 hBZ).2 (e ▸ Y_sub (hs hA)), v, hvh, hvA, hvB⟩, hvB⟩⟩, hvP⟩)
  have h5 : ∑ v ∈ (Partial.raysOf s).erase h, cosSq x p₁ v ≤ ∑ v ∈ sideQ T h, cosSq x p₁ v + ∑ v ∈ N \ sideP T h, cosSq x p₁ v := by
    rw [← Finset.sum_filter_ne_zero]
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => cosSq_nonneg _).trans ?_
    have := Finset.sum_union_inter (s₁ := sideQ T h) (s₂ := N \ sideP T h) (f := cosSq x p₁)
    have : 0 ≤ ∑ v ∈ sideQ T h ∩ (N \ sideP T h), cosSq x p₁ v := Finset.sum_nonneg fun _ _ => cosSq_nonneg _
    linarith
  have h6 : ∑ v ∈ N \ sideP T h, cosSq x p₁ v + ∑ v ∈ N ∩ sideP T h, cosSq x p₁ v = ∑ v ∈ N, cosSq x p₁ v := by
    rw [add_comm]; exact Finset.sum_inter_add_sum_sdiff _ _ _
  -- split `P`
  have h7 : ∑ p ∈ sideP T h, cosSq x p₁ p ≤ cosSq x p₁ p₁ + ∑ v ∈ N ∩ sideP T h, cosSq x p₁ v +
      ∑ p ∈ (sideP T h).filter fun p => p ≠ p₁ ∧ p ∉ Partial.raysOf (nbZ T h B₁ s), cosSq x p₁ p := by
    have hsub : sideP T h ⊆ insert p₁ ((N ∩ sideP T h) ∪ (sideP T h).filter fun p => p ≠ p₁ ∧ p ∉ Partial.raysOf (nbZ T h B₁ s)) := fun p h8 => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, hN, Finset.mem_erase]
      have := (mem_P.1 h8).1
      tauto
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => cosSq_nonneg _).trans ?_
    have hins : ∀ F : Finset V, ∑ p ∈ insert p₁ F, cosSq x p₁ p ≤ cosSq x p₁ p₁ + ∑ p ∈ F, cosSq x p₁ p := fun F => by
      by_cases e : p₁ ∈ F
      · rw [Finset.insert_eq_of_mem e]; have := cosSq_nonneg (x := x) (h := p₁) p₁; linarith
      · rw [Finset.sum_insert e]
    refine (hins _).trans ?_
    have := Finset.sum_union_inter (s₁ := N ∩ sideP T h) (s₂ := (sideP T h).filter fun p => p ≠ p₁ ∧ p ∉ Partial.raysOf (nbZ T h B₁ s)) (f := cosSq x p₁)
    have : 0 ≤ ∑ v ∈ (N ∩ sideP T h) ∩ (sideP T h).filter fun p => p ≠ p₁ ∧ p ∉ Partial.raysOf (nbZ T h B₁ s), cosSq x p₁ v := Finset.sum_nonneg fun _ _ => cosSq_nonneg _
    linarith
  rw [cosSq_self S.rays] at h7
  linarith

/-- **`h` unselected.**  If the rays that are close to each other extend over the loose bases, a private ray `p₁` of a base through `h`
gives a colouring: contradiction.  `g`: an upper bound for the number of partners. -/
theorem no_partner (hn : (Partial.raysOf T).card ≤ 30) {k g : ℕ} {τ : ℝ} (hτ : 0 < τ) (hk : Pick k τ) (hl : (loose T h).card ≤ k)
    (hg : g * τ ≤ 1) {B₁ : Finset V} (hB : B₁ ∈ marked T h) {p₁ : V} (hp : p₁ ∈ sideP T h) (hpB : p₁ ∈ B₁)
    (hs : ∀ s ⊆ sideY T h, (nbZ T h B₁ s).card = s.card → (∀ r ⊆ sideY T h, (nbZ T h B₁ r).card = r.card → r ⊆ s) →
      ((sideP T h).filter fun p => p ≠ p₁ ∧ p ∉ Partial.raysOf (nbZ T h B₁ s)).card ≤ g) : False := by
  have hBZ := marked_mem_Z hB
  obtain ⟨hBT, hhB⟩ := mem_marked.1 hB
  obtain ⟨s, h1, h2, h3⟩ := S.tight_max hBZ
  have h4 := S.partners hn hB hp hpB h1 h2
  have h5 := hs s h1 h2 h3
  set G := (sideP T h).filter fun p => p ≠ p₁ ∧ p ∉ Partial.raysOf (nbZ T h B₁ s) with hG
  obtain ⟨p, hpG, hpτ⟩ : ∃ p ∈ G, τ ≤ cosSq x p₁ p := by
    by_contra! hcon
    have hne : G.Nonempty := by
      by_contra e; rw [Finset.not_nonempty_iff_eq_empty.1 e, Finset.sum_empty] at h4; linarith
    have h6 := Finset.sum_lt_sum_of_nonempty hne hcon
    rw [Finset.sum_const, nsmul_eq_mul] at h6
    have : (G.card : ℝ) * τ ≤ g * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast h5) hτ.le
    linarith
  obtain ⟨hpP, hpn, hpN⟩ := Finset.mem_filter.1 hpG
  obtain ⟨-, ⟨B₂, hB₂, hpB₂⟩, -⟩ := mem_P.1 hpP
  have hne : B₂ ≠ B₁ := fun e => by
    subst e
    have := (cosSq_eq_zero S.rays).2 (S.adj hBT hpB hpB₂ (Ne.symm hpn)).2
    linarith
  obtain ⟨M, hMT, hM, hMc⟩ := S.match_two hn hBZ hB₂ hne h3 fun e => hpN (mem_rays.2 ⟨B₂, e, hpB₂⟩)
  have lf : ∀ A ∈ loose T h, A ∈ free T h := fun A hA => by rw [loose_eq] at hA; exact (Finset.mem_sdiff.1 hA).1
  obtain ⟨c, hc, c1, c2, c3⟩ := hk x (loose T h) p₁ p S.rays (fun A hA => ⟨S.base A (mem_loose.1 hA).1, S.P_free hp (lf A hA), S.P_free hpP (lf A hA)⟩)
    (fun A hA B hB n => Finset.disjoint_left.2 fun v hv => S.free_disj (lf A hA) (lf B hB) n hv) hl (Ne.symm hpn) hpτ
  have hc' := ind_iff.2 hc
  have hhc : h ∉ c := fun e => hc' p₁ c1 h e (S.adj hBT hpB hhB (mem_P.1 hp).1)
  obtain ⟨c', hc'', h6, -⟩ := S.repair subset_rfl hMT hM hc' (fun e => absurd e hhc) fun A hA hAM => by
    rcases (hMc A hA).1 hAM with rfl | rfl | h7
    · exact ⟨p₁, hpB, c1, fun C hC e => hAM (S.P_private hp hA (hMT hC) hpB e ▸ hC)⟩
    · exact ⟨p, hpB₂, c2, fun C hC e => hAM (S.P_private hpP hA (hMT hC) hpB₂ e ▸ hC)⟩
    · obtain ⟨v, hv, hvc⟩ := c3 A h7
      exact ⟨v, hv, hvc, fun C hC hvC => (mem_loose.1 h7).2.2 C (hMT hC) ⟨fun e => hAM (e ▸ hC), v, fun e => (mem_loose.1 h7).2.1 (e ▸ hv), hv, hvC⟩⟩
  obtain ⟨B, hB, h7⟩ := S.nocol hc''
  obtain ⟨v, hv, hvc⟩ := h6 B hB
  exact h7 v hv hvc

/-- **`h` selected, two rays in `Q`** (`t = 3`): one of them is within 45 degrees of `h`. -/
theorem no_two (hn : (Partial.raysOf T).card ≤ 30) {k : ℕ} (hk : Pick k (1 / 2)) (hl : (loose T h).card ≤ k) (ht : (marked T h).card = 3) :
    False := by
  have h1 := (S.five hn).1
  obtain ⟨q, r, n, e⟩ := Finset.card_eq_two.1 (by omega : (sideQ T h).card = 2)
  have h2 := S.Q_le hn
  rw [e, Finset.sum_pair n] at h2
  have key : ∀ q r, sideQ T h = {q, r} → q ≠ r → 1 / 2 ≤ cosSq x h q → False := fun q r e n h3 => by
    have hq : q ∈ sideQ T h := by rw [e]; simp
    have hr : r ∈ sideQ T h := by rw [e]; simp
    have lf : ∀ A ∈ loose T h, A ∈ free T h ∧ A ∉ sideY T h := fun A hA => by rw [loose_eq] at hA; exact Finset.mem_sdiff.1 hA
    obtain ⟨c, hc, c1, c2, c3⟩ := hk x (loose T h) h q S.rays (fun A hA => ⟨S.base A (mem_loose.1 hA).1, (mem_loose.1 hA).2.1, fun e => by
        obtain ⟨⟨B, hB, hqB⟩, -⟩ := mem_Q.1 hq
        exact S.free_disj (Y_sub hB) (lf A hA).1 (fun e' => (lf A hA).2 (e' ▸ hB)) hqB e⟩)
      (fun A hA B hB n => Finset.disjoint_left.2 fun v hv => S.free_disj (lf A hA).1 (lf B hB).1 n hv) hl (Q_ne hq).symm h3
    obtain ⟨A, hA, h4⟩ := S.omission_colour hn hr (ind_iff.2 hc) c1 fun q' hq' n' => by
      rw [e] at hq'; simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
      rcases hq' with rfl | rfl
      · exact c2
      · exact absurd rfl n'
    obtain ⟨v, hv, hvc⟩ := c3 A hA
    exact h4 v hv hvc
  rcases le_or_gt (1 / 2) (cosSq x h q) with h3 | h3
  · exact key q r e n h3
  · exact key r q (by rw [e, Finset.pair_comm]) n.symm (by linarith)

end OneException.Indep
