import OrdinaryPairsExtend.Statement

/-! # Which ordinary pairs extend at twenty-nine? (math-model 107zb): main theorems

READ THIS.  `fourRepeats` from 090d, 090g and the runs; `everyPair`. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths FiveRepeats

namespace OrdinaryPairsExtend

variable {V : Type} [Fintype V] {x : V → E} {B : Finset (Finset V)} {M : Set V}

/-- In the exception every list with a repeated ray has three available rays. -/
theorem full_of_rep (h : Exceptional x B M) {v : V} (hv : v ∈ rep B M) {t : Finset V} (ht : t ∈ B) (vt : v ∈ t) : sz M t = 3 := by
  obtain ⟨r, l, ri, li, e, hl, -⟩ := h
  obtain ⟨-, vM, two⟩ := mem_filter.1 hv
  have get : ∀ s ∈ B, ∃ j, l j = s := fun s hs => by rw [← e] at hs; obtain ⟨j, -, q⟩ := mem_image.1 hs; exact ⟨j, q⟩
  obtain ⟨j, rfl⟩ := get t ht
  have h1 : v ∈ (lists j).image r := by rw [← hl]; exact mem_filter.2 ⟨vt, vM⟩
  obtain ⟨i, ij, rfl⟩ := mem_image.1 h1
  obtain ⟨s, hs, s', hs', n⟩ := one_lt_card.1 (show 1 < #{t ∈ B | r i ∈ t} from two)
  obtain ⟨sB, is⟩ := mem_filter.1 hs; obtain ⟨sB', is'⟩ := mem_filter.1 hs'
  obtain ⟨k, rfl⟩ := get s sB; obtain ⟨k', rfl⟩ := get s' sB'
  have mem : ∀ k, r i ∈ l k → i ∈ lists k := fun k h => by
    have : r i ∈ (lists k).image r := by rw [← hl]; exact mem_filter.2 ⟨h, vM⟩
    obtain ⟨i', h', q⟩ := mem_image.1 this; rwa [ri q] at h'
  have dec : ∀ (i : Fin 18) (j k k' : Fin 9), i ∈ lists j → i ∈ lists k → i ∈ lists k' → k ≠ k' → #(lists j) = 3 := by decide +kernel
  unfold sz; rw [hl, card_image_of_injective _ ri]
  exact dec i j k k' ij (mem k is) (mem k' is') fun q => n (by rw [q])

/-- The exception has a ray that occurs once, in a list with a repeated ray. -/
theorem exists_once (h : Exceptional x B M) (tw : ∀ v, v ∉ M → times B v ≤ 2) : ∃ w ∉ M, times B w = 1 ∧ ∃ t ∈ B, w ∈ t ∧ ∃ v ∈ rep B M, v ∈ t := by
  obtain ⟨r, l, ri, li, e, hl, -⟩ := h
  have inB : ∀ j, l j ∈ B := fun j => by rw [← e]; exact mem_image_of_mem _ (mem_univ _)
  have mem : ∀ i k, i ∈ lists k → r i ∈ l k ∧ r i ∉ M := fun i k h => by
    have : r i ∈ ({v ∈ l k | v ∉ M} : Finset V) := by rw [hl]; exact mem_image_of_mem _ h
    exact mem_filter.1 this
  have a := mem 7 5 (by decide); have b := mem 9 5 (by decide); have c := mem 9 4 (by decide)
  refine ⟨r 7, a.2, card_eq_one.2 ⟨l 5, ?_⟩, l 5, inB 5, a.1, r 9, mem_filter.2 ⟨mem_univ _, b.2, one_lt_card.2 ⟨l 5, mem_filter.2 ⟨inB 5, b.1⟩, l 4, mem_filter.2 ⟨inB 4, c.1⟩, fun q => absurd (li q) (by decide)⟩⟩, b.1⟩
  ext s; rw [mem_filter, mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun q => q ▸ ⟨inB 5, a.1⟩⟩
  rw [← e] at h1; obtain ⟨k, -, rfl⟩ := mem_image.1 h1
  have : r 7 ∈ (lists k).image r := by rw [← hl]; exact mem_filter.2 ⟨h2, a.2⟩
  obtain ⟨i, hi, q⟩ := mem_image.1 this; rw [ri q] at hi
  have dec : ∀ k : Fin 9, (7 : Fin 18) ∈ lists k → k = 5 := by decide +kernel
  rw [dec k hi]

/-- A failure is padded to five marks, and then it is the exception. -/
theorem padded (H : EightBases) (P : NineInPaths.Runs) (R : Runs) (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (h : ¬Repair (orthGraph x) B M) (m5 : nm B M ≤ 5) (tw : ∀ v, v ∉ M → times B v ≤ 2) (r4 : #(rep B M) = 4) (T : Tight x B M) :
    ∃ M', M ⊆ M' ∧ rep B M' = rep B M ∧ Exceptional x B M' ∧ (nm B M = 5 → M' = M) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 5 - nm B M := ⟨_, rfl⟩
  induction k generalizing M with
  | zero =>
    have t := total_twice N tw
    have I : Input x B M := ⟨hx, N, h, by omega, fun t ht => by
      by_contra q; exact h (repair_of_empty hx N m5 ht (by omega)), tw, fun v hv => many_of_fail H hx N h m5 hv, fun v vM v1 t ht vt _ => outside_of_fail H hx N h m5 vM v1 ht vt⟩
    have c : ∃ t, Centre B M t := by
      obtain ⟨t, ht, k⟩ := P 18 (by norm_num) le_rfl V x B M I (by omega) (by omega)
      exact ⟨t, ht, k⟩
    exact ⟨M, subset_rfl, rfl, R V x B M I (by omega) r4 T c, fun _ => rfl⟩
  | succ k ih =>
    have t := total_twice N tw
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(once B M) by omega)
    have a := mark_mk hv
    have r := rep_mark hv
    obtain ⟨M', h1, h2, h3, -⟩ := ih (M := insert v M) (mark_repair h) (by omega) (fun w hw => tw w fun q => hw (Or.inr q)) (by rw [r]; exact r4) (by unfold Tight; rw [r]; exact T) (by omega)
    exact ⟨M', (Set.subset_insert v M).trans h1, h2.trans r, h3, fun q => by omega⟩

/-- **The lemma of section 1.** -/
theorem fourRepeats (H : EightBases) (P : NineInPaths.Runs) (R : Runs) : FourRepeats := by
  intro V _ x hx B M N m5 tw r4 T
  by_contra no
  rw [not_or] at no
  obtain ⟨h, no⟩ := no
  obtain ⟨M', s, r, X, e⟩ := padded H P R hx N h m5 tw r4 T
  by_cases q : nm B M = 5
  · exact no ⟨q, e q ▸ X⟩
  obtain ⟨w, wM, w1, t, ht, wt, v, hv, vt⟩ := exists_once X fun v hv => tw v fun k => hv (s k)
  have hw : w ∈ once B M := mem_filter.2 ⟨mem_univ _, fun k => wM (s k), w1⟩
  have a := mark_mk hw
  have r' := rep_mark hw
  obtain ⟨M'', s', r'', X', -⟩ := padded H P R (M := insert w M) hx N (mark_repair h) (by omega) (fun z hz => tw z fun q => hz (Or.inr q)) (by rw [r']; exact r4) (by unfold Tight; rw [r']; exact T)
  have f := full_of_rep X' (by rw [r'', r', ← r]; exact hv) ht vt
  have : sz M'' t < #t := card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨w, wt, fun k => (mem_filter.1 k).2 (s' (Set.mem_insert w M))⟩)
  rw [f, N.three ht] at this; exact lt_irrefl _ this

/-- **The theorem.** -/
theorem everyPair (L : FourRepeats) (C : ExceptionColours) (S : SpecifiedPair) (Z : ThreeRepeats.ZetaFive) (Z' : ThreeRepeats.ZetaLe) (NE : SharedPerpendiculars.NoExtra) : EveryPair := by
  intro V _ x fl u v c m5
  have z5 := Z' V x fl u v c m5
  rcases Nat.lt_or_ge (FewMarksFlat.zeta (orthGraph x) u v) 4 with k | k
  · exact S V x fl u v c m5 (by omega)
  rcases Nat.lt_or_ge 4 (FewMarksFlat.zeta (orthGraph x) u v) with k' | k'
  · exact Z V x fl u v c m5 (by omega)
  have N := nine_missed (FewMarksFlat.family fl) c
  obtain ⟨M, hM'⟩ : ∃ M : Set V, M = {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} := ⟨_, rfl⟩
  have hM : ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w := fun w => by rw [hM']; rfl
  obtain ⟨em, tw, r⟩ := pair_lists fl c hM
  refine extend (FewMarksFlat.family fl) c hM ?_
  rcases L V x ⟨fl.ks.ne_zero, fl.ks.not_parallel⟩ _ M N (by omega) tw (by omega) (fun a ha b hb ab => by
    obtain ⟨a2, sa⟩ := ThreeRepeats.rep_ord fl ha; obtain ⟨b2, -⟩ := ThreeRepeats.rep_ord fl hb
    obtain ⟨-, t, tb, at', bt⟩ := (NE V x fl a b a2 b2).1 ab
    exact ⟨t, sa t tb at', at', bt⟩) with h | ⟨-, h⟩
  · exact h
  · rw [hM'] at h
    exact absurd h (C V x fl.ks (by rw [fl.order]; norm_num) fl.thirteen u v c.1 c.2.2.2 N.nine)

/-- All hypotheses in one place. -/
theorem everyPair' (H : EightBases) (P : NineInPaths.Runs) (R : Runs) (C : ExceptionColours) (F : Smallest) (Q1 : OneCentre) (Q2 : TwoCentres) (Q3 : ThreeRepeats.Runs) (T : SlidingBasis.TwoPendants) (FD : LooseFull.FullDisjoint) (NE : SharedPerpendiculars.NoExtra) : EveryPair :=
  everyPair (fourRepeats H P R) C (specifiedPair F T (theorem107x H P Q1 Q2)) (ThreeRepeats.zetaFive (ThreeRepeats.theorem107z H Q3) T FD NE) (ThreeRepeats.zetaLe T FD NE) NE

end OrdinaryPairsExtend
