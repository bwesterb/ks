import SharedPerpendiculars.Matching
import NoSharedExtra.Main
import OrdinaryExtra.Main
import SevenChoices.Main

/-!
# All perpendicularities of shared rays come from the thirteen bases (math-model 094h): main theorems

READ THIS.  `noExtra` is the theorem; its hypotheses are the earlier results that it names and the seven rows `Runs`.  `isLineGraph`, `count`, `atMostFive` and `unhit` are the rest of the text.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open LooseFull (Bas bg Flat kk)
open EightOffFrame (off side)
open OrdinaryExtra (HasCode)
open InternalRays (NoFull)
open NoSharedExtra (Tests IsMatching Pr frame kk_eq side_pos two_bases Disj)

namespace SharedPerpendiculars

variable {V : Type} [Fintype V] {x : V → E} {u v : V}

/-- **Section 1**: with an extra pair of ordinary rays there is one as in `Ranked`. -/
theorem exists_ranked (H : LooseFull.ThirteenBases) (A2 : LooseFull.AtMostTwoLoose) (FD : LooseFull.FullDisjoint) (T : SlidingBasis.TwoPendants) (P : SixUntouched.EveryPlane) (Z : ForcedOne.OneNeeds 25)
    (F : OrdinaryExtra.FewMates) (fl : Flat x) (fu : ∃ t ∈ bases (orthGraph x), LooseFull.Full (orthGraph x) t) (a : Extra (orthGraph x) u v) (mu : mul (orthGraph x) u = 2)
    (mv : mul (orthGraph x) v = 2) : ∃ p q a b, a ≤ b ∧ b ≤ 2 ∧ a + b ≤ 3 ∧ Ranked x p q a b := by
  have hc := fl.critical H
  have sw : ∀ p q : V, ({q, p} : Finset V) = {p, q} := fun p q => Finset.pair_comm q p
  have few : ∀ p q, Extra (orthGraph x) p q → mul (orthGraph x) p = 2 → mul (orthGraph x) q = 2 → sharedMates (orthGraph x) p ≤ 2 ∧ sharedMates (orthGraph x) q ≤ 2 ∧
      sharedMates (orthGraph x) p + sharedMates (orthGraph x) q ≤ 3 := fun p q b hp hq => F V x fl p q hp hq b.1 b.2
  have all : ∀ p q, Extra (orthGraph x) p q → mul (orthGraph x) p = 2 → mul (orthGraph x) q = 2 → kk (orthGraph x) p + kk (orthGraph x) q = 4 + (side x {p, q} p).card + (side x {p, q} q).card ∧
      (side x {p, q} p).card + (side x {p, q} q).card ≤ 5 ∧ 1 ≤ (side x {p, q} p).card ∧ 1 ≤ (side x {p, q} q).card := by
    intro p q b hp hq
    have b' := NineOff.Extra.symm b
    obtain ⟨-, -, -, _, -, -, -, -, c, -⟩ := frame P hc fl b hp hq
    have k1 := kk_eq b hq; have k2 := kk_eq b' hp
    have s1 := side_pos Z fl b hp; have s2 := side_pos Z fl b' hq
    rw [sw] at k2 s2
    exact ⟨by omega, by omega, s1, s2⟩
  let key : V × V → ℕ := fun p => 10000 * sharedMates (orthGraph x) p.1 + 100 * sharedMates (orthGraph x) p.2 + (kk (orthGraph x) p.1 + kk (orthGraph x) p.2)
  have ne : (Finset.univ.filter (Pr x)).Nonempty := by
    rcases le_total (sharedMates (orthGraph x) u) (sharedMates (orthGraph x) v) with l | l
    exacts [⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, a, mu, mv, l⟩⟩, ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, NineOff.Extra.symm a, mv, mu, l⟩⟩]
  obtain ⟨⟨p, q⟩, hm, mx⟩ := Finset.exists_max_image _ key ne
  obtain ⟨-, b, hp, hq, l⟩ := Finset.mem_filter.1 hm
  simp only at b hp hq l
  obtain ⟨c9, lp, lq, T3⟩ := frame P hc fl b hp hq
  obtain ⟨k, c5, s1, s2⟩ := all p q b hp hq
  obtain ⟨-, zq, z3⟩ := few p q b hp hq
  refine ⟨p, q, _, _, l, zq, z3, ⟨hc, fl, fu, A2 V x fl, T V x fl, fun A hA B hB n a b => FD V x fl A B hA hB n a b, b, ⟨hp, hq⟩, ⟨rfl, rfl⟩, c9, ⟨s1, lp⟩, ⟨s2, lq⟩, T3, fun p' q' b' hp' hq' l' => ?_,
    fun p' q' b' hp' hq' => ?_⟩⟩
  · have m := mx (p', q') (Finset.mem_filter.2 ⟨Finset.mem_univ _, b', hp', hq', l'⟩)
    simp only [key] at m
    obtain ⟨k', c5', -⟩ := all p' q' b' hp' hq'
    obtain ⟨-, zq', -⟩ := few p' q' b' hp' hq'
    omega
  · obtain ⟨k', c5', -⟩ := all p' q' b' hp' hq'
    omega

/-- **The theorem of 094h**, from 087g (`H`), 094 (`A2`), 094b (`FD`), 094e (`T`), "at least six bases avoid every plane" (`P`), 093 (`Z`), 094f (`F`), 097h (`S`), 094g (`N`, for families
without a full base) and the seven rows. -/
theorem noExtra (H : LooseFull.ThirteenBases) (A2 : LooseFull.AtMostTwoLoose) (FD : LooseFull.FullDisjoint) (T : SlidingBasis.TwoPendants) (P : SixUntouched.EveryPlane) (Z : ForcedOne.OneNeeds 25)
    (F : OrdinaryExtra.FewMates) (S : FiveIndependent.SixHavePair) (N : NoSharedExtra.NoExtra) (R : Runs) : NoExtra := by
  intro V _ x fl u v mu mv
  by_cases nf : NoFull x
  · exact N V x fl nf u v mu mv
  have fu : ∃ t ∈ bases (orthGraph x), LooseFull.Full (orthGraph x) t := by
    by_contra k; push Not at k; exact nf fun t ht => k t ht
  refine ⟨fun a => ⟨a.ne, ?_⟩, fun ⟨n, t, ht, ut, vt⟩ => LooseFull.base_adj ht ut vt n⟩
  by_contra no
  obtain ⟨p, q, a, b, l, b2, l3, r⟩ := exists_ranked H A2 FD T P Z F fl fu ⟨a, no⟩ mu mv
  have t := NoSharedExtra.tests Z S fl
  obtain ⟨zp, zq⟩ := r.type
  have cp := OrdinaryExtra.exists_code fl r.twice.1 (by omega)
  have cq := OrdinaryExtra.exists_code fl r.twice.2 (by omega)
  rw [zp] at cp; rw [zq] at cq
  interval_cases b <;> interval_cases a <;> simp at cp cq l3
  · exact R.c00 x p q r cp cq t
  · exact R.c01 x p q r cp cq t
  · exact R.c11 x p q r cp cq t
  · rcases cq with cq | cq; exacts [R.c02 x p q r cp cq t, R.c03 x p q r cp cq t]
  · rcases cq with cq | cq; exacts [R.c12 x p q r cp cq, R.c13 x p q r cp cq]

/-- **"In particular"**: the line graph. -/
theorem isLineGraph (N : NoExtra) : IsLineGraph := by
  intro V _ x fl
  refine ⟨by convert fl.ten, ?_⟩
  have hG := fl.thin
  have ex : ∀ v : {v | mul (orthGraph x) v = 2}, ∃ A B : Bas (orthGraph x), A ≠ B ∧ v.1 ∈ A.1 ∧ v.1 ∈ B.1 ∧ ∀ t : Bas (orthGraph x), v.1 ∈ t.1 → t = A ∨ t = B := fun v => by
    obtain ⟨A, hA, B, hB, AB, vA, vB, only⟩ := two_bases v.2
    exact ⟨⟨A, hA⟩, ⟨B, hB⟩, fun k => AB (congrArg Subtype.val k), vA, vB, fun t vt => (only t.1 t.2 vt).imp (fun k => Subtype.ext k) fun k => Subtype.ext k⟩
  choose A B AB vA vB only using ex
  let f : {v | mul (orthGraph x) v = 2} → (bg (orthGraph x)).edgeSet := fun v => ⟨s(A v, B v), ⟨AB v, v.1, vA v, vB v⟩⟩
  have mem : ∀ v (t : Bas (orthGraph x)), t ∈ (f v).1 ↔ v.1 ∈ t.1 := fun v t => by
    show t ∈ s(A v, B v) ↔ _
    rw [Sym2.mem_iff]
    exact ⟨fun k => by rcases k with rfl | rfl; exacts [vA v, vB v], only v t⟩
  have inj : Function.Injective f := fun v w k => by
    by_contra n
    have h1 := (mem w (A v)).1 (k ▸ (mem v _).2 (vA v)); have h2 := (mem w (B v)).1 (k ▸ (mem v _).2 (vB v))
    exact AB v (Subtype.ext (LooseFull.base_eq hG (A v).2 (B v).2 (fun q => n (Subtype.ext q)) (vA v) h1 (vB v) h2))
  have sur : Function.Surjective f := fun ⟨e, he⟩ => by
    induction e using Sym2.ind with
    | _ s t =>
      obtain ⟨st, v, vs, vt⟩ := he
      have v2 : mul (orthGraph x) v = 2 := by
        refine le_antisymm (OrdinaryExtra.le_two fl v) ?_
        rw [LooseFull.mul_eq]
        exact Finset.one_lt_card.2 ⟨s.1, Finset.mem_filter.2 ⟨s.2, vs⟩, t.1, Finset.mem_filter.2 ⟨t.2, vt⟩, fun k => st (Subtype.ext k)⟩
      refine ⟨⟨v, v2⟩, Subtype.ext ?_⟩
      have h1 := (mem ⟨v, v2⟩ s).2 vs; have h2 := (mem ⟨v, v2⟩ t).2 vt
      exact (Sym2.mem_and_mem_iff st).1 ⟨h1, h2⟩
  refine ⟨⟨Equiv.ofBijective f ⟨inj, sur⟩, fun {v w} => ?_⟩⟩
  show (bg (orthGraph x)).lineGraph.Adj (f v) (f w) ↔ (orthGraph x).Adj v.1 w.1
  rw [SimpleGraph.lineGraph_adj_iff_exists, N V x fl v.1 w.1 v.2 w.2]
  constructor
  · rintro ⟨n, t, h1, h2⟩; exact ⟨fun k => n (congrArg f (Subtype.ext k)), t.1, t.2, (mem v t).1 h1, (mem w t).1 h2⟩
  · rintro ⟨n, t, ht, h1, h2⟩; exact ⟨fun k => n (congrArg Subtype.val (inj k)), ⟨t, ht⟩, (mem v _).2 h1, (mem w _).2 h2⟩

/-- A matching of rays as disjoint edges of the graph of the bases. -/
theorem edges_of {M : Finset V} (h : IsMatching x M) : ∃ P : Finset (Bas (orthGraph x) × Bas (orthGraph x)), (∀ e ∈ P, (bg (orthGraph x)).Adj e.1 e.2) ∧ Disj P ∧ P.card = M.card := by
  have ex : ∀ v : M, ∃ e : Bas (orthGraph x) × Bas (orthGraph x), (bg (orthGraph x)).Adj e.1 e.2 ∧ v.1 ∈ e.1.1 ∧ v.1 ∈ e.2.1 := fun v => by
    obtain ⟨A, hA, B, hB, AB, vA, vB, -⟩ := two_bases (h.1 v.1 v.2)
    exact ⟨(⟨A, hA⟩, ⟨B, hB⟩), ⟨fun k => AB (congrArg Subtype.val k), v.1, vA, vB⟩, vA, vB⟩
  choose e h1 h2 h3 using ex
  have on : ∀ v w, (w = (e v).1 ∨ w = (e v).2) → v.1 ∈ w.1 := fun v w k => by rcases k with rfl | rfl; exacts [h2 v, h3 v]
  refine ⟨Finset.univ.image e, fun p hp => ?_, fun p hp q hq w k1 k2 => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hp; exact h1 v
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hp; obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 hq
    rw [Subtype.ext (h.2 w.1 w.2 v.1 v.2 v'.1 v'.2 (on v w k1) (on v' w k2))]
  · rw [Finset.card_image_of_injective _ fun v v' k => Subtype.ext (h.2 (e v).1.1 (e v).1.2 v.1 v.2 v'.1 v'.2 (h2 v) (by rw [show (e v).1 = (e v').1 from congrArg Prod.fst k]; exact h2 v')), Finset.card_univ, Fintype.card_coe]

theorem fulls_eq (fl : Flat x) : (Finset.univ.filter fun t => (bg (orthGraph x)).degree t = 3).card = fulls x := by
  refine Finset.card_bij (fun t _ => t.1) (fun t ht => ?_) (fun _ _ _ _ k => Subtype.ext k) fun t ht => ?_
  · refine Finset.mem_filter.2 ⟨t.2, (fl.full_iff t).1 ?_⟩; convert (Finset.mem_filter.1 ht).2
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    refine ⟨⟨t, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩; convert (fl.full_iff ⟨t, h1⟩).2 h2

/-- **`13 - 2 ν = f + o`.** -/
theorem count : Count := by
  intro V _ x fl g g' h
  have c := fl.card_bas; have f := fulls_eq fl
  constructor
  · obtain ⟨P, h1, h2, h3⟩ := exists_matching h fun v => by convert fl.le_three v
    obtain ⟨M, hM, cM⟩ := NoSharedExtra.matching_of fl h1 h2
    exact ⟨M, hM, by omega⟩
  · intro M hM
    obtain ⟨P, h1, h2, h3⟩ := edges_of hM
    have := matching_le h h1 h2
    omega

theorem atMostFive (N : NoExtra) (S : FiveIndependent.SixHavePair) : AtMostFive := by
  intro V _ x fl
  have free : ∀ M : Finset V, IsMatching x M → ∀ u ∈ M, ∀ v ∈ M, ¬(orthGraph x).Adj u v := fun M hM u hu v hv a => by
    obtain ⟨n, t, ht, ut, vt⟩ := (N V x fl u v (hM.1 u hu) (hM.1 v hv)).1 a
    exact n (hM.2 t ht u hu v hv ut vt)
  have five : ∀ M : Finset V, IsMatching x M → M.card ≤ 5 := fun M hM => by
    by_contra k
    obtain ⟨I, sub, six⟩ := Finset.exists_subset_card_eq (show 6 ≤ M.card by omega)
    obtain ⟨v, hv, w, hw, a⟩ := S V x fl I six fun v hv => hM.1 v (sub hv)
    exact free M hM v (sub hv) w (sub hw) a
  refine ⟨fun M hM => ⟨free M hM, five M hM⟩, fun g g' h => ?_⟩
  obtain ⟨M, hM, c⟩ := (count V x fl g g' h).1
  have := five M hM; omega

theorem unhit : Unhit := by
  intro V _ x fl M hM mx
  constructor
  · have h1 := SevenChoices.card_met M fun t ht u hu v hv ut vt => hM.2 t ht u hu v hv ut vt
    rw [Finset.sum_congr rfl fun v hv => hM.1 v hv, Finset.sum_const, smul_eq_mul] at h1
    have h3 := Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => ∃ v ∈ M, v ∈ t)
    rw [h1, fl.thirteen] at h3
    have : ((bases (orthGraph x)).filter fun t => ∀ v ∈ M, v ∉ t) = (bases (orthGraph x)).filter fun t => ¬∃ v ∈ M, v ∈ t := Finset.filter_congr fun t _ => by push Not; rfl
    rw [this]; omega
  · intro s hs t ht h1 h2 n
    by_contra k
    obtain ⟨w, ws, wt⟩ := Finset.not_disjoint_iff.1 k
    have w2 : mul (orthGraph x) w = 2 := by
      refine le_antisymm (OrdinaryExtra.le_two fl w) ?_
      rw [LooseFull.mul_eq]
      exact Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨hs, ws⟩, t, Finset.mem_filter.2 ⟨ht, wt⟩, n⟩
    obtain ⟨A, hA, B, hB, AB, wA, wB, only⟩ := two_bases w2
    have wM : w ∉ M := fun q => h1 w q ws
    have un : ∀ r ∈ bases (orthGraph x), w ∈ r → ∀ v ∈ M, v ∉ r := fun r hr wr => by
      have st : r = s ∨ r = t := by
        have a := only s hs ws; have b := only t ht wt; have c := only r hr wr
        rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> tauto
      rcases st with rfl | rfl; exacts [h1, h2]
    have := mx (insert w M) ⟨fun v hv => ?_, fun r hr u hu v hv ur vr => ?_⟩
    · rw [Finset.card_insert_of_notMem wM] at this; omega
    · rcases Finset.mem_insert.1 hv with rfl | hv; exacts [w2, hM.1 v hv]
    · rcases Finset.mem_insert.1 hu with e1 | hu' <;> rcases Finset.mem_insert.1 hv with e2 | hv'
      · exact e1.trans e2.symm
      · exact absurd vr (un r hr (e1 ▸ ur) v hv')
      · exact absurd ur (un r hr (e2 ▸ vr) u hu')
      · exact hM.2 r hr u hu' v hv' ur vr

end SharedPerpendiculars
