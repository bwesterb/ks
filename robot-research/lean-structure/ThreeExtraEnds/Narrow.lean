import ThreeExtraEnds.Fives3
import ThreeExtraEnds.RowH
import ThreeExtraEnds.RowK

/-!
# `h` and `g` in the same part: more cases

`same_five`: that part has five bases, only single bases beside it.  `out_p`: `p` and `q` are rays of other parts, if there are at most seven other
bases.  `same_two`: another part of five bases and at most two single bases.  `same_nines`: another part of nine bases.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {P : Finset (Finset (Finset V))} {F K : Finset (Finset V)}

theorem fitH : Rows.Fit Rows.RowH.shape 2 (seq4 2 3 0 0) 5 2 := by constructor <;> decide
theorem fitK : Rows.Fit Rows.RowK.shape 2 (seq4 3 3 0 0) 4 2 := by constructor <;> decide

namespace Loose
variable (L : Loose G T h g p q P F F)
include L

/-- **A part of five bases with `h` and `g`, at most seven other bases.** -/
theorem same_five (h5 : F.card = 5) (h7 : T.card ≤ 12) : False := by
  have hs := L.strict
  obtain ⟨A, hA, m, hm⟩ := L.two.both_safe hs L.hF ⟨h5, L.bd5 L.hF h5⟩ L.inh L.ing
  obtain ⟨u, hu, hub⟩ := L.two.one_each hs L.hF ⟨h5, L.bd5 L.hF h5⟩ A hA
  obtain ⟨c, hc, huc, hm'⟩ := L.two.fixed (T \ F) Finset.sdiff_subset u (fun B hB huB => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hB
    obtain ⟨D, hD, h3⟩ := (Two.cases_mem hs h1).resolve_right (by simp)
    exact h2 (L.two.disj hs L.hF hD hA h3 hu huB ▸ h3)) (by have := (Two.card_out hs L.hF).1; omega)
  have hf : ∃ u ∈ c, SafeR (Ok h g p q c) F u := ⟨u, huc, hub, A, hA, hu, m, fun B hB => by
    obtain ⟨a1, ⟨a2, v, a3, a4⟩, a5⟩ := hm B hB; exact ⟨a1, ⟨a2, v, ⟨fun _ => a3.1, fun _ => a3.2⟩, a4⟩, a5⟩⟩
  refine L.finR hc hf hf fun D hD nD _ => ?_
  obtain ⟨v, v1, v2⟩ := L.two.bd_of hs hD hc fun B hB => hm' B (Finset.mem_sdiff.2 ⟨Two.subD hs hD hB, fun h => nD (hs.parts.disj D hD F L.hF B hB h)⟩)
  exact ⟨v, mem_bd.2 v1, v2⟩

/-- **`q` is a boundary ray of another part**, if there are at most seven bases outside `F` and `F` has two boundary rays. -/
theorem out_q (h7 : T.card ≤ 7 + F.card) (hb : 2 ≤ (bd F).card) : ∃ D ∈ P.erase F, q ∈ bd D := by
  by_contra! hq
  obtain ⟨u, n, hu⟩ := L.two.exists_safe_ne L.strict L.hF L.inh hb q
  exact L.fix_q h7 hu n fun D hD nD => hq D (Finset.mem_erase.2 ⟨nD, hD⟩)

/-- Two safe rays. -/
theorem two_safe (hb : 2 ≤ (bd F).card) : ∃ U ⊆ bd F, U.card = 2 ∧ ∀ u ∈ U, Two.Safe h F u := by
  obtain ⟨u, hu⟩ := L.two.exists_safe L.strict L.hF L.inh
  obtain ⟨u', n, hu'⟩ := L.two.exists_safe_ne L.strict L.hF L.inh hb u
  refine ⟨{u', u}, fun v hv => ?_, Finset.card_pair n, fun v hv => ?_⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;> rcases hv with rfl | rfl
  exacts [mem_bd.2 hu'.1, mem_bd.2 hu.1, hu', hu]

/-- **Another part `K`, nothing else, `q` no boundary ray of `F`.** -/
theorem pair_q (hK : K ∈ P.erase F) (h0 : ((P.erase F).erase K).card = 0) (hb : 2 ≤ (bd F).card) (hbK : 3 ≤ (bd K).card) (hq : q ∉ bd F) : False := by
  obtain ⟨nK, hKP⟩ := Finset.mem_erase.1 hK
  obtain ⟨U, U1, U2, U3⟩ := L.two_safe hb
  have h3 := Finset.pred_card_le_card_erase (s := bd K) (a := q)
  obtain ⟨u, hu, v, hv, huv⟩ := free_pair L.square (X := U) (Y := (bd K).erase q) (by omega) (by omega)
  obtain ⟨v1, v2⟩ := Finset.mem_erase.1 hv
  refine L.fin_q (ind_two huv) (by
    rintro (e | e)
    · exact hq (e ▸ U1 hu)
    · exact v1 e.symm) ⟨u, by simp, U3 u hu⟩ fun D hD nD => ?_
  have : D = K := by
    by_contra e
    have := Finset.card_pos.2 ⟨D, mem_O'.2 ⟨hD, nD, e⟩⟩
    omega
  exact ⟨v, this ▸ v2, by simp⟩

/-- **Another part `K` of five bases, one single base.** -/
theorem five_one (hK : K ∈ P.erase F) (hK5 : K.card = 5) (hO : ∀ D ∈ (P.erase F).erase K, D.card = 1) (h1 : ((P.erase F).erase K).card = 1) {u : V}
    (hu : Two.Safe h F u) (n : u ≠ q) : False := by
  obtain ⟨nK, hKP⟩ := Finset.mem_erase.1 hK
  obtain ⟨B, hBe⟩ := Finset.card_eq_one.1 h1
  have hB : B ∈ (P.erase F).erase K := by rw [hBe]; simp
  obtain ⟨hBP, nBF, nBK⟩ := mem_O'.1 hB
  have cB := L.sing hBP (hO B hB)
  have huF := mem_bd.2 hu.1
  have b5 := L.bd5 hKP hK5
  -- `K` and `B` without `q` and without the neighbours of `u`
  obtain ⟨h2, h3⟩ := L.hit L.hF hKP nK.symm (by omega) huF (Finset.erase_subset q (bd K))
  have h4 := Cl.left L.square cB (Finset.erase_subset q _) (L.dj L.hF hBP nBF.symm subset_rfl subset_rfl u huF)
  have dKB := L.pdisj hKP hBP nBK.symm
  have h5 : 6 ≤ ((bd K).erase q).card + ((bd B).erase q).card + (if q ∈ bd K ∨ q ∈ bd B then 0 else 1) ∧ 4 ≤ ((bd K).erase q).card ∧ 2 ≤ ((bd B).erase q).card := by
    have c3 := cB.1
    rw [Finset.card_erase_eq_ite, Finset.card_erase_eq_ite]
    split_ifs with a b <;> omega
  have fin : ∀ v ∈ (bd K).erase q, ∀ w ∈ (bd B).erase q, ¬G.Adj u v → ¬G.Adj u w → ¬G.Adj v w → False := fun v hv w hw a b d => by
    obtain ⟨v1, v2⟩ := Finset.mem_erase.1 hv
    obtain ⟨w1, w2⟩ := Finset.mem_erase.1 hw
    refine L.fin_q (ind_three a b d) (by rintro (e | e | e); exacts [n e.symm, v1 e.symm, w1 e.symm]) ⟨u, by simp, hu⟩ fun D hD nD => ?_
    by_cases e : D = K
    · exact ⟨v, e ▸ v2, by simp⟩
    · have := mem_O'.2 ⟨hD, nD, e⟩
      rw [hBe, Finset.mem_singleton] at this
      exact ⟨w, this ▸ w2, by simp⟩
  by_cases hB2 : 2 ≤ (((bd B).erase q).filter fun v => ¬G.Adj u v).card
  · obtain ⟨v, hv, w, hw, hvw⟩ := free_pair L.square (X := ((bd K).erase q).filter fun v => ¬G.Adj u v) (Y := ((bd B).erase q).filter fun v => ¬G.Adj u v) (by omega) hB2
    obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
    obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
    exact fin v v1 w w1 v2 w2 hvw
  · obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (((bd B).erase q).filter fun v => ¬G.Adj u v).card)
    obtain ⟨w1, w2⟩ := Finset.mem_filter.1 hw
    have hqK : q ∉ bd K := fun hq => by
      have : ((bd B).erase q).card = 3 := by rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.1 dKB hq), cB.1]
      omega
    have h6 : ((bd K).erase q).card = 5 := by rw [Finset.erase_eq_of_notMem hqK, b5]
    obtain ⟨h7, h8⟩ := L.hit hBP hKP nBK (by omega) (Finset.mem_of_mem_erase w1) ((Finset.filter_subset (fun v => ¬G.Adj u v) _).trans (Finset.erase_subset q (bd K)))
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < ((((bd K).erase q).filter fun v => ¬G.Adj u v).filter fun v => ¬G.Adj w v).card)
    obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
    obtain ⟨v1, v3⟩ := Finset.mem_filter.1 v1
    exact fin v v1 w w1 v3 w2 fun a => v2 a.symm

/-- **Another part `K` of five bases, two single bases, `q` in one of these three.** -/
theorem five_two (hK : K ∈ P.erase F) (hK5 : K.card = 5) (hO : ∀ D ∈ (P.erase F).erase K, D.card = 1) (h2 : ((P.erase F).erase K).card = 2)
    (hb : 2 ≤ (bd F).card) (hq : ∃ D ∈ P.erase F, q ∈ bd D) : False := by
  obtain ⟨nK, hKP⟩ := Finset.mem_erase.1 hK
  obtain ⟨U, U1, U2, U3⟩ := L.two_safe hb
  have b5 := L.bd5 hKP hK5
  obtain ⟨Q, hQ, hq⟩ := hq
  obtain ⟨nQ, hQP⟩ := Finset.mem_erase.1 hQ
  have capU : ∀ Y, Cap G Y U := fun Y z hz => (Finset.card_le_card (Finset.filter_subset _ _)).trans U2.le
  have qU : q ∉ U := fun e => L.dj L.hF hQP nQ.symm subset_rfl subset_rfl q (U1 e) hq
  have key : ∀ {B B'}, B ∈ (P.erase F).erase K → B' ∈ (P.erase F).erase K → B ≠ B' → q ∉ bd B' → False := fun {B B'} hB hB' n hqB' => by
    obtain ⟨a1, a2, a3⟩ := mem_O'.1 hB
    obtain ⟨b1, b2, b3⟩ := mem_O'.1 hB'
    have cB := L.sing a1 (hO B hB)
    have cB' := L.sing b1 (hO B' hB')
    have all : ∀ D ∈ P, D ≠ F → D = K ∨ D = B ∨ D = B' := fun D hD nD => by
      by_contra! e
      have hsub : ({B, B', D} : Finset (Finset (Finset V))) ⊆ (P.erase F).erase K := by
        intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl
        exacts [hB, hB', mem_O'.2 ⟨hD, nD, e.1⟩]
      have := Finset.card_le_card hsub
      rw [Finset.card_eq_three.2 ⟨B, B', D, n, e.2.1.symm, e.2.2.symm, rfl⟩] at this
      omega
    have fin : ∀ c : Set V, Ind G c → q ∉ c → (∃ v ∈ U, v ∈ c) → (∃ v ∈ bd K, v ∈ c) → (∃ v ∈ bd B, v ∈ c) → (∃ v ∈ bd B', v ∈ c) → False := fun c hc hqc ⟨u, u1, u2⟩ k1 k2 k3 =>
      L.fin_q hc hqc ⟨u, u2, U3 u u1⟩ fun D hD nD => by rcases all D hD nD with rfl | rfl | rfl <;> assumption
    by_cases hqK : q ∈ bd K
    · have hqB : q ∉ bd B := Finset.disjoint_left.1 (L.pdisj hKP a1 a3.symm) hqK
      have hX : (bd K).erase q ⊆ bd K := Finset.erase_subset _ _
      obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := row2 L.square fitK (fun g => Rows.RowK.choice) (by norm_num) (by norm_num) cB cB' (L.dj a1 b1 n subset_rfl subset_rfl)
        subset_rfl subset_rfl cB.1.ge cB'.1.ge (X := (bd K).erase q) (Y := U) (by rw [Finset.card_erase_of_mem hqK]; omega) U2.ge (L.dj a1 hKP a3 subset_rfl hX) (L.dj b1 hKP b3 subset_rfl hX)
        (L.dj a1 L.hF a2 subset_rfl U1) (L.dj b1 L.hF b2 subset_rfl U1) (L.dj hKP L.hF nK hX U1) (L.cap5 a1 hKP a3 hK5 subset_rfl hX) (L.cap5 b1 hKP b3 hK5 subset_rfl hX)
        (L.cap5 L.hF hKP nK.symm hK5 U1 hX) (capU _) (capU _) (capU _)
      obtain ⟨v, v1, v2⟩ := c5
      refine fin c c1 (fun hqc => ?_) c6 ⟨v, hX v1, v2⟩ c3 c4
      rcases c2 q hqc with e | e | e | e
      exacts [hqB e, hqB' e, (Finset.mem_erase.1 e).1 rfl, qU e]
    · have h3 := Finset.pred_card_le_card_erase (s := bd B) (a := q)
      have := cB.1
      obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := row2 L.square fitH (fun g => Rows.RowH.choice) (by norm_num) (by norm_num) cB cB' (L.dj a1 b1 n subset_rfl subset_rfl)
        (Finset.erase_subset q _) subset_rfl (by omega) cB'.1.ge (X := bd K) (Y := U) b5.ge U2.ge (L.dj a1 hKP a3 subset_rfl subset_rfl) (L.dj b1 hKP b3 subset_rfl subset_rfl)
        (L.dj a1 L.hF a2 subset_rfl U1) (L.dj b1 L.hF b2 subset_rfl U1) (L.dj hKP L.hF nK subset_rfl U1) (L.cap5 a1 hKP a3 hK5 subset_rfl subset_rfl) (L.cap5 b1 hKP b3 hK5 subset_rfl subset_rfl)
        (L.cap5 L.hF hKP nK.symm hK5 U1 subset_rfl) (capU _) (capU _) (capU _)
      obtain ⟨v, v1, v2⟩ := c3
      refine fin c c1 (fun hqc => ?_) c6 c5 ⟨v, Finset.mem_of_mem_erase v1, v2⟩ c4
      rcases c2 q hqc with e | e | e | e
      exacts [(Finset.mem_erase.1 e).1 rfl, hqB' e, hqK e, qU e]
  obtain ⟨B, B', n, hBe⟩ := Finset.card_eq_two.1 h2
  have hB : B ∈ (P.erase F).erase K := by rw [hBe]; simp
  have hB' : B' ∈ (P.erase F).erase K := by rw [hBe]; simp
  by_cases e : q ∈ bd B'
  · exact key hB' hB n.symm fun h => Finset.disjoint_left.1 (L.pdisj (mem_O'.1 hB).1 (mem_O'.1 hB').1 n) h e
  · exact key hB hB' n e

/-- **Only single bases beside `F`**: what is left has at least seven bases in `F`, and `p`, `q` are rays of single bases. -/
theorem same_more (hs : ∀ D ∈ P.erase F, D.card = 1) (h4 : 4 ≤ (P.erase F).card) (hb : 2 ≤ (bd F).card) :
    7 ≤ F.card ∧ (P.erase F).card ≤ 5 ∧ (∃ D ∈ P.erase F, p ∈ bd D) ∧ ∃ D ∈ P.erase F, q ∈ bd D := by
  have f1 := Two.inside_ne L.inh
  have tF := L.table L.hF
  have r := L.rays
  have b := L.bases
  have e1 := Finset.add_sum_erase _ rho L.hF
  have e3 := Finset.add_sum_erase _ (fun D => D.card) L.hF
  have o1 : ∑ D ∈ P.erase F, rho D = 3 * (P.erase F).card := by
    rw [Finset.sum_congr rfl (g := fun _ => 3) fun D hD => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    have := L.table (Finset.mem_of_mem_erase hD); have := hs D hD; omega
  have o2 : ∑ D ∈ P.erase F, D.card = (P.erase F).card := by rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul, mul_one]
  by_cases h5 : F.card = 5
  · exact (L.same_five h5 (by omega)).elim
  · exact ⟨by omega, by omega, L.swap.out_q (by omega) hb, L.out_q (by omega) hb⟩

/-- **Another part of five bases**: only the sole boundary ray `p = q` is left. -/
theorem same_two (hK : K ∈ P.erase F) (hK5 : K.card = 5) (hO : ∀ D ∈ (P.erase F).erase K, D.card = 1)
    (h : (F.card = 7 ∧ ((P.erase F).erase K).card = 2) ∨ (9 ≤ F.card ∧ ((P.erase F).erase K).card = 1)) : (bd F).card = 1 ∧ p = q ∧ p ∈ bd F := by
  have tF := L.table L.hF
  rcases h with ⟨h7, h2⟩ | ⟨h9, h1⟩
  · have b := L.bases
    have e3 := Finset.add_sum_erase _ (fun D => D.card) L.hF
    have e4 := Finset.add_sum_erase _ (fun D => D.card) hK
    have o2 : ∑ D ∈ (P.erase F).erase K, D.card = ((P.erase F).erase K).card := by rw [Finset.sum_congr rfl hO, Finset.sum_const, smul_eq_mul, mul_one]
    have hb : 2 ≤ (bd F).card := by omega
    exact (L.five_two hK hK5 hO h2 hb (L.out_q (by omega) hb)).elim
  · by_cases hb : 2 ≤ (bd F).card
    · obtain ⟨u, n, hu⟩ := L.two.exists_safe_ne L.strict L.hF L.inh hb q
      exact (L.five_one hK hK5 hO h1 hu n).elim
    have hb1 : (bd F).card = 1 := by omega
    obtain ⟨u, hu⟩ := L.two.exists_safe L.strict L.hF L.inh
    obtain ⟨v, hv⟩ := L.two.swap.exists_safe L.strict L.hF L.ing
    by_cases a : u = q
    swap
    · exact (L.five_one hK hK5 hO h1 hu a).elim
    by_cases b : v = p
    swap
    · exact (L.swap.five_one hK hK5 hO h1 hv b).elim
    exact ⟨hb1, Finset.card_le_one.1 hb1.le p (b ▸ mem_bd.2 hv.1) q (a ▸ mem_bd.2 hu.1), b ▸ mem_bd.2 hv.1⟩

/-- **Two parts of nine bases**: `p` and `q` are boundary rays of the part with `h` and `g`. -/
theorem same_nines (hK : K ∈ P.erase F) (h9 : F.card = 9) (k9 : K.card = 9) (h0 : ((P.erase F).erase K).card = 0) : p ∈ bd F ∧ q ∈ bd F := by
  have tF := L.table L.hF
  have tK := L.table (Finset.mem_of_mem_erase hK)
  constructor <;> by_contra n
  · exact L.swap.pair_q hK h0 (by omega) (by omega) n
  · exact L.pair_q hK h0 (by omega) (by omega) n

end Loose

end ThreeExtraEnds
