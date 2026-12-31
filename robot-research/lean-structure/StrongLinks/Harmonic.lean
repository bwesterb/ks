import StrongLinks.Statement
import TurnsHarmonic.Harmonic
import TwoWinners.Main

/-!
# 057n, section 1: the winners of five bases

READ THIS.  `clash_five`: for at most five bases, common rays allowed, the winners of two disjoint ones are at a right angle on at most the share 0.284075 of the directions.  Nothing is assumed: the price
of a contact is the angular theorem of 044 (`TwoWinners`), the sum over all pairs is the fourth harmonic of 040b (`TurnsHarmonic`).
-/

open scoped InnerProductSpace
open Classical TriangleRules MeasureTheory Finset
open TakeOver (share)
open Turns (cosSq cosTwoSq)
open TurnsHarmonic (Jp JS jc)

namespace StrongLinks

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The directions at which the bases of the set `P` have two disjoint members with winners at a right angle. -/
def Clash (x : V → E) (P : Finset (Finset V)) : Set E :=
  {p | ∃ A ∈ P, ∃ B ∈ P, Disjoint A B ∧ ∃ a b, TwoWinners.Winner (fun v => share p (x v)) A a ∧ TwoWinners.Winner (fun v => share p (x v)) B b ∧ (orthGraph x).Adj a b}

theorem cosSq_le (h0 : ∀ v, x v ≠ 0) (u v : V) : cosSq x u v ≤ 1 := by
  rw [← Turns.nx_sq]
  have := abs_real_inner_le_norm (Turns.nx x u) (Turns.nx x v)
  rw [Turns.nx_norm h0, Turns.nx_norm h0, one_mul] at this
  exact (sq_le_one_iff_abs_le_one _).2 this

/-- `J ≤ 21/4` for any two bases. -/
theorem Jp_le (h0 : ∀ v, x v ≠ 0) {A B : Finset V} (hA : (orthGraph x).IsNClique 3 A) (hB : (orthGraph x).IsNClique 3 B) : Jp x A B ≤ 21 / 4 := by
  obtain ⟨a, ha⟩ := Turns.exists_list hA
  obtain ⟨b, hb⟩ := Turns.exists_list hB
  have R := Turns.trans_orth h0 ha hb
  have : ∑ u ∈ A, ∑ v ∈ B, cosSq x u v ^ 2 ≤ ∑ u ∈ A, 1 := by
    refine sum_le_sum fun u hu => ?_
    obtain ⟨i, rfl⟩ := (ha.mem u).1 hu
    have r : ∑ v ∈ B, cosSq x (a i) v = 1 := by
      rw [TurnsHarmonic.sum_list hb, Fin.sum_univ_three]
      have := Turns.row_sq R i 0
      simp only [Turns.trans, Turns.nx_sq, zero_add] at this
      exact this
    rw [← r]
    refine sum_le_sum fun v _ => ?_
    rw [pow_two]; exact mul_le_of_le_one_left (Turns.cosSq_nonneg _ _) (cosSq_le h0 _ _)
  rw [sum_const, hA.card_eq] at this
  unfold Jp; norm_num at this ⊢; linarith

/-- **The price of a pair** (057n, section 1). -/
theorem pair_price (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {P : Finset (Finset V)} (hP : P ∈ T.powersetCard 2) : PatternRule.dir.real (Clash x P) ≤ 0.03112 - 0.00248 * (JS x P + 77 / 32) := by
  obtain ⟨sub, c2⟩ := mem_powersetCard.1 hP
  obtain ⟨A, B, AB, rfl⟩ := card_eq_two.1 c2
  have hA : A ∈ T := sub (by simp)
  have hB : B ∈ T := sub (by simp)
  rw [TurnsHarmonic.JS_pair AB]
  have cheap := Jp_le hx.ne_zero (hT A hA) (hT B hB)
  by_cases k : Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b
  · obtain ⟨dis, a, ha, b, hb, ab⟩ := k
    have q : ((A, B), a, b) ∈ TwoWinners.contacts x T := TwoWinners.mem_contacts.2 ⟨hA, hB, dis, ha, hb, ab⟩
    have le := TwoWinners.both_le TwoWinners.angular_theorem hx hT q
    have sub : Clash x {A, B} ⊆ TwoWinners.Both x ((A, B), a, b) := by
      rintro p ⟨C, hC, D, hD, CD, c, d, wc, wd, cd⟩
      have nA : ¬Disjoint A A := fun h => disjoint_left.1 h ha ha
      have nB : ¬Disjoint B B := fun h => disjoint_left.1 h hb hb
      simp only [mem_insert, mem_singleton] at hC hD
      rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
      · exact absurd CD nA
      · have := TwoWinners.contact_unique hx hT q (TwoWinners.mem_contacts.2 ⟨hA, hB, CD, wc.1, wd.1, cd⟩ : ((_, _), c, d) ∈ _) rfl
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, rfl⟩ := this; exact ⟨wc, wd⟩
      · have := TwoWinners.contact_unique hx hT q (TwoWinners.mem_contacts.2 ⟨hA, hB, CD.symm, wd.1, wc.1, cd.symm⟩ : ((_, _), d, c) ∈ _) rfl
        simp only [Prod.mk.injEq] at this
        obtain ⟨-, rfl, rfl⟩ := this; exact ⟨wd, wc⟩
      · exact absurd CD nB
    refine (measureReal_mono sub).trans (le.trans ?_)
    obtain ⟨e, he, ea⟩ := exists_mem_ne (by rw [(hT A hA).card_eq]; norm_num) a
    obtain ⟨f, hf, fb⟩ := exists_mem_ne (by rw [(hT B hB).card_eq]; norm_num) b
    dsimp only
    rw [TwoWinners.turn_eq hx hT hA ha ab.2 he ea, TwoWinners.turn_eq hx hT hB hb ab.symm.2 hf fb]
    have J := TurnsHarmonic.Jp_contact hx.ne_zero (hT A hA) (hT B hB) ha hb he hf ea fb ab.2
    have u0 := Turns.cosTwoSq_nonneg (x := x) b e
    have v0 := Turns.cosTwoSq_nonneg (x := x) a f
    have one : ∀ u v, cosTwoSq x u v ≤ 1 := fun u v => by
      have h1 := Turns.cosSq_nonneg (x := x) u v; have h2 := cosSq_le hx.ne_zero u v
      unfold cosTwoSq; nlinarith
    have u1 := one b e; have v1 := one a f
    generalize cosTwoSq x b e = X at *; generalize cosTwoSq x a f = Y at *
    have a0 := TwoWinners.A0_le; have kk := TwoWinners.KK_gt
    have k1 : 9568 / 10 ^ 6 * (X + Y) ≤ TwoWinners.KK * (X + Y) := mul_le_mul_of_nonneg_right kk.le (by linarith)
    have s1 : X ^ 2 ≤ X := by nlinarith
    have s2 : Y ^ 2 ≤ Y := by nlinarith
    unfold jc at J
    norm_num at a0 k1 ⊢
    linarith
  · have e : Clash x {A, B} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro p ⟨C, hC, D, hD, CD, c, d, wc, wd, cd⟩
      simp only [mem_insert, mem_singleton] at hC hD
      rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
      · exact disjoint_left.1 CD wc.1 wc.1
      · exact k ⟨CD, c, wc.1, d, wd.1, cd⟩
      · exact k ⟨CD.symm, d, wd.1, c, wc.1, cd.symm⟩
      · exact disjoint_left.1 CD wc.1 wc.1
    rw [e, measureReal_empty]; norm_num; linarith

/-- **057n, (1)**: at most five bases. -/
theorem clash_five (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (h5 : T.card ≤ 5) : PatternRule.dir.real (Clash x T) ≤ 0.284075 := by
  have sub : Clash x T ⊆ ⋃ P ∈ T.powersetCard 2, Clash x P := by
    rintro p ⟨A, hA, B, hB, AB, a, b, wa, wb, ab⟩
    have ne : A ≠ B := fun e => disjoint_left.1 AB wa.1 (e ▸ wa.1)
    simp only [Set.mem_iUnion]
    refine ⟨{A, B}, mem_powersetCard.2 ⟨fun C hC => ?_, card_pair ne⟩, A, by simp, B, by simp, AB, a, b, wa, wb, ab⟩
    simp only [mem_insert, mem_singleton] at hC
    rcases hC with rfl | rfl <;> assumption
  have h1 : PatternRule.dir.real (Clash x T) ≤ ∑ P ∈ T.powersetCard 2, (0.03112 - 0.00248 * (JS x P + 77 / 32)) :=
    (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun P hP => pair_price hx hT hP))
  have en := TurnsHarmonic.energy_pairs hx.ne_zero hT
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, sum_const, card_powersetCard, nsmul_eq_mul, nsmul_eq_mul] at h1
  generalize ∑ S ∈ T.powersetCard 2, JS x S = s at *
  generalize T.card = n at *
  interval_cases n <;> norm_num [Nat.choose] at h1 en ⊢ <;> linarith

end StrongLinks
