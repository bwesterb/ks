import NineRequired.Data.T3E0
import NineRequired.Data.T3E1
import NineRequired.Data.T3E2
import NineRequired.Data.T3E3
import NineRequired.Data.T4E0
import NineRequired.Data.T4E1
import NineRequired.Data.T4E2
import NineRequired.Data.T4E3
import NineRequired.Data.T5E0
import NineRequired.Data.T5E1
import NineRequired.Data.T5E2
import NineRequired.Data.T5E3
import NineRequired.Conf

/-!
# The count: which numbers of touched bases and contacts are left

Inequality (3) of 027b with the three tables.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace NineRequired

theorem table3_ok : table3.OK 89418754550 88546262452 485674784 := by
  refine ⟨table3_shape, table3_knots, fun i hi => ?_⟩
  interval_cases i
  · exact ⟨_, table3_edge0⟩
  · exact ⟨_, table3_edge1⟩
  · exact ⟨_, table3_edge2⟩
  · exact ⟨_, table3_edge3⟩
  · exact ⟨_, table3_edge4⟩
  · exact ⟨_, table3_edge5⟩
  · exact ⟨_, table3_edge6⟩
  · exact ⟨_, table3_edge7⟩
  · exact ⟨_, table3_edge8⟩
  · exact ⟨_, table3_edge9⟩
  · exact ⟨_, table3_edge10⟩
  · exact ⟨_, table3_edge11⟩
  · exact ⟨_, table3_edge12⟩
  · exact ⟨_, table3_edge13⟩
  · exact ⟨_, table3_edge14⟩
  · exact ⟨_, table3_edge15⟩
  · exact ⟨_, table3_edge16⟩
  · exact ⟨_, table3_edge17⟩
  · exact ⟨_, table3_edge18⟩
  · exact ⟨_, table3_edge19⟩
  · exact ⟨_, table3_edge20⟩
  · exact ⟨_, table3_edge21⟩
  · exact ⟨_, table3_edge22⟩
  · exact ⟨_, table3_edge23⟩
  · exact ⟨_, table3_edge24⟩
  · exact ⟨_, table3_edge25⟩
  · exact ⟨_, table3_edge26⟩
  · exact ⟨_, table3_edge27⟩
  · exact ⟨_, table3_edge28⟩
  · exact ⟨_, table3_edge29⟩
  · exact ⟨_, table3_edge30⟩
  · exact ⟨_, table3_edge31⟩
  · exact ⟨_, table3_edge32⟩
  · exact ⟨_, table3_edge33⟩
  · exact ⟨_, table3_edge34⟩
  · exact ⟨_, table3_edge35⟩
  · exact ⟨_, table3_edge36⟩
  · exact ⟨_, table3_edge37⟩
  · exact ⟨_, table3_edge38⟩
  · exact ⟨_, table3_edge39⟩
  · exact ⟨_, table3_edge40⟩
  · exact ⟨_, table3_edge41⟩
  · exact ⟨_, table3_edge42⟩
  · exact ⟨_, table3_edge43⟩
  · exact ⟨_, table3_edge44⟩
  · exact ⟨_, table3_edge45⟩
  · exact ⟨_, table3_edge46⟩
  · exact ⟨_, table3_edge47⟩

theorem table3_P : table3.P = 100000000012 := by decide +kernel

theorem table4_ok : table4.OK 89000341586 88788620592 445812166 := by
  refine ⟨table4_shape, table4_knots, fun i hi => ?_⟩
  interval_cases i
  · exact ⟨_, table4_edge0⟩
  · exact ⟨_, table4_edge1⟩
  · exact ⟨_, table4_edge2⟩
  · exact ⟨_, table4_edge3⟩
  · exact ⟨_, table4_edge4⟩
  · exact ⟨_, table4_edge5⟩
  · exact ⟨_, table4_edge6⟩
  · exact ⟨_, table4_edge7⟩
  · exact ⟨_, table4_edge8⟩
  · exact ⟨_, table4_edge9⟩
  · exact ⟨_, table4_edge10⟩
  · exact ⟨_, table4_edge11⟩
  · exact ⟨_, table4_edge12⟩
  · exact ⟨_, table4_edge13⟩
  · exact ⟨_, table4_edge14⟩
  · exact ⟨_, table4_edge15⟩
  · exact ⟨_, table4_edge16⟩
  · exact ⟨_, table4_edge17⟩
  · exact ⟨_, table4_edge18⟩
  · exact ⟨_, table4_edge19⟩
  · exact ⟨_, table4_edge20⟩
  · exact ⟨_, table4_edge21⟩
  · exact ⟨_, table4_edge22⟩
  · exact ⟨_, table4_edge23⟩
  · exact ⟨_, table4_edge24⟩
  · exact ⟨_, table4_edge25⟩
  · exact ⟨_, table4_edge26⟩
  · exact ⟨_, table4_edge27⟩
  · exact ⟨_, table4_edge28⟩
  · exact ⟨_, table4_edge29⟩
  · exact ⟨_, table4_edge30⟩
  · exact ⟨_, table4_edge31⟩
  · exact ⟨_, table4_edge32⟩
  · exact ⟨_, table4_edge33⟩
  · exact ⟨_, table4_edge34⟩
  · exact ⟨_, table4_edge35⟩
  · exact ⟨_, table4_edge36⟩
  · exact ⟨_, table4_edge37⟩
  · exact ⟨_, table4_edge38⟩
  · exact ⟨_, table4_edge39⟩
  · exact ⟨_, table4_edge40⟩
  · exact ⟨_, table4_edge41⟩
  · exact ⟨_, table4_edge42⟩
  · exact ⟨_, table4_edge43⟩
  · exact ⟨_, table4_edge44⟩
  · exact ⟨_, table4_edge45⟩
  · exact ⟨_, table4_edge46⟩
  · exact ⟨_, table4_edge47⟩

theorem table4_P : table4.P = 100000000014 := by decide +kernel

theorem table5_ok : table5.OK 87405088695 89216867955 314758474 := by
  refine ⟨table5_shape, table5_knots, fun i hi => ?_⟩
  interval_cases i
  · exact ⟨_, table5_edge0⟩
  · exact ⟨_, table5_edge1⟩
  · exact ⟨_, table5_edge2⟩
  · exact ⟨_, table5_edge3⟩
  · exact ⟨_, table5_edge4⟩
  · exact ⟨_, table5_edge5⟩
  · exact ⟨_, table5_edge6⟩
  · exact ⟨_, table5_edge7⟩
  · exact ⟨_, table5_edge8⟩
  · exact ⟨_, table5_edge9⟩
  · exact ⟨_, table5_edge10⟩
  · exact ⟨_, table5_edge11⟩
  · exact ⟨_, table5_edge12⟩
  · exact ⟨_, table5_edge13⟩
  · exact ⟨_, table5_edge14⟩
  · exact ⟨_, table5_edge15⟩
  · exact ⟨_, table5_edge16⟩
  · exact ⟨_, table5_edge17⟩
  · exact ⟨_, table5_edge18⟩
  · exact ⟨_, table5_edge19⟩
  · exact ⟨_, table5_edge20⟩
  · exact ⟨_, table5_edge21⟩
  · exact ⟨_, table5_edge22⟩
  · exact ⟨_, table5_edge23⟩
  · exact ⟨_, table5_edge24⟩
  · exact ⟨_, table5_edge25⟩
  · exact ⟨_, table5_edge26⟩
  · exact ⟨_, table5_edge27⟩
  · exact ⟨_, table5_edge28⟩
  · exact ⟨_, table5_edge29⟩
  · exact ⟨_, table5_edge30⟩
  · exact ⟨_, table5_edge31⟩
  · exact ⟨_, table5_edge32⟩
  · exact ⟨_, table5_edge33⟩
  · exact ⟨_, table5_edge34⟩
  · exact ⟨_, table5_edge35⟩
  · exact ⟨_, table5_edge36⟩
  · exact ⟨_, table5_edge37⟩
  · exact ⟨_, table5_edge38⟩
  · exact ⟨_, table5_edge39⟩
  · exact ⟨_, table5_edge40⟩
  · exact ⟨_, table5_edge41⟩
  · exact ⟨_, table5_edge42⟩
  · exact ⟨_, table5_edge43⟩
  · exact ⟨_, table5_edge44⟩
  · exact ⟨_, table5_edge45⟩
  · exact ⟨_, table5_edge46⟩
  · exact ⟨_, table5_edge47⟩

theorem table5_P : table5.P = 100000000012 := by decide +kernel

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

/-- Number of pairs `i < j` below `n`. -/
theorem card_lt : ∀ n ≤ 8, ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card = n * (n - 1) / 2 := by decide

/-- Inequality (3) of 027b for one table, in whole numbers. -/
theorem ineq (H : Conf x v F) (hf : Forces x F v) {d : Data} {L B C : ℕ} (hd : d.OK L B C) (K : Finset (Finset V × Finset V))
    (hKF : ∀ k ∈ K, k.1 ∈ F ∧ k.2 ∈ F) (hK : ∀ A ∈ F, ∀ B ∈ F, InC x v A B → (A, B) ∈ K ∨ (B, A) ∈ K) :
    d.P + (tou x v F).card * B + (ful x v F).card * L ≤ F.card * d.P + K.card * C := by
  classical
  obtain ⟨w, hT⟩ := hd.isTable
  have h := average H.rays H.base hf hT (Nat.cast_nonneg _) K hKF fun A hA B hB a b hab => hK A hA B hB ⟨a, b, hab⟩
  rw [Data.P_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  have e : (∑ t ∈ F, if ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0 then (B : ℝ) else (L : ℝ)) = (tou x v F).card * (B : ℝ) + (ful x v F).card * (L : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    unfold tou ful Touched
    congr!
  rw [e] at h
  have : ((d.P + (tou x v F).card * B + (ful x v F).card * L : ℕ) : ℝ) ≤ ((F.card * d.P + K.card * C : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

theorem tou_add_ful : (tou x v F).card + (ful x v F).card = F.card := by
  classical
  unfold tou ful
  convert Finset.card_filter_add_card_filter_not (s := F) (Touched x v)

/-- The arithmetic of 027b: `n` bases, `b` touched, `f` full, `m` contacts, `r` pairs without contact. -/
theorem arith {n b f m r : ℕ} (hn : n ≤ 8) (hs : b + f = n)
    (h3 : 100000000012 + b * 88546262452 + f * 89418754550 ≤ n * 100000000012 + m * 485674784)
    (h4 : 100000000014 + b * 88788620592 + f * 89000341586 ≤ n * 100000000014 + m * 445812166)
    (h5 : 100000000012 + b * 89216867955 + f * 87405088695 ≤ n * 100000000012 + m * 314758474) (hm : m + r ≤ n * (n - 1) / 2) :
    (b = 3 ∧ f = 5 ∧ r ≤ 1) ∨ (b = 4 ∧ f = 4 ∧ r ≤ 2) ∨ (b = 5 ∧ r ≤ 1) := by
  interval_cases n <;> norm_num at hm <;> omega

/-- **Eight bases that force**: 3, 4 or 5 of them are touched, and at most 1, 2, 1 pairs are not in contact. -/
theorem count (H : Conf x v F) (hf : Forces x F v) (hn : F.card ≤ 8) :
    ∃ (M : Finset (Finset V × Finset V)), (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬InC x v A B → (A, B) ∈ M ∨ (B, A) ∈ M) ∧
      (((tou x v F).card = 3 ∧ (ful x v F).card = 5 ∧ M.card ≤ 1) ∨ ((tou x v F).card = 4 ∧ (ful x v F).card = 4 ∧ M.card ≤ 2) ∨
        ((tou x v F).card = 5 ∧ M.card ≤ 1)) := by
  classical
  let e := F.equivFin
  let ps := (Finset.univ : Finset (Fin F.card × Fin F.card)).filter fun p => p.1 < p.2
  let φ : Fin F.card × Fin F.card → Finset V × Finset V := fun p => ((e.symm p.1).val, (e.symm p.2).val)
  let Q : Fin F.card × Fin F.card → Prop := fun p => InC x v (φ p).1 (φ p).2
  let K := (ps.filter Q).image φ
  let M := (ps.filter fun p => ¬Q p).image φ
  have hKM : K.card + M.card ≤ F.card * (F.card - 1) / 2 := by
    rw [← card_lt _ hn, ← Finset.card_filter_add_card_filter_not (s := ps) Q]
    exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have mem : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ p ∈ ps, φ p = (A, B) ∨ φ p = (B, A) := by
    intro A hA B hB hAB
    rcases lt_trichotomy (e ⟨A, hA⟩) (e ⟨B, hB⟩) with h | h | h
    · exact ⟨(e ⟨A, hA⟩, e ⟨B, hB⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, Or.inl (by simp [φ])⟩
    · exact absurd (congrArg Subtype.val (e.injective h)) hAB
    · exact ⟨(e ⟨B, hB⟩, e ⟨A, hA⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, Or.inr (by simp [φ])⟩
  have hK : ∀ A ∈ F, ∀ B ∈ F, InC x v A B → (A, B) ∈ K ∨ (B, A) ∈ K := by
    intro A hA B hB hC
    have hAB : A ≠ B := by
      rintro rfl
      obtain ⟨a, b, h⟩ := hC
      exact Finset.disjoint_left.1 h.disj h.memA h.memA
    obtain ⟨p, hp, h | h⟩ := mem A hA B hB hAB
    · exact Or.inl (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, by simp only [Q, h]; exact hC⟩, h⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, by simp only [Q, h]; exact hC.symm⟩, h⟩)
  have hKF : ∀ k ∈ K, k.1 ∈ F ∧ k.2 ∈ F := by
    intro k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨(e.symm p.1).2, (e.symm p.2).2⟩
  refine ⟨M, fun A hA B hB hAB hC => ?_, ?_⟩
  · obtain ⟨p, hp, h | h⟩ := mem A hA B hB hAB
    · exact Or.inl (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, by simp only [Q, h]; exact hC⟩, h⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, by simp only [Q, h]; exact fun h => hC h.symm⟩, h⟩)
  have h3 := ineq H hf table3_ok K hKF hK
  have h4 := ineq H hf table4_ok K hKF hK
  have h5 := ineq H hf table5_ok K hKF hK
  rw [table3_P] at h3
  rw [table4_P] at h4
  rw [table5_P] at h5
  have hs := tou_add_ful (x := x) (v := v) (F := F)
  exact arith hn hs h3 h4 h5 hKM

theorem one_pair {M : Finset (Finset V × Finset V)} (h : M.card ≤ 1) : ∃ r s, ∀ A B, (A, B) ∈ M ∨ (B, A) ∈ M →
    (A = r ∧ B = s) ∨ (A = s ∧ B = r) := by
  obtain ⟨⟨r, s⟩, h⟩ := Finset.card_le_one_iff_subset_singleton.1 h
  refine ⟨r, s, fun A B hAB => ?_⟩
  rcases hAB with h1 | h1 <;> have := Finset.mem_singleton.1 (h h1) <;> rw [Prod.mk.injEq] at this <;> tauto

theorem two_pairs' {M : Finset (Finset V × Finset V)} (h : M.card ≤ 2) : ∃ r s r' s', ∀ A B, (A, B) ∈ M ∨ (B, A) ∈ M →
    (A = r ∧ B = s) ∨ (A = s ∧ B = r) ∨ (A = r' ∧ B = s') ∨ (A = s' ∧ B = r') := by
  classical
  obtain ⟨p, q, h⟩ : ∃ p q, M ⊆ {p, q} := by
    rcases Nat.lt_or_ge M.card 2 with h1 | h1
    · obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 (Nat.lt_succ_iff.1 h1)
      exact ⟨p, p, by simpa using hp⟩
    · obtain ⟨p, q, -, e⟩ := Finset.card_eq_two.1 (le_antisymm h h1)
      exact ⟨p, q, e.le⟩
  obtain ⟨r, s⟩ := p
  obtain ⟨r', s'⟩ := q
  refine ⟨r, s, r', s', fun A B hAB => ?_⟩
  rcases hAB with h1 | h1 <;> have := h h1 <;>
    rw [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at this <;> tauto

/-- **At most eight bases that miss `v` do not force `v` to 0.** -/
theorem not_forces (H : Conf x v F) (hn : F.card ≤ 8) : ¬Forces x F v := by
  intro hf
  obtain ⟨M, hM, h⟩ := count H hf hn
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h3⟩
  · obtain ⟨r, s, h⟩ := one_pair h3
    exact H.case3 h1 h2 fun A hA B hB hAB hC => h A B (hM A hA B hB hAB hC)
  · obtain ⟨r, s, r', s', h⟩ := two_pairs' h3
    exact H.case4 h1 h2 fun A hA B hB hAB hC => h A B (hM A hA B hB hAB hC)
  · obtain ⟨r, s, h⟩ := one_pair h3
    exact H.five h1 fun A hA B hB hAB hC => h A B (hM A hA B hB hAB hC)

end NineRequired
