import FifteenOff.Statement

/-! # Removing one ray of each conflict, and the number of right angles -/

open scoped InnerProductSpace
open TriangleRules Finset RotatingSectors DoubleMisses

namespace FifteenOff

variable {V : Type} {x : V → E} {w : V → ℝ}

theorem J_nonneg (w0 : ∀ v, 0 ≤ w v) (a b : V) : 0 ≤ J x w a b := by unfold J; split_ifs; exacts [le_min (w0 a) (w0 b), le_rfl]

/-- **Remove the cheaper end of each conflict.** -/
theorem prune (w0 : ∀ v, 0 ≤ w v) : ∀ n, ∀ S : Finset V, #S = n → ∃ I ⊆ S, Indep x I ∧ 2 * ∑ v ∈ S, w v - ∑ a ∈ S, ∑ b ∈ S, J x w a b ≤ 2 * ∑ v ∈ I, w v := by
  classical
  intro n
  induction n with
  | zero => intro S h; rw [card_eq_zero] at h; subst h; exact ⟨∅, subset_rfl, fun a ha => absurd ha (notMem_empty _), by simp⟩
  | succ n ih =>
    intro S hS
    by_cases good : Indep x S
    · exact ⟨S, subset_rfl, good, sub_le_self _ (sum_nonneg fun a _ => sum_nonneg fun b _ => J_nonneg w0 a b)⟩
    unfold Indep at good; push Not at good
    obtain ⟨a, b, ha, hb, ab, o, le⟩ : ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0 ∧ w a ≤ w b := by
      obtain ⟨a, ha, b, hb, ab, o⟩ := good
      rcases le_total (w a) (w b) with k | k
      · exact ⟨a, b, ha, hb, ab, o, k⟩
      · exact ⟨b, a, hb, ha, ab.symm, by rw [real_inner_comm]; exact o, k⟩
    obtain ⟨I, sub, i1, i2⟩ := ih (S.erase a) (by rw [card_erase_of_mem ha]; omega)
    refine ⟨I, sub.trans (erase_subset _ _), i1, le_trans ?_ i2⟩
    have bS : b ∈ S.erase a := mem_erase.2 ⟨ab.symm, hb⟩
    have e1 : ∀ f : V → ℝ, ∑ v ∈ S, f v = f a + ∑ v ∈ S.erase a, f v := fun f => (add_sum_erase _ _ ha).symm
    have h1 : w a ≤ ∑ c ∈ S.erase a, J x w a c := le_trans (by unfold J; rw [ite_eq_left ⟨ab, o⟩, min_eq_left le]) (single_le_sum (f := fun c => J x w a c) (fun c _ => J_nonneg w0 a c) bS)
    have h2 : w a ≤ ∑ c ∈ S.erase a, J x w c a := le_trans (by unfold J; rw [ite_eq_left ⟨ab.symm, by rw [real_inner_comm]; exact o⟩, min_eq_right le]) (single_le_sum (f := fun c => J x w c a) (fun c _ => J_nonneg w0 c a) bS)
    rw [e1 w, e1 fun a => ∑ b ∈ S, J x w a b, e1 (J x w a)]
    have h3 : ∑ c ∈ S.erase a, ∑ b ∈ S, J x w c b = ∑ c ∈ S.erase a, J x w c a + ∑ c ∈ S.erase a, ∑ b ∈ S.erase a, J x w c b := by rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => e1 _
    rw [h3]; have := J_nonneg (x := x) w0 a a; linarith

open Classical in
/-- The ordered pairs of `P` at a right angle. -/
noncomputable def ord (x : V → E) (P : Finset V) : ℕ := ∑ a ∈ P, #{b ∈ P | a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0}

/-- **104d** on a part of the rays. -/
theorem ord_le (hx : BowTies.IsRays x) (P : Finset V) (ne : P.Nonempty) : (168 * ord x P : ℤ) ≤ 11 * (#P : ℤ) ^ 2 + 529 * #P - 250 := by
  classical
  have b := SeventyFive.bound_pos P (fun v => x v) ⟨fun v => hx.1 v, fun v w n => hx.2 v w fun e => n (Subtype.ext e)⟩ (by rw [Fintype.card_coe]; exact card_pos.2 ne)
  have s := (orthGraph fun v : P => x v).sum_degrees_eq_twice_card_edges
  have e : ord x P = ∑ v, (orthGraph fun v : P => x v).degree v := by
    unfold ord; rw [← sum_coe_sort P]
    refine sum_congr rfl fun a _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij' (fun b hb => ⟨b, (mem_filter.1 hb).1⟩) (fun b _ => b.1) (fun b hb => ?_) (fun b hb => ?_) (fun _ _ => rfl) fun _ _ => rfl
    · rw [SimpleGraph.mem_neighborFinset]
      have := (mem_filter.1 hb).2
      exact ⟨fun e => this.1 (congrArg Subtype.val e), this.2⟩
    · rw [SimpleGraph.mem_neighborFinset] at hb
      exact mem_filter.2 ⟨b.2, fun e => hb.1 (Subtype.ext e), hb.2⟩
  rw [Fintype.card_coe] at b
  have a : ord x P = 2 * SeventyTwo.angles fun v : P => x v := by rw [e, s]; unfold SeventyTwo.angles; congr!
  rw [a]; push_cast; linarith

theorem ord50 (hx : BowTies.IsRays x) (P : Finset V) (h : #P ≤ 50) : (ord x P : ℝ) ≤ 32 / 5 * #P := by
  rcases P.eq_empty_or_nonempty with e | ne
  · subst e; simp [ord]
  have b := ord_le hx P ne
  have : 5 * ord x P ≤ 32 * #P := by
    obtain ⟨n, hn⟩ : ∃ n, n = #P := ⟨_, rfl⟩
    rw [← hn] at b h ⊢; interval_cases n <;> omega
  have : (5 : ℝ) * ord x P ≤ 32 * #P := by exact_mod_cast this
  linarith

theorem ord30 (hx : BowTies.IsRays x) (P : Finset V) (h : #P ≤ 30) : (ord x P : ℝ) ≤ 5 * #P := by
  classical
  rcases P.eq_empty_or_nonempty with e | ne
  · subst e; simp [ord]
  have b := ord_le hx P ne
  have ev : Even (ord x P) := by
    unfold ord
    have : ∑ a ∈ P, #{b ∈ P | a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0} = #((P ×ˢ P).filter fun p => p.1 ≠ p.2 ∧ ⟪x p.1, x p.2⟫_ℝ = 0) := by
      rw [card_filter, sum_product]; exact sum_congr rfl fun a _ => card_filter _ _
    rw [this, ← Nat.not_odd_iff_even]
    intro od
    have z : ∑ p ∈ (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ ⟪x p.1, x p.2⟫_ℝ = 0), (1 : ZMod 2) = 0 := by
      refine sum_involution (fun p _ => p.swap) (fun _ _ => by decide) (fun p hp _ k => (mem_filter.1 hp).2.1 (congrArg Prod.snd k)) (fun p hp => ?_) fun p _ => Prod.swap_swap p
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
      obtain ⟨h4, h5⟩ := mem_product.1 h1
      exact mem_filter.2 ⟨mem_product.2 ⟨h5, h4⟩, h2.symm, by rw [real_inner_comm]; exact h3⟩
    rw [sum_const, nsmul_one, ZMod.natCast_eq_zero_iff] at z
    exact Nat.not_even_iff_odd.2 od (even_iff_two_dvd.2 z)
  have : ord x P ≤ 5 * #P := by
    obtain ⟨n, hn⟩ : ∃ n, n = #P := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := ev
    rw [← hn] at b h ⊢; interval_cases n <;> omega
  exact_mod_cast this

open Classical in
/-- **From sets to weights** (level sets). -/
theorem levels [Fintype V] (N : ℕ) (K : ℝ) (hK : ∀ P : Finset V, #P ≤ N → (ord x P : ℝ) ≤ K * #P) : ∀ n ≤ N, ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → #{v | 0 < w v} = n → ∑ a, ∑ b, J x w a b ≤ K * ∑ v, w v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn w w0 hw
  set P : Finset V := {v | 0 < w v} with hP
  have inP : ∀ v, v ∈ P ↔ 0 < w v := fun v => by simp [hP]
  rcases P.eq_empty_or_nonempty with e | ne
  · have z : ∀ v, w v = 0 := fun v => le_antisymm (not_lt.1 fun k => by have := (inP v).2 k; rw [e] at this; exact absurd this (notMem_empty _)) (w0 v)
    simp [J, z]
  obtain ⟨v0, h0, mn⟩ := exists_min_image P w ne
  have c0 := (inP v0).1 h0
  let w' : V → ℝ := fun v => if v ∈ P then w v - w v0 else 0
  have w0' : ∀ v, 0 ≤ w' v := fun v => by simp only [w']; split_ifs with k; exacts [sub_nonneg.2 (mn v k), le_rfl]
  have sub : ({v | 0 < w' v} : Finset V) ⊆ P.erase v0 := fun v hv => by
    have h := (mem_filter.1 hv).2
    simp only [w'] at h; split_ifs at h with k
    · exact mem_erase.2 ⟨fun q => by rw [q, sub_self] at h; exact lt_irrefl _ h, k⟩
    · exact absurd h (lt_irrefl _)
  have lt : #{v | 0 < w' v} < n := lt_of_le_of_lt (card_le_card sub) (by rw [card_erase_of_mem h0, hw]; have := card_pos.2 ne; omega)
  have i := ih _ lt (by omega) w' w0' rfl
  have e1 : ∀ v, w v = (if v ∈ P then w v0 else 0) + w' v := fun v => by
    simp only [w']; split_ifs with k
    · ring
    · rw [add_zero]; exact le_antisymm (not_lt.1 fun q => k ((inP v).2 q)) (w0 v)
  have e2 : ∀ a b, J x w a b = (if (a ∈ P ∧ b ∈ P) ∧ a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0 then w v0 else 0) + J x w' a b := fun a b => by
    unfold J; by_cases o : a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0
    · rw [ite_eq_left o, ite_eq_left o]
      by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
      · rw [ite_eq_left ⟨⟨ha, hb⟩, o⟩]; simp only [w', ite_eq_left ha, ite_eq_left hb]; rw [min_sub_sub_right]; ring
      · rw [ite_eq_right fun k => hb k.1.2, show w b = 0 by rw [e1 b]; simp [w', hb], show w' b = 0 from ite_eq_right hb, min_eq_right (w0 a), min_eq_right (w0' a)]; ring
      · rw [ite_eq_right fun k => ha k.1.1, show w a = 0 by rw [e1 a]; simp [w', ha], show w' a = 0 from ite_eq_right ha, min_eq_left (w0 b), min_eq_left (w0' b)]; ring
      · rw [ite_eq_right fun k => ha k.1.1, show w a = 0 by rw [e1 a]; simp [w', ha], show w' a = 0 from ite_eq_right ha, min_eq_left (w0 b), min_eq_left (w0' b)]; ring
    · rw [ite_eq_right o, ite_eq_right o, ite_eq_right fun k => o k.2, add_zero]
  have s1 : ∑ v, w v = w v0 * #P + ∑ v, w' v := by
    rw [sum_congr rfl fun v _ => e1 v, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  have s2 : ∑ a, ∑ b, J x w a b = w v0 * ord x P + ∑ a, ∑ b, J x w' a b := by
    have : ∀ a, ∑ b, J x w a b = (if a ∈ P then w v0 * #{b ∈ P | a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0} else 0) + ∑ b, J x w' a b := fun a => by
      rw [sum_congr rfl fun b _ => e2 a b, sum_add_distrib]; congr 1
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      split_ifs with k
      · rw [mul_comm]; congr 3; ext b; simp [k]
      · rw [filter_eq_empty_iff.2 fun b _ q => k q.1.1]; simp
    rw [sum_congr rfl fun a _ => this a, sum_add_distrib, sum_ite_mem, univ_inter, ← mul_sum]; unfold ord; push_cast; rfl
  rw [s1, s2]
  have := mul_le_mul_of_nonneg_left (hK P (hw ▸ hn)) c0.le
  nlinarith

end FifteenOff
