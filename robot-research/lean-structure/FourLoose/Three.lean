import FourLoose.Config

/-!
# Three bases, and the search for real rows

`three_bases`: when three bases leave no choice, the numbers of forbidden slots are at least `(3,0,0)`, `(2,2,0)` or `(2,1,1)` in some order.
`real_of`: the checks on the data of the search that make it complete for the contacts of a base.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

open Classical

/-- The patterns of forbidden slots. -/
def Pat (n₁ n₂ n₃ : ℕ) : Prop := 3 ≤ n₁ ∨ 3 ≤ n₂ ∨ 3 ≤ n₃ ∨ (2 ≤ n₁ ∧ 2 ≤ n₂) ∨ (2 ≤ n₁ ∧ 2 ≤ n₃) ∨ (2 ≤ n₂ ∧ 2 ≤ n₃) ∨
  (2 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃) ∨ (1 ≤ n₁ ∧ 2 ≤ n₂ ∧ 1 ≤ n₃) ∨ (1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 2 ≤ n₃)

/-- The number of forbidden slots. -/
noncomputable def cnt (B : Fin 3 → Prop) : ℕ := (Finset.univ.filter B).card

lemma cnt_free (B : Fin 3 → Prop) : cnt B + (Finset.univ.filter fun j => ¬B j).card = 3 := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3))) B
  simpa [cnt] using this

/-- One slot of each of three bases: first `s` in the base `a`, then one in `c`, then one in `b`. -/
lemma pick {O : Fin 4 → Fin 3 → Fin 4 → Fin 3 → Prop} {B : Fin 4 → Fin 3 → Prop} {a b c : Fin 4} (U : ∀ a b, a ≠ b → ∀ j k j' k', O a j b k → O a j' b k' → j = j' ∧ k = k')
    (ab : a ≠ b) (ac : a ≠ c) (cb : c ≠ b) (s : Fin 3) (hs : ¬B a s)
    (h : (2 ≤ (Finset.univ.filter fun j => ¬B b j).card ∧ (∀ j, ¬O a s b j) ∧ 2 ≤ (Finset.univ.filter fun j => ¬B c j).card) ∨
      ((Finset.univ.filter fun j => ¬B b j).card = 3 ∧ 2 ≤ (Finset.univ.filter fun j => ¬B c j).card)) :
    ∃ j k, ¬B a s ∧ ¬B b j ∧ ¬B c k ∧ ¬O a s b j ∧ ¬O a s c k ∧ ¬O c k b j := by
  have kill : ∀ {x y : Fin 4} (_ : x ≠ y) (i : Fin 3) (F : Finset (Fin 3)), F.card ≤ (F.filter fun j => ¬O x i y j).card + 1 := fun {x y} xy i F => by
    have e := Finset.card_filter_add_card_filter_not (s := F) fun j => ¬O x i y j
    have : (F.filter fun j => ¬¬O x i y j).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
      simp only [not_not, Finset.mem_filter] at hp hq
      exact (U x y xy i p i q hp.2 hq.2).2
    omega
  have c2 : 2 ≤ (Finset.univ.filter fun j => ¬B c j).card := by rcases h with h | h <;> omega
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (by have := kill ac s (Finset.univ.filter fun j => ¬B c j); omega : 0 < ((Finset.univ.filter fun j => ¬B c j).filter fun j => ¬O a s c j).card)
  have b2 : 2 ≤ ((Finset.univ.filter fun j => ¬B b j).filter fun j => ¬O a s b j).card := by
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, -⟩
    · rw [Finset.filter_true_of_mem fun j _ => h2 j]; exact h1
    · have := kill ab s (Finset.univ.filter fun j => ¬B b j); omega
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (by have := kill cb k ((Finset.univ.filter fun j => ¬B b j).filter fun j => ¬O a s b j); omega :
    0 < (((Finset.univ.filter fun j => ¬B b j).filter fun j => ¬O a s b j).filter fun j => ¬O c k b j).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hj
  exact ⟨j, k, hs, hj.1.1, hk.1, hj.1.2, hk.2, hj.2⟩

/-- **Three bases without a choice.** -/
theorem three_bases {O : Fin 4 → Fin 3 → Fin 4 → Fin 3 → Prop} {B : Fin 4 → Fin 3 → Prop} {a b c : Fin 4}
    (U : ∀ a b, a ≠ b → ∀ j k j' k', O a j b k → O a j' b k' → j = j' ∧ k = k') (S : ∀ a j b k, O a j b k → O b k a j) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (F : ∀ i j k, B a i ∨ B b j ∨ B c k ∨ O a i b j ∨ O a i c k ∨ O b j c k) : Pat (cnt (B a)) (cnt (B b)) (cnt (B c)) := by
  by_contra np
  have fa := cnt_free (B a); have fb := cnt_free (B b); have fc := cnt_free (B c)
  generalize cnt (B a) = n₁ at *; generalize cnt (B b) = n₂ at *; generalize cnt (B c) = n₃ at *
  have ex : ∀ {x : Fin 4}, 1 ≤ (Finset.univ.filter fun j => ¬B x j).card → ∃ s, ¬B x s := fun h => by
    obtain ⟨s, hs⟩ := Finset.card_pos.1 h; exact ⟨s, (Finset.mem_filter.1 hs).2⟩
  unfold Pat at np
  by_cases two : n₁ ≤ 1 ∧ n₂ ≤ 1 ∧ n₃ ≤ 1
  · obtain ⟨s, hs, hs'⟩ : ∃ s, ¬B a s ∧ ∀ j, ¬O a s b j := by
      by_contra no
      push Not at no
      have : (Finset.univ.filter fun j => ¬B a j).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
        obtain ⟨j, hj⟩ := no p (Finset.mem_filter.1 hp).2
        obtain ⟨k, hk⟩ := no q (Finset.mem_filter.1 hq).2
        exact (U a b ab _ _ _ _ hj hk).1
      omega
    obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := pick U ab ac bc.symm s hs (Or.inl ⟨by omega, hs', by omega⟩)
    rcases F s j k with h | h | h | h | h | h
    exacts [h1 h, h2 h, h3 h, h4 h, h5 h, h6 (S _ _ _ _ h)]
  · have : (n₁ ≤ 2 ∧ n₂ = 0 ∧ n₃ ≤ 1) ∨ (n₁ ≤ 2 ∧ n₃ = 0 ∧ n₂ ≤ 1) ∨ (n₂ ≤ 2 ∧ n₁ = 0 ∧ n₃ ≤ 1) ∨ (n₂ ≤ 2 ∧ n₃ = 0 ∧ n₁ ≤ 1) ∨
        (n₃ ≤ 2 ∧ n₁ = 0 ∧ n₂ ≤ 1) ∨ (n₃ ≤ 2 ∧ n₂ = 0 ∧ n₁ ≤ 1) := by omega
    rcases this with h | h | h | h | h | h
    · obtain ⟨s, hs⟩ := ex (x := a) (by omega)
      obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := pick U ab ac bc.symm s hs (Or.inr ⟨by omega, by omega⟩)
      rcases F s j k with h | h | h | h | h | h
      exacts [h1 h, h2 h, h3 h, h4 h, h5 h, h6 (S _ _ _ _ h)]
    · obtain ⟨s, hs⟩ := ex (x := a) (by omega)
      obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := pick U ac ab bc s hs (Or.inr ⟨by omega, by omega⟩)
      rcases F s k j with h | h | h | h | h | h
      exacts [h1 h, h3 h, h2 h, h5 h, h4 h, h6 h]
    · obtain ⟨s, hs⟩ := ex (x := b) (by omega)
      obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := pick U ab.symm bc ac.symm s hs (Or.inr ⟨by omega, by omega⟩)
      rcases F j s k with h | h | h | h | h | h
      exacts [h2 h, h1 h, h3 h, h4 (S _ _ _ _ h), h6 (S _ _ _ _ h), h5 h]
    · obtain ⟨s, hs⟩ := ex (x := b) (by omega)
      obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := pick U bc ab.symm ac s hs (Or.inr ⟨by omega, by omega⟩)
      rcases F k s j with h | h | h | h | h | h
      exacts [h3 h, h1 h, h2 h, h5 (S _ _ _ _ h), h6 h, h4 h]
    · obtain ⟨s, hs⟩ := ex (x := c) (by omega)
      obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := pick U ac.symm bc.symm ab.symm s hs (Or.inr ⟨by omega, by omega⟩)
      rcases F j k s with h | h | h | h | h | h
      exacts [h2 h, h3 h, h1 h, h6 (S _ _ _ _ h), h4 (S _ _ _ _ h), h5 (S _ _ _ _ h)]
    · obtain ⟨s, hs⟩ := ex (x := c) (by omega)
      obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := pick U bc.symm ac.symm ab s hs (Or.inr ⟨by omega, by omega⟩)
      rcases F k j s with h | h | h | h | h | h
      exacts [h3 h, h2 h, h1 h, h6 h, h5 (S _ _ _ _ h), h4 (S _ _ _ _ h)]

/-- Two disjoint bases have at most one right angle between them. -/
lemma one_contact {p q : Fin 3 → E} (p0 : ∀ j, p j ≠ 0) (q0 : ∀ j, q j ≠ 0) (po : ∀ j k, j ≠ k → ⟪p j, p k⟫_ℝ = 0) (qo : ∀ j k, j ≠ k → ⟪q j, q k⟫_ℝ = 0)
    (ap : ∀ j k, ∀ r : ℝ, q k ≠ r • p j) {j k j' k' : Fin 3} (h : ⟪p j, q k⟫_ℝ = 0) (h' : ⟪p j', q k'⟫_ℝ = 0) : j = j' ∧ k = k' := by
  have sw : ∀ {v w : E}, ⟪v, w⟫_ℝ = 0 → ⟪w, v⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have np : ∀ {z : Fin 3 → E}, (∀ j, z j ≠ 0) → (∀ j k, j ≠ k → ⟪z j, z k⟫_ℝ = 0) → ∀ j k, j ≠ k → ∀ r : ℝ, z k ≠ r • z j := fun z0 zo j k jk r e => by
    have := zo j k jk
    rw [e, inner_smul_right] at this
    rcases mul_eq_zero.1 this with h | h
    · exact z0 k (by rw [e, h, zero_smul])
    · exact z0 j (inner_self_eq_zero.1 h)
  by_cases ej : j = j'
  · subst ej
    refine ⟨rfl, ?_⟩
    by_contra ek
    obtain ⟨l, l1, l2⟩ := fin3_third k k' ek
    obtain ⟨r, hr⟩ := square (q0 k) (np q0 qo k k' ek) (p0 j) (q0 l) h h' (qo l k l1) (qo l k' l2)
    exact ap j l r hr
  · exfalso
    by_cases ek : k = k'
    · subst ek
      obtain ⟨l, l1, l2⟩ := fin3_third j j' ej
      obtain ⟨r, hr⟩ := square (p0 j) (np p0 po j j' ej) (p0 l) (q0 k) (po l j l1) (po l j' l2) (sw h) (sw h')
      exact ap l k r hr
    · -- `p j' ` and `q k` are both at right angles to `p j` and `q k'`
      obtain ⟨r, hr⟩ := square (p0 j) (ap j k') (p0 j') (q0 k) (po j' j (Ne.symm ej)) h' (sw h) (qo k k' ek)
      exact ap j' k r hr

/-! ### The search -/

/-- The mask of neighbours of the ray `k` in the data of the search. -/
def nbs : List RD → ℕ → ℕ
  | [], _ => 0
  | .mk i _ a _ :: l, k => if Nat.beq i k then a else nbs l k

/-- The data of the search are right, for the right angles `S`. -/
def rdB (n : ℕ) (S : ℕ → ℕ → Bool) (R : List RD) : Bool := R.all fun r => match r with
  | .mk i near adj _ => Nat.blt i n && Nat.blt near (2 ^ n) && Nat.blt adj (2 ^ n) &&
    (List.range n).all fun k => (!Nat.testBit adj k || S i k) && (!Nat.testBit near k || (!Nat.beq i k && !Nat.beq (Nat.land adj (nbs R k)) 0))

variable {n : ℕ} {Z : ℕ → E} {z : Fin 3 → E}

lemma nbs_mem {R : List RD} {k m : ℕ} (h : Nat.testBit (nbs R k) m = true) : ∃ r ∈ R, r.idx = k ∧ Nat.testBit r.adj m = true := by
  induction R with
  | nil => simp [nbs] at h
  | cons r l ih =>
    obtain ⟨i, x, a, y⟩ := r
    unfold nbs at h
    split at h
    · rename_i e; exact ⟨.mk i x a y, List.mem_cons_self, beqT.1 e, h⟩
    · obtain ⟨r, h1, h2⟩ := ih h; exact ⟨r, by simp [h1], h2⟩

/-- **The search is complete** for the contacts of the base `z` with the first `n` rays. -/
theorem real_of (hZ : Rays n Z) (hz : Off n Z z) {S : ℕ → ℕ → Bool} (hS : ∀ i < n, ∀ k < n, S i k = true → ⟪Z i, Z k⟫_ℝ = 0) {R : List RD} (h : rdB n S R = true)
    {ref : ℕ → List ℕ → List ℕ → List ℕ → Bool}
    (hr : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r → ∀ i A B C, ref i A B C = true → (i < n ∧ con Z z p i) → (∀ a ∈ A, a < n ∧ con Z z p a) →
      (∀ a ∈ B, a < n ∧ con Z z q a) → (∀ a ∈ C, a < n ∧ con Z z r a) → False) : Real ref R fun j i => i < n ∧ con Z z j i := by
  have all : ∀ r ∈ R, r.idx < n ∧ r.near < 2 ^ n ∧ r.adj < 2 ^ n ∧ ∀ k < n, (Nat.testBit r.adj k = true → S r.idx k = true) ∧
      (Nat.testBit r.near k = true → r.idx ≠ k ∧ Nat.land r.adj (nbs R k) ≠ 0) := by
    intro r hr
    have k := List.all_eq_true.1 h r hr
    obtain ⟨i, x, a, y⟩ := r
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beqF] at k
    refine ⟨k.1.1.1, k.1.1.2, k.1.2, fun j hj => ⟨fun b => ?_, fun b => ?_⟩⟩
    · exact ((k.2 j hj).1).resolve_left (by simpa [RD.adj] using b)
    · exact ((k.2 j hj).2).resolve_left (by simpa [RD.near] using b)
  refine ⟨fun r hrR j k h1 h2 => ?_, fun r hrR j j' k jj h1 h2 => ?_, fun r hrR j j' h1 h2 => ?_, hr⟩
  · rw [← Bool.not_eq_true]
    intro b
    obtain ⟨a1, a2, a3, a4⟩ := all r hrR
    obtain ⟨ne, m0⟩ := (a4 k h2.1).2 b
    obtain ⟨m, hm⟩ := Nat.exists_testBit_of_ne_zero m0
    change (r.adj &&& nbs R k).testBit m = true at hm
    rw [Nat.testBit_and, Bool.and_eq_true] at hm
    obtain ⟨r', hr', e, b'⟩ := nbs_mem hm.2
    have mn : m < n := by by_contra c; exact absurd hm.1 (by rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a3 (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))]; simp)
    exact same_slot hZ hz h1.1 h2.1 mn ne h1.2 h2.2 (hS _ h1.1 _ mn ((a4 m mn).1 hm.1)) (hS _ h2.1 _ mn (e ▸ ((all r' hr').2.2.2 m mn).1 b'))
  · rw [← Bool.not_eq_true]
    intro b
    exact (diff_slot hz jj h1.1 h2.1 (hZ.ne _ h1.1) (hZ.ne _ h2.1) h1.2 h2.2).2 (hS _ h1.1 _ h2.1 (((all r hrR).2.2.2 k h2.1).1 b))
  · by_contra jj
    exact (diff_slot hz jj h1.1 h2.1 (hZ.ne _ h1.1) (hZ.ne _ h2.1) h1.2 h2.2).1 rfl

end FourLoose
