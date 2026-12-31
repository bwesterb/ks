import FourPairs.Space
import FourPairs.Finite

/-!
# No four pairs can use the same horizontal ray: main theorems (math-model 056bo)

No hypothesis is left.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting NineRequired TwoSidedRepairs

set_option linter.unusedSectionVars false

namespace FourPairs

/-! ### Right angles between outer rays as equations -/

theorem weight_lt {M r : ℕ → ℝ} (h0 : ∀ i < 4, 0 ≤ M i) (hM : ∀ i k, i < k → k < 4 → M i < M k) (hr : ∀ a, 0 < r a) {a b : ℕ} (hab : a < b) (hb : b < 16)
    (h : r a * dx (a % 4) (M (a / 4)) * (r b * dx (b % 4) (M (b / 4))) + r a * dy (a % 4) (M (a / 4)) * (r b * dy (b % 4) (M (b / 4))) = -1) :
    possLt a b = true ∧ r a * r b * wval M (wcLt a b) = 1 := by
  have i4 : a / 4 < 4 := by omega
  have k4 : b / 4 < 4 := by omega
  have le : a / 4 ≤ b / 4 := by omega
  have j4 : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have l4 : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have rr := mul_pos (hr a) (hr b)
  have m1 := h0 _ i4
  have m2 := h0 _ k4
  have mm : 0 ≤ r a * r b * (M (a / 4) * M (b / 4)) := by positivity
  have md : a / 4 < b / 4 → 0 < r a * r b * (M (b / 4) - M (a / 4)) := fun k => mul_pos rr (by linarith [hM _ _ k k4])
  have me : a / 4 = b / 4 → r a * r b * (M (b / 4) - M (a / 4)) = 0 := fun k => by rw [k]; ring
  have wv : wval M (wcLt a b) = if (b % 4 + 4 - a % 4) % 4 = 2 then 1 + M (a / 4) * M (b / 4) else M (b / 4) - M (a / 4) := by
    unfold wval wcLt
    split_ifs with h1 h2 h2
    · rw [show (16 + 4 * (a / 4) + b / 4) / 4 % 4 = a / 4 by omega, show (16 + 4 * (a / 4) + b / 4) % 4 = b / 4 by omega]
    · omega
    · omega
    · rw [show (0 + 4 * (a / 4) + b / 4) / 4 % 4 = a / 4 by omega, show (0 + 4 * (a / 4) + b / 4) % 4 = b / 4 by omega]
  rw [wv]
  unfold possLt
  generalize hj : a % 4 = j at *
  generalize hl : b % 4 = l at *
  generalize M (a / 4) = μ at *
  generalize M (b / 4) = ν at *
  rcases le.lt_or_eq with k | k
  · have md := md k
    interval_cases j <;> interval_cases l <;> simp [dx, dy, k.ne] at h ⊢ <;> nlinarith
  · have me := me k
    interval_cases j <;> interval_cases l <;> simp [dx, dy, k] at h ⊢ <;> nlinarith

theorem weight {M r : ℕ → ℝ} (h0 : ∀ i < 4, 0 ≤ M i) (hM : ∀ i k, i < k → k < 4 → M i < M k) (hr : ∀ a, 0 < r a) {a b : ℕ} (hab : a ≠ b) (ha : a < 16) (hb : b < 16)
    (h : r a * dx (a % 4) (M (a / 4)) * (r b * dx (b % 4) (M (b / 4))) + r a * dy (a % 4) (M (a / 4)) * (r b * dy (b % 4) (M (b / 4))) = -1) :
    poss a b = true ∧ r a * r b * wval M (wc a b) = 1 := by
  unfold poss wc
  split_ifs with k
  · exact weight_lt h0 hM hr k hb h
  · rw [mul_comm (r a)]
    exact weight_lt h0 hM hr (by omega) ha (by linarith)

variable {V : Type} {x : V → E} {v Y : V} {F : Finset (Finset V)}

/-! ### Assembling -/

/-- The four inner pairs in the order of their slopes, with one outer ray in each slot. -/
structure Order (x : V → E) (v : V) (F : Finset (Finset V)) (Y : V) (p q h : V → ℝ) (T : ℕ → Finset V) (M : ℕ → ℝ) (e : ℕ → ℕ → V) (o : ℕ → V) (r : ℕ → ℝ) : Prop where
  mem : ∀ i < 4, T i ∈ through F Y
  zero : M 0 = 0
  up : ∀ i k, i < k → k < 4 → M i < M k
  quad : ∀ i < 4, Quad x v F Y p q h (if i = 0 then 2 else 4) (T i) (M i) (e i) (fun j => o (4 * i + j)) (fun j => r (4 * i + j))
  pos : ∀ a, 0 < r a

theorem mem_Sl {a : ℕ} (ha : a ∈ Sl) : a / 4 < 4 ∧ a % 4 < (if a / 4 = 0 then 2 else 4) ∧ a < 16 := by
  revert a; decide

namespace Nine

variable (N : Nine x v F Y)
include N

theorem exists_order (h4 : (through F Y).card = 4) (h1 : (exceptional x v F (Blocker x v (Rt x) F)).card ≤ 1) :
    ∃ p q h T M e o r, Frame x v Y p q h ∧ Order x v F Y p q h T M e o r := by
  -- the exceptional pair first
  obtain ⟨t0, ht0, ex⟩ : ∃ t0 ∈ through F Y, ∀ t ∈ through F Y, t ≠ t0 → t ∉ exceptional x v F (Blocker x v (Rt x) F) := by
    by_cases k : ∃ t ∈ through F Y, t ∈ exceptional x v F (Blocker x v (Rt x) F)
    · obtain ⟨t0, h, h'⟩ := k
      exact ⟨t0, h, fun t _ n ht => n (Finset.card_le_one.1 h1 t ht t0 h')⟩
    · push Not at k
      obtain ⟨t0, h⟩ := Finset.card_pos.1 (show 0 < (through F Y).card by omega)
      exact ⟨t0, h, fun t ht _ => k t ht⟩
  obtain ⟨p, q, h, K, ⟨a, ha, a0⟩, ⟨b, hb, b0⟩, e0, s0, r0, Q0⟩ := N.exists_frame ht0
  have ex2 : ∀ t ∈ (through F Y).erase t0, ∃ m e s r, 0 < m ∧ Quad x v F Y p q h 4 t m e s r := fun t ht =>
    N.exists_quad K ht0 (Finset.mem_erase.1 ht).2 (Finset.mem_erase.1 ht).1 (ex t (Finset.mem_erase.1 ht).2 (Finset.mem_erase.1 ht).1) ha hb a0 b0
  have : Nonempty V := ⟨v⟩
  choose! m e s r mp Q using ex2
  -- in the order of the slopes
  have inj : Set.InjOn m ((through F Y).erase t0) := fun t ht t' ht' k =>
    N.slope_ne K (Finset.mem_erase.1 ht).2 (Finset.mem_erase.1 ht').2 (Q t ht) (Q t' ht') k
  have c3 : (((through F Y).erase t0).image m).card = 3 := by rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem ht0, h4]
  let φ := (((through F Y).erase t0).image m).orderEmbOfFin c3
  have hφ : ∀ i, ∃ t ∈ (through F Y).erase t0, m t = φ i := fun i => Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ c3 i)
  choose u u1 u2 using hφ
  have u3 : ∀ i j : Fin 3, i < j → m (u i) < m (u j) := fun i j k => by rw [u2, u2]; exact φ.strictMono k
  let T : ℕ → Finset V := fun i => match i with | 0 => t0 | 1 => u 0 | 2 => u 1 | _ => u 2
  let M : ℕ → ℝ := fun i => match i with | 0 => 0 | 1 => m (u 0) | 2 => m (u 1) | _ => m (u 2)
  let e' : ℕ → ℕ → V := fun i => match i with | 0 => e0 | 1 => e (u 0) | 2 => e (u 1) | _ => e (u 2)
  let s' : ℕ → ℕ → V := fun i => match i with | 0 => s0 | 1 => s (u 0) | 2 => s (u 1) | _ => s (u 2)
  let r' : ℕ → ℕ → ℝ := fun i => match i with | 0 => r0 | 1 => r (u 0) | 2 => r (u 1) | _ => r (u 2)
  have Q' : ∀ i < 4, Quad x v F Y p q h (if i = 0 then 2 else 4) (T i) (M i) (e' i) (s' i) (r' i) := fun i hi => by
    interval_cases i
    exacts [Q0, Q _ (u1 0), Q _ (u1 1), Q _ (u1 2)]
  refine ⟨p, q, h, T, M, e', fun a => s' (a / 4) (a % 4), fun a => if 0 < r' (a / 4) (a % 4) then r' (a / 4) (a % 4) else 1, K, ?_, rfl, ?_, fun i hi => ?_, fun a => ?_⟩
  · intro i hi; interval_cases i
    exacts [ht0, (Finset.mem_erase.1 (u1 0)).2, (Finset.mem_erase.1 (u1 1)).2, (Finset.mem_erase.1 (u1 2)).2]
  · intro i k hik hk
    interval_cases k <;> interval_cases i
    exacts [mp _ (u1 0), mp _ (u1 1), u3 0 1 (by decide), mp _ (u1 2), u3 0 2 (by decide), u3 1 2 (by decide)]
  · have J : (if i = 0 then 2 else 4) ≤ 4 := by split_ifs <;> norm_num
    have es : ∀ j < 4, (4 * i + j) / 4 = i ∧ (4 * i + j) % 4 = j := fun j hj => by omega
    have q := Q' i hi
    refine ⟨q.mem0, q.mem1, q.ne, q.dir0, q.dir1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro j hj <;> obtain ⟨e1, e2⟩ := es j (hj.trans_le J) <;> simp only [e1, e2]
    · exact q.out j hj
    · exact q.orth j hj
    · rw [ite_eq_left (q.pos j hj)]; exact q.pos j hj
    · rw [ite_eq_left (q.pos j hj)]; exact q.px j hj
    · rw [ite_eq_left (q.pos j hj)]; exact q.py j hj
    · exact q.high j hj
  · split_ifs with k
    exacts [k, one_pos]

/-- **The contradiction.** -/
theorem absurd4 (h4 : 4 ≤ (through F Y).card) : False := by
  obtain ⟨n1, n2, n3, n4⟩ := N.numbers h4
  obtain ⟨p, q, h, T, M, e, o, r, K, O⟩ := N.exists_order n1 n4
  -- the slots
  have at' : ∀ a ∈ Sl, o a ∈ outer x v F Y ∧ ⟪x (e (a / 4) (a % 4 % 2)), x (o a)⟫_ℝ = 0 ∧ p (o a) = h (o a) * (r a * dx (a % 4) (M (a / 4))) ∧
      q (o a) = h (o a) * (r a * dy (a % 4) (M (a / 4))) ∧ h (o a) ≠ 0 := fun a ha => by
    obtain ⟨k1, k2, -⟩ := mem_Sl ha
    have Q := O.quad _ k1
    have e1 := Nat.div_add_mod a 4
    have := Q.out _ k2; have := Q.orth _ k2; have := Q.px _ k2; have := Q.py _ k2; have := Q.high _ k2
    simp only [e1] at *
    exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩
  have einner : ∀ i < 4, ∀ j, j < 2 → e i j ∈ act x v (T i) := fun i hi j hj => by
    interval_cases j
    exacts [(O.quad i hi).mem0, (O.quad i hi).mem1]
  have Tinj : ∀ i < 4, ∀ k < 4, T i = T k → i = k := fun i hi k hk h => by
    -- equal bases have equal slopes: `e` has at most one of two directions
    by_contra ne
    have key : ∀ i k, i < k → k < 4 → T i ≠ T k := fun i k hik hk h => by
      have lt := O.up i k hik hk
      have m0 : 0 ≤ M i := by
        rcases Nat.eq_zero_or_pos i with rfl | k0
        · exact O.zero.ge
        · rw [← O.zero]; exact (O.up 0 i k0 (hik.trans hk)).le
      have Qi := O.quad i (hik.trans hk)
      have Qk := O.quad k hk
      have ti := O.mem i (hik.trans hk)
      obtain ⟨a, b, ab, act_t⟩ := N.two_act ti
      have mi := Qi.mem1; have mk := Qk.mem1; have mi0 := Qi.mem0; have mk0 := Qk.mem0
      have ne1 : p (e i 1) ≠ 0 := fun z => by
        have z2 := Qi.dir1; rw [z, mul_zero] at z2
        have := N.rays.ne_zero (e i 1)
        apply this
        rw [← inner_self_eq_zero (𝕜 := ℝ), K.inner, z, z2, N.h_inner K (N.act_inner ti mi)]; ring
      have ne2 : p (e k 1) ≠ 0 := fun z => by
        have z2 := Qk.dir1; rw [z, mul_zero] at z2
        have := N.rays.ne_zero (e k 1)
        apply this
        rw [← inner_self_eq_zero (𝕜 := ℝ), K.inner, z, z2, N.h_inner K (N.act_inner (h ▸ ti) mk)]; ring
      by_cases s : e i 1 = e k 1
      · have := Qi.dir1; rw [s] at this ne1
        have := mul_right_cancel₀ ne1 (this.symm.trans Qk.dir1)
        linarith
      · have := base_orth (N.base (T i) (mem_through.1 ti).1).1 (mem_act.1 mi).1 (h ▸ (mem_act.1 mk).1) s
        rw [K.inner, N.h_inner K (N.act_inner ti mi), Qi.dir1, Qk.dir1] at this
        have z : p (e i 1) * p (e k 1) * (1 + M i * M k) = 0 := by linear_combination this
        have : 0 < 1 + M i * M k := by nlinarith
        exact mul_ne_zero (mul_ne_zero ne1 ne2) this.ne' z
    rcases lt_or_gt_of_ne ne with k' | k'
    · exact key i k k' hk h
    · exact key k i k' hi h.symm
  have einj : ∀ i < 4, ∀ k < 4, ∀ j < 2, ∀ l < 2, e i j = e k l → i = k ∧ j = l := fun i hi k hk j hj l hl h => by
    have mi := einner i hi j hj
    have mk := einner k hk l hl
    have t := Tinj i hi k hk (N.base_uniq (O.mem i hi) (O.mem k hk) (mem_act.1 mi).1 (h ▸ (mem_act.1 mk).1) (N.inner_orth (N.act_inner (O.mem i hi) mi)).2)
    subst t
    refine ⟨rfl, ?_⟩
    have ne := (O.quad i hi).ne
    interval_cases j <;> interval_cases l
    exacts [rfl, absurd h ne, absurd h.symm ne, rfl]
  -- an outer ray is at a right angle to one inner ray only
  have only : ∀ a ∈ Sl, ∀ i < 4, ∀ j < 2, ⟪x (e i j), x (o a)⟫_ℝ = 0 → i = a / 4 ∧ j = a % 4 % 2 := fun a ha i hi j hj k => by
    obtain ⟨k1, k2, -⟩ := at' a ha
    obtain ⟨l1, -, -⟩ := mem_Sl ha
    have l2 : a % 4 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    exact einj i hi _ l1 j hj _ l2 (N.uniq k1 (N.act_inner (O.mem i hi) (einner i hi j hj)) (N.act_inner (O.mem _ l1) (einner _ l1 _ l2)) k k2)
  have M0 : ∀ i < 4, 0 ≤ M i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | k0
    · exact O.zero.ge
    · rw [← O.zero]; exact (O.up 0 i k0 hi).le
  -- different slots have different rays
  have oinj : ∀ a ∈ Sl, ∀ b ∈ Sl, o a = o b → a = b := fun a ha b hb k => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := at' a ha
    obtain ⟨b1, b2, b3, b4, b5⟩ := at' b hb
    obtain ⟨l1, l2, l3⟩ := mem_Sl ha
    obtain ⟨w1, w2⟩ := only b hb _ l1 _ (Nat.mod_lt _ (by norm_num)) (k ▸ a2)
    rw [← k] at b3 b4
    have c3 := mul_left_cancel₀ a5 (a3.symm.trans b3)
    have c4 := mul_left_cancel₀ a5 (a4.symm.trans b4)
    rw [← w1] at c3 c4
    have ra := O.pos a
    have rb := O.pos b
    have mm := M0 _ l1
    suffices a % 4 = b % 4 by omega
    have j4 : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have j4' : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize a % 4 = j at *
    generalize b % 4 = l at *
    interval_cases j <;> interval_cases l <;> first | rfl | (exfalso; simp at w2; done) | (exfalso; simp only [dx, dy] at c3 c4; linarith)
  -- the fourteen rays are all outer rays
  have sl : Sl.toFinset.card = 14 := by decide
  have im : Sl.toFinset.image o = outer x v F Y := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy; exact (at' a (List.mem_toFinset.1 ha)).1
    · rw [n3, Finset.card_image_of_injOn, sl]
      intro a ha b hb; exact oinj a (by simpa using ha) b (by simpa using hb)
  -- the five outer bases have disjoint slots, none of them inner
  have sub : through F Y ⊆ F := Finset.filter_subset _ _
  have sa := N.sum_act
  rw [n1, n2] at sa
  have c5 : (F \ through F Y).card = 5 := by rw [Finset.card_sdiff_of_subset sub, N.nine, n1]
  have bi : ((F \ through F Y).biUnion (act x v)).card = 14 := by
    refine le_antisymm (Finset.card_biUnion_le.trans (by omega)) ?_
    rw [← n3]; exact Finset.card_le_card Finset.sdiff_subset
  have oe : outer x v F Y = (F \ through F Y).biUnion (act x v) := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by rw [bi, n3])
  have dis : ∀ s ∈ F \ through F Y, ∀ t ∈ F \ through F Y, ∀ y, y ∈ act x v s → y ∈ act x v t → s = t := fun s hs t ht y ys yt => by
    by_contra n
    have e1 : (F \ through F Y).biUnion (act x v) ⊆ ((act x v s).erase y) ∪ ((F \ through F Y).erase s).biUnion (act x v) := fun z hz => by
      obtain ⟨w, hw, zw⟩ := Finset.mem_biUnion.1 hz
      by_cases ws : w = s
      · by_cases zy : z = y
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_erase.2 ⟨Ne.symm n, ht⟩, zy ▸ yt⟩)
        · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨zy, ws ▸ zw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, Finset.mem_erase.2 ⟨ws, hw⟩, zw⟩)
    have e2 := (Finset.card_le_card e1).trans (Finset.card_union_le _ _)
    have e3 : (((F \ through F Y).erase s).biUnion (act x v)).card ≤ ∑ t ∈ (F \ through F Y).erase s, (act x v t).card := Finset.card_biUnion_le
    have e4 := Finset.add_sum_erase _ (fun t => (act x v t).card) hs
    have e5 := Finset.card_pos.2 ⟨y, ys⟩
    rw [bi, Finset.card_erase_of_mem ys] at e2
    omega
  -- the names of the outer bases: the pair last
  have ps : (ActivePairs.pairs x v F \ through F Y).card = 1 := by rw [Finset.card_sdiff_of_subset N.through_pairs, n1, n2]
  obtain ⟨P0, hP0⟩ := Finset.card_eq_one.1 ps
  have P0m := Finset.mem_sdiff.1 (show P0 ∈ ActivePairs.pairs x v F \ through F Y by rw [hP0]; simp)
  have P0F := (mem_pairs.1 P0m.1).1
  have fu : (F \ ActivePairs.pairs x v F).card = 4 := by rw [Finset.card_sdiff_of_subset pairs_sub, N.nine, n2]
  let ψ := (Finset.equivFinOfCardEq fu).symm
  let β : Fin 5 → Finset V := fun k => if hk : (k : ℕ) < 4 then (ψ ⟨k, hk⟩ : Finset V) else P0
  have β4 : ∀ k : Fin 5, k = 4 → β k = P0 := fun k hk => by subst hk; rfl
  have βn : ∀ k : Fin 5, k ≠ 4 → β k ∈ F ∧ β k ∉ ActivePairs.pairs x v F := fun k hk => by
    have : (k : ℕ) < 4 := by have := k.2; have : (k : ℕ) ≠ 4 := fun h => hk (Fin.ext h); omega
    simp only [β, this, dite_true]
    exact Finset.mem_sdiff.1 (ψ ⟨k, this⟩).2
  have βm : ∀ k, β k ∈ F \ through F Y := fun k => by
    by_cases hk : k = 4
    · rw [β4 k hk]; exact Finset.mem_sdiff.2 ⟨P0F, P0m.2⟩
    · exact Finset.mem_sdiff.2 ⟨(βn k hk).1, fun h => (βn k hk).2 (N.through_pairs h)⟩
  have βinj : Function.Injective β := fun k l hkl => by
    by_cases hk : k = 4 <;> by_cases hl : l = 4
    · rw [hk, hl]
    · exact absurd (by rw [← hkl, β4 k hk]; exact P0m.1) (βn l hl).2
    · exact absurd (by rw [hkl, β4 l hl]; exact P0m.1) (βn k hk).2
    · have k' : (k : ℕ) < 4 := by have := k.2; have : (k : ℕ) ≠ 4 := fun h => hk (Fin.ext h); omega
      have l' : (l : ℕ) < 4 := by have := l.2; have : (l : ℕ) ≠ 4 := fun h => hl (Fin.ext h); omega
      simp only [β, k', l', dite_true] at hkl
      have := ψ.injective (Subtype.ext hkl)
      exact Fin.ext (by simpa using congrArg Fin.val this)
  have βsurj : ∀ B ∈ F \ through F Y, ∃ k, β k = B := fun B hB => by
    have : Finset.univ.image β = F \ through F Y := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy; exact βm k) (by rw [c5, Finset.card_image_of_injective _ βinj]; simp)
    rw [← this] at hB
    obtain ⟨k, -, h⟩ := Finset.mem_image.1 hB; exact ⟨k, h⟩
  -- the context of a slot
  have ctx : ∀ a, ∃ k, a ∈ Sl → o a ∈ act x v (β k) := fun a => by
    by_cases ha : a ∈ Sl
    · have := (at' a ha).1
      rw [oe] at this
      obtain ⟨B, hB, h⟩ := Finset.mem_biUnion.1 this
      obtain ⟨k, rfl⟩ := βsurj B hB
      exact ⟨k, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose c hc using ctx
  have cu : ∀ a ∈ Sl, ∀ k, o a ∈ β k → c a = k := fun a ha k hk =>
    βinj (dis _ (βm _) _ (βm k) (o a) (hc a ha) (mem_act.2 ⟨hk, (mem_act.1 (hc a ha)).2⟩))
  have bb : ∀ k, IsBase x (β k) := fun k => (N.base _ (Finset.mem_sdiff.1 (βm k)).1).1
  refine no_arrangement (M := M) (r := r) O.zero (O.up 0 1 (by norm_num) (by norm_num)) (O.up 1 2 (by norm_num) (by norm_num)) (O.up 2 3 (by norm_num) (by norm_num)) O.pos
    (H := fun a b => a ∈ Sl ∧ b ∈ Sl ∧ a ≠ b ∧ ⟪x (o a), x (o b)⟫_ℝ = 0) (fun a b h => ⟨h.2.1, h.1, h.2.2.1.symm, comm0 h.2.2.2⟩) ?_ c ?_ ?_ ?_ ?_
  · -- the equations
    rintro a b ⟨ha, hb, n, k⟩
    obtain ⟨-, -, a3, a4, a5⟩ := at' a ha
    obtain ⟨-, -, b3, b4, b5⟩ := at' b hb
    refine weight M0 O.up O.pos n (mem_Sl ha).2.2 (mem_Sl hb).2.2 ?_
    rw [K.inner, a3, a4, b3, b4] at k
    apply mul_left_cancel₀ (mul_ne_zero a5 b5)
    linear_combination k
  · -- three slots or two
    intro k
    have : (Sl.filter fun a => c a = k).toFinset.image o = act x v (β k) := by
      ext y
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ⟨ha, rfl⟩, rfl⟩; exact hc a ha
      · intro hy
        have : y ∈ outer x v F Y := by rw [oe]; exact Finset.mem_biUnion.2 ⟨_, βm k, hy⟩
        rw [← im] at this
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
        exact ⟨a, ⟨List.mem_toFinset.1 ha, cu a (List.mem_toFinset.1 ha) k (mem_act.1 hy).1⟩, rfl⟩
    have e1 := congrArg Finset.card this
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide)), N.card_act (Finset.mem_sdiff.1 (βm k)).1] at e1
    · rw [e1]
      by_cases hk : k = 4
      · rw [ite_eq_left hk, β4 k hk, ite_eq_left P0m.1]
      · rw [ite_eq_right hk, ite_eq_right (βn k hk).2]
    · intro a ha b hb
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
      exact oinj a ha.1 b hb.1
  · -- inside a context
    intro a ha b hb n k
    exact ⟨ha, hb, n, base_orth (bb (c a)) (mem_act.1 (hc a ha)).1 (k ▸ (mem_act.1 (hc b hb)).1) fun h => n (oinj a ha b hb h)⟩
  · -- at most one contact
    rintro a ha b hb a' ha' b' hb' ⟨-, -, -, k⟩ ⟨-, -, -, k'⟩ e1 e2 n
    have ma := mem_act.1 (hc a ha); have mb := mem_act.1 (hc b hb)
    have ma' := mem_act.1 (hc a' ha'); have mb' := mem_act.1 (hc b' hb')
    rw [← e1] at ma'; rw [← e2] at mb'
    have d := disj_of_orth N.rays (bb (c a)) (bb (c b)) ma.1 mb.1 (fun z => n (cu a ha _ z)) (fun z => n (cu b hb _ z).symm) k
    obtain ⟨g1, g2⟩ := contact_unique N.rays (bb (c a)) (bb (c b)) (v := v) ⟨d, ma.1, mb.1, ma.2, mb.2, k⟩ ⟨d, ma'.1, mb'.1, ma'.2, mb'.2, k'⟩
    exact ⟨oinj a ha a' ha' g1, oinj b hb b' hb' g2⟩
  · -- a choice of one slot in each outer base
    intro g hg par
    -- in each inner pair a ray is left
    have left : ∀ i, ∃ j < 2, i < 4 → ∀ k, g k / 4 = i → g k % 2 ≠ j := fun i => by
      by_cases k : ∃ k, g k / 4 = i
      · obtain ⟨k, hk⟩ := k
        refine ⟨1 - g k % 2, by omega, fun _ l hl => ?_⟩
        have := par k l (hk.trans hl.symm)
        omega
      · push Not at k
        exact ⟨0, by norm_num, fun _ l hl => absurd hl (k l)⟩
    choose j j1 j2 using left
    obtain ⟨A, hA, B, hB, a, b, ct, ha, hb⟩ := select N.rays N.base N.forces ({y | ∃ k, y = o (g k)} ∪ {y | ∃ i < 4, y = e i (j i)}) fun t ht => by
      by_cases Yt : Y ∈ t
      · -- the bases through `Y` are the four inner ones
        have : (Finset.range 4).image T = through F Y := Finset.eq_of_subset_of_card_le
          (fun y hy => by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy; exact O.mem i (Finset.mem_range.1 hi))
          (by rw [n1, Finset.card_image_of_injOn, Finset.card_range]
              intro i hi k hk; exact Tinj i (by simpa using hi) k (by simpa using hk))
        have tm := mem_through.2 ⟨ht, Yt⟩
        rw [← this] at tm
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 tm
        have i4 := Finset.mem_range.1 hi
        have m := mem_act.1 (einner i i4 (j i) (j1 i))
        exact ⟨_, m.1, Or.inr ⟨i, i4, rfl⟩, m.2⟩
      · obtain ⟨k, rfl⟩ := βsurj t (Finset.mem_sdiff.2 ⟨ht, fun h => Yt (mem_through.1 h).2⟩)
        have m := hc (g k) (hg k).1
        rw [(hg k).2] at m
        exact ⟨_, (mem_act.1 m).1, Or.inl ⟨k, rfl⟩, (mem_act.1 m).2⟩
    have ab : a ≠ b := fun h => Finset.disjoint_left.1 ct.disj ct.memA (h ▸ ct.memB)
    have mix : ∀ k, ∀ i < 4, ⟪x (e i (j i)), x (o (g k))⟫_ℝ ≠ 0 := fun k i hi h => by
      obtain ⟨w1, w2⟩ := only (g k) (hg k).1 i hi (j i) (j1 i) h
      exact j2 i hi k w1.symm (by omega)
    rcases ha with ⟨k, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hb with ⟨l, rfl⟩ | ⟨i', hi', rfl⟩
    · exact ⟨k, l, fun h => ab (by rw [h]), (hg k).1, (hg l).1, fun h => ab (by rw [h]), ct.orth⟩
    · exact absurd (comm0 ct.orth) (mix k i' hi')
    · exact absurd ct.orth (mix l i hi)
    · have := Tinj i hi i' hi' (N.same_base K (O.mem i hi) (O.mem i' hi') (einner i hi _ (j1 i)) (einner i' hi' _ (j1 i')) ct.orth)
      subst this
      exact absurd rfl ab

end Nine

/-! ### The theorems -/

/-- **Theorem of 056bo.**  `x` gives different rays of ℝ³ (any number), `F` is a list of at most nine bases, `v` is a ray that cannot be 1: every set of rays that
contains `v` and has no right angle misses some base of the list.  Then every ray `y` at a right angle to `v` lies in at most three bases of the list. -/
theorem at_most_three (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hf : Forces x F v) {y : V} (hy : ⟪x v, x y⟫_ℝ = 0) :
    (through F y).card ≤ 3 := by
  obtain ⟨n, m⟩ := nine_miss hx hF rt_retained (forbids_of hf) h9
  by_contra h
  exact Nine.absurd4 ⟨hx, fun t ht => ⟨hF t ht, m t ht⟩, hf, n, hy⟩ (by omega)

/-- **The consequence.**  If at most ten bases force the ray `u` to one, then `u` lies in at most four of them, for any number of rays. -/
theorem at_most_four (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h10 : F.card ≤ 10) {u : V} (hu : ForcesOne x F u) : (through F u).card ≤ 4 := by
  rcases (through F u).eq_empty_or_nonempty with e | ⟨t, ht⟩
  · rw [e]; simp
  obtain ⟨tF, ut⟩ := mem_through.1 ht
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < (t.erase u).card by rw [Finset.card_erase_of_mem ut, (hF t tF).card_eq]; norm_num)
  obtain ⟨wu, wt⟩ := Finset.mem_erase.1 hw
  have o := base_orth (hF t tF) wt ut wu
  have hf : Forces x (F.erase t : Finset (Finset V)) w := by
    intro c h1 h2
    by_contra hc
    push Not at hc
    refine h1 w h2 u (hu c h1 fun s hs => ?_) wu o
    by_cases e : s = t
    · exact ⟨w, e ▸ wt, h2⟩
    · exact hc s (by simpa using ⟨hs, e⟩)
  have k := at_most_three hx (fun s hs => hF s (Finset.mem_of_mem_erase hs)) (by rw [Finset.card_erase_of_mem tF]; omega) hf o
  have : through F u ⊆ insert t (through (F.erase t) u) := fun s hs => by
    obtain ⟨h1, h2⟩ := mem_through.1 hs
    by_cases e : s = t
    · exact e ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_through.2 ⟨Finset.mem_erase.2 ⟨e, h1⟩, h2⟩)
  have := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  omega

end FourPairs
