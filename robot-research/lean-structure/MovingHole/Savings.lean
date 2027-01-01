import MovingHole.Claim

/-! # Counting the savings over the whole graph (107e, section 2, with the sharper cut of 107f, section 3)

`i v w`: the number (0, 1, 2) of the slot of the neighbour `w` at `v`.  Everything is in tenths of a millionth. -/

open Finset
open scoped Classical

namespace MovingHole

/-- The antisymmetric table `D`. -/
def dt : ℕ → ℕ → ℤ
  | 0, 1 => 6013 | 1, 0 => -6013
  | 0, 2 => 4756 | 2, 0 => -4756
  | 1, 2 => 2420 | 2, 1 => -2420
  | _, _ => 0

theorem dt_anti (a b : ℕ) : dt b a = -dt a b := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> rfl

variable {V : Type} [Fintype V] {K : SimpleGraph V}

/-- **The savings at a ray** (table in 107e section 1, with 6000 in place of 2000 as in 107f): `one`: a half has one gap only, `mix`: one half is long, the other short. -/
noncomputable def save (K : SimpleGraph V) (i : V → V → ℕ) (one mix : V → Prop) (v : V) : ℤ :=
  ∑ w ∈ K.neighborFinset v, dt (i v w) (i w v) +
  (if K.degree v ≤ 4 then (14730 : ℤ) + 60000 * (4 - (K.degree v : ℤ)) + (if one v then (20000 : ℤ) else 0) +
    ∑ w ∈ K.neighborFinset v, ((if i w v < 2 then (1070 : ℤ) else 0) + if i w v = 0 then (461 : ℤ) else 0)
  else if K.degree v = 5 then (18170 : ℤ)
  else (6390 : ℤ) + (if mix v then (2500 : ℤ) else 0) + ∑ w ∈ K.neighborFinset v, if i w v = 2 then (4887 : ℤ) else 0)

/-- The facts on the numbers that the count uses. -/
structure Slots (K : SimpleGraph V) (i : V → V → ℕ) (one mix : V → Prop) : Prop where
  le : ∀ v w, i v w ≤ 2
  five : ∀ v, K.degree v = 5 → #{w ∈ K.neighborFinset v | i v w = 2} ≤ 1
  flat : ∀ v, 6 ≤ K.degree v → ¬mix v → ∀ w, K.Adj v w → i v w = 0
  few : ∀ v, 6 ≤ K.degree v → mix v → #{w ∈ K.neighborFinset v | i v w ≠ 0} ≤ 3 ∧ #{w ∈ K.neighborFinset v | i v w = 2} ≤ 1
  low : ∀ v, K.degree v ≤ 4 → ¬one v → ∀ w, K.Adj v w → i v w = 2

/-- **The cut bound** `U(j,k)` of 107f. -/
def Uc (j k : ℕ) : ℕ := min (j.choose 2 + k) (min ((j.choose 2 + k * 3) / 2) ((j.choose 2 + k * 6) / 3))

/-- At most `U(j,k)` incidences lead from `j` rays into `k` rays, in a graph without four-cycles. -/
theorem cut (sq : ∀ a b, a ≠ b → ∀ y z, K.Adj a y → K.Adj b y → K.Adj a z → K.Adj b z → y = z) (J H : Finset V) :
    ∑ w ∈ J, #(K.neighborFinset w ∩ H) ≤ Uc #J #H := by
  have mN : ∀ v w, w ∈ K.neighborFinset v ↔ K.Adj v w := fun v w => SimpleGraph.mem_neighborFinset _ _ _
  have e : ∑ w ∈ J, #(K.neighborFinset w ∩ H) = ∑ y ∈ H, #(K.neighborFinset y ∩ J) := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := J) (t := H) (fun w y => K.Adj w y)
    refine Eq.trans (sum_congr rfl fun w _ => ?_) (this.trans (sum_congr rfl fun y _ => ?_))
    · congr 1; ext z; simp [bipartiteAbove, and_comm]
    · congr 1; ext z; simp [bipartiteBelow, and_comm, K.adj_comm]
  have pairs : ∑ y ∈ H, (#(K.neighborFinset y ∩ J)).choose 2 ≤ (#J).choose 2 := by
    have : ∑ y ∈ H, (#(K.neighborFinset y ∩ J)).choose 2 = #(H.biUnion fun y => powersetCard 2 (K.neighborFinset y ∩ J)) := by
      rw [card_biUnion]
      · exact sum_congr rfl fun y _ => (card_powersetCard _ _).symm
      · intro y _ z _ n
        refine disjoint_left.2 fun s hs hs' => n ?_
        obtain ⟨h1, h2⟩ := mem_powersetCard.1 hs; obtain ⟨h3, -⟩ := mem_powersetCard.1 hs'
        obtain ⟨a, b, ab, rfl⟩ := card_eq_two.1 h2
        have q : ∀ c ∈ ({a, b} : Finset V), K.Adj c y ∧ K.Adj c z := fun c hc =>
          ⟨((mN _ _).1 (mem_inter.1 (h1 hc)).1).symm, ((mN _ _).1 (mem_inter.1 (h3 hc)).1).symm⟩
        exact sq a b ab y z (q a (by simp)).1 (q b (by simp)).1 (q a (by simp)).2 (q b (by simp)).2
    rw [this, ← card_powersetCard]
    refine card_le_card fun s hs => ?_
    obtain ⟨y, -, h⟩ := mem_biUnion.1 hs
    exact powersetCard_mono inter_subset_right h
  have gen : ∀ (i c : ℕ), (∀ t : ℕ, i * t ≤ t.choose 2 + c) → i * ∑ y ∈ H, #(K.neighborFinset y ∩ J) ≤ (#J).choose 2 + #H * c := fun i c h => by
    rw [mul_sum]
    refine (sum_le_sum fun y _ => h _).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul]; exact Nat.add_le_add_right pairs _
  have ch : ∀ t : ℕ, ((t.choose 2 : ℕ) : ℤ) * 2 = t * (t - 1) := fun t => by
    have := Nat.choose_two_right t
    have h2 : 2 ∣ t * (t - 1) := (Nat.even_mul_pred_self t).two_dvd
    have : t.choose 2 * 2 = t * (t - 1) := by rw [this]; exact Nat.div_mul_cancel h2
    rcases t with _ | t
    · simp
    · have := congrArg (Nat.cast : ℕ → ℤ) this; push_cast at this ⊢; simpa using this
  have g1 := gen 1 1 fun t => by have := ch t; zify; rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | h <;> [simp; simp; nlinarith [(by exact_mod_cast h : (2:ℤ) ≤ t)]]
  have g2 := gen 2 3 fun t => by
    have := ch t; zify
    rcases (by omega : t ≤ 2 ∨ 3 ≤ t) with h | h
    · interval_cases t <;> norm_num [Nat.choose]
    · nlinarith [(by exact_mod_cast h : (3:ℤ) ≤ t)]
  have g3 := gen 3 6 fun t => by
    have := ch t; zify
    rcases (by omega : t ≤ 3 ∨ 4 ≤ t) with h | h
    · interval_cases t <;> norm_num [Nat.choose]
    · nlinarith [(by exact_mod_cast h : (4:ℤ) ≤ t)]
  rw [e]; unfold Uc
  refine le_min ?_ (le_min ?_ ?_) <;> omega

/-- **The count (2)**: `k = h + p` rays have at least five neighbours, `h` of them at least six; `X` is the sum of `d - 6` over these, `d₀` the sum of `4 - d` over the others. -/
theorem total (sq : ∀ a b, a ≠ b → ∀ y z, K.Adj a y → K.Adj b y → K.Adj a z → K.Adj b z → y = z) {i : V → V → ℕ} {one mix : V → Prop} (S : Slots K i one mix)
    {h p : ℕ} (hh : #{v : V | 6 ≤ K.degree v} = h) (hp : #{v : V | K.degree v = 5} = p) {X d₀ : ℤ} (hX : ∑ v : V with 6 ≤ K.degree v, ((K.degree v : ℤ) - 6) = X)
    (h0 : ∑ v : V with K.degree v ≤ 4, (4 - (K.degree v : ℤ)) = d₀) :
    14730 * ((Fintype.card V : ℤ) - (h + p)) + 18170 * p + 6390 * h + 60000 * d₀ + 1070 * max 0 (4 * p + 6 * h + X - Uc (h + p) (h + p)) + 5340 * max 0 (6 * h + X - Uc h (h + p)) ≤
      ∑ v, save K i one mix v := by
  set N := fun v => K.neighborFinset v with hN
  have mN : ∀ v w, w ∈ N v ↔ K.Adj v w := fun v w => SimpleGraph.mem_neighborFinset _ _ _
  have cN : ∀ v, #(N v) = K.degree v := fun v => SimpleGraph.card_neighborFinset_eq_degree _ _
  let A : Finset V := {v | 6 ≤ K.degree v}
  let P : Finset V := {v | K.degree v = 5}
  let L : Finset V := {v | K.degree v ≤ 4}
  let H : Finset V := A ∪ P
  have mA : ∀ v, v ∈ A ↔ 6 ≤ K.degree v := fun v => by simp [A]
  have mP : ∀ v, v ∈ P ↔ K.degree v = 5 := fun v => by simp [P]
  have mL : ∀ v, v ∈ L ↔ K.degree v ≤ 4 := fun v => by simp [L]
  have mH : ∀ v, v ∈ H ↔ 5 ≤ K.degree v := fun v => by rw [mem_union, mA, mP]; omega
  have dAP : Disjoint A P := disjoint_left.2 fun v h h' => by rw [mA] at h; rw [mP] at h'; omega
  have dHL : Disjoint H L := disjoint_left.2 fun v h h' => by rw [mH] at h; rw [mL] at h'; omega
  have un : (univ : Finset V) = H ∪ L := by
    symm; rw [eq_univ_iff_forall]; intro v
    exact mem_union.2 ((by omega : 5 ≤ K.degree v ∨ K.degree v ≤ 4).imp (mH v).2 (mL v).2)
  have cH : #H = h + p := by rw [card_union_of_disjoint dAP]; exact congrArg₂ _ hh hp
  have cL : (#L : ℤ) = Fintype.card V - (h + p) := by
    have := card_union_of_disjoint dHL; rw [← un, card_univ, cH] at this; rw [this]; push_cast; ring
  -- the table `D` cancels
  have D0 : ∑ v, ∑ w ∈ N v, dt (i v w) (i w v) = 0 := by
    have e : ∀ v, ∑ w ∈ N v, dt (i v w) (i w v) = ∑ w, if K.Adj v w then dt (i v w) (i w v) else 0 := fun v => by
      rw [← sum_filter]; exact sum_congr (by ext w; simp [hN]) fun _ _ => rfl
    have a : ∑ v, ∑ w ∈ N v, dt (i v w) (i w v) = -∑ v, ∑ w ∈ N v, dt (i v w) (i w v) := by
      conv_lhs => rw [sum_congr rfl fun v _ => e v, sum_comm]
      rw [sum_congr rfl fun v _ => e v, ← sum_neg_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [K.adj_comm w v, dt_anti (i v w) (i w v)]; split_ifs <;> simp
    linarith
  -- sums over low and high
  let Lo : V → ℤ := fun v => ∑ w ∈ N v, ((if i w v < 2 then 1070 else 0) + if i w v = 0 then 461 else 0)
  let Up : V → ℤ := fun v => ∑ w ∈ N v, if i w v = 2 then 4887 else 0
  have tot : ∑ v, save K i one mix v = ∑ v ∈ L, (14730 + 60000 * (4 - (K.degree v : ℤ)) + (if one v then 20000 else 0) + Lo v) + 18170 * p + ∑ v ∈ A, (6390 + (if mix v then 2500 else 0) + Up v) := by
    unfold save; rw [sum_add_distrib]; erw [D0]; rw [zero_add, un, sum_union dHL, sum_union dAP]
    have s1 : ∀ v ∈ A, ¬K.degree v ≤ 4 ∧ ¬K.degree v = 5 := fun v hv => by rw [mA] at hv; omega
    have s2 : ∀ v ∈ P, ¬K.degree v ≤ 4 ∧ K.degree v = 5 := fun v hv => by rw [mP] at hv; omega
    have s3 : ∀ v ∈ L, K.degree v ≤ 4 := fun v hv => (mL v).1 hv
    rw [sum_congr rfl fun v hv => by rw [if_neg (s1 v hv).1, if_neg (s1 v hv).2], sum_congr (s₁ := P) rfl fun v hv => by rw [if_neg (s2 v hv).1, if_pos (s2 v hv).2],
      sum_congr (s₁ := L) rfl fun v hv => by rw [if_pos (s3 v hv)]]
    rw [sum_const, show #P = p from hp, nsmul_eq_mul]; ring
  -- degree sums
  let ld : V → ℤ := fun w => #(N w ∩ L)
  have ldeg : ∀ w, ld w = K.degree w - #(N w ∩ H) := fun w => by
    have : N w = (N w ∩ H) ∪ (N w ∩ L) := by rw [← inter_union_distrib_left, ← un, inter_univ]
    have c := congrArg card this
    rw [card_union_of_disjoint (dHL.mono inter_subset_right inter_subset_right), cN] at c
    simp only [ld]; omega
  have sA : ∑ v ∈ A, (K.degree v : ℤ) = 6 * h + X := by
    have : ∑ v ∈ A, (K.degree v : ℤ) = ∑ v ∈ A, (((K.degree v : ℤ) - 6) + 6) := sum_congr rfl fun v _ => by ring
    rw [this, sum_add_distrib, sum_const, show #A = h from hh, nsmul_eq_mul]; erw [hX]; ring
  have sP : ∑ v ∈ P, (K.degree v : ℤ) = 5 * p := by
    rw [sum_congr rfl fun v hv => by rw [(mP v).1 hv], sum_const, show #P = p from hp, nsmul_eq_mul]; push_cast; ring
  have cA : 6 * h + X - Uc h (h + p) ≤ ∑ w ∈ A, ld w := by
    rw [sum_congr rfl fun w _ => ldeg w, sum_sub_distrib, sA]
    have c := cut sq A H; rw [show #A = h from hh, cH] at c
    have : (∑ w ∈ A, (#(N w ∩ H) : ℤ)) ≤ Uc h (h + p) := by exact_mod_cast c
    linarith
  have cHH : 5 * p + 6 * h + X - Uc (h + p) (h + p) ≤ ∑ w ∈ H, ld w := by
    rw [sum_congr rfl fun w _ => ldeg w, sum_sub_distrib, sum_union dAP, sA, sP]
    have c := cut sq H H; rw [cH] at c
    have : (∑ w ∈ H, (#(N w ∩ H) : ℤ)) ≤ Uc (h + p) (h + p) := by exact_mod_cast c
    linarith
  have ld0 : ∀ w, 0 ≤ ld w := fun w => Int.natCast_nonneg _
  let mx : ℤ := #{v ∈ A | mix v}
  let on : ℤ := #{v ∈ L | one v}
  -- swapping the two ends
  have swap : ∀ (B : Finset V) (r : V → V → Prop) [∀ w v, Decidable (r w v)], ∑ v ∈ L, (#{w ∈ N v | w ∈ B ∧ r w v} : ℤ) = ∑ w ∈ B, (#{v ∈ N w ∩ L | r w v} : ℤ) := fun B r _ => by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := L) (t := B) (fun v w => K.Adj v w ∧ r w v)
    have e1 : ∀ v, #{w ∈ N v | w ∈ B ∧ r w v} = #(bipartiteAbove (fun v w => K.Adj v w ∧ r w v) B v) := fun v => by
      congr 1; ext w; simp only [bipartiteAbove, mem_filter, mN]; tauto
    have e2 : ∀ w, #{v ∈ N w ∩ L | r w v} = #(bipartiteBelow (fun v w => K.Adj v w ∧ r w v) L w) := fun w => by
      congr 1; ext v; simp only [bipartiteBelow, mem_filter, mem_inter, mN, K.adj_comm w v]; tauto
    simp only [e1, e2]; exact_mod_cast this
  have sp : ∀ (w : V) (r : V → Prop) [DecidablePred r], (#{v ∈ N w ∩ L | r v} : ℤ) + #{v ∈ N w ∩ L | ¬r v} = ld w := fun w r _ => by
    have := card_filter_add_card_filter_not (s := N w ∩ L) r; simp only [ld]; exact_mod_cast this
  have lower : ∀ (B : Finset V) (r : V → V → Prop) [∀ w v, Decidable (r w v)] (bd : V → ℤ), (∀ w ∈ B, (#{v ∈ N w | ¬r w v} : ℤ) ≤ bd w) →
      ∑ w ∈ B, ld w - ∑ w ∈ B, bd w ≤ ∑ v ∈ L, (#{w ∈ N v | w ∈ B ∧ r w v} : ℤ) := fun B r _ bd hb => by
    rw [swap B r, ← sum_sub_distrib]
    refine sum_le_sum fun w hw => ?_
    have a := sp w (r w)
    have b : #{v ∈ N w ∩ L | ¬r w v} ≤ #{v ∈ N w | ¬r w v} := card_le_card (filter_subset_filter _ inter_subset_left)
    have c := hb w hw
    have b' : (#{v ∈ N w ∩ L | ¬r w v} : ℤ) ≤ #{v ∈ N w | ¬r w v} := by exact_mod_cast b
    linarith
  have smx : ∀ c : ℤ, ∑ w ∈ A, (if mix w then c else 0) = c * mx := fun c => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have none : ∀ w ∈ A, ¬mix w → ∀ r : ℕ → Prop, [DecidablePred r] → r 0 → #{v ∈ N w | ¬r (i w v)} = 0 := fun w hw nm r _ h0 => by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv; rw [S.flat w ((mA w).1 hw) nm v ((mN w v).1 hv)]; exact not_not.2 h0
  -- 107 at the low end
  have c1 : 4 * p + 6 * h + X - Uc (h + p) (h + p) - mx ≤ ∑ v ∈ L, (#{w ∈ N v | w ∈ H ∧ i w v < 2} : ℤ) := by
    have l := lower H (fun w v => i w v < 2) (fun w => if w ∈ P then 1 else if mix w then 1 else 0) fun w hw => by
      have two : ∀ v ∈ N w, ¬i w v < 2 → i w v = 2 ∨ 2 < i w v := fun v _ h => by omega
      rcases mem_union.1 hw with h | h
      · rw [if_neg (disjoint_left.1 dAP h)]
        by_cases m : mix w
        · rw [if_pos m]
          have a := (S.few w ((mA w).1 h) m).2
          refine le_trans ?_ (by exact_mod_cast a : (#{v ∈ N w | i w v = 2} : ℤ) ≤ 1)
          exact_mod_cast card_le_card fun v hv => by
            rw [mem_filter] at hv ⊢; exact ⟨hv.1, by have := S.le w v; omega⟩
        · rw [if_neg m, none w h m (fun n => n < 2) (by norm_num)]; rfl
      · rw [if_pos h]
        refine le_trans ?_ (by exact_mod_cast S.five w ((mP w).1 h) : (#{v ∈ N w | i w v = 2} : ℤ) ≤ 1)
        exact_mod_cast card_le_card fun v hv => by
          rw [mem_filter] at hv ⊢; exact ⟨hv.1, by have := S.le w v; omega⟩
    have b : ∑ w ∈ H, (if w ∈ P then (1 : ℤ) else if mix w then 1 else 0) = p + mx := by
      rw [sum_union dAP, sum_congr rfl fun w hw => by rw [if_neg (disjoint_left.1 dAP hw)], smx, sum_congr (s₁ := P) rfl fun w hw => by rw [if_pos hw], sum_const, show #P = p from hp]
      simp; ring
    rw [b] at l; linarith
  have c2 : 6 * h + X - Uc h (h + p) - 3 * mx ≤ ∑ v ∈ L, (#{w ∈ N v | w ∈ A ∧ i w v = 0} : ℤ) := by
    have l := lower A (fun w v => i w v = 0) (fun w => if mix w then 3 else 0) fun w hw => by
      by_cases m : mix w
      · rw [if_pos m]; exact_mod_cast (S.few w ((mA w).1 hw) m).1
      · rw [if_neg m, none w hw m (fun n => n = 0) rfl]; rfl
    rw [smx] at l; linarith
  have c3 : 6 * h + X - Uc h (h + p) - 4 * on ≤ ∑ w ∈ A, (#{v ∈ N w | i v w = 2} : ℤ) := by
    have a : ∑ w ∈ A, (#{v ∈ N w ∩ L | ¬i v w = 2} : ℤ) ≤ 4 * on := by
      rw [← swap A fun w v => ¬i v w = 2]
      have : ∑ v ∈ L, (if one v then (4 : ℤ) else 0) = 4 * on := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rw [← this]
      refine sum_le_sum fun v hv => ?_
      have d4 := (mL v).1 hv
      split_ifs with o
      · have : #{w ∈ N v | w ∈ A ∧ ¬i v w = 2} ≤ 4 := (card_filter_le _ _).trans ((cN v).le.trans d4)
        exact_mod_cast this
      · have : #{w ∈ N v | w ∈ A ∧ ¬i v w = 2} = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          exact fun w hw k => k.2 (S.low v d4 o w ((mN v w).1 hw))
        rw [this]; rfl
    have b : ∑ w ∈ A, ld w ≤ ∑ w ∈ A, (#{v ∈ N w | i v w = 2} : ℤ) + ∑ w ∈ A, (#{v ∈ N w ∩ L | ¬i v w = 2} : ℤ) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      have a := sp w fun v => i v w = 2
      have b : (#{v ∈ N w ∩ L | i v w = 2} : ℤ) ≤ #{v ∈ N w | i v w = 2} := by
        exact_mod_cast card_le_card (filter_subset_filter _ inter_subset_left)
      linarith
    linarith
  -- putting everything together
  have nn1 : (0 : ℤ) ≤ ∑ v ∈ L, (#{w ∈ N v | w ∈ H ∧ i w v < 2} : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have nn2 : (0 : ℤ) ≤ ∑ v ∈ L, (#{w ∈ N v | w ∈ A ∧ i w v = 0} : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have nn3 : (0 : ℤ) ≤ ∑ w ∈ A, (#{v ∈ N w | i v w = 2} : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have mx0 : 0 ≤ mx := Int.natCast_nonneg _
  have on0 : 0 ≤ on := Int.natCast_nonneg _
  have lo : 1070 * ∑ v ∈ L, (#{w ∈ N v | w ∈ H ∧ i w v < 2} : ℤ) + 461 * ∑ v ∈ L, (#{w ∈ N v | w ∈ A ∧ i w v = 0} : ℤ) ≤ ∑ v ∈ L, Lo v := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have a1 : (1070 : ℤ) * (#{w ∈ N v | w ∈ H ∧ i w v < 2} : ℤ) ≤ ∑ w ∈ N v, if i w v < 2 then 1070 else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      exact_mod_cast card_le_card fun w hw => by rw [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
    have a2 : (461 : ℤ) * (#{w ∈ N v | w ∈ A ∧ i w v = 0} : ℤ) ≤ ∑ w ∈ N v, if i w v = 0 then 461 else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
      exact_mod_cast card_le_card fun w hw => by rw [mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
    simp only [Lo]; rw [sum_add_distrib]; linarith
  have up : ∑ w ∈ A, Up w = 4887 * ∑ w ∈ A, (#{v ∈ N w | i v w = 2} : ℤ) := by
    rw [mul_sum]; refine sum_congr rfl fun w _ => ?_
    simp only [Up]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have son : ∑ v ∈ L, (if one v then (20000 : ℤ) else 0) = 20000 * on := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have sl : ∑ v ∈ L, (14730 + 60000 * (4 - (K.degree v : ℤ))) = 14730 * ((Fintype.card V : ℤ) - (h + p)) + 60000 * d₀ := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, cL, ← mul_sum]; erw [h0]; ring
  rw [tot, sum_add_distrib, sum_add_distrib, sl, son, sum_add_distrib, sum_add_distrib, smx, sum_const, show #A = h from hh, nsmul_eq_mul, up]
  rcases le_total 0 (4 * p + 6 * h + X - Uc (h + p) (h + p) : ℤ) with q | q <;> rcases le_total 0 (6 * h + X - Uc h (h + p) : ℤ) with q' | q' <;>
    simp only [max_eq_left q, max_eq_right q, max_eq_left q', max_eq_right q'] <;> linarith

end MovingHole
