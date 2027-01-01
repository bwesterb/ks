import DenseStarts.Parts

/-!
# A start among the far vertices is enough (034g §§2–5)
-/

open Classical Finset
open SevenStarts SixStarts NoFourfold
namespace DenseStarts

variable {V : Type} [Fintype V] {G : SimpleGraph V} {U : ℕ → ℕ} {n m s0 h : ℕ} {S C : Finset V}

/-- What the start `v` adds. -/
noncomputable def new (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := cl G (insert v S : Set V) \ S

/-- **(2)**: a start that is not enough adds at most five vertices; five only at `s0`, and then with at least
five pairs among them. -/
theorem block (D : Dense G U n m) (R : RowOK U n m s0 h) (hS : Closed G S) (h0 : s0 ≤ S.card) {v : V}
    (hv : v ∈ far G S) (hp : cl G (insert v S : Set V) ≠ univ) :
    (new G S v).card ≤ 5 ∧ ((new G S v).card = 5 → S.card = s0 ∧ 10 ≤ pairs G (new G S v) (new G S v)) := by
  set T := cl G (insert v S : Set V) with hT
  have hB : new G S v = T \ S := rfl
  have sT : S ⊆ T := sub_cl v
  have cT : Closed G T := closed_cl _
  have hh := closed_le D R cT (h0.trans (card_le_card sT)) hp
  have c1 := card_sdiff_add_card_eq_card sT
  rw [← hB] at c1
  have vB : v ∈ new G S v := mem_sdiff.2 ⟨self_cl v, (mem_far.1 hv).1⟩
  have e1 := total (G := G) T
  rw [cut cT] at e1
  have e2 : pairs G T T = pairs G S S + pairs G (new G S v) (new G S v) + 2 * pairs G S (new G S v) := by
    rw [hB, ← pairs_union disjoint_sdiff, union_sdiff_of_subset sT]
  have e3 : pairs G S (new G S v) + 1 ≤ (new G S v).card := by
    rw [pairs_symm, pairs_dg, ← add_sum_erase _ _ vB, ← card_erase_add_one vB]
    have z : dg G S v = 0 := (mem_filter.1 hv).2
    have : ∑ u ∈ (new G S v).erase v, dg G S u ≤ ∑ u ∈ (new G S v).erase v, 1 :=
      sum_le_sum fun u hu => dg_le_one hS (mem_sdiff.1 (mem_of_mem_erase hu)).2
    rw [← card_eq_sum_ones] at this
    omega
  have e4 : (bd G T).card ≤ Tᶜ.card := card_filter_le _ _
  have c2 := card_compl T
  rw [D.card] at c2
  have c3 : T.card ≤ n := D.card ▸ card_le_univ _
  have b1 := D.bound S
  have b2 := D.bound (new G S v)
  have b3 := D.bound Tᶜ
  have mm := D.many
  have c4 : Tᶜ.card = n - S.card - (new G S v).card := by omega
  rw [c4] at b3 e4
  by_cases h5 : 5 ≤ (new G S v).card
  · rcases R.step S.card (by omega) h0 (new G S v).card (by omega) h5 with r | ⟨r1, r2, r3⟩
    · omega
    · exact ⟨r1.le, fun _ => ⟨r2, by omega⟩⟩
  · exact ⟨by omega, fun h => absurd h.ge h5⟩

/-- The components that `v` touches. -/
noncomputable def hit (G : SimpleGraph V) (S : Finset V) (v : V) : Finset (Finset V) :=
  (comps G S).filter fun C => v ∈ touch G C (far G S)

/-- The vertices of these components. -/
noncomputable def hits (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := (hit G S v).biUnion fun C => C

theorem hits_card (v : V) : (hits G S v).card = ∑ C ∈ hit G S v, C.card :=
  card_biUnion fun _ h1 _ h2 hne => comp_disj (mem_filter.1 h1).1 (mem_filter.1 h2).1 hne

theorem hits_bd (v : V) : hits G S v ⊆ bd G S := fun _ hu => by
  obtain ⟨C, hC, h⟩ := mem_biUnion.1 hu; exact comp_sub (mem_filter.1 hC).1 h

theorem hits_new {v : V} (hv : v ∈ far G S) : insert v (hits G S v) ⊆ new G S v := by
  intro u hu
  rcases mem_insert.1 hu with rfl | hu
  · exact mem_sdiff.2 ⟨self_cl u, (mem_far.1 hv).1⟩
  · obtain ⟨C, hC, h⟩ := mem_biUnion.1 hu
    exact mem_sdiff.2 ⟨touch_fill (mem_filter.1 hC).1 hv (mem_filter.1 hC).2 h, (mem_bd.1 (hits_bd v hu)).1⟩

theorem hits_le {v : V} (hv : v ∈ far G S) : ∑ C ∈ hit G S v, C.card + 1 ≤ (new G S v).card := by
  rw [← hits_card, ← card_insert_of_notMem fun h => not_both hv (hits_bd v h)]
  exact card_le_card (hits_new hv)

theorem comp_dg (hC : C ∈ comps G S) {A : Finset V} (hA : A ⊆ bd G S) (hCA : C ⊆ A) {u : V} (hu : u ∈ C) :
    dg G A u = dg G C u := by
  unfold dg; congr 1; ext w
  simp only [mem_filter]
  exact ⟨fun h => ⟨comp_nb hC hu (hA h.1) h.2, h.2⟩, fun h => ⟨hCA h.1, h.2⟩⟩

theorem pairs_bd : pairs G (bd G S) (bd G S) = ∑ C ∈ comps G S, pairs G C C := by
  rw [pairs_dg, sum_comps]
  refine sum_congr rfl fun C hC => ?_
  rw [pairs_dg]; exact sum_congr rfl fun u hu => comp_dg hC Subset.rfl (comp_sub hC) hu

theorem pairs_far : pairs G (bd G S) (far G S) = ∑ C ∈ comps G S, pairs G C (far G S) := by
  rw [pairs_dg, sum_comps]; exact sum_congr rfl fun C _ => (pairs_dg _ _).symm

theorem bd_card : (bd G S).card = ∑ C ∈ comps G S, C.card := by
  rw [card_eq_sum_ones, sum_comps]; exact sum_congr rfl fun C _ => (card_eq_sum_ones _).symm

theorem sizes (D : Dense G U n m) : S.card + (bd G S).card + (far G S).card = n := by
  have h1 := card_union_of_disjoint (far_bd (G := G) S).2
  rw [(far_bd S).1, card_compl, D.card] at h1
  have : S.card ≤ n := D.card ▸ card_le_univ _
  omega

/-- All pairs, for a closed set. -/
theorem all_pairs (D : Dense G U n m) (hS : Closed G S) :
    2 * m ≤ 2 * U S.card + pairs G Sᶜ Sᶜ + 2 * (bd G S).card := by
  have e1 := total (G := G) S
  rw [cut hS] at e1
  have := D.many; have := D.bound S; omega

theorem few_far (D : Dense G U n m) (hS : Closed G S) :
    m + (far G S).card ≤ U S.card + U (n - S.card) + (n - S.card) := by
  have e1 := all_pairs D hS
  have e2 := D.bound Sᶜ
  have e3 := sizes (S := S) D
  rw [card_compl, D.card] at e2
  omega

/-- **(6)**. -/
theorem delete (D : Dense G U n m) (hS : Closed G S) (hC : C ∈ comps G S) {f : ℕ} (hf : pairs G C C = 2 * f) :
    m ≤ U S.card + (bd G S).card + U (n - S.card - C.card) + (f + pairs G C (far G S)) := by
  have e1 := all_pairs D hS
  have sub : C ⊆ Sᶜ := (comp_sub hC).trans (filter_subset _ _)
  have e2 : pairs G Sᶜ Sᶜ = pairs G C C + pairs G (Sᶜ \ C) (Sᶜ \ C) + 2 * pairs G C (Sᶜ \ C) := by
    rw [← pairs_union disjoint_sdiff, union_sdiff_of_subset sub]
  have e3 : pairs G C (Sᶜ \ C) ≤ pairs G C (far G S) := by
    rw [pairs_dg, pairs_dg]
    refine sum_le_sum fun u hu => card_le_card fun w hw => ?_
    rw [mem_filter, mem_sdiff, ← (far_bd (G := G) S).1, mem_union] at hw
    exact mem_filter.2 ⟨hw.1.1.resolve_right fun h => hw.1.2 (comp_nb hC hu h hw.2), hw.2⟩
  have e4 := D.bound (Sᶜ \ C)
  have c1 := card_sdiff_add_card_eq_card sub
  rw [card_compl, D.card] at c1
  have c2 : (Sᶜ \ C).card = n - S.card - C.card := by omega
  rw [c2] at e4
  omega

/-- **(5)**, for any weights of the components. -/
theorem sum_bound (D : Dense G U n m) (hS : Closed G S) {f q : Finset V → ℕ}
    (hf : ∀ C ∈ comps G S, pairs G C C = 2 * f C) {a b : ℕ}
    (h1 : ∀ C ∈ comps G S, 8 * (f C + pairs G C (far G S)) ≤ b * C.card + 4 * (q C * (touch G C (far G S)).card) +
      ∑ u ∈ C, dg G (far G S) u * (dg G (far G S) u - 1))
    (h2 : ∀ v ∈ far G S, ∑ C ∈ hit G S v, q C ≤ a) :
    8 * m + (far G S).card ≤ 8 * U S.card + (b + 8) * (bd G S).card + 4 * (a * (far G S).card) +
      (far G S).card * (far G S).card + 6 * (far G S).card := by
  have e1 := all_pairs D hS
  have e2 : pairs G Sᶜ Sᶜ = pairs G (far G S) (far G S) + pairs G (bd G S) (bd G S) +
      2 * pairs G (bd G S) (far G S) := by
    rw [← (far_bd (G := G) S).1, pairs_union (far_bd S).2, pairs_symm (bd G S) (far G S)]
  rw [pairs_bd, pairs_far] at e2
  rw [sum_congr rfl hf, ← mul_sum] at e2
  have e3 := sum_le_sum h1
  simp only [sum_add_distrib, ← mul_sum] at e3
  rw [← bd_card, ← sum_comps] at e3
  have e4 : ∑ C ∈ comps G S, q C * (touch G C (far G S)).card ≤ a * (far G S).card := by
    have : ∀ C ∈ comps G S, q C * (touch G C (far G S)).card =
        ∑ v ∈ far G S, if v ∈ touch G C (far G S) then q C else 0 := fun C _ => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; congr 2
      ext v; rw [mem_filter]; exact ⟨fun h => ⟨(mem_touch.1 h).1, h⟩, fun h => h.2⟩
    rw [sum_congr rfl this, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    rw [← sum_filter]; exact h2 v hv
  have e5 := common_le D.square (far G S) (far G S ∪ bd G S)
  rw [sum_union (far_bd S).2] at e5
  have e6 : 4 * pairs G (far G S) (far G S) ≤
      ∑ v ∈ far G S, dg G (far G S) v * (dg G (far G S) v - 1) + 6 * (far G S).card := by
    rw [pairs_dg, mul_sum, mul_comm 6, ← smul_eq_mul (far G S).card, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    generalize dg G (far G S) v = d
    rcases d with _ | _ | _ | d
    · omega
    · omega
    · omega
    · rw [show d + 1 + 1 + 1 - 1 = d + 2 by omega]; nlinarith
  have e7 : (far G S).card * ((far G S).card - 1) + (far G S).card = (far G S).card * (far G S).card := by
    rcases (far G S).card with _ | k
    · rfl
    · rw [Nat.add_sub_cancel]; ring
  rw [add_mul]
  omega

/-- **034g §§2–5**: if there are far vertices, one of them gives everything. -/
theorem some_far (D : Dense G U n m) (R : RowOK U n m s0 h) (hS : Closed G S) (h0 : s0 ≤ S.card)
    (hK : (far G S).Nonempty) : ∃ v ∈ far G S, cl G (insert v S : Set V) = univ := by
  by_contra hno
  push Not at hno
  have bl := fun v hv => block D R hS h0 hv (hno v hv)
  have sz := sizes (S := S) D
  have st := R.start
  have k1 : 1 ≤ (far G S).card := hK.card_pos
  have ff := few_far D hS
  choose f hf using fun C : Finset V => pairs_two (G := G) C
  have le4 : ∀ v ∈ far G S, ∑ C ∈ hit G S v, C.card ≤ 4 := fun v hv => by
    have := hits_le hv; have := (bl v hv).1; omega
  have hitting : ∀ C ∈ comps G S, ∀ v ∈ touch G C (far G S), v ∈ far G S ∧ C ∈ hit G S v := fun C hC v hv =>
    ⟨(mem_touch.1 hv).1, mem_filter.2 ⟨hC, hv⟩⟩
  have c4 : ∀ C ∈ comps G S, C.card ≤ 4 := fun C hC => by
    obtain ⟨v, hv⟩ := touched D R hS h0 hK hC
    obtain ⟨h1, h2⟩ := hitting C hC v hv
    exact (single_le_sum (f := fun C : Finset V => C.card) (fun _ _ => Nat.zero_le _) h2).trans (le4 v h1)
  have dCK : ∀ C ∈ comps G S, Disjoint C (far G S) := fun C hC =>
    disjoint_right.2 fun u h1 h2 => not_both h1 (comp_sub hC h2)
  have num := fun C hC => comp_numbers D.square (dCK C hC) (hf C) (comp_nonempty hC).card_pos (c4 C hC)
  by_cases hs : S.card = s0
  swap
  · -- more known vertices than at the start
    have := sum_bound D hS (q := fun C => C.card) (a := 3) (b := 8) (fun C _ => hf C)
      (fun C hC => (num C hC).three) fun v hv => by
        have := hits_le hv; have h5 := bl v hv; have : (new G S v).card ≠ 5 := fun h => hs (h5.2 h).1
        omega
    have c := R.above S.card (Nat.lt_succ_of_le (closed_le D R hS h0 fun e => by
      obtain ⟨u, hu⟩ := hK; exact (mem_far.1 hu).1 (e ▸ mem_univ u))) (by omega) (far G S).card (by omega) k1 ff
    have : n - S.card = (bd G S).card + (far G S).card := by omega
    rw [this] at c
    nlinarith
  rw [hs] at ff
  have hns : n - s0 = (bd G S).card + (far G S).card := by omega
  by_cases k9 : (far G S).card < 10
  · have := sum_bound D hS (q := fun C => C.card) (a := 4) (b := 8) (fun C _ => hf C)
      (fun C hC => (num C hC).three) le4
    have c := R.low (far G S).card k9 k1
    rw [hs] at this; rw [hns] at c
    nlinarith
  have k10 : 10 ≤ (far G S).card := by omega
  have hr : n - s0 - (far G S).card = (bd G S).card := by omega
  -- a component with two or more vertices touches two far vertices
  have l2 : ∀ C ∈ comps G S, 2 ≤ C.card → 2 ≤ (touch G C (far G S)).card := by
    intro C hC h2
    by_contra hl
    have a1 := (num C hC).few (by omega)
    have a2 := R.six (far G S).card (by omega) k10 ff C.card (by have := c4 C hC; omega) h2
    have a3 := delete D hS hC (hf C)
    rw [hr] at a2; rw [hs] at a3
    have := c4 C hC
    generalize C.card = c at *
    interval_cases c
    · have := a1.1 rfl; norm_num at a2; omega
    · have := a1.2.1 rfl; norm_num at a2; omega
    · have := a1.2.2 rfl; norm_num at a2; omega
  -- full starts touch each component once
  have once : ∀ v ∈ far G S, ∑ C ∈ hit G S v, C.card = 4 → insert v (hits G S v) = new G S v ∧
      ∀ C ∈ hit G S v, dg G C v = 1 := by
    intro v hv h4
    have e : insert v (hits G S v) = new G S v := eq_of_subset_of_card_le (hits_new hv) (by
      rw [card_insert_of_notMem fun h => not_both hv (hits_bd v h), hits_card, h4]; exact (bl v hv).1)
    refine ⟨e, fun C hC => ?_⟩
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    have n0 : dg G C v ≠ 0 := (mem_filter.1 hC2).2
    by_contra h1
    have h2 : 1 < dg G C v := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h2
    rw [mem_filter] at ha hb
    have c2 : 2 ≤ C.card := le_trans h2 (card_filter_le _ _)
    obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by have := l2 C hC1 c2; omega : 1 < (touch G C (far G S)).card) v
    obtain ⟨w1, -⟩ := hitting C hC1 w hw
    have cf := touch_fill hC1 w1 hw
    have vT : v ∈ cl G (insert w S : Set V) := two_mem (closed_cl _) hab (cf ha.1) (cf hb.1) ha.2 hb.2
    have sub : insert w (new G S v) ⊆ new G S w := by
      intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · exact mem_sdiff.2 ⟨self_cl u, (mem_far.1 w1).1⟩
      · rw [new, mem_sdiff] at hu
        exact mem_sdiff.2 ⟨cl_sub (closed_cl _) vT (sub_cl w) hu.1, hu.2⟩
    have nw : w ∉ new G S v := by
      rw [← e, mem_insert, not_or]
      exact ⟨hwv, fun h => not_both w1 (hits_bd v h)⟩
    have := card_le_card sub
    rw [card_insert_of_notMem nw, ← e, card_insert_of_notMem fun h => not_both hv (hits_bd v h), hits_card, h4] at this
    have := (bl w w1).1
    omega
  -- the pairs of a full start
  have full : ∀ v ∈ far G S, ∑ C ∈ hit G S v, C.card = 4 → 5 ≤ ∑ C ∈ hit G S v, (f C + 1) := by
    intro v hv h4
    obtain ⟨e, h1⟩ := once v hv h4
    have vn : v ∉ hits G S v := fun h => not_both hv (hits_bd v h)
    have c5 : (new G S v).card = 5 := by rw [← e, card_insert_of_notMem vn, hits_card, h4]
    have p := ((bl v hv).2 c5).2
    have dj : ∀ C ∈ hit G S v, ∀ C' ∈ hit G S v, C ≠ C' → Disjoint C C' := fun C h1 C' h2 hne =>
      comp_disj (G := G) (S := S) (mem_filter.1 h1).1 (mem_filter.1 h2).1 hne
    have p1 : pairs G (hits G S v) (hits G S v) = ∑ C ∈ hit G S v, 2 * f C := by
      rw [pairs_dg]
      nth_rewrite 1 [hits]
      rw [sum_biUnion dj]
      refine sum_congr rfl fun C hC => ?_
      rw [← hf C, pairs_dg]
      exact sum_congr rfl fun u hu => comp_dg (mem_filter.1 hC).1 (hits_bd v) (subset_biUnion_of_mem (fun C => C) hC) hu
    have p2 : dg G (hits G S v) v = ∑ C ∈ hit G S v, 1 := by
      have : dg G (hits G S v) v = ∑ C ∈ hit G S v, dg G C v := by
        unfold dg hits
        rw [filter_biUnion, card_biUnion fun a h1 b h2 hne => disjoint_filter_filter (dj a h1 b h2 hne)]
      rw [this]; exact sum_congr rfl h1
    have p3 : pairs G (new G S v) (new G S v) = pairs G (hits G S v) (hits G S v) + 2 * dg G (hits G S v) v := by
      rw [← e, (pairs_erase (mem_insert_self v (hits G S v))).1, erase_insert vn]
    rw [p3, p1, p2, ← mul_sum] at p
    rw [sum_add_distrib]; omega
  -- components with four vertices
  have four : ∀ C ∈ comps G S, C.card = 4 → pairs G C (far G S) = (touch G C (far G S)).card ∧ f C = 4 := by
    intro C hC h4
    have a : ∀ v ∈ touch G C (far G S), v ∈ far G S ∧ hit G S v = {C} := by
      intro v hv
      obtain ⟨v1, v2⟩ := hitting C hC v hv
      refine ⟨v1, eq_singleton_iff_unique_mem.2 ⟨v2, fun C' hC' => ?_⟩⟩
      by_contra hne
      have a1 := add_sum_erase _ (fun C : Finset V => C.card) v2
      have a2 : C'.card ≤ ∑ C ∈ (hit G S v).erase C, C.card :=
        single_le_sum (f := fun C : Finset V => C.card) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨hne, hC'⟩)
      have a3 := (comp_nonempty (mem_filter.1 hC').1).card_pos
      have a4 := le4 v v1
      omega
    have b : ∀ v ∈ touch G C (far G S), ∑ C ∈ hit G S v, C.card = 4 := fun v hv => by
      rw [(a v hv).2, sum_singleton, h4]
    constructor
    · rw [pairs_touch, card_eq_sum_ones]
      exact sum_congr rfl fun v hv => (once v (a v hv).1 (b v hv)).2 C (by rw [(a v hv).2]; exact mem_singleton_self C)
    · obtain ⟨v, hv⟩ := touched D R hS h0 hK hC
      have := full v (a v hv).1 (b v hv)
      rw [(a v hv).2, sum_singleton] at this
      have := (num C hC).fc; omega
  let q : Finset V → ℕ := fun C => if f C = C.card then C.card - 1 else C.card
  have q3 : ∀ v ∈ far G S, ∑ C ∈ hit G S v, q C ≤ 3 := by
    intro v hv
    have ql : ∀ C ∈ hit G S v, q C ≤ C.card := fun C _ => by simp only [q]; split_ifs <;> omega
    by_cases h4 : ∑ C ∈ hit G S v, C.card = 4
    · have a := full v hv h4
      have : ∃ C ∈ hit G S v, f C = C.card := by
        by_contra hc
        push Not at hc
        have : ∑ C ∈ hit G S v, (f C + 1) ≤ ∑ C ∈ hit G S v, C.card := sum_le_sum fun C hC => by
          have := hc C hC; have := (num C (mem_filter.1 hC).1).fc; omega
        omega
      obtain ⟨C, hC, e⟩ := this
      have : ∑ C ∈ hit G S v, q C < ∑ C ∈ hit G S v, C.card := sum_lt_sum ql ⟨C, hC, by
        have := (comp_nonempty (mem_filter.1 hC).1).card_pos
        simp only [q, e, ite_true]; omega⟩
      omega
    · have := sum_le_sum ql; have := le4 v hv; omega
  rcases R.high (far G S).card (by omega) k10 ff with c | ⟨c1, c2⟩
  · have := sum_bound D hS (q := q) (a := 3) (b := 8) (fun C _ => hf C)
      (fun C hC => (num C hC).seven rfl fun h => (four C hC h).1) q3
    rw [hs] at this; rw [hns] at c
    nlinarith
  · have := sum_bound D hS (q := q) (a := 3) (b := 6) (fun C _ => hf C)
      (fun C hC => (num C hC).last rfl (four C hC) (by
        have a1 := c1 C.card (by have := c4 C hC; omega) (comp_nonempty hC).card_pos
        have a2 := delete D hS hC (hf C)
        rw [hr] at a1; rw [hs] at a2; omega)) q3
    rw [hs] at this; rw [hr, hns] at c2
    nlinarith

end DenseStarts
