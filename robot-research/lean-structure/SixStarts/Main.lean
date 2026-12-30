import SixStarts.Count
import SixStarts.Statement
import SevenStarts.Main

/-!
# Six starting rays (math-model 034b): the theorem

`six`: the theorem.  `six_critical`, `six_smallest`: for all right angles and all bases, and for a system with
the smallest number of rays.  `real_of_one` (math-model 035) is in `Realify.lean`.
-/

open scoped InnerProductSpace

namespace SixStarts

open Classical TriangleRules NoFourfold SevenStarts

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- One step in numbers. -/
lemma Step.gain (hG : Rich G) (hN : NoSquare G) {S S' : Finset V} (h : Step G S S') (h9 : (S' \ S).card ≤ 9) :
    Gain (¬OnB G S) (S' \ S).card (new G S S').card (2 * pairs G (S' \ S) S + pairs G (S' \ S) (S' \ S)) := by
  have h3 : 3 ≤ (S' \ S).card := by rw [Finset.card_sdiff_of_subset h.sub]; have := h.three; omega
  have c := contacts (S' := S') h.closed
  have f := le_ff hN (W := S' \ S) (by omega)
  refine ⟨h3, (new_le hN h.closed h3 h9).1, by omega, fun p => ?_, fun e p => ?_, fun e p => ?_⟩
  · have := c.2 (h.off p); omega
  · have := first_full hN h.closed h3 h9 (h.off p) e
    have := c.2 (h.off p); omega
  · have cl := last_full hG hN h.closed h.closed' h.sub (not_not.1 p) h3 h9 e
    rw [cl.card_eq] at *
    simp only [ff] at f; omega

/-- The first step in numbers. -/
lemma Step.first (hN : NoSquare G) {S S' : Finset V} (hB : G.IsNClique 3 S) (h : Step G S S') (hp : ¬OnB G S)
    (h9 : (S' \ S).card ≤ 9) :
    First (S' \ S).card (new G S S').card (2 * pairs G (S' \ S) S + pairs G (S' \ S) (S' \ S)) := by
  have h3 : 3 ≤ (S' \ S).card := by rw [Finset.card_sdiff_of_subset h.sub]; have := h.three; omega
  have c := (contacts (S' := S') h.closed).2 (h.off hp)
  have f := le_ff hN (W := S' \ S) (by omega)
  have l := (ff_lin h3 h9).1
  obtain ⟨s1, s2⟩ := start_block hN hB h3 h9 (h.off hp)
  refine ⟨by omega, fun e => ⟨s2 e, ?_⟩⟩
  have := (first_full hN h.closed h3 h9 (h.off hp) e).2
  omega

/-- There is an interior vertex. -/
lemma not_onB (hG : Rich G) (hN : NoSquare G) {B : Finset V} (hB : G.IsNClique 3 B) (hu : B ≠ Finset.univ) :
    ¬OnB G B := by
  obtain ⟨v, -, hv, -⟩ := one_interior hG hN hB (closed_base hN hB) subset_rfl hu
  intro h
  obtain ⟨s, hs, vs⟩ := h v hv.1
  exact hv.2 s hs vs

omit [Fintype V] in
lemma onB_mono {S S' : Finset V} (h : S ⊆ S') (hb : OnB G S) : OnB G S' := fun v hv => by
  obtain ⟨s, hs, vs⟩ := hb v fun h' => hv (h h')
  exact ⟨s, h hs, vs⟩

/-- **The inequalities from areas exclude the totals**, with `e` twice the number of extra right angles. -/
lemma no_total {x : V → E} (hx : TakeOver.Position G x) (hN : NoSquare G)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (hcov : ∀ v, Covered (G.cliqueFinset 3) v)
    (h28 : 28 ≤ Fintype.card V) (h30 : Fintype.card V ≤ 30) (hT : (G.cliqueFinset 3).card + 16 ≤ Fintype.card V)
    (hM : 3 * pairs G Finset.univ Finset.univ + 126 ≤ 16 * Fintype.card V)
    (hfull : Fintype.card V ≤ (G.cliqueFinset 3).card + 16 → pairs G Finset.univ Finset.univ + 10 ≤ 4 * Fintype.card V ∧
      (Fintype.card V = 30 → pairs G Finset.univ Finset.univ + 16 ≤ 4 * Fintype.card V)) :
    Fintype.card V = 30 ∧ (G.cliqueFinset 3).card = 13 ∧ 114 ≤ pairs G Finset.univ Finset.univ := by
  have cT : ∀ t ∈ G.cliqueFinset 3, G.IsNClique 3 t := fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  have k : Fintype.card V ≤ 3 * (G.cliqueFinset 3).card := by
    rw [← SevenStarts.sum_through cT, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v _ => FlatBudget.covered_iff.1 (hcov v)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le k
  have s := sum_extras hN cT
  obtain ⟨m, hm⟩ := pairs_two (G := G) Finset.univ
  by_contra hc
  have c := charge_all hx hN cT hU hcov (w := w) (e := pairs G Finset.univ Finset.univ - 6 * (G.cliqueFinset 3).card)
    hw (by omega) (by omega)
  set e := pairs G Finset.univ Finset.univ - 6 * (G.cliqueFinset 3).card with he
  generalize pairs G Finset.univ Finset.univ = M at *
  generalize (G.cliqueFinset 3).card = T at *
  generalize Fintype.card V = n at *
  have w12 : w ≤ 12 := by omega
  have big : ∀ b : ℕ, e ≤ b → (e:ℝ) ≤ b := fun b h => by exact_mod_cast h
  interval_cases w <;> simp only [ff] at c <;> push_cast at c
  · have := big 58 (by omega); push_cast at this; linarith
  · have := big 52 (by omega); push_cast at this; linarith
  · have := big 48 (by omega); push_cast at this; linarith
  · have := big 52 (by omega); push_cast at this; linarith
  · have := big 46 (by omega); push_cast at this; linarith
  · have := big 42 (by omega); push_cast at this; linarith
  · have := big 46 (by omega); push_cast at this; linarith
  · have := big 40 (by omega); push_cast at this; linarith
  · have := big 36 (by omega); push_cast at this; linarith
  · have := big 34 (by omega); push_cast at this; linarith
  · have := big 28 (by omega); push_cast at this; linarith
  · omega
  · have := big 20 (by omega); push_cast at this; linarith

/-- **13 bases on 30 rays: not many loose bases**: not five, and not four if there are 57 right angles. -/
lemma no_loose {x : V → E} (hx : TakeOver.Position G x) (hN : NoSquare G)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (hcov : ∀ v, Covered (G.cliqueFinset 3) v)
    (h30 : Fintype.card V = 30) (hT : (G.cliqueFinset 3).card = 13)
    (hM : pairs G Finset.univ Finset.univ ≤ 118) {I : Finset ℕ} {Q : ℕ → Finset V} (hQ : ∀ i ∈ I, Loose G (Q i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) :
    ¬(5 ≤ I.card ∨ I.card = 4 ∧ pairs G Finset.univ Finset.univ ≤ 114) := by
  have cT : ∀ t ∈ G.cliqueFinset 3, G.IsNClique 3 t := fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  have hw : 3 * (G.cliqueFinset 3).card = Fintype.card V + 9 := by omega
  have hL : ∀ v ∈ I.biUnion Q, kk (G.cliqueFinset 3) v = 1 ∧ mm G (G.cliqueFinset 3) v ≤ 1 := fun v hv => by
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 hv
    exact loose_ray hN (hQ i hi) hv
  have cL : (I.biUnion Q).card = 3 * I.card := by
    rw [Finset.card_biUnion hd, Finset.sum_congr rfl fun i hi => (hQ i hi).1.card_eq, Finset.sum_const,
      smul_eq_mul, mul_comm]
  obtain ⟨k1, k2, -⟩ := sum_kk cT hcov hw
  rintro (h5 | ⟨h4, h57⟩)
  · have c := charge_loose hx hN cT hU hcov hw (by norm_num) (e := 40) (by omega) hL
    have f : ff (sh (G.cliqueFinset 3)).card ≤ 13 := ff_mono 9 (by norm_num) _ (by omega)
    have f' : (ff (sh (G.cliqueFinset 3)).card : ℝ) ≤ 13 := by exact_mod_cast f
    have h5' : (5:ℝ) ≤ I.card := by exact_mod_cast h5
    rw [cL, hT] at c
    push_cast at c
    linarith
  · by_cases h2 : ∀ v, kk (G.cliqueFinset 3) v ≤ 2
    · have c := charge_flat hx hN cT hU hcov hw (by norm_num) (e := 36) (by omega) hL h2
      rw [cL, hT, h4] at c
      norm_num [ff] at c
    · push Not at h2
      obtain ⟨v, hv⟩ := h2
      have c := charge_loose hx hN cT hU hcov hw (by norm_num) (e := 36) (by omega) hL
      have s8 : (sh (G.cliqueFinset 3)).card ≤ 8 := by
        have vs : v ∈ sh (G.cliqueFinset 3) := Finset.mem_filter.2 ⟨Finset.mem_univ _, shared_kk.2 (by omega)⟩
        have : ∑ v ∈ sh (G.cliqueFinset 3), 2 < ∑ v ∈ sh (G.cliqueFinset 3), kk (G.cliqueFinset 3) v :=
          Finset.sum_lt_sum (fun u hu => shared_kk.1 (Finset.mem_filter.1 hu).2) ⟨v, vs, hv⟩
        rw [Finset.sum_const, smul_eq_mul] at this
        omega
      have f : ff (sh (G.cliqueFinset 3)).card ≤ 11 := ff_mono 8 (by norm_num) _ s8
      have f' : (ff (sh (G.cliqueFinset 3)).card : ℝ) ≤ 11 := by exact_mod_cast f
      rw [cL, hT, h4] at c
      push_cast at c
      linarith

/-- **Seven steps never lead to 28, 29 or 30 rays.** -/
theorem no_seven {x : V → E} (hx : TakeOver.Position G x) (hG : Rich G) (hN : NoSquare G)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (h28 : 28 ≤ Fintype.card V) (h30 : Fintype.card V ≤ 30)
    {S : ℕ → Finset V} (hB : G.IsNClique 3 (S 0)) (hS7 : S 7 = Finset.univ)
    (hs : ∀ i < 7, Step G (S i) (S (i + 1))) : False := by
  have hcov : ∀ v, Covered (G.cliqueFinset 3) v := fun v => by
    obtain ⟨a, b, va, vb, ab⟩ := hG.in_triangle v
    exact ⟨{v, a, b}, tri_of_adj va vb ab, by simp⟩
  let d : ℕ → ℕ := fun i => (S (i + 1) \ S i).card
  let t : ℕ → ℕ := fun i => (new G (S i) (S (i + 1))).card
  let h : ℕ → ℕ := fun i => 2 * pairs G (S (i + 1) \ S i) (S i) + pairs G (S (i + 1) \ S i) (S (i + 1) \ S i)
  -- sums
  have sums : ∀ k ≤ 7, (S k).card = 3 + ∑ i ∈ Finset.range k, d i ∧
      (inside G (S k)).card = 1 + ∑ i ∈ Finset.range k, t i ∧
      pairs G (S k) (S k) ≤ 6 + ∑ i ∈ Finset.range k, h i := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simpa using hB.card_eq, ?_, ?_⟩
      · have b := (budget_zero hB).2 (by rw [hB.card_eq]; norm_num)
        have := b.1; rw [hB.card_eq] at this
        have : 0 < (inside G (S 0)).card := Finset.card_pos.2 ⟨S 0, mem_inside.2 ⟨hB, subset_rfl⟩⟩
        rw [Finset.range_zero, Finset.sum_empty]; omega
      · have := le_ff hN (W := S 0) (by rw [hB.card_eq]; norm_num)
        rw [hB.card_eq] at this; rw [Finset.range_zero, Finset.sum_empty]; exact this
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have st := hs k (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      refine ⟨?_, ?_, ?_⟩
      · have := Finset.card_sdiff_of_subset st.sub
        have := Finset.card_le_card st.sub
        show _ = 3 + (_ + (S (k + 1) \ S k).card); omega
      · have sub : inside G (S k) ⊆ inside G (S (k + 1)) := fun q hq =>
          mem_inside.2 ⟨(mem_inside.1 hq).1, (mem_inside.1 hq).2.trans st.sub⟩
        have := Finset.card_sdiff_of_subset sub
        have := Finset.card_le_card sub
        show _ = 1 + (_ + (inside G (S (k + 1)) \ inside G (S k)).card); omega
      · have := pairs_grow (G := G) st.sub
        show _ ≤ 6 + (_ + (2 * pairs G (S (k + 1) \ S k) (S k) + pairs G (S (k + 1) \ S k) (S (k + 1) \ S k)))
        omega
  obtain ⟨n1, n2, n3⟩ := sums 7 le_rfl
  have hi : inside G Finset.univ = G.cliqueFinset 3 := by
    unfold inside; exact Finset.filter_true_of_mem fun t _ => Finset.subset_univ t
  rw [hS7, Finset.card_univ] at n1
  rw [hS7, hi] at n2
  rw [hS7] at n3
  have d3 : ∀ i < 7, 3 ≤ d i := fun i hi => by
    show 3 ≤ (S (i + 1) \ S i).card
    rw [Finset.card_sdiff_of_subset (hs i hi).sub]; have := (hs i hi).three; omega
  have d9 : ∀ i < 7, d i ≤ 9 := by
    have a0 := d3 0 (by omega); have a1 := d3 1 (by omega); have a2 := d3 2 (by omega); have a3 := d3 3 (by omega)
    have a4 := d3 4 (by omega); have a5 := d3 5 (by omega); have a6 := d3 6 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at n1
    intro i hi
    interval_cases i <;> omega
  -- the last phase begins at step `P`
  have mono : ∀ b ≤ 7, ∀ a ≤ b, S a ⊆ S b := by
    intro b
    induction b with
    | zero => intro _ a ha; rw [Nat.le_zero.1 ha]
    | succ b ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · exact (ih (by omega) a (by omega)).trans (hs b (by omega)).sub
      · rw [le_antisymm ha h]
  have start : ¬OnB G (S 0) := not_onB hG hN hB fun e => by
    have := congrArg Finset.card e; rw [hB.card_eq, Finset.card_univ] at this; omega
  have ex : ∃ P, OnB G (S P) := ⟨7, fun v hv => absurd (hS7 ▸ Finset.mem_univ v) hv⟩
  obtain ⟨P, hP, hmin⟩ : ∃ P, OnB G (S P) ∧ ∀ i < P, ¬OnB G (S i) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  have P7 : P ≤ 7 := by
    by_contra hc
    exact hmin 7 (by omega) fun v hv => absurd (hS7 ▸ Finset.mem_univ v) hv
  have P1 : 1 ≤ P := by
    by_contra hc
    obtain rfl : P = 0 := by omega
    exact start hP
  have iffP : ∀ i < 7, (¬OnB G (S i) ↔ i < P) := fun i hi => by
    refine ⟨fun h => ?_, hmin i⟩
    by_contra hc
    exact h (onB_mono (mono i hi.le P (by omega)) hP)
  have gain : ∀ i < 7, Gain (i < P) (d i) (t i) (h i) := fun i hi => by
    have := (hs i hi).gain hG hN (d9 i hi)
    rwa [propext (iffP i hi)] at this
  have first : First (d 0) (t 0) (h 0) := (hs 0 (by norm_num)).first hN hB start (d9 0 (by norm_num))
  have bases : ∑ i ∈ Finset.range 7, t i + 14 ≤ ∑ i ∈ Finset.range 7, d i := by
    have : ∑ i ∈ Finset.range 7, (t i + 2) ≤ ∑ i ∈ Finset.range 7, d i :=
      Finset.sum_le_sum fun i hi => (gain i (Finset.mem_range.1 hi)).bases
    rw [Finset.sum_add_distrib] at this; simpa using this
  have all := arith_all gain first n1.symm h30
  have rest := no_total hx hN hU hcov h28 h30 (by omega) (by omega) (fun hf => by
    have := arith_full P1 P7 gain first n1.symm (by omega)
    exact ⟨by omega, fun e => by have := this.2 e; omega⟩)
  obtain ⟨r1, r2, r3⟩ := rest
  have even : ∃ m, ∑ i ∈ Finset.range 7, h i = 2 * m := by
    refine Finset.induction_on (Finset.range 7) ⟨0, rfl⟩ fun a s ha ⟨m, hm⟩ => ?_
    obtain ⟨q, hq⟩ := pairs_two (G := G) (S (a + 1) \ S a)
    refine ⟨m + pairs G (S (a + 1) \ S a) (S a) + q, ?_⟩
    rw [Finset.sum_insert ha, hm]
    show 2 * _ + _ + _ = _
    rw [hq]; ring
  obtain ⟨j, hj, full, cases⟩ := arith_rest P1 P7 gain first (by omega) (by omega) (by omega) (by omega) even
  set I := (Finset.range 7).filter fun i => P ≤ i ∧ i ≠ j with hI
  have memI : ∀ i ∈ I, i < 7 ∧ P ≤ i ∧ i ≠ j := fun i hi => by simpa [hI] using hi
  have loose : ∀ i ∈ I, Loose G (S (i + 1) \ S i) := fun i hi => by
    obtain ⟨i7, Pi, ij⟩ := memI i hi
    have st := hs i i7
    have b : OnB G (S i) := not_not.1 fun h => absurd ((iffP i i7).1 h) (by omega)
    exact last_loose st.closed st.closed' st.sub b
      (last_full hG hN st.closed st.closed' st.sub b (d3 i i7) (d9 i i7) (full i i7 ij))
  have dis : ∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (S (i + 1) \ S i) (S (k + 1) \ S k) := by
    have key : ∀ i ∈ I, ∀ k ∈ I, i < k → Disjoint (S (i + 1) \ S i) (S (k + 1) \ S k) := fun i _ k hk hik =>
      (Finset.disjoint_sdiff).mono_left (Finset.sdiff_subset.trans (mono k (memI k hk).1.le (i + 1) hik))
    intro i hi k hk hik
    rcases lt_or_gt_of_ne hik with h | h
    · exact key i hi k hk h
    · exact (key k hk i hi h).symm
  have nl := no_loose hx hN hU hcov r1 r2 (by omega) loose dis
  rcases cases with c | c | ⟨P3, c, eq⟩
  · exact nl (Or.inl c)
  · exact nl (Or.inr ⟨c.1, by omega⟩)
  · -- everything is extreme
    have := no_queue hN P1 P3 hB (fun a ha => hs a (by omega)) (fun a ha => (eq a ha).1) ?_ ?_ hP (I := I)
      (Q := fun i => S (i + 1) \ S i) (fun i hi => ⟨loose i hi,
        Finset.sdiff_disjoint.mono_right (mono i (memI i hi).1.le P (memI i hi).2.1)⟩) dis
    · omega
    · -- the first step has a base, so an edge
      have t1 : (new G (S 0) (S 1)).card = 1 := (eq 0 P1).2.1
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (by omega : 0 < (new G (S 0) (S 1)).card)
      obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 (new_two (hs 0 (by norm_num)).closed hq)
      obtain ⟨a1, a2⟩ := Finset.mem_inter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_inter.1 hb
      exact ⟨a, a2, b, b2, (new_clique hq).1.isClique a1 b1 ab⟩
    · intro a a1 aP
      have st := hs a (by omega)
      have h10 : 10 ≤ 2 * pairs G (S (a + 1) \ S a) (S a) + pairs G (S (a + 1) \ S a) (S (a + 1) \ S a) :=
        (eq a aP).2.2 a1
      have c3 : (S (a + 1) \ S a).card = 3 := (eq a aP).1
      have g := (contacts (S' := S (a + 1)) st.closed).2 (st.off (hmin a aP))
      have f := le_ff hN (W := S (a + 1) \ S a) (by omega)
      rw [c3] at g f
      simp only [ff] at f
      refine ⟨clique_of_pairs c3 (by omega), ?_⟩
      rw [touch_pairs st.closed Finset.sdiff_disjoint]; omega

/-- **The theorem for the graph**: `G` in space, `Rich`, without a colouring. -/
theorem six_graph {x : V → E} (hx : TakeOver.Position G x) (hG : Rich G) (hN : NoSquare G)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (h30 : Fintype.card V ≤ 30) {B : Finset V}
    (hB : G.IsNClique 3 B) : ∃ D : Finset V, D.card ≤ 6 ∧ (∀ v ∈ D, Interior G B v) ∧
      ∀ v, Built G (B ∪ D : Set V) v := by
  obtain ⟨D, h1, h2, S, s0, s1, s2⟩ := run hG hN hB
  refine ⟨D, ?_, h1, h2⟩
  by_contra h7
  push Not at h7
  have hcov : ∀ v, Covered (G.cliqueFinset 3) v := fun v => by
    obtain ⟨a, b, va, vb, ab⟩ := hG.in_triangle v
    exact ⟨{v, a, b}, tri_of_adj va vb ab, by simp⟩
  have bud : ∀ k ≤ D.card, Budget G k (S k) := by
    intro k
    induction k with
    | zero => intro _; rw [s0]; exact budget_zero hB
    | succ k ih =>
      intro hk
      have st := s2 k (by omega)
      exact budget_step hN st.closed st.sub st.three (ih (by omega))
  have b := bud D.card le_rfl
  rw [s1] at b
  have c := b.1
  rw [Finset.card_univ] at c
  by_cases h : Fintype.card V ≤ 3 * D.card + 6
  · exact no_budget hx hN hU hcov b h (Or.inl (by omega))
  · have d7 : D.card = 7 := by omega
    rw [d7] at s1 s2 h
    exact no_seven hx hG hN hU (by omega) h30 (s0 ▸ hB) s1 s2

end

/-- **At most six further starting rays, all interior** (math-model 034b). -/
theorem six : SixTheorem := by
  intro V _ x H T hx hH hT hn B hB
  obtain ⟨b, -⟩ := Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)
  have : Nonempty V := ⟨b⟩
  obtain ⟨D, h1, h2, h3⟩ := six_graph (position hx) (hT.rich.mono hH) (noSquare hx) (uncol_mono hT hH) hn hB
  exact ⟨D, h1, fun v hv => (interior_iff hB).1 (h2 v hv), h3⟩

/-- All right angles and all bases, every ray needed. -/
theorem six_critical {V : Type} [Fintype V] (x : V → E) (hx : BowTies.IsRays x)
    (h : Critical (orthGraph x)) (hn : Fintype.card V ≤ 30) (B : Finset V)
    (hB : (orthGraph x).IsNClique 3 B) : ∃ D : Finset V, D.card ≤ 6 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v :=
  six x _ _ hx le_rfl (listed_of_critical h) hn B hB

/-- A Kochen-Specker system with the smallest number of rays. -/
theorem six_smallest {V : Type} [Fintype V] (x : V → E) (h : IsSmallestKS x)
    (hn : Fintype.card V ≤ 30) (B : Finset V) (hB : (orthGraph x).IsNClique 3 B) :
    ∃ D : Finset V, D.card ≤ 6 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v :=
  six_critical x ⟨h.ks.ne_zero, h.ks.not_parallel⟩ h.critical hn B hB

end SixStarts
