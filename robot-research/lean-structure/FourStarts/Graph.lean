import FourStarts.Charge
import FourStarts.Count

/-!
# Five greedy steps are impossible (math-model 034f)

`no_area`: the areas exclude the counts.  `no_five`: five greedy steps never lead to 29 or 30 vertices with eleven
triangles.  Both facts about small graphs are hypotheses here (`AllFacts`, `SmallFacts`); `Table.lean` proves them.
-/

namespace FourStarts

open Classical TriangleRules NoFourfold SevenStarts SixStarts FiveStarts

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **The areas exclude the counts**: `I` lists the loose bases, `r = |I|`, `M` right angles. -/
lemma no_area {x : V → E} (hx : TakeOver.Position G x) (hN : NoSquare G)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (hcov : ∀ v, Covered (G.cliqueFinset 3) v)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (hT : (G.cliqueFinset 3).card = 11)
    {I : Finset ℕ} {Q : ℕ → Finset V} (hQ : ∀ i ∈ I, Loose G (Q i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) {M : ℕ}
    (hM : pairs G Finset.univ Finset.univ = 2 * M) (h29 : Fintype.card V = 29 → M ≤ 60 + I.card)
    (h30 : Fintype.card V = 30 → M ≤ 62 + I.card ∨ (M ≤ 63 + I.card ∧ ∃ Z : Finset V, 3 ≤ Z.card ∧
      ∀ v ∈ Z, kk (G.cliqueFinset 3) v = 1 ∧ 3 ≤ mm G (G.cliqueFinset 3) v)) : False := by
  have cT : ∀ t ∈ G.cliqueFinset 3, G.IsNClique 3 t := fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  have hL : ∀ v ∈ I.biUnion Q, kk (G.cliqueFinset 3) v = 1 ∧ mm G (G.cliqueFinset 3) v ≤ 1 := fun v hv => by
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 hv
    exact loose_ray hN (hQ i hi) hv
  have cL : (I.biUnion Q).card = 3 * I.card := by
    rw [Finset.card_biUnion hd, Finset.sum_congr rfl fun i hi => (hQ i hi).1.card_eq, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have s := sum_extras hN cT
  obtain ⟨e, he⟩ : ∃ e, 2 * M = e + 66 := ⟨2 * M - 66, by omega⟩
  have he' : pairs G Finset.univ Finset.univ ≤ e + 6 * (G.cliqueFinset 3).card := by omega
  rcases hn with n | n
  · have b := h29 n
    have hw : 3 * (G.cliqueFinset 3).card = Fintype.card V + 4 := by omega
    have a := charge_all hx hN cT hU hcov hw (by omega) he'
    have l := charge_loose hx hN cT hU hcov hw (by omega) he' hL
    obtain ⟨k1, k2, -⟩ := sum_kk cT hcov hw
    have f1 : (ff (sh (G.cliqueFinset 3)).card : ℝ) ≤ 4 := by
      exact_mod_cast (ff_mono 4 (by norm_num) _ (by omega) : ff (sh (G.cliqueFinset 3)).card ≤ 4)
    rw [cL, hT] at l
    have b' : (e:ℝ) ≤ 54 + 2 * I.card := by exact_mod_cast (by omega : e ≤ 54 + 2 * I.card)
    rcases Nat.eq_zero_or_pos I.card with r | r
    · rw [r, Nat.cast_zero] at b'; norm_num [ff] at a; linarith
    · have r' : (1:ℝ) ≤ I.card := by exact_mod_cast r
      push_cast at l; linarith
  · have hw : 3 * (G.cliqueFinset 3).card = Fintype.card V + 3 := by omega
    obtain ⟨k1, k2, -⟩ := sum_kk cT hcov hw
    have f1 : (ff (sh (G.cliqueFinset 3)).card : ℝ) ≤ 3 := by
      exact_mod_cast (ff_mono 3 (by norm_num) _ (by omega) : ff (sh (G.cliqueFinset 3)).card ≤ 3)
    rcases h30 n with b | ⟨b, Z, z3, hZ⟩
    · have b' : (e:ℝ) ≤ 58 + 2 * I.card := by exact_mod_cast (by omega : e ≤ 58 + 2 * I.card)
      rcases Nat.eq_zero_or_pos I.card with r | r
      · have a := charge_three hx hN hU hcov hw he' (Z := ∅) (by simp)
        rw [r, Nat.cast_zero] at b'; norm_num at a; linarith
      · have l := charge_loose hx hN cT hU hcov hw (by omega) he' hL
        rw [cL, hT] at l
        have r' : (1:ℝ) ≤ I.card := by exact_mod_cast r
        push_cast at l; linarith
    · have b' : (e:ℝ) ≤ 60 + 2 * I.card := by exact_mod_cast (by omega : e ≤ 60 + 2 * I.card)
      have z3' : (3:ℝ) ≤ Z.card := by exact_mod_cast z3
      rcases Nat.eq_zero_or_pos I.card with r | r
      · have a := charge_three hx hN hU hcov hw he' hZ
        rw [r, Nat.cast_zero] at b'; norm_num at a; linarith
      · have l := charge_loose' hx hN cT hU hcov hw (by omega) he' hL hZ
        rw [cL, hT] at l
        have r' : (1:ℝ) ≤ I.card := by exact_mod_cast r
        push_cast at l; linarith

omit [Fintype V] in
lemma rows_spec {D e : ℕ} {p : ℕ × ℕ} (h : p ∈ rows D e) :
    (D = 12 ∧ (e = 19 ∨ e = 20 ∨ e = 21 ∧ (p = (4, 3) ∨ p = (5, 1) ∨ p = (6, 0)))) ∨
    (D = 13 ∧ (e = 22 ∨ e = 23 ∧ (p = (3, 4) ∨ p = (5, 1) ∨ p = (6, 0)) ∨ e = 24 ∧ (p = (4, 4) ∨ p = (6, 1)))) ∨
    (D = 14 ∧ (e = 25 ∧ (p = (2, 8) ∨ p = (3, 5) ∨ p = (4, 3) ∨ p = (5, 1) ∨ p = (6, 0)) ∨
      e = 26 ∧ (p = (5, 3) ∨ p = (6, 1) ∨ p = (7, 0)) ∨ e = 27 ∧ p = (6, 2))) ∨
    (D = 15 ∧ (e = 28 ∧ (p = (4, 4) ∨ p = (5, 2) ∨ p = (6, 0)) ∨ e = 29 ∧ (p = (6, 2) ∨ p = (7, 0)) ∨
      e = 30 ∧ p = (8, 0))) := by
  unfold rows at h
  split at h <;> simp at h ⊢ <;> exact h

/-- The table for one block. -/
lemma big (hF : AllFacts) (hN : NoSquare G) {S S' : Finset V} (hS : Closed G S) {e : ℕ}
    (he : pairs G (S' \ S) (S' \ S) = 2 * e) :
    Big (S' \ S).card e (new3 G S S').card (new2 G S S').card (hole G S S').card := by
  have f := fun h => le_ff hN (W := S' \ S) h
  have u2 := hole_two hN hS (S' := S')
  have u3 := hole_three hN hS (S' := S')
  have sc := sumcc_eq hN hS (S' := S')
  have key : ∀ (h : (S' \ S).card = 12 ∧ 19 ≤ e ∨ (S' \ S).card = 13 ∧ 22 ≤ e ∨ (S' \ S).card = 14 ∧ 25 ≤ e ∨
      (S' \ S).card = 15 ∧ 28 ≤ e), Facts G (S' \ S) := fun h => hF hN (by omega)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := f (by omega); rw [h] at this; simp only [ff] at this; omega
  · have := f (by omega); rw [h] at this; simp only [ff] at this; omega
  · by_cases c : 19 ≤ e
    · obtain ⟨p, hp, h1, h2⟩ := (key (Or.inl ⟨h, c⟩)).row e he
      rcases rows_spec hp with h' | h' | h' | h' <;> obtain ⟨h0, h'⟩ := h' <;> try omega
      rcases h' with r | r | ⟨r, rfl | rfl | rfl⟩ <;> (try simp only at h1 h2) <;> omega
    · omega
  · by_cases c : 22 ≤ e
    · have F := key (Or.inr (Or.inl ⟨h, c⟩))
      obtain ⟨p, hp, h1, h2⟩ := F.row e he
      have ap : (e = 23 ∧ ((new3 G S S').card < 4 ∧ (lone G (S' \ S)).card < 6) ∨ e = 24 ∧ (new3 G S S').card < 6) →
          (lone G (S' \ S)).card ≤ (new2 G S S').card + (hole G S S').card :=
        fun hh => u3 (F.apart h (by omega))
      rcases rows_spec hp with h' | h' | h' | h' <;> obtain ⟨h0, h'⟩ := h' <;> try omega
      rcases h' with r | ⟨r, rfl | rfl | rfl⟩ | ⟨r, rfl | rfl⟩ <;> (try simp only at h1 h2) <;> omega
    · omega
  · by_cases c : 25 ≤ e
    · obtain ⟨p, hp, h1, h2⟩ := (key (Or.inr (Or.inr (Or.inl ⟨h, c⟩)))).row e he
      rcases rows_spec hp with h' | h' | h' | h' <;> obtain ⟨h0, h'⟩ := h' <;> try omega
      rcases h' with ⟨r, rfl | rfl | rfl | rfl | rfl⟩ | ⟨r, rfl | rfl | rfl⟩ | ⟨r, rfl⟩ <;> (try simp only at h1 h2) <;> omega
    · omega
  · by_cases c : 28 ≤ e
    · obtain ⟨p, hp, h1, h2⟩ := (key (Or.inr (Or.inr (Or.inr ⟨h, c⟩)))).row e he
      rcases rows_spec hp with h' | h' | h' | h' <;> obtain ⟨h0, h'⟩ := h' <;> try omega
      rcases h' with ⟨r, rfl | rfl | rfl⟩ | ⟨r, rfl | rfl⟩ | ⟨r, rfl⟩ <;> (try simp only at h1 h2) <;> omega
    · omega

/-- The first block with at most nine vertices: at most `|D| - 2` contacts, or at most `|D| - 1` edges inside. -/
lemma first_start (hN : NoSquare G) {S S' : Finset V} (hB : G.IsNClique 3 S) (h3 : 3 ≤ (S' \ S).card)
    (h9 : (S' \ S).card ≤ 9) (hv : ∃ v ∈ S' \ S, ∀ s ∈ S, ¬G.Adj v s) :
    pairs G (S' \ S) S + 2 ≤ (S' \ S).card ∨ pairs G (S' \ S) (S' \ S) + 2 ≤ 2 * (S' \ S).card :=
  (start_block hN hB h3 h9 hv).1

/-- **Five greedy steps never lead to 29 or 30 vertices with eleven triangles.** -/
theorem no_five (hF : AllFacts) (hF' : SmallFacts) {x : V → E} (hx : TakeOver.Position G x) (hG : Rich G)
    (hN : NoSquare G) (hU : GraphUncolourable G (G.cliqueFinset 3))
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (hT : (G.cliqueFinset 3).card = 11)
    {S : ℕ → Finset V} (hB : G.IsNClique 3 (S 0)) (hSk : S 5 = Finset.univ)
    (hs : ∀ i < 5, GStep G (S i) (S (i + 1))) : False := by
  have hcov : ∀ v, Covered (G.cliqueFinset 3) v := fun v => by
    obtain ⟨a, b, va, vb, ab⟩ := hG.in_triangle v
    exact ⟨{v, a, b}, tri_of_adj va vb ab, by simp⟩
  let D : ℕ → Finset V := fun i => S (i + 1) \ S i
  choose e he using fun i => pairs_two (G := G) (D i)
  let d : ℕ → ℕ := fun i => (D i).card
  let g : ℕ → ℕ := fun i => pairs G (D i) (S i)
  let q : ℕ → ℕ := fun i => (bare G (S i) (D i)).card
  let a : ℕ → ℕ := fun i => (new3 G (S i) (S (i + 1))).card
  let b : ℕ → ℕ := fun i => (new2 G (S i) (S (i + 1))).card
  let h : ℕ → ℕ := fun i => (hole G (S i) (S (i + 1))).card
  have in0 : inside G (S 0) = {S 0} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_inside.2 ⟨hB, subset_rfl⟩, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := mem_inside.1 ht
    exact Finset.eq_of_subset_of_card_le h2 (by rw [h1.card_eq, hB.card_eq])
  have un0 : (unc G (S 0)).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    exact h2 (S 0) (by rw [in0]; simp) h1
  have p0 : pairs G (S 0) (S 0) = 6 := by
    have h : ∀ v ∈ S 0, dg G (S 0) v = 2 := fun v hv => by
      have : (S 0).filter (G.Adj v) = (S 0).erase v := by
        ext u; rw [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2.ne', h1⟩, fun ⟨h1, h2⟩ => ⟨h2, hB.isClique hv h2 h1.symm⟩⟩
      unfold dg; rw [this, Finset.card_erase_of_mem hv, hB.card_eq]
    rw [pairs_dg, Finset.sum_congr rfl h, Finset.sum_const, hB.card_eq]; rfl
  have sums : ∀ l ≤ 5, (S l).card = 3 + ∑ i ∈ Finset.range l, d i ∧
      (inside G (S l)).card = 1 + ∑ i ∈ Finset.range l, (a i + b i) ∧
      pairs G (S l) (S l) = 6 + 2 * ∑ i ∈ Finset.range l, (e i + g i) ∧
      ∑ i ∈ Finset.range l, h i ≤ (unc G (S l)).card + ∑ i ∈ Finset.range l, b i := by
    intro l
    induction l with
    | zero => intro _; simp [hB.card_eq, in0, p0]
    | succ l ih =>
      intro hl
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      have st := hs l (by omega)
      simp only [Finset.sum_range_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := Finset.card_sdiff_of_subset st.sub
        have := Finset.card_le_card st.sub
        show _ = 3 + (_ + (S (l + 1) \ S l).card); omega
      · have sub : inside G (S l) ⊆ inside G (S (l + 1)) := fun q hq =>
          mem_inside.2 ⟨(mem_inside.1 hq).1, (mem_inside.1 hq).2.trans st.sub⟩
        have := Finset.card_sdiff_of_subset sub
        have := Finset.card_le_card sub
        have c := new_card (G := G) (S := S l) (S' := S (l + 1))
        change _ = (inside G (S (l + 1)) \ inside G (S l)).card at c
        show _ = 1 + (_ + ((new3 G (S l) (S (l + 1))).card + (new2 G (S l) (S (l + 1))).card)); omega
      · have h1 := pairs_grow (G := G) st.sub
        have h2 := he l
        change pairs G (S (l + 1) \ S l) (S (l + 1) \ S l) = _ at h2
        show _ = 6 + 2 * (_ + (e l + pairs G (S (l + 1) \ S l) (S l)))
        omega
      · have := unc_step st.closed st.sub
        show _ + (hole G (S l) (S (l + 1))).card ≤ _ + (_ + (new2 G (S l) (S (l + 1))).card)
        omega
  obtain ⟨n1, n2, n3, n4⟩ := sums 5 le_rfl
  have hi : inside G Finset.univ = G.cliqueFinset 3 := by
    unfold inside; exact Finset.filter_true_of_mem fun t _ => Finset.subset_univ t
  rw [hSk, Finset.card_univ] at n1
  rw [hSk, hi, hT] at n2
  rw [hSk] at n3
  have un5 : (unc G (S 5)).card = 0 := by
    refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
    obtain ⟨t, ht, vt⟩ := hcov v
    exact (Finset.mem_filter.1 hv).2 t (by rw [hSk, hi]; exact ht) vt
  have mono : ∀ b ≤ 5, ∀ a ≤ b, S a ⊆ S b := by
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
  have ex : ∃ P, OnB G (S P) := ⟨5, fun v hv => absurd (hSk ▸ Finset.mem_univ v) hv⟩
  obtain ⟨P, hP, hmin⟩ : ∃ P, OnB G (S P) ∧ ∀ i < P, ¬OnB G (S i) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  have P1 : 1 ≤ P := by
    by_contra hc
    obtain rfl : P = 0 := by omega
    exact start hP
  have last : ∀ i < 5, P ≤ i → OnB G (S i) := fun i hi h => onB_mono (mono i hi.le P h) hP
  have d3 : ∀ i < 5, 3 ≤ d i := fun i hi => by
    show 3 ≤ (S (i + 1) \ S i).card
    rw [Finset.card_sdiff_of_subset (hs i hi).sub]; have := (hs i hi).three; omega
  have two : ∀ i < 5, P ≤ i → ∀ v ∈ S (i + 1) \ S i, 2 ≤ dg G (S (i + 1) \ S i) v := fun i hi h v hv =>
    last_degree hG (hs i hi).closed (hs i hi).closed' (hs i hi).sub (last i hi h) hv
  have bp : ∀ i < 5, g i + q i = d i := fun i hi =>
    bare_pairs (D := S (i + 1) \ S i) (hs i hi).closed Finset.sdiff_disjoint
  have ed : ∀ i < 5, 3 * a i + b i ≤ e i := fun i hi => by
    have h1 := new_edges hN (hs i hi).closed (S' := S (i + 1))
    have h2 := he i
    change pairs G (S (i + 1) \ S i) (S (i + 1) \ S i) = _ at h2
    show 3 * (new3 G (S i) (S (i + 1))).card + (new2 G (S i) (S (i + 1))).card ≤ _
    omega
  have H : ∀ i < 5, Nums (i = 0) (P ≤ i) (d i) (e i) (g i) (q i) (a i) (b i) (h i) := by
    intro i hi
    have st := hs i hi
    have c := st.closed
    have hei : pairs G (S (i + 1) \ S i) (S (i + 1) \ S i) = 2 * e i := he i
    have sc := sumcc_eq hN c (S' := S (i + 1))
    have nc := new_card (G := G) (S := S i) (S' := S (i + 1))
    have sf := hF' hN (W := S (i + 1) \ S i)
    have off : ¬P ≤ i → 1 ≤ q i := fun hh => by
      obtain ⟨v, hv, h0⟩ := st.off (hmin i (by omega))
      exact Finset.card_pos.2 ⟨v, mem_bare.2 ⟨hv, h0⟩⟩
    have clq : d i = 3 → P ≤ i → G.IsNClique 3 (S (i + 1) \ S i) := fun i3 Pi => by
      refine clique_of_pairs i3 ?_
      have : ∑ v ∈ S (i + 1) \ S i, 2 ≤ ∑ v ∈ S (i + 1) \ S i, dg G (S (i + 1) \ S i) v :=
        Finset.sum_le_sum (two i hi Pi)
      rw [Finset.sum_const, smul_eq_mul, show (S (i + 1) \ S i).card = 3 from i3] at this
      rw [pairs_dg]; omega
    have small : d i ≤ 9 → a i + b i + 2 ≤ d i ∧ e i ≤ ff (d i) := fun h9 => by
      have h1 := (new_le hN c (d3 i hi) h9).1
      have h2 := le_ff hN (W := S (i + 1) \ S i) (h9.trans (by norm_num))
      refine ⟨?_, ?_⟩
      · show (new3 G (S i) (S (i + 1))).card + (new2 G (S i) (S (i + 1))).card + 2 ≤ (S (i + 1) \ S i).card
        omega
      · show _ ≤ ff (S (i + 1) \ S i).card
        omega
    have loose : d i = 3 → P ≤ i → a i = 1 := fun i3 Pi => by
      have cl := clq i3 Pi
      have h1 : S (i + 1) \ S i ∈ new3 G (S i) (S (i + 1)) := by
        obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [cl.card_eq]; norm_num : 0 < (S (i + 1) \ S i).card)
        refine Finset.mem_filter.2 ⟨new_of (mem_inside.2 ⟨cl, Finset.sdiff_subset⟩) hv (Finset.mem_sdiff.1 hv).2, ?_⟩
        rw [Finset.inter_self, cl.card_eq]; norm_num
      have h2 : 1 ≤ a i := Finset.card_pos.2 ⟨_, h1⟩
      have := small (by omega); omega
    refine ⟨d3 i hi, bp i hi, off, fun Pi => ⟨?_, ?_, ?_⟩, ed i hi, ?_, ?_, small, fun i3 => ?_, loose,
      fun h4 h' => ?_, fun h5 h' => ?_, fun i0 h9 => ?_, fun i0 => ?_⟩
    · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
      obtain ⟨h1, h2⟩ := mem_bare.1 hv
      obtain ⟨s, hs, vs⟩ := last i hi Pi v (Finset.mem_sdiff.1 h1).2
      exact h2 s hs vs
    · exact hole_last hG st.closed' st.sub (last i hi Pi)
    · exact no_four hN (two i hi Pi)
    · have m := matched hN c (S' := S (i + 1))
      have dj : Disjoint ((new2 G (S i) (S (i + 1))).biUnion fun t => t ∩ (S (i + 1) \ S i))
          (bare G (S i) (S (i + 1) \ S i)) := Finset.disjoint_left.2 fun v hv hv' => by
        obtain ⟨-, w, hw⟩ := matched_mem hv
        obtain ⟨z, zS, vz, -⟩ := hw.2.2.2
        exact (mem_bare.1 hv').2 z zS vz
      have h1 := Finset.card_le_card (Finset.union_subset (fun v hv => (matched_mem hv).1) (fun v hv => (mem_bare.1 hv).1) :
        ((new2 G (S i) (S (i + 1))).biUnion fun t => t ∩ (S (i + 1) \ S i)) ∪ bare G (S i) (S (i + 1) \ S i) ⊆
          S (i + 1) \ S i)
      rw [Finset.card_union_of_disjoint dj, ← m] at h1
      have h2 := bp i hi
      change g i + (bare G (S i) (S (i + 1) \ S i)).card = (S (i + 1) \ S i).card at h2
      show 2 * (new2 G (S i) (S (i + 1))).card ≤ g i
      omega
    · exact hole_one
    · by_cases Pi : P ≤ i
      · have := loose i3 Pi; have := small (by omega); omega
      · have h1 : (S (i + 1)).card = (S i).card + 3 := by
          have h1 : (S (i + 1) \ S i).card = 3 := i3
          rw [Finset.card_sdiff_of_subset st.sub] at h1; have := st.three; omega
        have h2 := Finset.card_pos.2 (st.base (hmin i (by omega)) h1)
        have := small (by omega)
        change (new2 G (S i) (S (i + 1))).card + (new3 G (S i) (S (i + 1))).card = _ at nc
        change (new3 G (S i) (S (i + 1))).card + (new2 G (S i) (S (i + 1))).card + 2 ≤ d i ∧ _ at this
        show (new3 G (S i) (S (i + 1))).card + (new2 G (S i) (S (i + 1))).card = 1
        omega
    · have := sf.1 h4 (by omega)
      show 1 ≤ (new3 G (S i) (S (i + 1))).card; omega
    · have := sf.2 h5 (by omega)
      show 2 ≤ (new3 G (S i) (S (i + 1))).card; omega
    · subst i0
      have := first_start hN hB (d3 0 hi) h9 (st.off start)
      rcases this with h | h
      · exact Or.inl h
      · right; change _ ≤ 2 * d 0 at h; omega
    · subst i0
      have p := fun hh => plane hN hB (D := S (0 + 1) \ S 0) Finset.sdiff_disjoint hh
      change (q 0 ≤ 12 → _ ≤ d 0 + 5 * q 0 + 2 * ff (q 0)) at p
      rw [hei] at p
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      · have := p (by omega)
        rw [h] at this; simp only [ff] at this; omega
  have late' : ∀ i < 5, (∀ l < i, l < P → d l = 3) → q i ≤ 1 → 2 * e i ≤ 3 * d i + 5 * q i := by
    intro i hi hl h1
    have := late hN hB (fun l h => hs l (by omega)) (fun b hb a ha => mono b (by omega) a ha) (fun l h hb => ?_) h1
    · change pairs G (D i) (D i) ≤ 3 * d i + 5 * q i at this
      have := he i; omega
    · have e : (S (l + 1) \ S l).card = 3 := hl l h (by
        by_contra hc; exact hb (last l (by omega) (by omega)))
      rw [Finset.card_sdiff_of_subset (hs l (by omega)).sub] at e
      have := (hs l (by omega)).three
      omega
  set I := (Finset.range 5).filter fun i => P ≤ i ∧ d i = 3 with hI
  have memI : ∀ i ∈ I, i < 5 ∧ P ≤ i ∧ d i = 3 := fun i hi => by simpa [hI] using hi
  obtain ⟨c29, c30⟩ := count P1 H (fun i hi => big hF hN (hs i hi).closed (he i)) hn n1.symm (by omega) (by omega)
    late' rfl (r := I.card) (by rw [hI, Finset.card_filter])
  have loose : ∀ i ∈ I, Loose G (S (i + 1) \ S i) := fun i hi => by
    obtain ⟨ik, Pi, i3⟩ := memI i hi
    have st := hs i ik
    refine last_loose st.closed st.closed' st.sub (last i ik Pi) (clique_of_pairs i3 ?_)
    have : ∑ v ∈ S (i + 1) \ S i, 2 ≤ ∑ v ∈ S (i + 1) \ S i, dg G (S (i + 1) \ S i) v :=
      Finset.sum_le_sum (two i ik Pi)
    rw [Finset.sum_const, smul_eq_mul, show (S (i + 1) \ S i).card = 3 from i3] at this
    rw [pairs_dg]; omega
  have dis : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → Disjoint (S (i + 1) \ S i) (S (l + 1) \ S l) := by
    have key : ∀ i ∈ I, ∀ l ∈ I, i < l → Disjoint (S (i + 1) \ S i) (S (l + 1) \ S l) := fun i _ l hl hil =>
      (Finset.disjoint_sdiff).mono_left (Finset.sdiff_subset.trans (mono l (memI l hl).1.le (i + 1) hil))
    intro i hi l hl hil
    rcases lt_or_gt_of_ne hil with h | h
    · exact key i hi l hl h
    · exact (key l hl i hi h).symm
  refine no_area hx hN hU hcov hn hT loose dis (M := 3 + ∑ i ∈ Finset.range 5, (e i + g i)) (by omega) c29
    fun h30 => ?_
  rcases c30 h30 with h | ⟨h, i, hi, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have hw : 3 * (G.cliqueFinset 3).card = Fintype.card V + 3 := by omega
    have hei : pairs G (S (i + 1) \ S i) (S (i + 1) \ S i) = 2 * e i := he i
    rcases h' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have F := hF hN (W := S (i + 1) \ S i) (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))
      obtain ⟨Z, z1, z2⟩ := many hN (hs i hi).closed hcov hw (c := 3) (F.fourteen h1 (by omega))
      change 3 ≤ Z.card + q i at z1
      exact ⟨Z, by omega, z2⟩
    · have F := hF hN (W := S (i + 1) \ S i) (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩)))
      obtain ⟨Z, z1, z2⟩ := many hN (hs i hi).closed hcov hw (c := 6) (F.fifteen h1 (by omega))
      change 6 ≤ Z.card + q i at z1
      exact ⟨Z, by omega, z2⟩

/-- **The theorem for the graph**, with the two facts about small graphs as hypotheses. -/
theorem four_graph_of (hF : AllFacts) (hF' : SmallFacts) {x : V → E} (hx : TakeOver.Position G x) (hG : Rich G)
    (hN : NoSquare G) (hU : GraphUncolourable G (G.cliqueFinset 3))
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (hT : (G.cliqueFinset 3).card = 11) {B : Finset V}
    (hB : G.IsNClique 3 B) : ∃ D : Finset V, D.card ≤ 4 ∧ (∀ v ∈ D, Interior G B v) ∧
      ∀ v, Built G (B ∪ D : Set V) v := by
  obtain ⟨D, h1, h2, S, s0, s1, s2⟩ := FiveStarts.run hG hN hB
  refine ⟨D, ?_, h1, h2⟩
  by_contra h5
  by_cases h6 : 6 ≤ D.card
  · exact no_six hx hG hN hU (by omega) (Or.inr (by omega)) h6 (s0 ▸ hB) s1 s2
  · have e : D.card = 5 := by omega
    rw [e] at s1 s2
    exact no_five hF hF' hx hG hN hU hn hT (s0 ▸ hB) s1 s2

end

end FourStarts
