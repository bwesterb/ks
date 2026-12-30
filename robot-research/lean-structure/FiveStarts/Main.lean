import FiveStarts.Steps
import FiveStarts.Statement

/-!
# Five starting rays through twelve bases (math-model 034e): the theorem

`no_count`: the areas exclude the counts.  `no_six`: six or more greedy steps are impossible.
`five`: the theorem.  `five_small`: at most 26 rays, any number of bases.
-/

open scoped InnerProductSpace

namespace FiveStarts

open Classical TriangleRules NoFourfold SevenStarts SixStarts

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **The areas exclude the counts**: `I` lists loose bases (three rays of degree three), `r = |I|`; at most
`3n - 31 + r` right angles, for 30 rays at most `58 + r`. -/
lemma no_count {x : V → E} (hx : TakeOver.Position G x) (hN : NoSquare G)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (hcov : ∀ v, Covered (G.cliqueFinset 3) v)
    (h21 : 21 ≤ Fintype.card V) (h30 : Fintype.card V ≤ 30) (hT : (G.cliqueFinset 3).card ≤ 12)
    (hT' : Fintype.card V ≤ 26 → (G.cliqueFinset 3).card + 14 ≤ Fintype.card V)
    {I : Finset ℕ} {Q : ℕ → Finset V} (hQ : ∀ i ∈ I, Loose G (Q i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j))
    (hM : pairs G Finset.univ Finset.univ + 62 ≤ 6 * Fintype.card V + 2 * I.card)
    (hM' : Fintype.card V = 30 → pairs G Finset.univ Finset.univ ≤ 116 + 2 * I.card) : False := by
  have cT : ∀ t ∈ G.cliqueFinset 3, G.IsNClique 3 t := fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  have k : Fintype.card V ≤ 3 * (G.cliqueFinset 3).card := by
    rw [← SevenStarts.sum_through cT, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v _ => FlatBudget.covered_iff.1 (hcov v)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le k
  have w10 : w ≤ 10 := by omega
  have s := sum_extras hN cT
  have hL : ∀ v ∈ I.biUnion Q, kk (G.cliqueFinset 3) v = 1 ∧ mm G (G.cliqueFinset 3) v ≤ 1 := fun v hv => by
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 hv
    exact loose_ray hN (hQ i hi) hv
  have cL : (I.biUnion Q).card = 3 * I.card := by
    rw [Finset.card_biUnion hd, Finset.sum_congr rfl fun i hi => (hQ i hi).1.card_eq, Finset.sum_const,
      smul_eq_mul, mul_comm]
  obtain ⟨k1, k2, -⟩ := sum_kk cT hcov hw
  set e := pairs G Finset.univ Finset.univ - 6 * (G.cliqueFinset 3).card with he
  have he' : pairs G Finset.univ Finset.univ ≤ e + 6 * (G.cliqueFinset 3).card := by omega
  have a := charge_all hx hN cT hU hcov hw (by omega) he'
  have l := charge_loose hx hN cT hU hcov hw (by omega) he' hL
  have f1 : ff (sh (G.cliqueFinset 3)).card ≤ ff w := ff_mono w (by omega) _ (by omega)
  have f1' : (ff (sh (G.cliqueFinset 3)).card : ℝ) ≤ ff w := by exact_mod_cast f1
  -- the last case
  have flat : (G.cliqueFinset 3).card = 12 → I.card = 2 → w = 6 ∧ e ≤ 48 ∨ w = 7 ∧ e ≤ 44 → False := by
    intro hT12 hr hw67
    by_cases h2 : ∀ v, kk (G.cliqueFinset 3) v ≤ 2
    · have c := charge_flat hx hN cT hU hcov hw (by omega) he' hL h2
      rw [cL, hT12, hr] at c
      rcases hw67 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · have h' : (e:ℝ) ≤ 48 := by exact_mod_cast h
        norm_num [ff] at c; linarith
      · have h' : (e:ℝ) ≤ 44 := by exact_mod_cast h
        norm_num [ff] at c; linarith
    · push Not at h2
      obtain ⟨v, hv⟩ := h2
      have s1 : (sh (G.cliqueFinset 3)).card + 1 ≤ w := by
        have vs : v ∈ sh (G.cliqueFinset 3) := Finset.mem_filter.2 ⟨Finset.mem_univ _, shared_kk.2 (by omega)⟩
        have : ∑ v ∈ sh (G.cliqueFinset 3), 2 < ∑ v ∈ sh (G.cliqueFinset 3), kk (G.cliqueFinset 3) v :=
          Finset.sum_lt_sum (fun u hu => shared_kk.1 (Finset.mem_filter.1 hu).2) ⟨v, vs, hv⟩
        rw [Finset.sum_const, smul_eq_mul] at this
        omega
      rw [cL, hT12, hr] at l
      push_cast at l
      rcases hw67 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · have h' : (e:ℝ) ≤ 48 := by exact_mod_cast h
        have f : (ff (sh (G.cliqueFinset 3)).card : ℝ) ≤ 6 := by
          exact_mod_cast (ff_mono 5 (by norm_num) _ (by omega) : ff (sh (G.cliqueFinset 3)).card ≤ 6)
        linarith
      · have h' : (e:ℝ) ≤ 44 := by exact_mod_cast h
        have f : (ff (sh (G.cliqueFinset 3)).card : ℝ) ≤ 7 := by
          exact_mod_cast (ff_mono 6 (by norm_num) _ (by omega) : ff (sh (G.cliqueFinset 3)).card ≤ 7)
        linarith
  rw [cL] at l
  generalize (ff (sh (G.cliqueFinset 3)).card : ℝ) = z at *
  have six : 6 * (G.cliqueFinset 3).card ≤ pairs G Finset.univ Finset.univ := by omega
  clear hL cL k1 k2 f1 hQ hd s hU hcov cT hx hN
  clear_value e
  generalize pairs G Finset.univ Finset.univ = M at *
  generalize (G.cliqueFinset 3).card = T at *
  generalize Fintype.card V = n at *
  generalize I.card = r at *
  by_cases h12 : T = 12 ∧ 29 ≤ n
  · obtain ⟨rfl, h29⟩ := h12
    have hw67 : w = 6 ∧ e ≤ 44 + 2 * r ∨ w = 7 ∧ e ≤ 40 + 2 * r := by omega
    rcases Nat.lt_trichotomy r 2 with h | h | h
    · have h' : (r:ℝ) ≤ 1 := by exact_mod_cast (by omega : r ≤ 1)
      rcases hw67 with ⟨rfl, b⟩ | ⟨rfl, b⟩
      · have b' : (e:ℝ) ≤ 44 + 2 * r := by exact_mod_cast b
        norm_num [ff] at a; linarith
      · have b' : (e:ℝ) ≤ 40 + 2 * r := by exact_mod_cast b
        norm_num [ff] at a; linarith
    · exact flat rfl h (by omega)
    · have h' : (3:ℝ) ≤ r := by exact_mod_cast h
      push_cast at l
      rcases hw67 with ⟨rfl, b⟩ | ⟨rfl, b⟩
      · have b' : (e:ℝ) ≤ 44 + 2 * r := by exact_mod_cast b
        norm_num [ff] at f1'; linarith
      · have b' : (e:ℝ) ≤ 40 + 2 * r := by exact_mod_cast b
        norm_num [ff] at f1'; linarith
  · have hw' : 3 * (T:ℝ) = n + w := by exact_mod_cast hw
    have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
    have b : (e:ℝ) + 6 * T + 62 ≤ 6 * n + 2 * r ∧ (n = 30 → (e:ℝ) + 6 * T ≤ 116 + 2 * r) := by
      refine ⟨by exact_mod_cast (by omega : e + 6 * T + 62 ≤ 6 * n + 2 * r), fun h => ?_⟩
      exact_mod_cast (by omega : e + 6 * T ≤ 116 + 2 * r)
    obtain ⟨b, b2⟩ := b
    clear flat he he' hM hM' k
    have T7 : 7 ≤ T := by omega
    by_cases n30 : n = 30
    · have b2 := b2 n30
      interval_cases T <;> interval_cases w <;> first
        | omega
        | (norm_num [ff] at a f1' l b2 hw'; linarith)
    · clear b2
      interval_cases T <;> interval_cases w <;> first
        | omega
        | (norm_num [ff] at a f1' l b hw'; linarith)

/-- **Six or more greedy steps never lead to at most 30 rays with at most 12 bases.** -/
theorem no_six {x : V → E} (hx : TakeOver.Position G x) (hG : Rich G) (hN : NoSquare G)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (h30 : Fintype.card V ≤ 30)
    (hT : Fintype.card V ≤ 26 ∨ (G.cliqueFinset 3).card ≤ 12) {k : ℕ} (hk : 6 ≤ k)
    {S : ℕ → Finset V} (hB : G.IsNClique 3 (S 0)) (hSk : S k = Finset.univ)
    (hs : ∀ i < k, GStep G (S i) (S (i + 1))) : False := by
  have hcov : ∀ v, Covered (G.cliqueFinset 3) v := fun v => by
    obtain ⟨a, b, va, vb, ab⟩ := hG.in_triangle v
    exact ⟨{v, a, b}, tri_of_adj va vb ab, by simp⟩
  let d : ℕ → ℕ := fun i => (S (i + 1) \ S i).card
  let t : ℕ → ℕ := fun i => (new G (S i) (S (i + 1))).card
  let h : ℕ → ℕ := fun i => 2 * pairs G (S (i + 1) \ S i) (S i) + pairs G (S (i + 1) \ S i) (S (i + 1) \ S i)
  -- sums
  have sums : ∀ l ≤ k, (S l).card = 3 + ∑ i ∈ Finset.range l, d i ∧
      (inside G (S l)).card = 1 + ∑ i ∈ Finset.range l, t i ∧
      pairs G (S l) (S l) ≤ 6 + ∑ i ∈ Finset.range l, h i := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨by simpa using hB.card_eq, ?_, ?_⟩
      · have b := (budget_zero hB).2 (by rw [hB.card_eq]; norm_num)
        have := b.1; rw [hB.card_eq] at this
        have : 0 < (inside G (S 0)).card := Finset.card_pos.2 ⟨S 0, mem_inside.2 ⟨hB, subset_rfl⟩⟩
        rw [Finset.range_zero, Finset.sum_empty]; omega
      · have := le_ff hN (W := S 0) (by rw [hB.card_eq]; norm_num)
        rw [hB.card_eq] at this; rw [Finset.range_zero, Finset.sum_empty]; exact this
    | succ l ih =>
      intro hl
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have st := hs l (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      refine ⟨?_, ?_, ?_⟩
      · have := Finset.card_sdiff_of_subset st.sub
        have := Finset.card_le_card st.sub
        show _ = 3 + (_ + (S (l + 1) \ S l).card); omega
      · have sub : inside G (S l) ⊆ inside G (S (l + 1)) := fun q hq =>
          mem_inside.2 ⟨(mem_inside.1 hq).1, (mem_inside.1 hq).2.trans st.sub⟩
        have := Finset.card_sdiff_of_subset sub
        have := Finset.card_le_card sub
        show _ = 1 + (_ + (inside G (S (l + 1)) \ inside G (S l)).card); omega
      · have := pairs_grow (G := G) st.sub
        show _ ≤ 6 + (_ + (2 * pairs G (S (l + 1) \ S l) (S l) + pairs G (S (l + 1) \ S l) (S (l + 1) \ S l)))
        omega
  obtain ⟨n1, n2, n3⟩ := sums k le_rfl
  have hi : inside G Finset.univ = G.cliqueFinset 3 := by
    unfold inside; exact Finset.filter_true_of_mem fun t _ => Finset.subset_univ t
  rw [hSk, Finset.card_univ] at n1
  rw [hSk, hi] at n2
  rw [hSk] at n3
  have d3 : ∀ i < k, 3 ≤ d i := fun i hi => by
    show 3 ≤ (S (i + 1) \ S i).card
    rw [Finset.card_sdiff_of_subset (hs i hi).sub]; have := (hs i hi).three; omega
  have dn : ∀ i < k, d i + 3 * k ≤ Fintype.card V := fun i hi => by
    have e := Finset.add_sum_erase (Finset.range k) d (Finset.mem_range.2 hi)
    have : ∑ j ∈ (Finset.range k).erase i, 3 ≤ ∑ j ∈ (Finset.range k).erase i, d j :=
      Finset.sum_le_sum fun j hj => d3 j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, smul_eq_mul] at this
    omega
  have d12 : ∀ i < k, d i ≤ 12 := fun i hi => by have := dn i hi; omega
  have n21 : 21 ≤ Fintype.card V := by have := dn 0 (by omega); have := d3 0 (by omega); omega
  -- the last phase begins at step `P`
  have mono : ∀ b ≤ k, ∀ a ≤ b, S a ⊆ S b := by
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
  have ex : ∃ P, OnB G (S P) := ⟨k, fun v hv => absurd (hSk ▸ Finset.mem_univ v) hv⟩
  obtain ⟨P, hP, hmin⟩ : ∃ P, OnB G (S P) ∧ ∀ i < P, ¬OnB G (S i) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  have P1 : 1 ≤ P := by
    by_contra hc
    obtain rfl : P = 0 := by omega
    exact start hP
  have last : ∀ i < k, P ≤ i → OnB G (S i) := fun i hi h => onB_mono (mono i hi.le P h) hP
  -- the numbers of a step
  have ct := fun i (hi : i < k) => contacts (S' := S (i + 1)) (hs i hi).closed
  have fe := fun i (hi : i < k) => le_ff hN (W := S (i + 1) \ S i) (d12 i hi)
  have two : ∀ i < k, P ≤ i → ∀ v ∈ S (i + 1) \ S i, 2 ≤ dg G (S (i + 1) \ S i) v := fun i hi h v hv =>
    last_degree hG (hs i hi).closed (hs i hi).closed' (hs i hi).sub (last i hi h) hv
  have even : ∀ i, ∃ m, h i = 2 * m := fun i => by
    obtain ⟨q, hq⟩ := pairs_two (G := G) (S (i + 1) \ S i)
    exact ⟨pairs G (S (i + 1) \ S i) (S i) + q, by show 2 * _ + _ = _; rw [hq]; ring⟩
  have off0 := (hs 0 (by omega)).off start
  have ten : 10 ≤ d 0 → h 0 + 6 ≤ 2 * d 0 + 2 * ff (d 0) := fun h10 =>
    first_ten hN hB h10 (d12 0 (by omega)) off0
  have H : Steps P k d h := by
    refine ⟨d3, fun i hi => ?_, fun i hi hiP => ?_, ?_, fun i _ => even i, fun i hi h => no_four hN (two i hi h)⟩
    · have := (ct i hi).1; have := fe i hi
      show 2 * _ + _ ≤ 2 * (S (i + 1) \ S i).card + 2 * ff (S (i + 1) \ S i).card
      omega
    · have := (ct i hi).2 ((hs i hi).off (hmin i hiP)); have := fe i hi
      show 2 * _ + _ + 2 ≤ 2 * (S (i + 1) \ S i).card + 2 * ff (S (i + 1) \ S i).card
      omega
    · by_cases h10 : 10 ≤ d 0
      · have := ten h10; omega
      · have h9 : (S (0 + 1) \ S 0).card ≤ 9 := by change ¬10 ≤ (S (0 + 1) \ S 0).card at h10; omega
        have a := (start_block hN hB (d3 0 (by omega)) h9 off0).1
        have b := (ct 0 (by omega)).2 off0
        have c := fe 0 (by omega)
        have e := (SixStarts.ff_lin (d3 0 (by omega)) h9).1
        change (S (0 + 1) \ S 0).card ≤ ff (S (0 + 1) \ S 0).card at e
        show 2 * _ + _ + 4 ≤ 2 * (S (0 + 1) \ S 0).card + 2 * ff (S (0 + 1) \ S 0).card
        omega
  -- the claim, when the earlier steps are small
  have cl : ∀ i < k, (∀ l < i, l < P → d l = 3) → (bare G (S i) (S (i + 1) \ S i)).card ≤ 1 →
      pairs G (S (i + 1) \ S i) (S (i + 1) \ S i) ≤ 3 * d i + 5 * (bare G (S i) (S (i + 1) \ S i)).card := by
    intro i hi hl h1
    refine late hN hB (fun l h => hs l (by omega)) (fun b hb a ha => mono b (by omega) a ha) (fun l h hb => ?_) h1
    have e : (S (l + 1) \ S l).card = 3 := hl l h (by
      by_contra hc; exact hb (last l (by omega) (by omega)))
    rw [Finset.card_sdiff_of_subset (hs l (by omega)).sub] at e
    have := (hs l (by omega)).three
    omega
  have bp := fun i (hi : i < k) => bare_pairs (D := S (i + 1) \ S i) (hs i hi).closed Finset.sdiff_disjoint
  set I := (Finset.range k).filter fun i => P ≤ i ∧ d i = 3 with hI
  have memI : ∀ i ∈ I, i < k ∧ P ≤ i ∧ d i = 3 := fun i hi => by simpa [hI] using hi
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
  have small : Fintype.card V ≤ 26 → (G.cliqueFinset 3).card + 14 ≤ Fintype.card V := fun h26 => by
    have : ∑ i ∈ Finset.range k, (t i + 2) ≤ ∑ i ∈ Finset.range k, d i :=
      Finset.sum_le_sum fun i hi => by
        have hi := Finset.mem_range.1 hi
        exact (new_le hN (hs i hi).closed (d3 i hi) (by have := dn i hi; show d i ≤ 9; omega)).1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega
  have thirty : Fintype.card V = 30 → pairs G Finset.univ Finset.univ ≤ 116 + 2 * I.card := fun h30 => by
    have := count_thirty H P1 hk (n1.symm.trans h30) ?_ ?_ (I := I) (fun i => by simp [hI])
    · omega
    · intro i hi d12 oth
      by_cases i0 : i = 0
      · subst i0
        have := ten (by omega)
        rw [d12] at this; simp only [ff, ite_true] at this ⊢; omega
      rw [ite_eq_right i0]
      have b := bp i hi
      have f := fe i hi
      have c := cl i hi fun l hl _ => oth l (by omega) (by omega)
      obtain ⟨m, hm⟩ := even i
      change _ = d i at b
      change _ ≤ 2 * ff (d i) at f
      rw [d12] at b f c
      simp only [ff] at f
      change 2 * _ + _ = _ at hm
      show 2 * _ + _ + 0 ≤ 62
      by_cases h1 : (bare G (S i) (S (i + 1) \ S i)).card ≤ 1
      · have := c h1; omega
      · omega
    · intro i hi Pi d10 oth
      have b := bp i hi
      have b0 : (bare G (S i) (S (i + 1) \ S i)).card = 0 := by
        refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
        obtain ⟨h1, h2⟩ := mem_bare.1 hv
        obtain ⟨s, hs, vs⟩ := last i hi Pi v (Finset.mem_sdiff.1 h1).2
        exact h2 s hs vs
      have c := cl i hi (fun l hl hP => oth l hP (by omega)) (by omega)
      change _ = d i at b
      rw [d10] at b c
      show 2 * _ + _ ≤ 50
      omega
  refine no_count hx hN hU hcov n21 h30 ?_ small loose dis ?_ thirty
  · rcases hT with h | h
    · have := small h; omega
    · exact h
  · by_cases e30 : Fintype.card V = 30
    · have := thirty e30; omega
    · have := count H hk n1.symm (fun i hi => by have := dn i hi; omega) (I := I) (fun i => by simp [hI])
      omega

/-- **The theorem for the graph**: `G` in space, `Rich`, without a colouring, at most 30 vertices, and at most 26
or at most 12 triangles. -/
theorem five_graph {x : V → E} (hx : TakeOver.Position G x) (hG : Rich G) (hN : NoSquare G)
    (hU : GraphUncolourable G (G.cliqueFinset 3)) (h30 : Fintype.card V ≤ 30)
    (hT : Fintype.card V ≤ 26 ∨ (G.cliqueFinset 3).card ≤ 12) {B : Finset V}
    (hB : G.IsNClique 3 B) : ∃ D : Finset V, D.card ≤ 5 ∧ (∀ v ∈ D, Interior G B v) ∧
      ∀ v, Built G (B ∪ D : Set V) v := by
  obtain ⟨D, h1, h2, S, s0, s1, s2⟩ := run hG hN hB
  refine ⟨D, ?_, h1, h2⟩
  by_contra h6
  exact no_six hx hG hN hU h30 hT (by omega) (s0 ▸ hB) s1 s2

lemma baseCount_eq (x : V → E) : baseCount x = ((orthGraph x).cliqueFinset 3).card := by
  rw [← Set.ncard_coe_finset]; unfold baseCount; congr 1; ext t
  simp

end

lemma both {V : Type} [Fintype V] (x : V → E) (H : SimpleGraph V) (T : Finset (Finset V))
    (hx : BowTies.IsRays x) (hH : H ≤ orthGraph x) (hT : RayCritical H T) (h30 : Fintype.card V ≤ 30)
    (h : Fintype.card V ≤ 26 ∨ baseCount x ≤ 12) (B : Finset V) (hB : (orthGraph x).IsNClique 3 B) :
    ∃ D : Finset V, D.card ≤ 5 ∧ (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧
      ∀ v, Built (orthGraph x) (B ∪ D : Set V) v := by
  obtain ⟨b, -⟩ := Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)
  have : Nonempty V := ⟨b⟩
  rw [baseCount_eq] at h
  obtain ⟨D, h1, h2, h3⟩ := five_graph (position hx) (hT.rich.mono hH) (noSquare hx) (uncol_mono hT hH) h30 h hB
  exact ⟨D, h1, fun v hv => (interior_iff hB).1 (h2 v hv), h3⟩

/-- **At most five further starting rays, all interior** (math-model 034e). -/
theorem five : FiveTheorem := fun x H T hx hH hT hn h12 B hB => both x H T hx hH hT hn (Or.inr h12) B hB

/-- At most 26 rays, any number of bases. -/
theorem five_small : FiveSmall := fun x H T hx hH hT hn B hB =>
  both x H T hx hH hT (by omega) (Or.inl hn) B hB

/-- All right angles and all bases, every ray needed. -/
theorem five_critical {V : Type} [Fintype V] (x : V → E) (hx : BowTies.IsRays x)
    (h : Critical (orthGraph x)) (hn : Fintype.card V ≤ 30) (h12 : baseCount x ≤ 12) (B : Finset V)
    (hB : (orthGraph x).IsNClique 3 B) : ∃ D : Finset V, D.card ≤ 5 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v :=
  five x _ _ hx le_rfl (listed_of_critical h) hn h12 B hB

/-- A Kochen-Specker system with the smallest number of rays. -/
theorem five_smallest {V : Type} [Fintype V] (x : V → E) (h : IsSmallestKS x)
    (hn : Fintype.card V ≤ 30) (h12 : baseCount x ≤ 12) (B : Finset V) (hB : (orthGraph x).IsNClique 3 B) :
    ∃ D : Finset V, D.card ≤ 5 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v :=
  five_critical x ⟨h.ks.ne_zero, h.ks.not_parallel⟩ h.critical hn h12 B hB

end FiveStarts
