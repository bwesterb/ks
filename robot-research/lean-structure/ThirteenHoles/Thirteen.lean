import ThirteenHoles.Direct
import ThirteenHoles.Contacts
import ThirteenHoles.Rows

/-! # 052f, section 4: the two stages -/

open Classical TriangleRules OddHoles StarBases TwoHoles
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ThirteenHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 5 → V} {x : V → E}

lemma near_card (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) :
    (near G c i).card = (only G c i).card + ((thirds G c i).card + (thirds G c (i + 4)).card) := by
  simp only [Finset.card_eq_sum_ones]; exact sum_near h4 hc i fun _ => 1

/-- All inequalities of sections 1 and 2 for one pentagon that meets every odd hole, with the true numbers of pairs. -/
theorem geometry (hd : HolesDecide (orthGraph x)) (h : IsKS x) (hc : Ring (orthGraph x) c) (tr : Meets (orthGraph x) c) :
    Check.SysF (fun i => r (orthGraph x) (c i)) (fun i => r (orthGraph x) (c (i + 1)) - ee (orthGraph x) c i)
      (fun i => r (orthGraph x) (c (i + 4)) - ee (orthGraph x) c (i + 4)) (fun i => (thirds (orthGraph x) c i).card) (fun i => (only (orthGraph x) c i).card)
      (fun i => (prs (orthGraph x) c i).card) (tt x c) (Kp x c) (Km x c) := by
  have h4 := noFourCycle (ks_rays h)
  have T := three hd h hc tr
  have aa : ∀ i, r (orthGraph x) (c (i + 1)) - ee (orthGraph x) c i = TwoHoles.away (orthGraph x) (c (i + 1)) (c i) := fun i => by have := away_next hc i; omega
  have aa' : ∀ i, r (orthGraph x) (c (i + 4)) - ee (orthGraph x) c (i + 4) = TwoHoles.away (orthGraph x) (c (i + 4)) (c i) := fun i => by have := away_prev hc i; omega
  simp only [aa, aa']
  have nc : ∀ i, ((TwoHoles.away (orthGraph x) (c (i + 1)) (c i) + TwoHoles.away (orthGraph x) (c (i + 4)) (c i) + (thirds (orthGraph x) c i).card +
      (thirds (orthGraph x) c (i + 4)).card + (only (orthGraph x) c i).card : ℕ) : ℝ) =
      TwoHoles.away (orthGraph x) (c (i + 1)) (c i) + TwoHoles.away (orthGraph x) (c (i + 4)) (c i) + (near (orthGraph x) c i).card := fun i => by
    rw [near_card h4 hc]; push_cast; ring
  refine ⟨tt_nonneg, fun i => (tt_lt h hc i).le, four_eq h hc, fun i => ?_, Kp_pairs h hc, Km_pairs h hc, fun i => (T i).2.2, fun i hj => ?_, fun i hj => ?_, fun i => ?_⟩
  · have p := (T (i + 4)).1
    have m := (T (i + 1)).2.1
    rw [(TwoHoles.ix i).2.2.2.2.2.2.2.2.2.2.2.2.1] at p
    rw [(TwoHoles.ix i).2.2.2.1] at m
    exact ⟨p, m⟩
  · rw [nc]; exact one_dir' hd h hc tr i (by omega)
  · rw [nc]; exact one_dir hd h hc tr i (by omega)
  · refine (both_pairs h hc i).trans (le_of_eq ?_)
    unfold TwoHoles.kap bb; push_cast; ring

/-- The numbers of a well numbered pentagon form a row. -/
lemma row_of (hd : HolesDecide (orthGraph x)) (h : IsKS x) (h13 : (bases (orthGraph x)).card = 13) (hn : 29 ≤ Fintype.card V)
    (cov : ∀ v, 1 ≤ r (orthGraph x) v) (hc : Ring (orthGraph x) c) (all : ∀ c', Ring (orthGraph x) c' → Meets (orthGraph x) c')
    (top : ∀ i, r (orthGraph x) (c i) ≤ r (orthGraph x) (c 0)) (dir : r (orthGraph x) (c 4) ≤ r (orthGraph x) (c 1)) :
    Check.Row (fun i => r (orthGraph x) (c i)) (ee (orthGraph x) c) (fun i => (thirds (orthGraph x) c i).card) (fun i => (only (orthGraph x) c i).card)
      (kap (orthGraph x) c) := by
  have tr := all c hc
  have h4 := noFourCycle (ks_rays h)
  have kk := kap_le h4 hc
  have fr := free_card h4 hc
  have s1 := sha_le h4 hc cov
  have p1 := pri_le hd h all hc
  have ps := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => pri_sha (G := orthGraph x) (c := c) i
  rw [Finset.sum_add_distrib] at ps
  rw [h13] at fr s1
  have an := away_next hc
  have ap := away_prev hc
  have kc : ∀ i, k (orthGraph x) (c i) ≤ Check.lim (fun i => r (orthGraph x) (c i)) (ee (orthGraph x) c) (kap (orthGraph x) c) i := by
    intro i
    have f := four h (c i)
    have f' := fun q => five h (v := c i) q
    have q1 : ee (orthGraph x) c i = 0 → k (orthGraph x) (c i) + k (orthGraph x) (c (i + 1)) + 4 ≤ 13 := fun e => by
      rw [← h13]; exact pair h (hc.adj i) (Finset.card_eq_zero.1 e)
    have q4 : ee (orthGraph x) c (i + 4) = 0 → k (orthGraph x) (c (i + 4)) + k (orthGraph x) (c i) + 4 ≤ 13 := fun e => by
      rw [← h13]; refine pair h (hc.edges i).2.2.2.2 (Finset.card_eq_zero.1 ?_)
      unfold ee at e; rwa [(TwoHoles.ix i).2.2.2.2.2.2.2.2.2.2.2.2.1] at e
    have k1 := kk (i + 1); have k4 := kk (i + 4)
    rw [h13] at f f'
    unfold Check.lim Check.capk
    beta_reduce
    refine le_min ?_ (le_min ?_ ?_)
    · split_ifs with q
      · have := f' q; omega
      · omega
    · split_ifs with q
      · have := q1 q; omega
      · omega
    · split_ifs with q
      · have := q4 q; omega
      · omega
  refine ⟨top, dir, fun i => cov _, fun i => ?_, ee_le h4 hc, ee_two h4 hc, fun i => Finset.card_filter_le _ _, by omega, by omega, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i e => ?_, by omega, ?_⟩
  · have := no_private_edge hd h hc tr i
    have := cov (c i); have := cov (c (i + 1)); omega
  · have := an i; have := ap i
    unfold TwoHoles.kap bb; omega
  · have := kap_ge hd h hc tr i
    have := an i; have := ap i; omega
  · have f := four h (c i)
    have f' := fun q => five h (v := c i) q
    have := kk i
    rw [h13] at f f'
    exact ⟨by omega, fun q => by have := f' q; omega⟩
  · have := pair h (hc.adj i) (Finset.card_eq_zero.1 e)
    have := kk i; have := kk (i + 1); omega
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) (p1.trans (by omega))
    have := only_le h4 hc i
    have := kk i
    have := kc i
    omega

lemma alone_eq (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) : (alone G c i).card = r G (c i) - ee G c i - ee G c (i + 4) := by
  have := alone_card h4 hc i
  unfold alone; omega

/-- **Both stages of the check for one pentagon**: the two statements of section 3 hold, and (5) fails. -/
theorem checked (hd : HolesDecide (orthGraph x)) (h : IsKS x) (h13 : (bases (orthGraph x)).card = 13) (hn : 29 ≤ Fintype.card V)
    (cov : ∀ v, 1 ≤ r (orthGraph x) v) (hc : Ring (orthGraph x) c) (all : ∀ c', Ring (orthGraph x) c' → Meets (orthGraph x) c')
    (top : ∀ i, r (orthGraph x) (c i) ≤ r (orthGraph x) (c 0)) (dir : r (orthGraph x) (c 4) ≤ r (orthGraph x) (c 1)) :
    Tame (orthGraph x) c ∧ Check.full (fun i => (only (orthGraph x) c i).card) (fun i => (alone (orthGraph x) c i).card) (fun i => (prs (orthGraph x) c i).card)
      (15 - ∑ i, r (orthGraph x) (c i)) (13 + ∑ i, ee (orthGraph x) c i - ∑ i, r (orthGraph x) (c i)) (∑ i, (thirds (orthGraph x) c i).card) = true := by
  have h4 := noFourCycle (ks_rays h)
  have g := geometry hd h hc (all c hc)
  have R := Check.row_check (row_of hd h h13 hn cov hc all top dir) (g.weaken fun i => Nat.zero_le _)
  simp only [← alone_eq h4 hc] at R
  refine ⟨fun i hi => ?_, (R.2 _ (fun i => ?_) fun i => prs_two h4 i).resolve_right fun hd => Check.deadS_sound g hd⟩
  · have := (TwoHoles.Check.all5_iff _).1 R.1 i
    have h1 : r (orthGraph x) (c i) = 1 := le_antisymm hi (cov _)
    have := Check.imp this (by rw [Nat.beq_eq]; exact h1)
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
    obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := this
    exact ⟨⟨u1, u2, u3, u4⟩, u5, u6, u7⟩
  · exact Finset.card_le_card (prs_alone i)

/-- (5) holds for a pentagon with as many private rays as possible. -/
theorem not_full (hd : HolesDecide (orthGraph x)) (h : IsKS x) (h13 : (bases (orthGraph x)).card = 13) (hn : 29 ≤ Fintype.card V)
    (cov : ∀ v, 1 ≤ r (orthGraph x) v) (hc : Ring (orthGraph x) c) (all : ∀ c', Ring (orthGraph x) c' → Meets (orthGraph x) c')
    (tame : ∀ c', Ring (orthGraph x) c' → Tame (orthGraph x) c')
    (max : (∃ i, r (orthGraph x) (c i) ≤ 1) ∨ ∀ c', Ring (orthGraph x) c' → ∀ i, 2 ≤ r (orthGraph x) (c' i)) :
    Check.full (fun i => (only (orthGraph x) c i).card) (fun i => (alone (orthGraph x) c i).card) (fun i => (prs (orthGraph x) c i).card)
      (15 - ∑ i, r (orthGraph x) (c i)) (13 + ∑ i, ee (orthGraph x) c i - ∑ i, r (orthGraph x) (c i)) (∑ i, (thirds (orthGraph x) c i).card) ≠ true := by
  have h4 := noFourCycle (ks_rays h)
  have C := contacts h4 hc tame (fun t ht i j u v hu hv ut vt => one_private hd h all hc ht hu hv ut vt) max
  have fr := free_card h4 hc
  have s1 := sha_le h4 hc cov
  have ps := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => pri_sha (G := orthGraph x) (c := c) i
  have pe := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => con_ext (G := orthGraph x) (c := c) i
  rw [Finset.sum_add_distrib] at ps pe
  have cm : ∑ i, (con (orthGraph x) c i).card ≤ ∑ i, min (only (orthGraph x) c i).card ((alone (orthGraph x) c i).card + (prs (orthGraph x) c i).card) :=
    Finset.sum_le_sum fun i _ => le_min (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) (con_le i)
  rw [h13] at fr s1
  unfold Check.full
  rw [TwoHoles.Check.seq_eq, Ne, Nat.blt_eq, Check.sum_eq, Check.sum_eq]
  generalize (∑ i, min (only (orthGraph x) c i).card ((alone (orthGraph x) c i).card + (prs (orthGraph x) c i).card)) = M' at *
  omega

/-! ### Numbering -/

lemma shift (hc : Ring G c) (j : Fin 5) : Ring G fun i => c (i + j) :=
  ⟨fun a b e => add_right_cancel (hc.inj e), fun i => by have := hc.adj (i + j); rwa [add_right_comm] at this⟩

lemma ix_shift : ∀ i j k : Fin 5, i - j + k + j = i + k ∧ i - j + k + 1 + j = i + k + 1 := by decide

lemma ix_rev : ∀ i : Fin 5, -(-i + 1 + 1) = i + 3 ∧ -(-i + 2 + 1) = i + 2 ∧ -(-i + 3 + 1) = i + 1 := by decide

lemma tame_shift {j : Fin 5} (h : Tame G fun i => c (i + j)) : Tame G c := fun i hi => by
  have := h (i - j) (by simpa using hi)
  unfold ee at this ⊢
  simpa only [(ix_shift i j _).1, (ix_shift i j _).2] using this

lemma tame_rev (h : Tame G fun i => c (-i)) : Tame G c := fun i hi => by
  have := h (-i) (by simpa using hi)
  have n := ix_neg i
  have k := ix_rev i
  unfold ee at this ⊢
  beta_reduce at this
  rw [n.1, n.2.1, n.2.2.1, n.2.2.2.1, k.1, k.2.1, k.2.2, cn_comm (c (i + 4)) (c (i + 3)), cn_comm (c (i + 3)) (c (i + 2)), cn_comm (c (i + 2)) (c (i + 1))] at this
  have k2 := TwoHoles.ix i
  rw [k2.1, k2.2.2.2.2.1, k2.2.2.2.2.2.2.2.2.1]
  exact ⟨⟨this.1.2.2.2, this.1.2.2.1, this.1.2.1, this.1.1⟩, this.2.2.2, this.2.2.1, this.2.1⟩

/-- Every pentagon can be renumbered so that `c 0` has the largest multiplicity and that of `c 4` is at most that of `c 1`. -/
lemma numbered (hc : Ring G c) : ∃ c', Ring G c' ∧ (∀ i, r G (c' i) ≤ r G (c' 0)) ∧ r G (c' 4) ≤ r G (c' 1) ∧ (Tame G c' → Tame G c) ∧
    ((∃ i, r G (c i) ≤ 1) → ∃ i, r G (c' i) ≤ 1) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => r G (c i)) Finset.univ_nonempty
  have p1 : (∃ i, r G (c i) ≤ 1) → ∃ i, r G (c (i + j)) ≤ 1 := fun ⟨i, hi⟩ => ⟨i - j, by simpa using hi⟩
  by_cases hd' : r G (c (4 + j)) ≤ r G (c (1 + j))
  · exact ⟨_, shift hc j, fun i => by simpa using hj (i + j) (Finset.mem_univ _), hd', tame_shift, p1⟩
  · exact ⟨_, rev (shift hc j), fun i => by simpa using hj (-i + j) (Finset.mem_univ _), (not_le.1 hd').le, fun h => tame_shift (tame_rev (c := fun i => c (i + j)) h),
      fun h => by obtain ⟨i, hi⟩ := p1 h; exact ⟨-i, by simpa using hi⟩⟩

/-- **052f.**  Thirteen bases, at least 29 rays, every ray in a base, a pentagon: not every pentagon meets every odd hole. -/
theorem no_all_thirteen (hd : HolesDecide (orthGraph x)) (h : IsKS x) (h13 : (bases (orthGraph x)).card = 13) (hn : 29 ≤ Fintype.card V)
    (cov : ∀ v, 1 ≤ r (orthGraph x) v) (hc : Ring (orthGraph x) c) : ¬∀ c', Ring (orthGraph x) c' → Meets (orthGraph x) c' := by
  intro all
  have tame : ∀ c', Ring (orthGraph x) c' → Tame (orthGraph x) c' := fun c' hc' => by
    obtain ⟨d, h1, h2, h3, h5, -⟩ := numbered hc'
    exact h5 (checked hd h h13 hn cov h1 all h2 h3).1
  have fin : ∀ c', Ring (orthGraph x) c' → ((∃ i, r (orthGraph x) (c' i) ≤ 1) ∨ ∀ c', Ring (orthGraph x) c' → ∀ i, 2 ≤ r (orthGraph x) (c' i)) → False := fun c' hc' hm => by
    obtain ⟨d, h1, h2, h3, -, h6⟩ := numbered hc'
    exact not_full hd h h13 hn cov h1 all tame (hm.imp h6 id) (checked hd h h13 hn cov h1 all h2 h3).2
  by_cases hp : ∃ c', Ring (orthGraph x) c' ∧ ∃ i, r (orthGraph x) (c' i) ≤ 1
  · obtain ⟨c', hc', hi⟩ := hp
    exact fin c' hc' (.inl hi)
  · push Not at hp
    exact fin c hc (.inr fun c' hc' i => hp c' hc' i)

end ThirteenHoles
