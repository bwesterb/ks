import SelectedAfterDeletion.Bound
import SelectedAfterDeletion.Arith

/-!
# Main theorems (068, section 1; 068b)

No hypothesis stands for an outside result; the two tables and the final count are evaluated by the kernel.
-/

open scoped InnerProductSpace

namespace SelectedAfterDeletion

open Classical TriangleRules
open TwoThreefold (bases)

variable {V : Type} [Fintype V] {x : V → E}

/-- In space two different rays have one common perpendicular. -/
lemma oneCommon (hx : BowTies.IsRays x) : OneCommon (orthGraph x) := fun a b ab w w' h1 h2 h3 h4 => by
  by_contra n
  exact BowTies.no_ring_of_four hx (a := a) (b := w) (c := b) (d := w') ab n h1.symm.2 h2.2 h4.symm.2 h3.2

lemma rows_exist (h : OneCut.RayCritical x) (v : V) : ∃ S, Row (orthGraph x) v S := by
  obtain ⟨c, h1, h2, h3⟩ := SelectionCode.crit_of h v
  exact ⟨c, h1, h2, h3⟩

/-! ### 068, section 1 -/

/-- **Exact repetitions** (068): a selection `S` without `v` misses either one base, and then it is a row for exactly the three deletions in it, or at least two, and then for `v` only. -/
theorem exact_repetitions (h : OneCut.RayCritical x) {v : V} {S : Set V} (hS : Row (orthGraph x) v S) :
    (∃ B, missed (orthGraph x) S = {B} ∧ ∀ w, Row (orthGraph x) w S ↔ w ∈ B) ∨ (2 ≤ (missed (orthGraph x) S).card ∧ ∀ w, Row (orthGraph x) w S ↔ w = v) :=
  repetitions (oneCommon ⟨h.ks.ne_zero, h.ks.not_parallel⟩) (TwoThreefold.unc h.ks) hS

/-- **`d ≥ r + 3` if `u` can never be 1 after one deletion**; and then every row without `u` selects at least two neighbours of `u`. -/
theorem never_one (h : OneCut.RayCritical x) {u : V} (h0 : H (orthGraph x) u = ∅) :
    (through (orthGraph x) u).card + 3 ≤ (nbr (orthGraph x) u).card ∧ ∀ S, Row (orthGraph x) u S → 2 ≤ ({a ∈ nbr (orthGraph x) u | a ∈ S} : Finset V).card :=
  ⟨degree_of_empty (oneCommon ⟨h.ks.ne_zero, h.ks.not_parallel⟩) (TwoThreefold.unc h.ks) (rows_exist h u) h0, fun _ => two_blockers (TwoThreefold.unc h.ks) h0⟩

/-- A ray of degree three can be 1 after some deletion. -/
theorem degree_three (h : OneCut.RayCritical x) {u : V} (h3 : (nbr (orthGraph x) u).card ≤ 3) : (H (orthGraph x) u).Nonempty := by
  by_contra n
  have h0 := Finset.not_nonempty_iff_eq_empty.1 n
  have := (never_one h h0).1
  have := (covered_and_three (oneCommon ⟨h.ks.ne_zero, h.ks.not_parallel⟩) (TwoThreefold.unc h.ks) (rows_exist h u)).1
  omega

/-! ### 068b -/

/-- At least nine bases avoid each ray (027c). -/
lemma nine_avoid (ks : IsKS x) (u : V) : 9 ≤ (avoid (orthGraph x) u).card := by
  refine NineRequired.basePrice_nine x u _ ⟨ks.ne_zero, ks.not_parallel⟩ (fun t ht => base_of ht) fun c hc uc => ?_
  obtain ⟨t, ht, n⟩ := TwoThreefold.unc ks c fun a ha b hb ab => hc a ha b hb ab.1 ab.2
  exact ⟨t, Finset.mem_coe.2 (mem_avoid.2 ⟨ht, fun k => n u k uc⟩), n⟩

/-- **From the check to the bound.** -/
theorem more_than (h : OneCut.RayCritical x) (u : V) {N k dmin h₀ t₀ l₀ : ℕ} (hc : ck N k dmin h₀ t₀ l₀ = true) (hn : Fintype.card V ≤ N) (hk : (avoid (orthGraph x) u).card = k)
    (hd : dmin ≤ (nbr (orthGraph x) u).card) (h1 : 1 ≤ h₀) : h₀ < (H (orthGraph x) u).card := by
  by_contra hh
  have hx : BowTies.IsRays x := ⟨h.ks.ne_zero, h.ks.not_parallel⟩
  have O := oneCommon hx
  have U := TwoThreefold.unc h.ks
  have cov := fun v => (covered_and_three O U (rows_exist h v)).1
  obtain ⟨c1, c2, c3, c4⟩ := active_count (u := u) O
  obtain ⟨p1, p2⟩ := private_slots (u := u) O cov
  have x1 := ext_card (u := u) O
  have parts := card_parts (G := orthGraph x) (u := u)
  have fb := card_avoid (G := orthGraph x) (u := u)
  obtain ⟨i1, i2⟩ := inside O (H (orthGraph x) u)
  have i3 := few_bases (SelectionCode.girth_of_rays hx (SelectionCode.tri_bases x)) {t ∈ bases (orthGraph x) | t ⊆ H (orthGraph x) u} (Finset.filter_subset _ _) (H (orthGraph x) u)
    fun t ht => (Finset.mem_filter.1 ht).2
  have tk : ({t ∈ bases (orthGraph x) | t ⊆ H (orthGraph x) u} : Finset (Finset V)).card ≤ k := hk ▸ Finset.card_le_card fun t ht => by
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    exact mem_avoid.2 ⟨t1, fun e => not_self u (t2 e)⟩
  obtain ⟨e, he⟩ := even_ed (r := (orthGraph x).Adj) (fun _ _ h => h.symm) (fun _ h => h.ne rfl) (act (orthGraph x) u)
  obtain ⟨l, hl⟩ := even_ed (r := (orthGraph x).Adj) (fun _ _ h => h.symm) (fun _ h => h.ne rfl) (H (orthGraph x) u)
  obtain ⟨_, pA, wA, TA⟩ := priced_A
  obtain ⟨_, pB, wB, TB⟩ := priced_B
  have A := total (u := u) h.ks O TA (by norm_num) (by norm_num)
  have B := total (u := u) h.ks O TB (by norm_num) (by norm_num)
  rw [he] at x1
  rw [hl] at A B
  have se := card_ed (r := (orthGraph x).Adj) (act (orthGraph x) u)
  have sl := card_ed (r := (orthGraph x).Adj) (H (orthGraph x) u)
  rw [he] at se
  rw [hl] at sl
  have nine := nine_avoid h.ks u
  have d3 := (covered_and_three O U (rows_exist h u)).2
  refine no_numbers hc hn (by rw [← parts]) hd (by omega) (by rw [fb, hk]) ?_ c1 c2 c3 c4 (fun a => by rw [se]; exact tangent _ _ a) (fun a => tangent _ _ a) p1 p2 x1 (not_lt.1 hh) h1 i1 i2 i3
    (fun a => by rw [sl]; exact tangent _ _ a) tk A B
  -- there is an active ray
  by_contra q0
  have q0 : (act (orthGraph x) u).card = 0 := by omega
  rw [q0] at c4
  have b0 : (tou (orthGraph x) u).card = 0 := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < (full (orthGraph x) u).card by omega)
  have := Finset.card_le_card (full_act ht)
  rw [q0, (mem_bases.1 (full_sub ht)).card_eq] at this
  omega

/-- **The table of 068b.**  A system of at most 30 or 31 rays in which no ray can be left out; `k ≤ 16` bases avoid the ray `u`: the number of deletions after which `u` can be 1 is at least
the number in the table (`guaranteed`). -/
theorem deletions (h : OneCut.RayCritical x) (u : V) {n : ℕ} (hn : Fintype.card V ≤ n) (h31 : n ≤ 31) : guaranteed n (avoid (orthGraph x) u).card ≤ (H (orthGraph x) u).card := by
  have O := oneCommon ⟨h.ks.ne_zero, h.ks.not_parallel⟩
  have d3 := (covered_and_three O (TwoThreefold.unc h.ks) (rows_exist h u)).2
  have n31 := hn.trans h31
  generalize hk : (avoid (orthGraph x) u).card = k
  unfold guaranteed
  split
  · exact more_than h u ck_31_9 n31 hk d3 (by norm_num)
  · exact more_than h u ck_31_10 n31 hk d3 (by norm_num)
  · exact more_than h u ck_31_11 n31 hk d3 (by norm_num)
  · exact more_than h u ck_31_12 n31 hk d3 (by norm_num)
  · exact more_than h u ck_31_13 n31 hk d3 (by norm_num)
  · exact more_than h u ck_31_14 n31 hk d3 (by norm_num)
  · exact more_than h u ck_31_15 n31 hk d3 (by norm_num)
  · split_ifs with h30
    · exact more_than h u ck_30_16 (hn.trans h30) hk d3 (by norm_num)
    · rcases Nat.lt_or_ge 3 (nbr (orthGraph x) u).card with d4 | d4
      · exact (more_than h u ck_31_16_4 n31 hk d4 (by norm_num)).le
      · exact Finset.card_pos.2 (degree_three h d4)
  · exact Nat.zero_le _

/-- Order 31 with sixteen avoiding bases: two deletions from degree four on, three from degree five on. -/
theorem deletions_31 (h : OneCut.RayCritical x) (u : V) (hn : Fintype.card V ≤ 31) (hk : (avoid (orthGraph x) u).card = 16) :
    (4 ≤ (nbr (orthGraph x) u).card → 2 ≤ (H (orthGraph x) u).card) ∧ (5 ≤ (nbr (orthGraph x) u).card → 3 ≤ (H (orthGraph x) u).card) :=
  ⟨fun d => more_than h u ck_31_16_4 hn hk d (by norm_num), fun d => more_than h u ck_31_16_5 hn hk d (by norm_num)⟩

/-- **The theorem of 068b.**  At most 31 rays, no ray can be left out, at most 17 bases: every ray is 1 in a colouring after some single deletion; on at most 30 rays after at least three. -/
theorem every_ray_can_be_one (h : OneCut.RayCritical x) (hn : Fintype.card V ≤ 31) (hT : (bases (orthGraph x)).card ≤ 17) (u : V) :
    (H (orthGraph x) u).Nonempty ∧ (Fintype.card V ≤ 30 → 3 ≤ (H (orthGraph x) u).card) := by
  have O := oneCommon ⟨h.ks.ne_zero, h.ks.not_parallel⟩
  have c := (covered_and_three O (TwoThreefold.unc h.ks) (rows_exist h u)).1
  have k9 := nine_avoid h.ks u
  have s : (through (orthGraph x) u).card + (avoid (orthGraph x) u).card = (bases (orthGraph x)).card := Finset.card_filter_add_card_filter_not _
  have g1 := deletions h u hn le_rfl
  have k16 : (avoid (orthGraph x) u).card ≤ 16 := by omega
  refine ⟨Finset.card_pos.1 (lt_of_lt_of_le ?_ g1), fun h30 => le_trans ?_ (deletions h u h30 (by norm_num))⟩
  · interval_cases (avoid (orthGraph x) u).card <;> norm_num [guaranteed]
  · interval_cases (avoid (orthGraph x) u).card <;> norm_num [guaranteed]

end SelectedAfterDeletion
