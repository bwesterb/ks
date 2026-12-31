import ActivePairs.Cost

/-!
# Twelve bases, one ray in three of them, all others in one or two (math-model 056aa, section 4)

`Around x o` (from `CommonMate`): a Kochen-Specker system, every ray in a base, every ray except `o` in one or two bases.
-/

open scoped InnerProductSpace
open Classical BowTies TwoThreefold CommonMate
open TriangleRules hiding sg sg_sq sg_ne
open QuadrantSwitches (ks_cannotBeZero)

namespace ActivePairs

variable {V : Type} [Fintype V] {x : V → E} {o u v s y : V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- An active extra pair, both rays in bases, is a contact. -/
lemma linked_of_extra (hx : IsRays x) (au : Act G o u) (as : Act G o s) (e : Extra G u s) (hu : 1 ≤ mul G u) (hs : 1 ≤ mul G s) :
    Linked x o (off x o) u s := by
  obtain ⟨A, hA⟩ := Finset.card_pos.1 (show 0 < ((bases G).filter fun t => u ∈ t).card from hu)
  obtain ⟨B, hB⟩ := Finset.card_pos.1 (show 0 < ((bases G).filter fun t => s ∈ t).card from hs)
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hA
  obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hB
  have miss : ∀ {w} {t : Finset V}, Act G o w → t ∈ bases G → w ∈ t → o ∉ t := fun aw ht hw ho =>
    aw.2 ((mem_bases.1 ht).1 o ho _ hw aw.1.symm)
  exact (linked_iff hx).2 ⟨e.1, au, as, A, a1, B, b1, miss au a1 a2, miss as b1 b2, a2, b2,
    NineRequired.disj_of_orth (cut hx) (SimpleGraph.mem_cliqueFinset_iff.1 a1) (SimpleGraph.mem_cliqueFinset_iff.1 b1) a2 b2
      (fun h => e.2 ⟨B, b1, h, b2⟩) (fun h => e.2 ⟨A, a1, a2, h⟩) e.1.2⟩

/-- For multiplicities one and two the general `surplus` is the number `M` of the text. -/
theorem surplus_eq (h : Around x o) : surplus x o = (doubled x o).card := by
  have hx := rays_of h.ks
  have : doubled x o = (Finset.univ.filter fun p : V × V => Linked x o (off x o) p.1 p.2).filter
      fun p => Extra G p.1 p.2 ∧ mul G p.2 = 2 := by
    ext p
    simp only [doubled, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun ⟨h1, h2, h3, h4⟩ => ⟨linked_of_extra hx h1 h2 h3 (h.covered _) (h.covered _), h3, h4⟩
    · exact fun ⟨h1, h2, h3⟩ => ⟨((linked_iff hx).1 h1).2.1, ((linked_iff hx).1 h1).2.2.1, h2, h3⟩
  rw [this, Finset.card_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have l := (linked_iff hx).1 (Finset.mem_filter.1 hp).2
  have m1 := h.covered p.2
  have m2 := h.others p.2 l.2.2.1.1
  by_cases t : Together G p.1 p.2
  · rw [ite_eq_right (fun q => q.1.2 t)]; unfold cost; rw [ite_eq_left t]; omega
  · have e : Extra G p.1 p.2 := ⟨l.1, t⟩
    unfold cost; rw [ite_eq_right t]
    by_cases k : mul G p.2 = 2
    · rw [ite_eq_left ⟨e, k⟩]; omega
    · rw [ite_eq_right (fun q => k q.2)]; omega

/-- **Each twofold ray other than `o` and its mates gives a pair of bases with a common ray**: at least `w - H` such pairs. -/
theorem twofold_le (hx : IsRays x) (h2 : mul G o ≠ 2) : (twofold x).card ≤ (crossing x o).card + (twofoldMates x o).card := by
  have sub : twofoldMates x o ⊆ twofold x := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2.2⟩
  have e := Finset.card_sdiff_add_card_eq_card sub
  suffices (twofold x \ twofoldMates x o).card ≤ (crossing x o).card by omega
  have key : ∀ v ∈ twofold x \ twofoldMates x o, ∃ A B, A ≠ B ∧ (bases G).filter (fun t => v ∈ t) = {A, B} ∧ A ∈ off x o ∧ B ∈ off x o ∧
      v ∈ A ∧ v ∈ B := by
    intro v hv
    obtain ⟨h1, h3⟩ := Finset.mem_sdiff.1 hv
    have h1 := (Finset.mem_filter.1 h1).2
    have vo : v ≠ o := by rintro rfl; exact h2 h1
    have miss : ∀ t ∈ bases G, v ∈ t → o ∉ t := fun t ht vt ot =>
      h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(mem_bases.1 ht).1 o ot v vt vo.symm, t, ht, ot, vt⟩, h1⟩)
    obtain ⟨A, B, ne, e⟩ := Finset.card_eq_two.1 h1
    have mA : A ∈ (bases G).filter fun t => v ∈ t := by
      have : A ∈ ({A, B} : Finset (Finset V)) := by simp
      rw [← e] at this; simpa using this
    have mB : B ∈ (bases G).filter fun t => v ∈ t := by
      have : B ∈ ({A, B} : Finset (Finset V)) := by simp
      rw [← e] at this; simpa using this
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 mA
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 mB
    exact ⟨A, B, ne, by simpa using e, mem_off.2 ⟨a1, miss A a1 a2⟩, mem_off.2 ⟨b1, miss B b1 b2⟩, a2, b2⟩
  refine Finset.card_le_card_of_injOn (fun v => (bases G).filter fun t => v ∈ t) (fun v hv => ?_) fun v hv v' hv' e => ?_
  · obtain ⟨A, B, ne, e, hA, hB, vA, vB⟩ := key v hv
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, fun q => ?_⟩
    · simp only [e, Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hA, hB⟩
    · simp only [e]; exact Finset.card_pair ne
    · simp only [e] at q
      exact Finset.disjoint_left.1 (q A (by simp) B (by simp) ne) vA vB
  · obtain ⟨A, B, ne, e1, hA, hB, vA, vB⟩ := key v hv
    have e : (bases G).filter (fun t => v ∈ t) = (bases G).filter fun t => v' ∈ t := e
    have mA : A ∈ (bases G).filter fun t => v' ∈ t := by rw [← e, e1]; simp
    have mB : B ∈ (bases G).filter fun t => v' ∈ t := by rw [← e, e1]; simp
    by_contra n
    exact ne (base_eq (sq hx) (mem_off.1 hA).1 (mem_off.1 hB).1 n vA (Finset.mem_filter.1 mA).2 vB (Finset.mem_filter.1 mB).2)

/-- **Inequality (3)**: `m + U + M ≤ 36 - (w - H)`. -/
theorem inequality_three (h : Around x o) (h12 : (bases G).card = 12) (h3 : mul G o = 3) :
    (contacts x o (off x o)).card + (gaps x o).card + (doubled x o).card + (twofold x).card ≤ 36 + (twofoldMates x o).card := by
  have hx := rays_of h.ks
  have a := count hx o
  have b := twofold_le (o := o) hx (by omega)
  have c := off_card (x := x) o
  rw [show (off x o).card = 9 by omega, show Nat.choose 9 2 = 36 by decide, surplus_eq h] at a
  omega

/-- `w = 34 - n`. -/
theorem order_eq (h : Around x o) (h12 : (bases G).card = 12) (h3 : mul G o = 3) : (twofold x).card + Fintype.card V = 34 := by
  have a := sum_mul (x := x)
  have b : ∀ v, mul G v = 1 + (if mul G v = 2 then 1 else 0) + if v = o then 2 else 0 := by
    intro v
    by_cases e : v = o
    · subst e; simp [h3]
    · have := h.covered v; have := h.others v e
      split_ifs <;> omega
  rw [Finset.sum_congr rfl fun v _ => b v, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter, Finset.sum_ite_eq' Finset.univ o, h12, Finset.card_univ] at a
  simp only [Finset.mem_univ, ite_true] at a
  unfold twofold
  omega

/-- **(5)**: two low pairs imply `U + M ≥ 5` and `m ≤ 31 - w + H`. -/
theorem five_missing (h : Around x o) (h12 : (bases G).card = 12) (h3 : mul G o = 3) (h2 : 2 ≤ (lowPairs x o (off x o)).card) :
    5 ≤ (gaps x o).card + (doubled x o).card ∧ (contacts x o (off x o)).card + (twofold x).card ≤ 31 + (twofoldMates x o).card := by
  have a := two_cost h.ks h2
  have b := inequality_three h h12 h3
  rw [surplus_eq h] at a
  omega

/-- `H ≤ b`. -/
theorem mates_le (hx : IsRays x) (o : V) : (twofoldMates x o).card ≤ (pairs x o (off x o)).card := by
  rw [pairs_card hx, Finset.card_eq_sum_ones]
  unfold load
  refine (Finset.sum_le_sum fun y hy => ?_).trans (Finset.sum_le_sum_of_subset (fun y hy =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2.1.1⟩ : twofoldMates x o ⊆ Finset.univ.filter fun y => (G).Adj o y))
  obtain ⟨-, m, e⟩ := Finset.mem_filter.1 hy
  unfold cost; rw [ite_eq_left m.2, e]

/-- `b ≤ 4` on at most thirty rays (024d). -/
theorem pairs_le_four (h : Around x o) (h12 : (bases G).card = 12) (h3 : mul G o = 3) (h30 : Fintype.card V ≤ 30) :
    (pairs x o (off x o)).card ≤ 4 := by
  have := load_bound h.ks h30 o
  rw [pairs_card (rays_of h.ks)]; omega

/-- The table for the nine bases that miss `o`. -/
theorem table_twelve (h : Around x o) (h12 : (bases G).card = 12) (h3 : mul G o = 3) {M : Finset (Finset V)} (hM : M ⊆ lowPairs x o (off x o))
    (hc : M.card ≤ 3) : table (pairs x o (off x o)).card M.card ≤ (contacts x o (off x o)).card :=
  table_le (cut (rays_of h.ks)) off_base (off_forces h.ks o) (by have := off_card (x := x) o; omega) hM hc

/-- **Two low pairs at twelve bases on at most thirty rays**: `b = 3` and `H ≥ 32 - n`, or `b = 4` and `H ≥ 30 - n`.  So `b = 2` is excluded;
for `b = 3` there are at least three twofold mates of `o` at order 29 and at least two at order 30. -/
theorem two_low_twelve (h : Around x o) (h12 : (bases G).card = 12) (h3 : mul G o = 3) (h30 : Fintype.card V ≤ 30)
    (h2 : 2 ≤ (lowPairs x o (off x o)).card) :
    ((pairs x o (off x o)).card = 3 ∧ 32 ≤ Fintype.card V + (twofoldMates x o).card) ∨
      ((pairs x o (off x o)).card = 4 ∧ 30 ≤ Fintype.card V + (twofoldMates x o).card) := by
  obtain ⟨M, hM, hc⟩ := Finset.exists_subset_card_eq h2
  have a := table_twelve h h12 h3 hM (by omega)
  have b := (five_missing h h12 h3 h2).2
  have c := order_eq h h12 h3
  have d := mates_le (rays_of h.ks) o
  have e := pairs_le_four h h12 h3 h30
  have f := h2.trans (Finset.card_le_card lowPairs_sub)
  rw [hc] at a
  generalize (pairs x o (off x o)).card = b at *
  interval_cases b <;> simp only [table] at a <;> omega

/-- **All neighbours of `o` private** (last paragraph of the text): in a ray-critical family on at most thirty rays `b` is 2 or 3, and all pair
contexts except at most one have both endpoints of contact degree at least two. -/
theorem all_private (h : Around x o) (hcrit : ∀ v, Needed G v) (h12 : (bases G).card = 12) (h3 : mul G o = 3)
    (h30 : Fintype.card V ≤ 30) (hp : ∀ y, (G).Adj o y → mul G y = 1) :
    ((pairs x o (off x o)).card = 2 ∨ (pairs x o (off x o)).card = 3) ∧ (lowPairs x o (off x o)).card ≤ 1 ∧
      ∀ t ∈ pairs x o (off x o), t ∉ lowPairs x o (off x o) → ∀ a ∈ t, ⟪x o, x a⟫_ℝ ≠ 0 → 2 ≤ deg x o (off x o) a := by
  have hx := rays_of h.ks
  obtain ⟨a, b, c⟩ := two_or_three h hcrit h30 h12 h3 hp
  have e := pairs_card hx o
  have H : twofoldMates x o = ∅ := Finset.filter_eq_empty_iff.2 fun y _ q => by have := hp y q.1.1; omega
  refine ⟨by omega, ?_, fun t ht hn a ha ia => ?_⟩
  · by_contra hc
    have := two_low_twelve h h12 h3 h30 (by omega)
    rw [H, Finset.card_empty] at this
    omega
  · have one := one_le_deg (cut hx) off_base (off_forces h.ks o) (by have := off_card (x := x) o; omega) (Finset.mem_filter.1 ht).1 ha ia
    by_contra hc
    exact hn (Finset.mem_filter.2 ⟨ht, a, ha, ia, by omega⟩)

end ActivePairs
