import CommonMate.Main

/-!
# The sum around one ray (math-model 056y, section 4)

`Around x o`: a Kochen-Specker system, every ray in a base, every ray other than `o` in at most two.  The text has `T = 12` bases
and `r(o) = 3`; here `r(o) + 9 ≤ T`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies TwoThreefold
open QuadrantSwitches (CannotBeZero ks_cannotBeZero allBases untouched mult)

namespace CommonMate

variable {V : Type} [Fintype V] {x : V → E} {o v y z w u : V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ### Rays in at most two bases leave five bases -/

/-- **Four untouched bases need three bases through the ray**, any number of rays. -/
theorem four_needs_three (hx : IsRays x) (hv : CannotBeZero x v) (h4 : (free G v).card = 4) : 3 ≤ mul G v := by
  have hT := QuadrantSwitches.allBases_bases x
  have hp := hx.ne_zero v
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < (free G v).card)
  have hs' : s ∈ untouched x (allBases x) (x v) := free_eq hx v ▸ hs
  have key : ∀ u ∈ s, ∃ b, (b ∈ bases G ∧ v ∈ b) ∧ ∃ h ∈ b, QuadrantSwitches.Horizontal x (x v) h ∧ Orth x h u := by
    intro u hu
    have a := QuadrantSwitches.multiplicity hx hv u
    have b : mult x (allBases x) (x v) u ≠ 0 := Finset.card_ne_zero.2 ⟨s, Finset.mem_filter.2 ⟨hs', hu⟩⟩
    rw [← free_eq hx] at a
    obtain ⟨h, h', -, -, -, c, d, e, f, -⟩ := QuadrantSwitches.top_structure hx hT hp hv.blocks (u := u) (by rw [← free_eq hx]; omega)
    exact ⟨{v, h, h'}, ⟨triangle ((adj_iff hx).2 c) ((adj_iff hx).2 d) ((adj_iff hx).2 e), by simp⟩, h, by simp, c, f⟩
  choose! f hf h hh hor hu using key
  rw [← (mem_bases.1 (mem_free.1 hs).1).2]
  refine Finset.card_le_card_of_injOn f (fun u hu => Finset.mem_filter.2 (hf u hu)) fun u us u' us' e => ?_
  refine QuadrantSwitches.one_per_base hx hT hp hs' us us' ⟨QuadrantSwitches.active_of_untouched hx hT hs' us,
    QuadrantSwitches.active_of_untouched hx hT hs' us', Or.inr ⟨h u, h u', ⟨hor u us, hor u' us', ?_⟩, hu u us, hu u' us'⟩⟩
  by_cases n : h u = h u'
  · exact Or.inl n
  · exact Or.inr ((mem_bases.1 (hf u us).1).1 _ (hh u us) _ (e ▸ hh u' us') n).2

/-- **A ray in at most two bases leaves at least five untouched**, any number of rays. -/
theorem five_of_low (hx : IsRays x) (hv : CannotBeZero x v) (h2 : mul G v ≤ 2) : 5 ≤ (free G v).card := by
  have a := QuadrantSwitches.four_le hx (QuadrantSwitches.allBases_bases x) (hx.ne_zero v) hv.blocks
  rw [← free_eq hx] at a
  by_contra c
  have := four_needs_three hx hv (by omega); omega

/-! ### The charge of an active ray -/

/-- The excess of `C(v)` over `D = T - 4 - r(o)`; in the text `D = 5`. -/
noncomputable def excess (H : SimpleGraph V) (o v : V) : ℕ := total H v - ((bases H).card - 4 - mul H o)

lemma excess_le (h : IsKS x) (h9 : mul G o + 9 ≤ (bases G).card) (a : Act G o v) :
    excess G o v ≤ both G v o ∧ (excess G o v = both G v o → 0 < both G v o → Tight G v o) := by
  have b := second_inequality h (act_symm a)
  have c := le_max_left (load G v) (load G o)
  unfold excess total
  refine ⟨by omega, fun d e => (tight_iff (ks_cannotBeZero h v).1).2 (by omega)⟩

lemma both_place (hx : IsRays x) (a : Act G o v) (oy : (G).Adj o y) (vy : (G).Adj v y) :
    both G v o = (if Together G v y then 1 else 0) + if Together G o y then 1 else 0 := (both_eq hx (act_symm a)).2 y vy oy

/-- The number of extra neighbours, if they are known. -/
lemma extraDeg_eq {S : Finset V} (h : ∀ q, Extra G y q ↔ q ∈ S) : extraDeg G y = S.card := by
  unfold extraDeg; congr 1; ext q; simp [h]

/-- **`y` an extra neighbour of `o`.** -/
lemma charge_extra (h : Around x o) (h9 : mul G o + 9 ≤ (bases G).card) (e : Extra G o y) :
    ∑ v with Act G o v ∧ (G).Adj v y, excess G o v ≤ allowance G o y := by
  have hx := (ks_cannotBeZero h.ks o).1
  have cz := fun v => (ks_cannotBeZero h.ks v).2
  have y2 := h.others y e.1.ne'
  -- a charging ray
  have key : ∀ v, Act G o v → (G).Adj v y → excess G o v ≠ 0 → excess G o v = 1 ∧ Tight G v o ∧ Together G v y := by
    intro v a vy n
    obtain ⟨b, c⟩ := excess_le h.ks h9 a
    rw [both_place hx a e.1 vy, if_neg e.2] at b c
    by_cases t : Together G v y
    · rw [if_pos t] at b c; exact ⟨by omega, c (by omega) (by omega), t⟩
    · rw [if_neg t] at b; omega
  -- its partner in the base with `y` does not charge
  have partner : ∀ v w, {v, y, w} ∈ bases G → Act G o v → (G).Adj v y → excess G o v ≠ 0 → excess G o w = 0 := by
    intro v w hB a vy n
    obtain ⟨-, t, -⟩ := key v a vy n
    obtain ⟨l1, l2⟩ := equality_loads hx (cz v) (act_symm a) hB e.1 t
    have c : cost G y o = mul G o := if_neg fun t => e.2 (together_symm t)
    have f := five_of_low hx (cz y) y2
    have g := untouched_count hx y
    have m1 := together_mul (tog hB (by simp) (by simp) : Together G y v)
    have m2 := together_mul (tog hB (by simp) (by simp) : Together G y w)
    unfold excess total
    have := h.covered y
    omega
  let S := Finset.univ.filter fun v => (Act G o v ∧ (G).Adj v y) ∧ excess G o v ≠ 0
  have s1 : ∑ v with Act G o v ∧ (G).Adj v y, excess G o v = S.card := by
    rw [← Finset.sum_filter_ne_zero, Finset.filter_filter, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨-, ⟨a, b⟩, c⟩ := Finset.mem_filter.1 hv
    exact (key v a b c).1
  have s2 : S.card ≤ mul G y := by
    have t : ∀ v ∈ S, ∃ b, b ∈ bases G ∧ v ∈ b ∧ y ∈ b := fun v hv => by
      obtain ⟨-, ⟨a, b⟩, c⟩ := Finset.mem_filter.1 hv
      exact (key v a b c).2.2
    choose! f f1 f2 f3 using t
    refine Finset.card_le_card_of_injOn f (fun v hv => Finset.mem_filter.2 ⟨f1 v hv, f3 v hv⟩) fun v hv v' hv' q => ?_
    by_contra n
    obtain ⟨-, ⟨a, b⟩, c⟩ := Finset.mem_filter.1 hv
    obtain ⟨-, ⟨a', b'⟩, c'⟩ := Finset.mem_filter.1 hv'
    obtain ⟨w, ew, -, -, -⟩ := mem_pair (f1 v hv) (f2 v hv) (f3 v hv) b.ne
    have m := f2 v' hv'
    rw [← q, ew] at m
    simp only [Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl
    exacts [n rfl, b'.ne rfl, c' (partner v v' (ew ▸ f1 v hv) a b c)]
  rw [s1, allowance, if_neg e.2]
  split_ifs with m1 m2
  · omega
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨-, ⟨a, vy⟩, c⟩ := Finset.mem_filter.1 hv
    obtain ⟨-, t, s, hs, vs, ys⟩ := key v a vy c
    obtain ⟨w, rfl, -, vw, yw⟩ := mem_pair hs vs ys vy.ne
    obtain ⟨-, ⟨u, a1, a2, a3, a4, a5, a6⟩, -⟩ := tight_mate hx (cz v) (act_symm a) hs vy vw yw e.1 t
    -- the only base through `y`
    have only : ∀ q, (G).Adj y q → Together G y q → q = v ∨ q = w := by
      rintro q yq ⟨s', hs', h1, h2⟩
      have := Finset.card_le_one.1 (show (Finset.filter (fun t => y ∈ t) (bases G)).card ≤ 1 from m1.le) s'
        (Finset.mem_filter.2 ⟨hs', h1⟩) _ (Finset.mem_filter.2 ⟨hs, ys⟩)
      rw [this] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with q | q | q
      exacts [Or.inl q, absurd q yq.ne', Or.inr q]
    refine m2 ((extraDeg_eq (S := {o, u}) fun q => ?_).trans (Finset.card_pair a4.symm))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨yq, nt⟩
      by_contra! hc
      have qv : q ≠ v := by rintro rfl; exact nt ⟨_, hs, ys, vs⟩
      have qw : q ≠ w := by rintro rfl; exact nt ⟨_, hs, ys, by simp⟩
      rcases cost_zero.1 (a6 q yq qv qw hc.1 hc.2) with ⟨t, -⟩ | t
      · exact nt t
      · have := h.covered q; omega
    · rintro (rfl | rfl)
      · exact e.symm
      · exact ⟨a1, fun t => (only q a1 t).elim a2 a3⟩
  · omega

/-- **The two other rays of a second base through a mate `y` of `o`** charge at most three together, at most two if they are private. -/
lemma charge_base {p q : V} (h : Around x o) (h9 : mul G o + 9 ≤ (bases G).card) (m : Mate G o y) (hB : {p, y, q} ∈ bases G)
    (ap : Act G o p) (aq : Act G o q) :
    excess G o p + excess G o q ≤ 3 ∧ (mul G p = 1 → mul G q = 1 → excess G o p + excess G o q ≤ 2) := by
  have hx := (ks_cannotBeZero h.ks o).1
  have cz := fun v => (ks_cannotBeZero h.ks v).2
  have one : ∀ p q, {p, y, q} ∈ bases G → Act G o p → Act G o q →
      excess G o p ≤ 2 ∧ (excess G o p = 2 → excess G o q ≤ 1 ∧ (mul G p = 1 → mul G q = 1 → excess G o q = 0)) := by
    intro p q hB ap aq
    obtain ⟨py, pq, yq⟩ := triad hB
    obtain ⟨b, c⟩ := excess_le h.ks h9 ap
    rw [both_place hx ap m.1 py, if_pos m.2, if_pos (tog hB (by simp) (by simp))] at b c
    refine ⟨b, fun e => ?_⟩
    have l := (equality_loads hx (cz p) (act_symm ap) hB m.1 (c e (by omega))).2
    have := h.others p ap.1
    have := h.others q aq.1
    have := h.others y m.1.ne'
    have := h.covered p
    have := h.covered q
    have := h.covered y
    unfold excess total
    exact ⟨by omega, fun _ _ => by omega⟩
  have hB' : {q, y, p} ∈ bases G := by
    have : ({q, y, p} : Finset V) = {p, y, q} := by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rwa [this]
  obtain ⟨a, b⟩ := one p q hB ap aq
  obtain ⟨c, d⟩ := one q p hB' aq ap
  refine ⟨?_, fun h1 h2 => ?_⟩
  · by_cases e : excess G o p = 2
    · have := (b e).1; omega
    · omega
  · by_cases e : excess G o p = 2
    · have := (b e).2 h1 h2; omega
    by_cases e' : excess G o q = 2
    · have := (d e').2 h2 h1; omega
    · omega

/-- **`y` a mate of `o`.** -/
lemma charge_mate (h : Around x o) (h9 : mul G o + 9 ≤ (bases G).card) (m : Mate G o y) :
    ∑ v with Act G o v ∧ (G).Adj v y, excess G o v ≤ allowance G o y := by
  have hx := (ks_cannotBeZero h.ks o).1
  have cz := fun v => (ks_cannotBeZero h.ks v).2
  have y2 := h.others y m.1.ne'
  -- a charging extra neighbour of `y`
  have key : ∀ v, Act G o v → (G).Adj v y → ¬Together G v y → excess G o v ≠ 0 → excess G o v = 1 ∧
      ∀ u, (G).Adj y u → u ≠ v → u ≠ o → Together G y u ∧ mul G u = 1 := by
    intro v a vy t n
    obtain ⟨b, c⟩ := excess_le h.ks h9 a
    rw [both_place hx a m.1 vy, if_neg t, if_pos m.2] at b c
    refine ⟨by omega, fun u yu n1 n2 => ?_⟩
    rcases equality_extra hx (cz v) (act_symm a) ⟨vy, t⟩ m.1 (c (by omega) (by omega)) yu n1 n2 with q | q
    · exact q
    · have := h.covered u; omega
  -- the extra neighbours charge at most one together
  let X := Finset.univ.filter fun v => (Act G o v ∧ (G).Adj v y) ∧ ¬Together G v y
  have ext1 : (∑ v ∈ X, excess G o v = 0) ∨ (∑ v ∈ X, excess G o v = 1 ∧
      ∃ v, Extra G y v ∧ ∀ u, (G).Adj y u → u ≠ v → u ≠ o → Together G y u ∧ mul G u = 1) := by
    by_cases c : ∀ v ∈ X, excess G o v = 0
    · exact Or.inl (Finset.sum_eq_zero c)
    · push Not at c
      obtain ⟨v, hv, n⟩ := c
      obtain ⟨-, ⟨a, b⟩, t⟩ := Finset.mem_filter.1 hv
      obtain ⟨e1, e2⟩ := key v a b t n
      refine Or.inr ⟨?_, v, ⟨b.symm, fun s => t (together_symm s)⟩, e2⟩
      rw [Finset.sum_eq_single_of_mem v hv, e1]
      intro u hu nu
      obtain ⟨-, ⟨a', b'⟩, t'⟩ := Finset.mem_filter.1 hu
      exact absurd (together_symm (e2 u b'.symm nu a'.1).1) t'
  have split : ∑ v with Act G o v ∧ (G).Adj v y, excess G o v =
      (∑ v with (Act G o v ∧ (G).Adj v y) ∧ Together G v y, excess G o v) + ∑ v ∈ X, excess G o v := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun v => Together G v y), Finset.filter_filter, Finset.filter_filter]
  obtain ⟨B, hB, oB, yB⟩ := id m.2
  have notB : ∀ v, Act G o v → v ∉ B := fun v a c => a.2 ((mem_bases.1 hB).1 o oB v c a.1.symm)
  rw [split, allowance, if_pos m.2]
  split_ifs with m1 m2
  -- `y` private
  all_goals try
    have none : ∑ v with (Act G o v ∧ (G).Adj v y) ∧ Together G v y, excess G o v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      obtain ⟨-, ⟨a, -⟩, s, hs, vs, ys⟩ := Finset.mem_filter.1 hv
      have := Finset.card_le_one.1 (show (Finset.filter (fun t => y ∈ t) (bases G)).card ≤ 1 from m1.le) s
        (Finset.mem_filter.2 ⟨hs, ys⟩) B (Finset.mem_filter.2 ⟨hB, yB⟩)
      exact absurd (this ▸ vs) (notB v a)
  · rcases ext1 with e | ⟨e, -⟩ <;> omega
  · rcases ext1 with e | ⟨e, v, ev, only⟩
    · omega
    · refine absurd ((extraDeg_eq (S := {v}) fun q => ?_).trans (Finset.card_singleton v)) m2
      rw [Finset.mem_singleton]
      constructor
      · rintro ⟨yq, nt⟩
        by_contra n
        exact nt (only q yq n (by rintro rfl; exact nt (together_symm m.2))).1
      · rintro rfl; exact ev
  -- `y` in two bases
  · by_cases c : ∃ C ∈ bases G, y ∈ C ∧ C ≠ B
    · obtain ⟨C, hC, yC, nC⟩ := c
      have two : ∀ s ∈ bases G, y ∈ s → s = B ∨ s = C := by
        intro s hs ys
        by_contra! hc
        have : ({s, B, C} : Finset (Finset V)).card ≤ mul G y := Finset.card_le_card fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          exacts [Finset.mem_filter.2 ⟨hs, ys⟩, Finset.mem_filter.2 ⟨hB, yB⟩, Finset.mem_filter.2 ⟨hC, yC⟩]
        rw [Finset.card_eq_three.2 ⟨s, B, C, hc.1, hc.2, nC.symm, rfl⟩] at this
        omega
      obtain ⟨p, pC, n1, -⟩ := third hC y y
      obtain ⟨q, eC, py, pq, yq⟩ := mem_pair hC pC yC n1
      have oC : o ∉ C := fun hc => nC (base_eq (sq hx) hC hB m.1.ne hc yC oB yB)
      have act : ∀ r ∈ C, r ≠ y → Act G o r := fun r hr n => by
        refine ⟨by rintro rfl; exact oC hr, fun a => oC ?_⟩
        exact close (sq hx) hC hr yC n a m.1
      have ap := act p pC n1
      have aq := act q (by rw [eC]; simp) yq.ne'
      rw [eC] at hC
      have cb := charge_base h h9 m hC ap aq
      have le : ∑ v with (Act G o v ∧ (G).Adj v y) ∧ Together G v y, excess G o v ≤ excess G o p + excess G o q := by
        rw [← Finset.sum_pair pq.ne]
        refine Finset.sum_le_sum_of_subset fun v hv => ?_
        obtain ⟨-, ⟨a, b⟩, s, hs, vs, ys⟩ := Finset.mem_filter.1 hv
        rcases two s hs ys with rfl | rfl
        · exact absurd vs (notB v a)
        · rw [eC] at vs
          simp only [Finset.mem_insert, Finset.mem_singleton] at vs ⊢
          rcases vs with r | r | r
          exacts [Or.inl r, absurd r b.ne, Or.inr r]
      rcases ext1 with e | ⟨e, v, ev, only⟩
      · omega
      · have t1 : Together G y p := ⟨_, hC, by simp, by simp⟩
        have t2 : Together G y q := ⟨_, hC, by simp, by simp⟩
        have := cb.2 (only p py.symm (by rintro rfl; exact ev.2 t1) ap.1).2 (only q yq (by rintro rfl; exact ev.2 t2) aq.1).2
        omega
    · push Not at c
      have := h.covered y
      have : mul G y ≤ 1 := Finset.card_le_one.2 fun s hs s' hs' =>
        (c s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2).trans (c s' (Finset.mem_filter.1 hs').1 (Finset.mem_filter.1 hs').2).symm
      omega

/-- **Inequality (3), general form**: the excesses `max(0, C(v) - (T - 4 - r(o)))` of the active rays add up to at most the sum of the
allowances of the neighbours of `o`. -/
theorem sum_excess (h : Around x o) (h9 : mul G o + 9 ≤ (bases G).card) :
    ∑ v with Act G o v, excess G o v ≤ ∑ y with (G).Adj o y, allowance G o y := by
  have hx := (ks_cannotBeZero h.ks o).1
  calc ∑ v with Act G o v, excess G o v
      ≤ ∑ v with Act G o v, ∑ y with (G).Adj o y ∧ (G).Adj v y, excess G o v := by
        refine Finset.sum_le_sum fun v hv => ?_
        have a := (Finset.mem_filter.1 hv).2
        by_cases c : excess G o v = 0
        · rw [c]; exact Nat.zero_le _
        have b := (excess_le h.ks h9 a).1
        by_cases hn : ∃ y, (G).Adj o y ∧ (G).Adj v y
        · obtain ⟨y, hy⟩ := hn
          exact Finset.single_le_sum (f := fun _ => excess G o v) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩)
        · push Not at hn
          rw [(both_eq hx (act_symm a)).1 fun y b c => hn y c b] at b; omega
    _ = ∑ y with (G).Adj o y, ∑ v with Act G o v ∧ (G).Adj v y, excess G o v := by
        refine Finset.sum_comm' fun v y => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    _ ≤ _ := Finset.sum_le_sum fun y hy => by
        have hy := (Finset.mem_filter.1 hy).2
        by_cases t : Together G o y
        exacts [charge_mate h h9 ⟨hy, t⟩, charge_extra h h9 ⟨hy, t⟩]

/-- **Inequality (3)** in the words of the text (there `T = 12`, `r(o) = 3`, so `T - 4 - r(o) = 5`): `W`, `H` are the private and the
ordinary mates of `o`, `P`, `Q` its private and ordinary extra neighbours, `C(v) = k(v) + r(v)`, `m` the number of extra neighbours. -/
theorem inequality_three (h : Around x o) (h9 : mul G o + 9 ≤ (bases G).card) :
    ∑ v with Act G o v, (total G v - ((bases G).card - 4 - mul G o)) ≤
      (Finset.univ.filter fun w => Mate G o w ∧ mul G w = 1 ∧ extraDeg G w = 1).card
      + 3 * (Finset.univ.filter fun y => Mate G o y ∧ mul G y = 2).card
      + (Finset.univ.filter fun p => Extra G o p ∧ mul G p = 1 ∧ extraDeg G p = 2).card
      + 2 * (Finset.univ.filter fun y => Extra G o y ∧ mul G y = 2).card := by
  refine (sum_excess h h9).trans (le_of_eq ?_)
  simp only [Finset.card_filter, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases a : (G).Adj o y
  · have h1 := h.covered y
    have h2 := h.others y a.ne'
    rcases (by omega : mul G y = 1 ∨ mul G y = 2) with e | e <;> by_cases t : Together G o y <;>
      simp [a, t, e, Mate, Extra, allowance]
  · simp [a, Mate, Extra]

/-- **Twelve bases, `r(o) = 3`**: the text's form. -/
theorem inequality_three_twelve (h : Around x o) (h12 : (bases G).card = 12) (h3 : mul G o = 3) :
    ∑ v with Act G o v, (total G v - 5) ≤
      (Finset.univ.filter fun w => Mate G o w ∧ mul G w = 1 ∧ extraDeg G w = 1).card
      + 3 * (Finset.univ.filter fun y => Mate G o y ∧ mul G y = 2).card
      + (Finset.univ.filter fun p => Extra G o p ∧ mul G p = 1 ∧ extraDeg G p = 2).card
      + 2 * (Finset.univ.filter fun y => Extra G o y ∧ mul G y = 2).card := by
  have := inequality_three h (by omega)
  rwa [h12, h3] at this

/-! ### The last paragraph of section 4 -/

/-- **All neighbours of `o` private**: `C(v) ≤ T - 3 - r(o)` for every active `v` (the text: 6). -/
theorem private_total (h : IsKS x) (hp : ∀ y, (G).Adj o y → mul G y = 1) (a : Act G o v) :
    total G v + mul G o + 3 ≤ (bases G).card ∧ both G v o ≤ 1 := by
  have hx := (ks_cannotBeZero h o).1
  have b := second_inequality h (act_symm a)
  have c := le_max_left (load G v) (load G o)
  have d : both G v o ≤ 1 := by
    have s1 := share_le (x := x) v o
    have s2 := share_le (x := x) o v
    by_contra hc
    have b1 : share G v o = 1 := by unfold both at hc; omega
    have c1 : share G o v = 1 := by unfold both at hc; omega
    unfold share at b1 c1
    split_ifs at b1 with b2
    split_ifs at c1 with c2
    obtain ⟨y, m, n⟩ := b2
    obtain ⟨y', m', n'⟩ := c2
    obtain rfl := normal_unique hx a.1 n m.1 m'.1 n'
    obtain ⟨-, s, hs, h1, h2⟩ := m
    obtain ⟨-, s', hs', h1', h2'⟩ := m'
    have := Finset.card_le_one.1 (show (Finset.filter (fun t => y' ∈ t) (bases G)).card ≤ 1 from (hp y' n).le) s
      (Finset.mem_filter.2 ⟨hs, h2⟩) s' (Finset.mem_filter.2 ⟨hs', h2'⟩)
    exact a.2 ((mem_bases.1 hs').1 o h1' v (this ▸ h1) a.1.symm)
  unfold total
  exact ⟨by omega, d⟩

/-- **If moreover `t(o) = r(v) + 3`** (the text: `k(o) = 4`, so `t(o) = 5`, and `r(v) = 2`), **then `C(v) ≤ T - 4 - r(o)`** (the text: 5). -/
theorem private_ordinary (h : IsKS x) (hp : ∀ y, (G).Adj o y → mul G y = 1) (a : Act G o v) (ht : (free G o).card = mul G v + 3) :
    total G v + mul G o + 4 ≤ (bases G).card ∧ both G v o = 1 := by
  have hx := (ks_cannotBeZero h o).1
  obtain ⟨b, c⟩ := private_total h hp a
  have d := first hx (ks_cannotBeZero h o).2 a
  rw [both_symm] at d
  have e : both G v o = 1 := by omega
  have f := one_end hx (ks_cannotBeZero h o).2 (ks_cannotBeZero h v).2 a (by rw [both_symm, e])
  have t : Tight G o v := by unfold Tight; rw [both_symm]; omega
  have g : ¬Tight G v o := fun g => f ⟨t, g⟩
  rw [tight_iff hx] at g
  unfold total at b ⊢
  exact ⟨by omega, e⟩

end CommonMate
