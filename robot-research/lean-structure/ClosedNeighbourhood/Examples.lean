import ClosedNeighbourhood.Trees

/-! # Controls: the 31 rays of Conway and Kochen (kernel computation)

* `ck_critical`: a ray-critical system exists, so the theorems speak about something.
* `axis_z`, `axis_y`: the rows of the table of the text for the axes `(0,0,1)` (ray 0) and `(0,1,0)` (ray 3).
* `pole`: the ray 23 = `(1,2,-1)`; one deletion forces 0, another forces 1; the removal of section 4 takes two rays and one base.
* `condition_needed`: an unpaired horizontal ray outside `W` whose deletion does not force `v` to 1.
* `uncolourable_needed`: without "no colouring" `forced_one` is false. -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide
open Exchange.Examples (ck ck_isKS ck_orth dot z tris)

namespace ClosedNeighbourhood.Examples

/-! ### Every ray is needed -/

/-- For every ray `q` a colouring of the others. -/
def cols : List ℕ := [9181262, 40055089, 4612915, 9181255, 4667431, 9335047, 9335047, 40055089, 9334855, 942375, 1342380071, 9334855, 40051121, 273094695, 9320519, 9335045, 946471, 71590707, 1346574375, 473127, 9330759, 1346574375, 604267315, 946471, 276831310, 6500659, 4612915, 276831310, 4667431, 71590707, 273094695]

def colOK (q : Fin 31) (S : ℕ) : Bool := Nat.blt S (2 ^ 31) && (!S.testBit q &&
  (((List.finRange 31).all fun a => !S.testBit a || S &&& nb a == 0) &&
  tris.all fun t => t.1 == q || (t.2.1 == q || (t.2.2 == q || (S.testBit t.1 || (S.testBit t.2.1 || S.testBit t.2.2))))))

theorem cols_ok : ((List.finRange 31).all fun q => colOK q (cols.getD q.1 0)) = true := by decide +kernel

theorem ck_critical : RayCritical ck := by
  classical
  refine ⟨ck_isKS, fun q => ?_⟩
  have h := List.all_eq_true.1 cols_ok q (List.mem_finRange q)
  simp only [colOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  set S := cols.getD q.1 0
  refine ⟨bits S, by simp [mem_bits, h2], fun a ha b hb o => ?_, fun t ht hq => ?_⟩
  · have := (h3 a (List.mem_finRange a)).resolve_left (by rw [mem_bits] at ha; simp [ha])
    exact (land_zero h1).1 this b hb (orth_nb.1 (orthGraph_adj.1 o).2)
  · obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := triple_of_isBase (x := ck) ((@SimpleGraph.mem_cliqueFinset_iff _ _ _ (_) (_) _ _).1 ht)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨qa, qb, qd⟩ := hq
    obtain ⟨t, ht, e⟩ := tris_all a b (orth_nb.1 ab) d (orth_nb.1 ad) (orth_nb.1 bd)
    have := h4 t ht
    have key : a ∈ bits S ∨ b ∈ bits S ∨ d ∈ bits S := by
      simp only [mem_bits]
      rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Ne.symm qa, Ne.symm qb, Ne.symm qd, false_or] at this <;> tauto
    rcases key with k | k | k
    exacts [⟨a, by simp, k⟩, ⟨b, by simp, k⟩, ⟨d, by simp, k⟩]

/-! ### Counting bases and neighbours -/

/-- The 17 bases as sets. -/
def sets : Finset (Finset (Fin 31)) := (tris.map fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin 31))).toFinset

theorem bases_eq : Cutting.bases ck = sets := by
  ext t
  rw [mem_bases, sets, List.mem_toFinset, List.mem_map]
  constructor
  · intro h
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := triple_of_isBase h
    obtain ⟨t, ht, e⟩ := tris_all a b (orth_nb.1 ab) d (orth_nb.1 ad) (orth_nb.1 bd)
    refine ⟨t, ht, ?_⟩
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> ext w <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨o1, o2, o3⟩ := tris_orth t ht
    exact isBase_triple ck_isKS.isRays (orth_nb.2 o1) (orth_nb.2 o2) (orth_nb.2 o3)

theorem bases_card : (Cutting.bases ck).card = 17 := by rw [bases_eq]; decide +kernel

theorem hor_card (v : Fin 31) : (horizontal ck v).ncard = (hors v).length := by
  have nd : (hors v).Nodup := (List.nodup_finRange 31).filter _
  rw [show horizontal ck v = ↑(hors v).toFinset by ext h; rw [Finset.mem_coe, List.mem_toFinset, mem_hors]; rfl,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]

theorem through_card (v : Fin 31) : (Cutting.through ck v).card = (sets.filter fun t => v ∈ t).card := by
  classical
  rw [← bases_eq]; congr 1; ext t; rw [mem_through, Finset.mem_filter, mem_bases]

theorem free_card (v : Fin 31) : (basesIn ck (active ck v)).card = (sets.filter fun t => ∀ a ∈ t, isAct v a = true).card := by
  classical
  rw [← bases_eq]; congr 1; ext t; rw [mem_basesIn, Finset.mem_filter, mem_bases]; simp only [act_iff]

/-- A state with only ZZ obstructions: no D and no OO. -/
def zzOnly (v : Fin 31) (q : ℕ × ℕ) : Bool := (q.1 &&& q.2 == 0) && (hps v).all fun g => !q.1.testBit g.1 || !q.1.testBit g.2

/-- The states whose rows have neither D nor OO; every row has an obstruction, so these are the rows with ZZ only. -/
def zzStates (v : Fin 31) : Set (Set (Fin 31) × Set (Fin 31)) :=
  {p | p ∈ states ck v ∧ (∀ h ∈ p.1, h ∉ p.2) ∧ ∀ h ∈ p.1, ∀ k ∈ p.1, ¬Orth ck h k}

theorem zz_card {v : Fin 31} {T : Tr} (hT : IsTree v T) : (zzStates v).ncard = (T.list.filter (zzOnly v)).length := by
  refine count_states hT (zzOnly v) (A := fun P Q => (∀ h ∈ P, h ∉ Q) ∧ ∀ h ∈ P, ∀ k ∈ P, ¬Orth ck h k) fun q hq => ?_
  obtain ⟨S, hS, e⟩ := (mem_states hT).2 ⟨q, hq, rfl⟩
  have hv : ∀ h ∈ bits q.1, Orth ck v h := fun h hh => by rw [(Prod.mk.inj e).1] at hh; exact hh.1
  rw [zzOnly, Bool.and_eq_true, beq_iff_eq, land_zero (Tr.ok_sound (p := q.1) (q := q.2) hT.ok hq).1.1, List.all_eq_true]
  refine and_congr_right fun _ => ⟨fun H h hh k hk o => ?_, fun H g hg => ?_⟩
  · have := H (h, k) (List.mem_flatMap.2 ⟨h, mem_hors.2 (hv h hh), List.mem_map.2 ⟨k, List.mem_filter.2 ⟨mem_hors.2 (hv k hk), orth_nb.1 o⟩, rfl⟩⟩)
    rw [mem_bits] at hh hk
    simp [hh, hk] at this
  · obtain ⟨h, h1, hm⟩ := List.mem_flatMap.1 hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
    have o := orth_nb.2 (List.mem_filter.1 hk).2
    have := fun a b => H h a k b o
    simp only [mem_bits] at this
    simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
    tauto

theorem states_card {v : Fin 31} {T : Tr} (hT : IsTree v T) : (states ck v).ncard = T.list.length := by
  have := count_states hT (fun _ => true) (A := fun _ _ => True) fun _ _ => by simp
  simpa using this

/-- After deleting `h`, the bit 1 (0) is possible for `v`. -/
def CanOne (v h : Fin 31) : Prop := ∃ c, IsColouring ck {h}ᶜ c ∧ v ∈ c
def CanZero (v h : Fin 31) : Prop := ∃ c, IsColouring ck {h}ᶜ c ∧ v ∉ c

/-- The table of all single deletions at `v`: `(h, 1 possible, 0 possible)`. -/
def table (v : Fin 31) (T : Tr) : List (Fin 31 × Bool × Bool) := (hors v).map fun h => (h, T.list.any (one1 v h), T.list.any (zero1 v h))

theorem table_sound {v : Fin 31} {T : Tr} (hT : IsTree v T) {h : Fin 31} {a b : Bool} (hm : (h, a, b) ∈ table v T) :
    Orth ck v h ∧ (CanOne v h ↔ a = true) ∧ (CanZero v h ↔ b = true) := by
  obtain ⟨g, hg, e⟩ := List.mem_map.1 hm
  obtain ⟨rfl, rfl, rfl⟩ : g = h ∧ _ = a ∧ _ = b := by simpa using e
  have vh := mem_hors.1 hg
  exact ⟨vh, one_iff hT vh, zero_iff hT vh⟩

theorem row_zero {v : Fin 31} {T : Tr} (hT : IsTree v T) {h : Fin 31} (hm : (h, false, true) ∈ table v T) :
    CanZero v h ∧ ¬CanOne v h := by
  obtain ⟨-, h1, h2⟩ := table_sound hT hm; simp [h1, h2]
theorem row_one {v : Fin 31} {T : Tr} (hT : IsTree v T) {h : Fin 31} (hm : (h, true, false) ∈ table v T) :
    CanOne v h ∧ ¬CanZero v h := by
  obtain ⟨-, h1, h2⟩ := table_sound hT hm; simp [h1, h2]
theorem row_both {v : Fin 31} {T : Tr} (hT : IsTree v T) {h : Fin 31} (hm : (h, true, true) ∈ table v T) :
    CanZero v h ∧ CanOne v h := by
  obtain ⟨-, h1, h2⟩ := table_sound hT hm; simp [h1, h2]

theorem table0 : table 0 tree0 = [(3, true, true), (10, true, true), (15, true, true), (20, true, true), (24, false, true),
    (27, false, true)] := by decide +kernel
theorem table3 : table 3 tree3 = [(0, true, true), (13, false, true), (14, true, true), (15, true, true), (16, true, true),
    (17, false, true), (29, false, true), (30, false, true)] := by decide +kernel
theorem table23 : table 23 tree23 = [(5, true, false), (9, false, true), (16, true, true), (27, true, true)] := by decide +kernel

/-- **The axis `(0,0,1)`**, first row of the table of the text: `t = 4`, `r = 3`, `d = 6`, 143 states, 6 with ZZ only; of the six
single deletions two leave only 0, four leave both values. -/
theorem axis_z : (basesIn ck (active ck 0)).card = 4 ∧ (Cutting.through ck 0).card = 3 ∧ (horizontal ck 0).ncard = 6 ∧
    (states ck 0).ncard = 143 ∧ (zzStates 0).ncard = 6 ∧
    (∀ h ∈ ({24, 27} : Finset (Fin 31)), CanZero 0 h ∧ ¬CanOne 0 h) ∧
    ∀ h ∈ ({3, 10, 15, 20} : Finset (Fin 31)), CanZero 0 h ∧ CanOne 0 h := by
  refine ⟨by rw [free_card]; decide +kernel, by rw [through_card]; decide +kernel, by rw [hor_card]; decide +kernel,
    by rw [states_card isTree0]; decide +kernel, by rw [zz_card isTree0]; decide +kernel, fun h hh => ?_, fun h hh => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> exact row_zero isTree0 (by rw [table0]; simp)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> exact row_both isTree0 (by rw [table0]; simp)

/-- **The axis `(0,1,0)`**, second row of the table: `t = 6`, `r = 4`, `d = 8`, 208 states, 11 with ZZ only; four single deletions
leave only 0, four leave both. -/
theorem axis_y : (basesIn ck (active ck 3)).card = 6 ∧ (Cutting.through ck 3).card = 4 ∧ (horizontal ck 3).ncard = 8 ∧
    (states ck 3).ncard = 208 ∧ (zzStates 3).ncard = 11 ∧
    (∀ h ∈ ({13, 17, 29, 30} : Finset (Fin 31)), CanZero 3 h ∧ ¬CanOne 3 h) ∧
    ∀ h ∈ ({0, 14, 15, 16} : Finset (Fin 31)), CanZero 3 h ∧ CanOne 3 h := by
  refine ⟨by rw [free_card]; decide +kernel, by rw [through_card]; decide +kernel, by rw [hor_card]; decide +kernel,
    by rw [states_card isTree3]; decide +kernel, by rw [zz_card isTree3]; decide +kernel, fun h hh => ?_, fun h hh => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> exact row_zero isTree3 (by rw [table3]; simp)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> exact row_both isTree3 (by rw [table3]; simp)

/-! ### The ray `(1,2,-1)` -/

theorem marked_iff {v a : Fin 31} : Marked ck v a ↔ ∃ t ∈ free v, a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 := by
  constructor
  · rintro ⟨T, hT, hA, i, rfl⟩
    obtain ⟨t, ht, e⟩ := tris_all (T 0) (T 1) (orth_nb.1 (hT 0 1 (by decide))) (T 2) (orth_nb.1 (hT 0 2 (by decide)))
      (orth_nb.1 (hT 1 2 (by decide)))
    refine ⟨t, ?_, ?_⟩
    · simp only [free, List.mem_filter, Bool.and_eq_true, act_iff]
      rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨ht, hA _, hA _, hA _⟩
    · fin_cases i <;> rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨t, ht, e⟩
    simp only [free, List.mem_filter, Bool.and_eq_true, act_iff] at ht
    obtain ⟨o1, o2, o3⟩ := tris_orth t ht.1
    refine ⟨![t.1, t.2.1, t.2.2], isBase_of (orth_nb.2 o1) (orth_nb.2 o2) (orth_nb.2 o3), ?_, ?_⟩
    · intro i; fin_cases i
      exacts [ht.2.1, ht.2.2.1, ht.2.2.2]
    · rcases e with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

theorem no_common : ∀ d : Fin 31, (nb 5).testBit d = true → (nb 23).testBit d = true → False := by decide +kernel

/-- **The ray 5 = `(0,1,2)` points to 23 = `(1,2,-1)`.** -/
theorem points : PointsTo ck 5 23 := by
  refine ⟨by rw [through_card]; decide +kernel, by rw [hor_card]; decide +kernel, orth_nb.2 (by decide +kernel), fun t ht hv => ?_⟩
  obtain ⟨h1, h2⟩ := mem_through.1 ht
  have o := (orthGraph_adj.1 (h1.isClique h2 hv (by decide))).2
  have hc := h1.card_eq
  obtain ⟨d, hd⟩ : ∃ d, d ∈ (t.erase 5).erase 23 := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by decide, hv⟩), Finset.card_erase_of_mem h2, hc]; norm_num
  simp only [Finset.mem_erase] at hd
  have o1 := orth_nb.1 (orthGraph_adj.1 (h1.isClique h2 hd.2.2 (Ne.symm hd.2.1))).2
  have o2 := orth_nb.1 (orthGraph_adj.1 (h1.isClique hv hd.2.2 (Ne.symm hd.1))).2
  exact no_common d o1 o2

/-- **A pole with the last column positive**: `(t, r, d) = (12, 1, 4)`; after deleting 5 only 1 is possible, after deleting 9 only
0, after deleting 16 or 27 both.  So a single deletion can force either value. -/
theorem pole : (basesIn ck (active ck 23)).card = 12 ∧ (Cutting.through ck 23).card = 1 ∧ (horizontal ck 23).ncard = 4 ∧
    (states ck 23).ncard = 17 ∧ (zzStates 23).ncard = 3 ∧ (CanOne 23 5 ∧ ¬CanZero 23 5) ∧ (CanZero 23 9 ∧ ¬CanOne 23 9) ∧
    (CanZero 23 16 ∧ CanOne 23 16) ∧ CanZero 23 27 ∧ CanOne 23 27 := by
  exact ⟨by rw [free_card]; decide +kernel, by rw [through_card]; decide +kernel, by rw [hor_card]; decide +kernel,
    by rw [states_card isTree23]; decide +kernel, by rw [zz_card isTree23]; decide +kernel, row_one isTree23 (by rw [table23]; simp),
    row_zero isTree23 (by rw [table23]; simp), row_both isTree23 (by rw [table23]; simp), row_both isTree23 (by rw [table23]; simp)⟩

/-- **The condition on `C_h` in the set `W` is needed**: the ray 27 is an unpaired horizontal at 23, but not in `W`, and after
deleting it `v = 0` is possible. -/
theorem condition_needed : 27 ∈ unpaired ck 23 ∧ 27 ∉ removable ck 23 ∧ CanZero 23 27 := by
  refine ⟨⟨orth_nb.2 (by decide +kernel), fun k vk hk => ?_⟩, fun h => ?_, pole.2.2.2.2.2.2.2.2.1⟩
  · exact (by decide +kernel : ∀ k : Fin 31, (nb 23).testBit k = true → (nb 27).testBit k = false) k (orth_nb.1 vk) |>.symm.trans
      (orth_nb.1 hk) |> Bool.false_ne_true
  · obtain ⟨c, hc, hv⟩ := pole.2.2.2.2.2.2.2.2.1
    exact hv (forced_one ck_isKS (U := {27}) (by rintro _ rfl; exact h) c hc)

/-- **At the pole 23 the set `W` is `{5}`; it takes two rays and one base.** -/
theorem pole_removal : removable ck 23 = {5} ∧ lostRays ck 23 {5} = 2 ∧ lostBases ck 23 {5} = 1 := by
  classical
  have hr := ck_isKS.isRays
  refine ⟨?_, ?_, ?_⟩
  · refine subset_antisymm (fun h hh => ?_) (by rintro _ rfl; exact (points.removable hr).1)
    have h1 := orth_nb.1 hh.1.1
    have h2 := (by decide +kernel : ∀ h : Fin 31, (nb 23).testBit h = true → h = 5 ∨ h = 9 ∨ h = 16 ∨ h = 27) h h1
    rcases h2 with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (orth_nb.2 (by decide +kernel)) (hh.1.2 16 (orth_nb.2 (by decide +kernel)))
    · exact absurd (orth_nb.2 (by decide +kernel)) (hh.1.2 9 (orth_nb.2 (by decide +kernel)))
    · exact absurd hh condition_needed.2.1
  · have e : {a | a ∈ contact ck 23 5 ∧ ¬Marked ck 23 a} = {6} := by
      ext a
      simp only [Set.mem_ofPred_eq, contact, marked_iff, ← act_iff, orth_nb, Set.mem_singleton_iff]
      exact (by decide +kernel : ∀ a : Fin 31, ((isAct 23 a = true ∧ (nb 5).testBit a = true) ∧
        ¬∃ t ∈ free 23, a = t.1 ∨ a = t.2.1 ∨ a = t.2.2) ↔ a = 6) a
    rw [lostRays_single, e, Set.ncard_singleton]
  · rw [lostBases_pointers hr (by rintro _ rfl; exact points)]; simp

/-! ### `forced_one` needs a system without colouring -/

/-- **Two rays at a right angle**: `h` is an unpaired horizontal without contacts, and `v` need not be 1 after deleting it. -/
theorem uncolourable_needed : ∃ x : Fin 2 → E, IsRays x ∧ 1 ∈ removable x 0 ∧ ¬AllOne x {1}ᶜ 0 := by
  let l : Fin 2 → Fin 31 := fun i => if i = 0 then 23 else 5
  have hl : ∀ i j, i ≠ j → l i ≠ l j := by decide
  have hr : IsRays (fun i => ck (l i)) := ⟨fun i => ck_isKS.ne_zero _, fun i j h => ck_isKS.not_parallel _ _ (hl i j h)⟩
  have no : ∀ T : Fin 3 → Fin 2, ¬IsBase (fun i => ck (l i)) T := fun T hT =>
    absurd (Fintype.card_le_of_injective T (IsBase.inj hr hT)) (by simp)
  have o : Orth (fun i => ck (l i)) 0 1 := show Orth ck 23 5 from orth_symm points.orth
  refine ⟨_, hr, ⟨⟨o, fun k vk hk => ?_⟩, Or.inl fun a _ ⟨T, hT, _⟩ => no T hT⟩, fun h => ?_⟩
  · have h0 := hr.ne_of_orth vk
    have h1 := hr.ne_of_orth hk
    omega
  · exact h ∅ ⟨by simp, by simp, fun T hT _ => absurd hT (no T)⟩

end ClosedNeighbourhood.Examples
