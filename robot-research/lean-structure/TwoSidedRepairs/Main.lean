import TwoSidedRepairs.Count

/-!
# Active blockers are needed on both sides (math-model 056ae)

No hypothesis is left in `two_exceptional`: tables 3 and 5 of 027b, the extra conditions and the arithmetic are checked by the kernel.
In the corollary for twelve bases the bounds for the number of contacts, which the text takes from 056bg and 056y, are explicit hypotheses.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting NineRequired

namespace TwoSidedRepairs

/-- What inequalities (with repairs) give with table 3 or table 5, whichever is better; at least the table of the text. -/
def sharp : ℕ → ℕ → ℕ
  | 1, 1 => 20 | 1, 2 => 32
  | 2, 1 => 19 | 2, 2 => 30
  | 3, 1 => 17 | 3, 2 => 29 | 3, 3 => 40
  | 4, 1 => 15 | 4, 2 => 27 | 4, 3 => 39
  | 5, 1 => 13 | 5, 2 => 25 | 5, 3 => 38
  | 6, 1 => 11 | 6, 2 => 27 | 6, 3 => 43
  | 7, 1 => 15 | 7, 2 => 32 | 7, 3 => 49
  | 8, 1 => 21 | 8, 2 => 38 | 8, 3 => 55
  | 9, 1 => 27 | 9, 2 => 44 | 9, 3 => 61
  | _, _ => 0

theorem table_le_sharp : ∀ b ≤ 9, ∀ f ≤ 3, table b f ≤ sharp b f := by decide

theorem sharp_one {b f m : ℕ} (hb : b ≤ 9) (hf : f ≤ 3) (hfb : f ≤ b)
    (h3 : 2 * 100000000012 + (2 * b - f) * 88546262452 + 2 * (9 - b) * 89418754550 ≤ (2 * 9 - f) * 100000000012 + 2 * m * 485674784 + (f - 1) * 0)
    (h5 : 2 * 100000000012 + (2 * b - f) * 89216867955 + 2 * (9 - b) * 87405088695 ≤
      (2 * 9 - f) * 100000000012 + 2 * m * 314758474 + (f - 1) * 215623562) : sharp b f ≤ m := by
  interval_cases f <;> interval_cases b <;> simp only [sharp] <;> omega

theorem sharp_both {b m : ℕ} (hb : b ≤ 9) (hb' : 1 ≤ b)
    (h3 : 100000000012 + (b - 1) * 88546262452 + (9 - b) * 89418754550 ≤ (9 - 1) * 100000000012 + m * 485674784)
    (h5 : 100000000012 + (b - 1) * 89216867955 + (9 - b) * 87405088695 ≤ (9 - 1) * 100000000012 + m * 314758474) : sharp b 2 ≤ m := by
  interval_cases b <;> simp only [sharp] <;> omega

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)} {κ : Type}

/-! ### For any kind of contacts -/

section
variable {Bl : Finset V → V → V → Prop} {K : Finset κ} {a b : κ → V} {A B : κ → Finset V → Prop} {M : Finset (Finset V)}

theorem net_one (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (N : Net x v F Bl K a b A B) (h9 : F.card = 9)
    (hM : M ⊆ exceptional x v F Bl) (h3 : M.card ≤ 3) : sharp (ActivePairs.pairs x v F).card M.card ≤ K.card := by
  have a3 := one_nat hx hF N hM h3 (Er := 0) table3_ok sided3 (by rw [corr3]; simp)
  have a5 := one_nat hx hF N hM h3 (Er := 215623562) table5_ok sided5 (by rw [corr5]; norm_num)
  rw [table3_P, h9] at a3
  rw [table5_P, h9] at a5
  exact sharp_one (h9 ▸ Finset.card_le_card pairs_sub) h3 (Finset.card_le_card (hM.trans exceptional_sub)) a3 a5

theorem net_both (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (N : Net x v F Bl K a b A B) (h9 : F.card = 9)
    {t : Finset V} (ht : t ∈ ActivePairs.pairs x v F) (ho : Opposite x v Bl t) : sharp (ActivePairs.pairs x v F).card 2 ≤ K.card := by
  have a3 := both_nat hx hF N ht ho table3_ok sided3
  have a5 := both_nat hx hF N ht ho table5_ok sided5
  rw [table3_P, h9] at a3
  rw [table5_P, h9] at a5
  exact sharp_both (h9 ▸ Finset.card_le_card pairs_sub) (Finset.card_pos.2 ⟨t, ht⟩) a3 a5

theorem net_two (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (N : Net x v F Bl K a b A B) (h9 : F.card = 9)
    (hK : K.card + (ActivePairs.pairs x v F).card.choose 2 ≤ F.card.choose 2 + (ActivePairs.pairs x v F).card ^ 2 / 3) :
    (exceptional x v F Bl).card ≤ 2 := by
  by_contra h
  obtain ⟨M, hM, h3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (exceptional x v F Bl).card by omega)
  have a := net_one hx hF N h9 hM h3.le
  have c : 3 ≤ (ActivePairs.pairs x v F).card := h3 ▸ Finset.card_le_card (hM.trans exceptional_sub)
  have d : (ActivePairs.pairs x v F).card ≤ 9 := h9 ▸ Finset.card_le_card pairs_sub
  rw [h9] at hK
  rw [h3] at a
  generalize (ActivePairs.pairs x v F).card = n at *
  interval_cases n <;> simp only [sharp] at a <;> simp [Nat.choose] at hK <;> omega

/-- With fewer contacts than the second column asks: at most one exceptional pair context, and it is not deficient on both sides. -/
theorem net_few (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (N : Net x v F Bl K a b A B) (h9 : F.card = 9)
    (hK : K.card < sharp (ActivePairs.pairs x v F).card 2) :
    (exceptional x v F Bl).card ≤ 1 ∧ ∀ t ∈ ActivePairs.pairs x v F, ¬Opposite x v Bl t := by
  constructor
  · by_contra h
    obtain ⟨M, hM, h2⟩ := Finset.exists_subset_card_eq (show 2 ≤ (exceptional x v F Bl).card by omega)
    have a := net_one hx hF N h9 hM (by omega)
    rw [h2] at a; omega
  · intro t ht ho
    have := net_both hx hF N h9 ht ho
    omega

theorem seven_few {b m : ℕ} (h7 : 7 ≤ b) (hb : b ≤ 9) (hK : m + b.choose 2 ≤ Nat.choose 9 2 + b ^ 2 / 3) : m < sharp b 2 := by
  interval_cases b <;> simp only [sharp] <;> simp [Nat.choose] at hK <;> omega

/-- Not deficient on both sides: there is a side on which every active ray of `t` has a blocker. -/
theorem good_side {t : Finset V} (h : ¬Opposite x v Bl t) : ∃ up, ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 → ∀ h ∈ t, ⟪x v, x h⟫_ℝ = 0 →
    ∃ y, Bl t u y ∧ Side x v h up y := by
  unfold Opposite Lacks at h
  push Not at h
  by_cases k : ∃ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 ∧ ∃ h ∈ t, ⟪x v, x h⟫_ℝ = 0 ∧ ∀ y, Bl t u y → ¬Side x v h true y
  · exact ⟨false, h k⟩
  · push Not at k; exact ⟨true, k⟩

/-- Outside the exceptional ones, every active ray has blockers on both sides. -/
theorem both_sides {t : Finset V} (ht : t ∈ ActivePairs.pairs x v F) (h : t ∉ exceptional x v F Bl) {u h' : V} (hu : u ∈ t)
    (au : ⟪x v, x u⟫_ℝ ≠ 0) (hh : h' ∈ t) (h0 : ⟪x v, x h'⟫_ℝ = 0) (up : Bool) : ∃ y, Bl t u y ∧ Side x v h' up y := by
  by_contra hcon
  push Not at hcon
  classical
  exact h (Finset.mem_filter.2 ⟨ht, u, hu, au, up, h', hh, h0, hcon⟩)
end

/-! ### Retained constraints -/

variable {R : V → V → Prop}

/-- Constraints that are dropped only help: `Forbids` with fewer constraints is the stronger statement. -/
theorem Forbids.forces (hR : Retained x R) (h : Forbids R F v) : Forces x F v := by
  intro c h1 h2
  exact h c h2 fun a ha b hb hab r => h1 a ha b hb hab (hR.orth a b r)

/-- **The order lemma with retained constraints** (056ae section 3, from 044): an active choice in every base contains a retained contact. -/
theorem select_kept (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) (S : Set V)
    (hS : ∀ t ∈ F, ∃ a ∈ t, a ∈ S ∧ ⟪x v, x a⟫_ℝ ≠ 0) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ a b, Contact x v A B a b ∧ R a b ∧ a ∈ S ∧ b ∈ S := by
  classical
  let U : Finset V := F.biUnion id
  have hU : ∀ t ∈ F, ∀ a ∈ t, a ∈ U := fun t ht a ha => Finset.mem_biUnion.2 ⟨t, ht, ha⟩
  let e := U.equivFin
  let g : V → ℕ := fun a => if h : a ∈ U then (e ⟨a, h⟩ : ℕ) else 0
  have gi : ∀ a ∈ U, ∀ b ∈ U, g a = g b → a = b := by
    intro a ha b hb h
    simp only [g, dite_eq_left ha, dite_eq_left hb] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  -- the first choice in every base
  have hw : ∀ t ∈ F, ∃ a ∈ t, a ∈ S ∧ ⟪x v, x a⟫_ℝ ≠ 0 ∧ ∀ w ∈ t, w ∈ S → ⟪x v, x w⟫_ℝ ≠ 0 → g w ≤ g a := by
    intro t ht
    obtain ⟨s, hs, hsS, hsv⟩ := hS t ht
    obtain ⟨a, ha, hm⟩ := Finset.exists_max_image (t.filter fun a => a ∈ S ∧ ⟪x v, x a⟫_ℝ ≠ 0) g ⟨s, Finset.mem_filter.2 ⟨hs, hsS, hsv⟩⟩
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2.1, ha.2.2, fun w hw h1 h2 => hm w (Finset.mem_filter.2 ⟨hw, h1, h2⟩)⟩
  let Win : Finset V → V → Prop := fun t a => a ∈ t ∧ a ∈ S ∧ ⟪x v, x a⟫_ℝ ≠ 0 ∧ ∀ w ∈ t, w ∈ S → ⟪x v, x w⟫_ℝ ≠ 0 → g w ≤ g a
  let P : V → Prop := fun a => ∃ t ∈ F, Win t a
  have wf : WellFounded fun a b : V => R a b ∧ g a < g b := (InvImage.wf g Nat.lt_wfRel.wf).mono fun _ _ h => h.2
  obtain ⟨D, hD⟩ := exists_greedy _ wf P
  obtain ⟨B, hB, hm⟩ := hf (insert v D) (Set.mem_insert _ _) (by
    have k : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ¬R a b := by
      intro a ha b hb hab h
      obtain ⟨⟨ta, hta, wa⟩, ma⟩ := (hD a).1 ha
      obtain ⟨⟨tb, htb, wb⟩, mb⟩ := (hD b).1 hb
      rcases lt_or_gt_of_ne (fun h => hab (gi a (hU ta hta a wa.1) b (hU tb htb b wb.1) h)) with h' | h'
      · exact mb a ⟨h, h'⟩ ha
      · exact ma b ⟨hR.symm _ _ h, h'⟩ hb
    have k' : ∀ a ∈ D, ¬R v a := by
      intro a ha h
      obtain ⟨⟨ta, hta, wa⟩, ma⟩ := (hD a).1 ha
      exact wa.2.2.1 (hR.orth _ _ h)
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact k' b hb
    · exact fun h => k' a ha (hR.symm _ _ h)
    · exact k a ha b hb hab)
  obtain ⟨b, hb⟩ := hw B hB
  have hbD : b ∉ D := fun h => hm b hb.1 (Set.mem_insert_of_mem _ h)
  have := mt (hD b).2 hbD
  push Not at this
  obtain ⟨a, ⟨hab, hlt⟩, ha⟩ := this ⟨B, hB, hb⟩
  obtain ⟨A, hA, wa⟩ := ((hD a).1 ha).1
  have o := hR.orth _ _ hab
  have haB : a ∉ B := fun h => hm a h (Set.mem_insert_of_mem _ ha)
  have hbA : b ∉ A := fun h => absurd (wa.2.2.2 b h hb.2.1 hb.2.2.1) (not_le.2 hlt)
  exact ⟨A, hA, B, hB, a, b, ⟨disj_of_orth hx (hF A hA).1 (hF B hB).1 wa.1 hb.1 haB hbA o, wa.1, hb.1, wa.2.2.1, hb.2.2.1, o⟩, hab, wa.2.1, hb.2.1⟩

/-- **When `y` blocks `u` at `t`**: `u ∈ t`, `y ∉ t`, and `u`, `y` are the ends of a retained contact, of any two bases. -/
theorem blocker_of (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) {t A B : Finset V} (ht : t ∈ F) (hB : B ∈ F) {u y : V}
    (c : Contact x v A B u y) (r : R u y) (hu : u ∈ t) (hy : y ∉ t) : Blocker x v R F t u y :=
  ⟨c.actB, r, B, hB, disj_of_orth hx (hF t ht).1 (hF B hB).1 hu c.memB (Finset.disjoint_left.1 c.disj c.memA) hy c.orth, c.memB⟩

theorem mem_kept (hR : Retained x R) {a b : V} : s(a, b) ∈ kept x v R F ↔ ActivePairs.Linked x v F a b ∧ R a b := by
  classical
  unfold kept
  rw [Finset.mem_filter, ActivePairs.mem_contacts]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨a, b, rfl, h⟩⟩
  rintro ⟨a', b', h, r⟩
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [r, hR.symm _ _ r]

theorem out_eq {α : Type} (s : Sym2 α) : s((Quot.out s).1, (Quot.out s).2) = s := Quot.out_eq s

/-- The contacts of 056ae in the general form. -/
theorem net_kept (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) :
    Net x v F (Blocker x v R F) (kept x v R F) (fun s => (Quot.out s).1) (fun s => (Quot.out s).2) (fun _ _ => True) (fun _ _ => True) := by
  have key : ∀ s ∈ kept x v R F, ActivePairs.Linked x v F (Quot.out s).1 (Quot.out s).2 ∧ R (Quot.out s).1 (Quot.out s).2 := fun s hs =>
    (mem_kept hR).1 (by rw [out_eq]; exact hs)
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun f hf' => ?_, fun s hs t ht _ h1 h2 => ?_, fun s hs t ht _ h1 h2 => ?_, fun s hs l hl t ht t' ht' _ h1 _ h2 h => ?_⟩
  · obtain ⟨⟨A, -, B, -, c⟩, -⟩ := key s hs; exact c.actA
  · obtain ⟨⟨A, -, B, -, c⟩, -⟩ := key s hs; exact c.actB
  · obtain ⟨⟨A, -, B, -, c⟩, -⟩ := key s hs; exact c.orth
  · obtain ⟨A, hA, B, hB, a, b, c, r, ⟨t, ht, e1⟩, s, hs, e2⟩ := select_kept hx hF hR hf {a | ∃ t ∈ F, f t = a} fun t ht =>
      ⟨f t, (hf' t ht).1, ⟨t, ht, rfl⟩, (hf' t ht).2⟩
    refine ⟨s(a, b), (mem_kept hR).2 ⟨⟨A, hA, B, hB, c⟩, r⟩, ?_⟩
    rcases Sym2.eq_iff.1 (out_eq s(a, b)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨t, ht, trivial, e1.trans h1.symm⟩, s, hs, trivial, e2.trans h2.symm⟩
    · exact ⟨⟨s, hs, trivial, e2.trans h1.symm⟩, t, ht, trivial, e1.trans h2.symm⟩
  · obtain ⟨⟨A, -, B, hB, c⟩, r⟩ := key s hs; exact blocker_of hx hF ht hB c r h1 h2
  · obtain ⟨⟨A, hA, B, hB, c⟩, r⟩ := key s hs
    exact blocker_of hx hF ht hA ⟨c.disj.symm, c.memB, c.memA, c.actB, c.actA, by rw [real_inner_comm]; exact c.orth⟩ (hR.symm _ _ r) h1 h2
  · rw [← out_eq s, ← out_eq l]
    rcases h with ⟨-, e1, -, e2⟩ | ⟨-, e1, -, e2⟩
    · rw [e1, e2]
    · rw [e1, e2]; exact Sym2.eq_swap

/-! ### Section 1 -/

/-- Fewer than nine bases never forbid `v` at one, also with fewer constraints (027c). -/
theorem nine_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) : 9 ≤ F.card :=
  ActivePairs.nine_le hx hF (hf.forces hR)

open Classical in
/-- **A list of at most nine bases that forbids `v` has exactly nine members, and all miss `v`.** -/
theorem nine_miss (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hR : Retained x R) (hf : Forbids R F v) (h9 : F.card ≤ 9) :
    F.card = 9 ∧ ∀ t ∈ F, v ∉ t := by
  have h1 : Forbids R (F.filter fun t => v ∉ t) v := by
    intro c hv hc
    obtain ⟨t, ht, h⟩ := hf c hv hc
    exact ⟨t, Finset.mem_filter.2 ⟨ht, fun h' => h v h' hv⟩, h⟩
  have h2 := nine_le hx (fun t ht => ⟨hF t (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩) hR h1
  have h3 := Finset.card_filter_le F fun t => v ∉ t
  have h4 := Finset.filter_card_eq (show (F.filter fun t => v ∉ t).card = F.card by omega)
  exact ⟨by omega, h4⟩

/-- **No active ray lacks all blockers** (from 056ac section 1): if the list without `t` no longer forbids `v` with all right angles. -/
theorem exists_blocker_of_needed (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) [DecidableEq (Finset V)]
    {t : Finset V} (ht : t ∈ F) (hn : ¬Forces x (F.erase t : Finset (Finset V)) v) {u : V} (hu : u ∈ t) (au : ⟪x v, x u⟫_ℝ ≠ 0) :
    ∃ y, Blocker x v R F t u y := by
  unfold Forces at hn
  push Not at hn
  obtain ⟨c, h1, h2, h3⟩ := hn
  have h4 : ∀ a ∈ c, a ∉ t := by
    intro a ha hat
    obtain ⟨s, hs, h⟩ := hf c h2 fun a ha b hb hab r => h1 a ha b hb hab (hR.orth _ _ r)
    by_cases e : s = t
    · exact h a (e ▸ hat) ha
    · obtain ⟨b, hb, hbc⟩ := h3 s (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨e, hs⟩))
      exact h b hb hbc
  obtain ⟨A, hA, B, hB, a, b, k, r, ha, hb⟩ := select_kept hx hF hR hf (insert u c) (fun s hs => by
    by_cases e : s = t
    · subst e; exact ⟨u, hu, Set.mem_insert _ _, au⟩
    · obtain ⟨a, ha, hac⟩ := h3 s (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨e, hs⟩))
      exact ⟨a, ha, Set.mem_insert_of_mem _ hac, h1 v h2 a hac fun e => (hF s hs).2 (e ▸ ha)⟩)
  have ne : a ≠ b := by rintro rfl; exact Finset.disjoint_left.1 k.disj k.memA k.memB
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact absurd rfl ne
    · exact ⟨b, blocker_of hx hF ht hB k r hu (h4 b hb)⟩
  · rcases hb with rfl | hb
    · exact ⟨a, blocker_of hx hF ht hA ⟨k.disj.symm, k.memB, k.memA, k.actB, k.actA, by rw [real_inner_comm]; exact k.orth⟩ (hR.symm _ _ r) hu (h4 a ha)⟩
    · exact absurd k.orth (h1 a ha b hb ne)

/-- The same for nine bases. -/
theorem exists_blocker (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) (h9 : F.card = 9)
    {t : Finset V} (ht : t ∈ F) {u : V} (hu : u ∈ t) (au : ⟪x v, x u⟫_ℝ ≠ 0) : ∃ y, Blocker x v R F t u y := by
  classical
  refine exists_blocker_of_needed hx hF hR hf ht (fun h => ?_) hu au
  have := ActivePairs.nine_le hx (fun s hs => hF s (Finset.mem_of_mem_erase hs)) h
  rw [Finset.card_erase_of_mem ht] at this
  omega

open Classical in
/-- **The maximum of `m`** (056ae section 1): `m + b (b - 1) / 2 ≤ n (n - 1) / 2 + ⌊b² / 3⌋`; for nine bases `m ≤ 36 - b (b - 1) / 2 + ⌊b² / 3⌋`. -/
theorem kept_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) :
    (kept x v R F).card + (ActivePairs.pairs x v F).card.choose 2 ≤ F.card.choose 2 + (ActivePairs.pairs x v F).card ^ 2 / 3 := by
  have key : ∀ s ∈ kept x v R F, ∃ P : Finset (Finset V), ∃ A ∈ F, ∃ B ∈ F, ∃ a b, P = {A, B} ∧ s = s(a, b) ∧ Contact x v A B a b := by
    intro s hs
    obtain ⟨⟨A, hA, B, hB, c⟩, -⟩ := (mem_kept hR).1 (by rw [out_eq]; exact hs)
    exact ⟨{A, B}, A, hA, B, hB, _, _, rfl, (out_eq s).symm, c⟩
  choose! g hg using key
  refine graph_bound ⟨hx, hF⟩ g (fun s hs => ?_) fun s hs l hl e => ?_
  · obtain ⟨A, hA, B, hB, a, b, e, -, c⟩ := hg s hs
    exact ⟨A, hA, B, hB, e, a, b, c⟩
  · obtain ⟨A, hA, B, hB, a, b, e1, rfl, c⟩ := hg s hs
    obtain ⟨A', hA', B', hB', a', b', e2, rfl, c'⟩ := hg l hl
    have : ({A, B} : Set (Finset V)) = {A', B'} := by
      have := congrArg (fun P : Finset (Finset V) => (P : Set (Finset V))) (e1.symm.trans (e.trans e2))
      simpa using this
    rcases pair_unique ⟨hx, hF⟩ hA hB c c' this with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

/-! ### Sections 3 and 4 -/

/-- **The table of 056ae** for `f ≤ 3` exceptional pair contexts among `b`: at least `table b f` retained contacts; even `sharp b f`. -/
theorem table_le_kept (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) (h9 : F.card = 9)
    {M : Finset (Finset V)} (hM : M ⊆ exceptional x v F (Blocker x v R F)) (h3 : M.card ≤ 3) :
    table (ActivePairs.pairs x v F).card M.card ≤ (kept x v R F).card ∧ sharp (ActivePairs.pairs x v F).card M.card ≤ (kept x v R F).card := by
  have := net_one hx hF (net_kept hx hF hR hf) h9 hM h3
  exact ⟨(table_le_sharp _ (h9 ▸ Finset.card_le_card pairs_sub) _ h3).trans this, this⟩

/-- **The second column for one pair context** that lacks blockers on both sides. -/
theorem opposite_le_kept (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) (h9 : F.card = 9)
    {t : Finset V} (ht : t ∈ ActivePairs.pairs x v F) (ho : Opposite x v (Blocker x v R F) t) :
    table (ActivePairs.pairs x v F).card 2 ≤ (kept x v R F).card ∧ sharp (ActivePairs.pairs x v F).card 2 ≤ (kept x v R F).card := by
  have := net_both hx hF (net_kept hx hF hR hf) h9 ht ho
  exact ⟨(table_le_sharp _ (h9 ▸ Finset.card_le_card pairs_sub) _ (by norm_num)).trans this, this⟩

/-- At most two exceptional pair contexts. -/
theorem exceptional_le_two (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) (h9 : F.card = 9) :
    (exceptional x v F (Blocker x v R F)).card ≤ 2 := net_two hx hF (net_kept hx hF hR hf) h9 (kept_le hx hF hR)

/-- **Theorem of 056ae.**  Nine orthogonal triples of distinct rays of ℝ³ forbid `v` at one, with some of the right angles as constraints.  Then at
all but at most two pair contexts `t` each of the two active rays `u` has blockers on both sides of the plane of `v` and `t`. -/
theorem two_exceptional (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hR : Retained x R) (hf : Forbids R F v) (h9 : F.card = 9) :
    ∃ S ⊆ ActivePairs.pairs x v F, S.card ≤ 2 ∧ ∀ t ∈ ActivePairs.pairs x v F, t ∉ S → ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 →
      ∀ h ∈ t, ⟪x v, x h⟫_ℝ = 0 → ∀ up, ∃ y, Blocker x v R F t u y ∧ Side x v h up y := by
  have hF' : ∀ t ∈ F, IsBase x t ∧ v ∉ t := fun t ht => ⟨hF t ht, (nine_miss hx hF hR hf h9.le).2 t ht⟩
  exact ⟨exceptional x v F (Blocker x v R F), exceptional_sub, exceptional_le_two hx hF' hR hf h9,
    fun t ht h u hu au h' hh h0 up => both_sides ht h hu au hh h0 up⟩

/-- **More than the text**: with seven, eight or nine pair contexts at most **one** is exceptional, and on one side both rays have blockers. -/
theorem one_exceptional_of_seven (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) (h9 : F.card = 9)
    (h7 : 7 ≤ (ActivePairs.pairs x v F).card) : (exceptional x v F (Blocker x v R F)).card ≤ 1 ∧
      ∀ t ∈ ActivePairs.pairs x v F, ∃ up, ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 → ∀ h ∈ t, ⟪x v, x h⟫_ℝ = 0 →
        ∃ y, Blocker x v R F t u y ∧ Side x v h up y := by
  have k := kept_le hx hF hR
  rw [h9] at k
  have := net_few hx hF (net_kept hx hF hR hf) h9 (seven_few h7 (h9 ▸ Finset.card_le_card pairs_sub) k)
  exact ⟨this.1, fun t ht => good_side (this.2 t ht)⟩

/-! ### Section 5 -/

/-- **Corollary for twelve bases**, from the bounds for `m` alone.  `hm` is what the text takes from 056v, 056z, 056bg and 056y: 2, 3 or 4 pair
contexts, and fewer than 30, 29, 27 retained contacts. -/
theorem twelve (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hR : Retained x R) (hf : Forbids R F v) (h9 : F.card = 9)
    (hm : ((ActivePairs.pairs x v F).card = 2 ∧ (kept x v R F).card < 30) ∨ ((ActivePairs.pairs x v F).card = 3 ∧ (kept x v R F).card < 29) ∨
      ((ActivePairs.pairs x v F).card = 4 ∧ (kept x v R F).card < 27)) : (exceptional x v F (Blocker x v R F)).card ≤ 1 ∧
      ∀ t ∈ ActivePairs.pairs x v F, ∃ up, ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 → ∀ h ∈ t, ⟪x v, x h⟫_ℝ = 0 →
        ∃ y, Blocker x v R F t u y ∧ Side x v h up y := by
  have := net_few hx hF (net_kept hx hF hR hf) h9 (by
    rcases hm with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> exact h)
  exact ⟨this.1, fun t ht => good_side (this.2 t ht)⟩

end TwoSidedRepairs
