import ActivePairs.Repair

/-!
# At most two pairs with a choice of contact degree one: main theorems (math-model 056aa, sections 1 to 3)

No hypothesis is left: the angular tables of 027b, the new prices `D` of 056aa and the last arithmetic are checked by the kernel.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting NineRequired

namespace ActivePairs

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

/-! ### Section 1 -/

/-- The nine triples of the text are different and miss `v`; fewer than nine never forbid `v` at one (027c). -/
theorem nine_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) : 9 ≤ F.card := basePrice_nine x v F hx hF hf

open Classical in
/-- **At most one contact for each two bases**: `m ≤ n (n - 1) / 2`, so `m ≤ 36` for nine bases. -/
theorem contacts_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) : (contacts x v F).card ≤ F.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  have key : ∀ s ∈ contacts x v F, ∃ P, P ∈ F.powersetCard 2 ∧ ∃ A ∈ F, ∃ B ∈ F, ∃ a b, P = {A, B} ∧ s = s(a, b) ∧ NineRequired.Contact x v A B a b := by
    intro s hs
    obtain ⟨a, b, rfl, A, hA, B, hB, h⟩ := (Finset.mem_filter.1 hs).2
    have ne : A ≠ B := by rintro rfl; exact Finset.disjoint_left.1 h.disj h.memA h.memA
    exact ⟨{A, B}, Finset.mem_powersetCard.2 ⟨by simp [Finset.insert_subset_iff, hA, hB], Finset.card_pair ne⟩, A, hA, B, hB, a, b, rfl, rfl, h⟩
  choose! g h1 h2 using key
  refine Finset.card_le_card_of_injOn g h1 fun s hs s' hs' e => ?_
  obtain ⟨A, hA, B, hB, a, b, e1, rfl, c⟩ := h2 s hs
  obtain ⟨A', hA', B', hB', a', b', e2, rfl, c'⟩ := h2 s' hs'
  rw [e, e2] at e1
  have m1 : A' ∈ ({A, B} : Finset (Finset V)) := e1 ▸ by simp
  have m2 : B' ∈ ({A, B} : Finset (Finset V)) := e1 ▸ by simp
  have ne : A' ≠ B' := by rintro rfl; exact Finset.disjoint_left.1 c'.disj c'.memA c'.memA
  simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
  rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
  · exact absurd rfl ne
  · obtain ⟨rfl, rfl⟩ := contact_unique hx (hF _ hA).1 (hF _ hB).1 c c'
    rfl
  · obtain ⟨rfl, rfl⟩ := contact_unique hx (hF _ hA).1 (hF _ hB).1 c
      ⟨c'.disj.symm, c'.memB, c'.memA, c'.actB, c'.actA, by rw [real_inner_comm]; exact c'.orth⟩
    exact Sym2.eq_swap
  · exact absurd rfl ne

open Classical in
/-- **Every active ray of a needed base has a contact**: if the list without the base `t` no longer forbids `v` at one, every active ray
of `t` is an end of a contact.  Any number of bases. -/
theorem one_le_deg_of_needed (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) {t : Finset V} {u : V} (ht : t ∈ F)
    (hn : ¬Forces x (F.erase t : Finset (Finset V)) v) (hu : u ∈ t) (hau : ⟪x v, x u⟫_ℝ ≠ 0) : 1 ≤ deg x v F u := by
  unfold Forces at hn
  push Not at hn
  obtain ⟨c, h1, h2, h3⟩ := hn
  obtain ⟨A, hA, B, hB, a, b, hc, ha, hb⟩ := select hx hF hf (insert u c) (fun s hs => by
    by_cases e : s = t
    · subst e; exact ⟨u, hu, Set.mem_insert _ _, hau⟩
    · obtain ⟨a, ha, hac⟩ := h3 s (by simpa using ⟨hs, e⟩)
      exact ⟨a, ha, Set.mem_insert_of_mem _ hac, h1 v h2 a hac fun e => (hF s hs).2 (e ▸ ha)⟩)
  have l : Linked x v F a b := ⟨A, hA, B, hB, hc⟩
  have ne := linked_ne l
  have : ∃ b, Linked x v F u b := by
    rcases ha with rfl | ha
    · exact ⟨b, l⟩
    rcases hb with rfl | hb
    · exact ⟨a, linked_symm l⟩
    · exact absurd hc.orth (h1 a ha b hb ne)
  obtain ⟨b, hb⟩ := this
  exact Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨linked_rays (linked_symm hb), hb⟩⟩

open Classical in
/-- **First claim of 056aa**: nine bases forbid `v` at one; then every active ray has contact degree at least one. -/
theorem one_le_deg (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h9 : F.card = 9) {t : Finset V} {u : V}
    (ht : t ∈ F) (hu : u ∈ t) (hau : ⟪x v, x u⟫_ℝ ≠ 0) : 1 ≤ deg x v F u := by
  refine one_le_deg_of_needed hx hF hf ht (fun h => ?_) hu hau
  have := nine_le hx (fun s hs => hF s (Finset.mem_of_mem_erase hs)) h
  rw [Finset.card_erase_of_mem ht] at this
  omega

/-! ### Sections 2 and 3 -/

open Classical in
/-- Inequality (2) for one list of whole numbers: `b` pair contexts, `f` of them with a marked end, `m` contacts, `q` the sum of the
contact degrees of the marked rays. -/
theorem repair_nat (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) {d : Data} {L B C D : ℕ} (hd : d.OK L B C)
    (hr : repOK d C D = true) (hq : posOK d = true) (S : Finset V) :
    d.P + ((pairs x v F).card - (marked x v F S).card) * B + (F.card - (pairs x v F).card) * L ≤
      (F.card - (marked x v F S).card) * d.P + (contacts x v F).card * C + (∑ a ∈ S, deg x v F a) * D := by
  have h := repair hx hF hf (isTable hd) (isRepair hd hr hq) S
  have s1 : marked x v F S ⊆ pairs x v F := Finset.filter_subset _ _
  have s2 : pairs x v F ⊆ F := Finset.filter_subset _ _
  have e1 : (F \ marked x v F S).filter (Touched x v) = pairs x v F \ marked x v F S := by
    ext t; simp only [Finset.mem_filter, Finset.mem_sdiff, pairs]; tauto
  have e2 : (F \ marked x v F S).filter (fun t => ¬Touched x v t) = F \ pairs x v F := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, fun k => h.2 (Finset.mem_filter.1 k).2⟩,
      fun h => ⟨⟨h.1, fun k => h.2 (s1 k)⟩, fun k => h.2 (Finset.mem_filter.2 ⟨h.1, k⟩)⟩⟩
  rw [Data.P_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, e1, e2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Finset.card_sdiff_of_subset s1, Finset.card_sdiff_of_subset s2, Finset.card_sdiff_of_subset (s1.trans s2)] at h
  have : ((d.P + ((pairs x v F).card - (marked x v F S).card) * B + (F.card - (pairs x v F).card) * L : ℕ) : ℝ) ≤
      (((F.card - (marked x v F S).card) * d.P + (contacts x v F).card * C + (∑ a ∈ S, deg x v F a) * D : ℕ) : ℝ) := by
    push_cast at h ⊢; linarith
  exact_mod_cast this

/-- **Inequality (2) of 056aa with the three tables**, for any number of bases and any set `S` of marked rays. -/
theorem inequality_two (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (S : Finset V) :
    let n := F.card; let b := (pairs x v F).card; let f := (marked x v F S).card
    let m := (contacts x v F).card; let q := ∑ a ∈ S, deg x v F a
    100000000012 + (b - f) * 88546262452 + (n - b) * 89418754550 ≤ (n - f) * 100000000012 + m * 485674784 + q * 5726800000 ∧
    100000000014 + (b - f) * 88788620592 + (n - b) * 89000341586 ≤ (n - f) * 100000000014 + m * 445812166 + q * 5605600000 ∧
    100000000012 + (b - f) * 89216867955 + (n - b) * 87405088695 ≤ (n - f) * 100000000012 + m * 314758474 + q * 5392300000 := by
  have h3 := repair_nat hx hF hf table3_ok rep3 pos3 S
  have h4 := repair_nat hx hF hf table4_ok rep4 pos4 S
  have h5 := repair_nat hx hF hf table5_ok rep5 pos5 S
  rw [table3_P] at h3
  rw [table4_P] at h4
  rw [table5_P] at h5
  exact ⟨h3, h4, h5⟩

open Classical in
/-- Marked endpoints of low pairs, one for each member of `M`. -/
theorem exists_marks (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) {M : Finset (Finset V)} (hM : M ⊆ lowPairs x v F) :
    ∃ S : Finset V, marked x v F S = M ∧ ∑ a ∈ S, deg x v F a = M.card := by
  have key : ∀ t ∈ M, ∃ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 ∧ deg x v F a = 1 := fun t ht => (Finset.mem_filter.1 (hM ht)).2
  have : Nonempty V := ⟨v⟩
  choose! u u1 u2 u3 using key
  have pr : ∀ t ∈ M, t ∈ pairs x v F := fun t ht => (Finset.mem_filter.1 (hM ht)).1
  have sep : ∀ t ∈ M, ∀ s ∈ pairs x v F, u t ∈ s → s = t := by
    intro t ht s hs h
    by_contra ne
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 (pr t ht)
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hs
    exact u2 t ht (touched_share hx (hF s b1).1 (hF t a1).1 (hF s b1).2 (hF t a1).2 b2 a2 ne h (u1 t ht))
  refine ⟨M.image u, ?_, ?_⟩
  · ext t
    constructor
    · intro h
      obtain ⟨h1, a, ha, -, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h2
      exact sep s hs t h1 ha ▸ hs
    · exact fun h => Finset.mem_filter.2 ⟨pr t h, u t, u1 t h, u2 t h, Finset.mem_image_of_mem u h⟩
  · rw [Finset.sum_image fun s hs t ht e => sep t ht s (pr s hs) (by rw [show u t = u s from e.symm]; exact u1 s hs), Finset.sum_congr rfl u3, Finset.sum_const, smul_eq_mul, mul_one]

/-- The arithmetic of the table. -/
theorem table_arith {b f m : ℕ} (hb : b ≤ 9) (hf : f ≤ 3) (hfb : f ≤ b)
    (h3 : 100000000012 + (b - f) * 88546262452 + (9 - b) * 89418754550 ≤ (9 - f) * 100000000012 + m * 485674784 + f * 5726800000)
    (h4 : 100000000014 + (b - f) * 88788620592 + (9 - b) * 89000341586 ≤ (9 - f) * 100000000014 + m * 445812166 + f * 5605600000)
    (h5 : 100000000012 + (b - f) * 89216867955 + (9 - b) * 87405088695 ≤ (9 - f) * 100000000012 + m * 314758474 + f * 5392300000) :
    table b f ≤ m := by
  interval_cases f <;> interval_cases b <;> simp only [table] <;> omega

theorem lowPairs_sub : lowPairs x v F ⊆ pairs x v F := Finset.filter_subset _ _

open Classical in
theorem mem_lowPairs {t : Finset V} : t ∈ lowPairs x v F ↔ t ∈ F ∧ Touched x v t ∧ ∃ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 ∧ deg x v F a = 1 := by
  unfold lowPairs pairs
  rw [Finset.mem_filter, Finset.mem_filter, and_assoc]

open Classical in
/-- **The table of 056aa.**  Nine bases forbid `v` at one, `b` of them leave a pair, and `M` is a set of `f ≤ 3` pair contexts each with an
endpoint of contact degree one: then there are at least `table b f` contacts. -/
theorem table_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h9 : F.card = 9) {M : Finset (Finset V)}
    (hM : M ⊆ lowPairs x v F) (h3 : M.card ≤ 3) : table (pairs x v F).card M.card ≤ (contacts x v F).card := by
  obtain ⟨S, h1, h2⟩ := exists_marks hx hF hM
  have h := inequality_two hx hF hf S
  simp only [h1, h2, h9] at h
  exact table_arith (h9 ▸ Finset.card_le_card (Finset.filter_subset _ _)) h3 (Finset.card_le_card (hM.trans lowPairs_sub)) h.1 h.2.1 h.2.2

open Classical in
/-- **Main theorem of 056aa.**  Nine bases forbid `v` at one: at most two of their pair contexts have an endpoint of contact degree
one. -/
theorem two_low (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h9 : F.card = 9) : (lowPairs x v F).card ≤ 2 := by
  by_contra h
  obtain ⟨M, hM, h3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (lowPairs x v F).card by omega)
  have a := table_le hx hF hf h9 hM h3.le
  have b := contacts_le hx hF
  have c : 3 ≤ (pairs x v F).card := h3 ▸ Finset.card_le_card (hM.trans lowPairs_sub)
  have d : (pairs x v F).card ≤ 9 := h9 ▸ Finset.card_le_card (Finset.filter_subset _ _)
  rw [h9, show Nat.choose 9 2 = 36 by decide] at b
  rw [h3] at a
  generalize (pairs x v F).card = n at a c d
  interval_cases n <;> simp only [table] at a <;> omega

/-- The value of the text: the largest of the three quotients, rounded up. -/
def quotient (b f : ℕ) : ℤ :=
  let r (L B C P D : ℤ) : ℤ := -(-((9 - b) * L + (b - f) * B - (8 - f) * P - f * D) / C)
  max (r 89418754550 88546262452 485674784 100000000012 5726800000)
    (max (r 89000341586 88788620592 445812166 100000000014 5605600000) (r 87405088695 89216867955 314758474 100000000012 5392300000))

/-- The table is exactly what inequality (2) gives. -/
theorem table_exact : ∀ b ≤ 9, ∀ f ≤ 3, 1 ≤ f → f ≤ b → (table b f : ℤ) = quotient b f := by decide +kernel

end ActivePairs
