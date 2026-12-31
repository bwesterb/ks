import TwoSidedRepairs.Main

/-!
# Two full and seven binary contexts (math-model 056al, sections 3 and 4)

Contacts between slots (occurrences) instead of rays; `K` is any set of retained contacts for which the slot problem is impossible.
The program `slot_arcs.py` is replaced by kernel checks (`Tab.lean`: `side5`, `corr5`; the table itself: `NineRequired.table5_ok`).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting NineRequired

namespace TwoSidedRepairs

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)} {K : Finset (Sym2 (Finset V × V))}

theorem slot_data (hK : K ⊆ slotContacts x v F) {s : Sym2 (Finset V × V)} (hs : s ∈ K) :
    (Quot.out s).1.1 ∈ F ∧ (Quot.out s).2.1 ∈ F ∧ Contact x v (Quot.out s).1.1 (Quot.out s).2.1 (Quot.out s).1.2 (Quot.out s).2.2 := by
  classical
  obtain ⟨h1, A, B, a, b, e, c⟩ := Finset.mem_filter.1 (hK hs)
  rw [← out_eq s, Finset.mk_mem_sym2_iff] at h1
  refine ⟨(Finset.mem_product.1 h1.1).1, (Finset.mem_product.1 h1.2).1, ?_⟩
  rcases Sym2.eq_iff.1 ((out_eq s).trans e) with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact c
  · exact ⟨c.disj.symm, c.memB, c.memA, c.actB, c.actA, by rw [real_inner_comm]; exact c.orth⟩

/-- The contacts of 056al in the general form. -/
theorem net_slots (hK : K ⊆ slotContacts x v F) (hf : SlotsForbid x v F K) :
    Net x v F (SlotBlocker K) K (fun s => (Quot.out s).1.2) (fun s => (Quot.out s).2.2) (fun s t => t = (Quot.out s).1.1)
      (fun s t => t = (Quot.out s).2.1) := by
  refine ⟨fun s hs => (slot_data hK hs).2.2.actA, fun s hs => (slot_data hK hs).2.2.actB, fun s hs => (slot_data hK hs).2.2.orth, fun f hf' => ?_,
    fun s hs t _ e _ _ => ?_, fun s hs t _ e _ _ => ?_, fun s hs l hl t _ t' _ e1 _ e2 _ h => ?_⟩
  · obtain ⟨A, hA, B, hB, h⟩ := hf f hf'
    refine ⟨_, h, ?_⟩
    rcases Sym2.eq_iff.1 (out_eq s((A, f A), (B, f B))) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨⟨A, hA, by rw [e1], by rw [e1]⟩, B, hB, by rw [e2], by rw [e2]⟩
    · exact ⟨⟨B, hB, by rw [e1], by rw [e1]⟩, A, hA, by rw [e2], by rw [e2]⟩
  · refine ⟨(Quot.out s).2.1, ?_⟩
    rw [e, Prod.mk.eta, Prod.mk.eta, out_eq]; exact hs
  · refine ⟨(Quot.out s).1.1, ?_⟩
    rw [e, Prod.mk.eta, Prod.mk.eta, Sym2.eq_swap, out_eq]; exact hs
  · rw [← out_eq s, ← out_eq l]
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rw [Prod.ext (e1.symm.trans h1) h2.symm, Prod.ext (e2.symm.trans h3) h4.symm]
    · rw [Prod.ext (e1.symm.trans h1) h2.symm, Prod.ext (e2.symm.trans h3) h4.symm]; exact Sym2.eq_swap

/-- **The easy half of the splitting**: if the slot problem is impossible, `F` forbids `v` at one. -/
theorem SlotsForbid.forces (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hK : K ⊆ slotContacts x v F) (hf : SlotsForbid x v F K) : Forces x F v := by
  intro c h1 h2
  by_contra hcon
  push Not at hcon
  have : ∀ t, ∃ a, t ∈ F → a ∈ t ∧ a ∈ c := fun t => by
    by_cases ht : t ∈ F
    · obtain ⟨a, ha, hac⟩ := hcon t (Finset.mem_coe.2 ht); exact ⟨a, fun _ => ⟨ha, hac⟩⟩
    · exact ⟨v, fun h => absurd h ht⟩
  choose f hf' using this
  obtain ⟨k, hk, ⟨t, ht, -, e1⟩, s, hs, -, e2⟩ := (net_slots hK hf).hit f fun t ht =>
    ⟨(hf' t ht).1, h1 v h2 _ (hf' t ht).2 fun e => (hF t ht).2 (e ▸ (hf' t ht).1)⟩
  have c' := (slot_data hK hk).2.2
  have o := c'.orth
  have ne : (Quot.out k).1.2 ≠ (Quot.out k).2.2 := fun e => Finset.disjoint_left.1 c'.disj c'.memA (e ▸ c'.memB)
  exact h1 _ (e1 ▸ (hf' t ht).2) _ (e2 ▸ (hf' s hs).2) ne o

/-- **All slots need a contact**: nine bases, any slot `(t, u)`. -/
theorem slot_needed (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hK : K ⊆ slotContacts x v F) (hf : SlotsForbid x v F K) (h9 : F.card ≤ 9)
    {t : Finset V} (ht : t ∈ F) {u : V} (hu : u ∈ t) (au : ⟪x v, x u⟫_ℝ ≠ 0) : ∃ y, SlotBlocker K t u y := by
  classical
  have hn : ¬Forces x (F.erase t : Finset (Finset V)) v := fun h => by
    have := ActivePairs.nine_le hx (fun s hs => hF s (Finset.mem_of_mem_erase hs)) h
    rw [Finset.card_erase_of_mem ht] at this
    omega
  unfold Forces at hn
  push Not at hn
  obtain ⟨c, h1, h2, h3⟩ := hn
  have : ∀ s, ∃ a, s ∈ F → a ∈ s ∧ ⟪x v, x a⟫_ℝ ≠ 0 ∧ (s = t → a = u) ∧ (s ≠ t → a ∈ c) := fun s => by
    by_cases e : s = t
    · exact ⟨u, fun _ => ⟨e ▸ hu, au, fun _ => rfl, fun h => absurd e h⟩⟩
    by_cases hs : s ∈ F
    · obtain ⟨a, ha, hac⟩ := h3 s (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨e, hs⟩))
      exact ⟨a, fun _ => ⟨ha, h1 v h2 _ hac fun e => (hF s hs).2 (e ▸ ha), fun h => absurd h e, fun _ => hac⟩⟩
    · exact ⟨v, fun h => absurd h hs⟩
  choose f hf' using this
  obtain ⟨A, hA, B, hB, hk⟩ := hf f fun s hs => ⟨(hf' s hs).1, (hf' s hs).2.1⟩
  by_cases eA : A = t
  · exact ⟨f B, B, by rw [← (hf' A hA).2.2.1 eA, ← eA]; exact hk⟩
  by_cases eB : B = t
  · exact ⟨f A, A, by rw [← (hf' B hB).2.2.1 eB, ← eB, Sym2.eq_swap]; exact hk⟩
  exfalso
  obtain ⟨-, A', B', a, b, e, c'⟩ := Finset.mem_filter.1 (hK hk)
  have ne : a ≠ b := fun e => Finset.disjoint_left.1 c'.disj c'.memA (e ▸ c'.memB)
  have ca := (hf' A hA).2.2.2 eA
  have cb := (hf' B hB).2.2.2 eB
  rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [Prod.mk.injEq] at e1 e2 <;> rw [e1.2] at ca <;> rw [e2.2] at cb
  · exact h1 a ca b cb ne c'.orth
  · exact h1 a cb b ca ne c'.orth

/-- **The graph bound for slots**: `m ≤ 31` for two full and seven binary contexts. -/
theorem slots_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hK : K ⊆ slotContacts x v F) :
    K.card + (ActivePairs.pairs x v F).card.choose 2 ≤ F.card.choose 2 + (ActivePairs.pairs x v F).card ^ 2 / 3 := by
  classical
  refine graph_bound ⟨hx, hF⟩ (fun s => {(Quot.out s).1.1, (Quot.out s).2.1}) (fun s hs => ?_) fun s hs l hl e => ?_
  · obtain ⟨h1, h2, c⟩ := slot_data hK hs
    exact ⟨_, h1, _, h2, rfl, _, _, c⟩
  · obtain ⟨h1, h2, c⟩ := slot_data hK hs
    obtain ⟨-, -, c'⟩ := slot_data hK hl
    have := congrArg (fun P : Finset (Finset V) => (P : Set (Finset V))) e
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    rw [← out_eq s, ← out_eq l]
    rcases pair_unique ⟨hx, hF⟩ h1 h2 c c' this with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · rw [Prod.ext e1 e3, Prod.ext e2 e4]
    · rw [Prod.ext e1 e3, Prod.ext e2 e4]; exact Sym2.eq_swap

/-- **Theorem of 056al, section 3.**  Nine orthogonal triples of distinct rays of ℝ³ that miss `v`, seven of them leaving a pair; the slot problem is
impossible with the retained contacts `K`.  Then there are at most 31 contacts; every slot has one; for all but at most one of the seven pair contexts
both slots have contacts on both sides; at every pair context there is a side on which both slots have contacts; and if an exception occurs there
are at least 15 contacts. -/
theorem seven_binary (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hK : K ⊆ slotContacts x v F) (hf : SlotsForbid x v F K) (h9 : F.card = 9)
    (h7 : (ActivePairs.pairs x v F).card = 7) :
    K.card ≤ 31 ∧
    (∀ t ∈ F, ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 → ∃ y, SlotBlocker K t u y) ∧
    (∃ S ⊆ ActivePairs.pairs x v F, S.card ≤ 1 ∧ (S.Nonempty → 15 ≤ K.card) ∧ ∀ t ∈ ActivePairs.pairs x v F, t ∉ S →
      ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 → ∀ h ∈ t, ⟪x v, x h⟫_ℝ = 0 → ∀ up, ∃ y, SlotBlocker K t u y ∧ Side x v h up y) ∧
    ∀ t ∈ ActivePairs.pairs x v F, ∃ up, ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 → ∀ h ∈ t, ⟪x v, x h⟫_ℝ = 0 →
        ∃ y, SlotBlocker K t u y ∧ Side x v h up y := by
  have k := slots_le hx hF hK
  have N := net_slots hK hf
  have few := net_few hx hF N h9 (seven_few (by omega) (by omega) (h9 ▸ k))
  rw [h9, h7] at k
  refine ⟨by simp [Nat.choose] at k; omega, fun t ht u hu au => slot_needed hx hF hK hf h9.le ht hu au,
    ⟨exceptional x v F (SlotBlocker K), exceptional_sub, few.1, fun hn => ?_, fun t ht h u hu au h' hh h0 up => both_sides ht h hu au hh h0 up⟩,
    fun t ht => good_side (few.2 t ht)⟩
  have := net_one hx hF N h9 le_rfl (few.1.trans (by norm_num))
  rw [h7, le_antisymm few.1 hn.card_pos] at this
  exact this

/-- **The other numbers of binary contexts** (not in the text): at most two exceptional pair contexts, at most one if there are seven or more. -/
theorem slots_exceptional (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hK : K ⊆ slotContacts x v F) (hf : SlotsForbid x v F K) (h9 : F.card = 9) :
    (exceptional x v F (SlotBlocker K)).card ≤ 2 ∧ (7 ≤ (ActivePairs.pairs x v F).card → (exceptional x v F (SlotBlocker K)).card ≤ 1) :=
  ⟨net_two hx hF (net_slots hK hf) h9 (slots_le hx hF hK), fun h7 =>
    (net_few hx hF (net_slots hK hf) h9 (seven_few h7 (h9 ▸ Finset.card_le_card pairs_sub) (h9 ▸ slots_le hx hF hK))).1⟩

/-- **The splitting theorem of 056al, sections 1 and 2**, for the list `F`: if `F` forbids `v` at one, the slot problem with all contacts is
impossible.  Formalised separately (library `SplitSlots`, `forces_iff_slots`, for at most two full contexts); here a named hypothesis.
`optional/Split.lean` derives it from that library. -/
def Splits (x : V → E) (v : V) (F : Finset (Finset V)) : Prop := Forces x F v → SlotsForbid x v F (slotContacts x v F)

/-- **The two parts of 056al together**: nine triples that forbid `v`, seven of them pair contexts, all contacts retained. -/
theorem seven_forced (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (split : Splits x v F) (hf : Forces x F v) (h9 : F.card = 9)
    (h7 : (ActivePairs.pairs x v F).card = 7) :
    (slotContacts x v F).card ≤ 31 ∧ (exceptional x v F (SlotBlocker (slotContacts x v F))).card ≤ 1 ∧
      ∀ t ∈ ActivePairs.pairs x v F, ∃ up, ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 → ∀ h ∈ t, ⟪x v, x h⟫_ℝ = 0 →
        ∃ y, SlotBlocker (slotContacts x v F) t u y ∧ Side x v h up y :=
  ⟨(seven_binary hx hF subset_rfl (split hf) h9 h7).1, (slots_exceptional hx hF subset_rfl (split hf) h9).2 h7.ge,
    (seven_binary hx hF subset_rfl (split hf) h9 h7).2.2.2⟩

end TwoSidedRepairs
