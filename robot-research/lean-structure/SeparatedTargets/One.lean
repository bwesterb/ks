import SeparatedTargets.Basic

/-! # Section 1 of 055e: one source

`F.card ≤ 11` means: exactly eleven (`Listed.eleven`). -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts Classical

namespace SeparatedTargets

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {A B D t : Finset V} {a b u v w f g : V} {c : Set V}

/-- **Deleting the source base forces the target to 1.**  Any number of bases. -/
theorem forced (h : Listed x F) (s : Source x F A a v) (hc : Colours (orthGraph x) (F.erase A) c) : v ∈ c := by
  obtain ⟨b, hb, hv⟩ := restore h (S := {a}) (A := fun _ => A) (τ := fun _ => v) (c := c)
    (fun b hb => by rw [Finset.mem_singleton.1 hb]; exact s)
    (fun b hb d hd => by rw [Finset.mem_singleton.1 hb, Finset.mem_singleton.1 hd]; exact (orthGraph x).loopless.irrefl a)
    (by rwa [Finset.image_singleton, Finset.sdiff_singleton_eq_erase])
  exact hv

/-- With at most eleven bases the other ten do have a colouring, and the target lies in one of them. -/
theorem forcesOne (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) : ForcesOne (orthGraph x) (F.erase A) v :=
  ⟨exists_colouring h.rays (fun t ht => h.base t (Finset.mem_of_mem_erase ht)) (by rw [Finset.card_erase_of_mem s.base]; omega),
    fun _ hc => forced h s hc⟩

/-- **Every other neighbour of a target is in at most `T - 10` bases.** -/
theorem target_neighbour (h : Listed x F) (s : Source x F A a v) (hw : (orthGraph x).Adj v w) (hwa : w ≠ a) : 10 + mult F w ≤ F.card := by
  have hwA : w ∉ A := fun k => hwa (s.unique_in h k hw)
  have h1 := never (u := w) h.rays (fun t ht => h.base t (Finset.mem_of_mem_erase ht)) fun c hc hwc => hc.indep v (forced h s hc) w hwc hw
  rw [mult_erase hwA, Finset.card_erase_of_mem s.base] at h1
  have := Finset.card_pos.2 ⟨A, s.base⟩
  omega

/-- **All neighbours of a target are private** (eleven bases). -/
theorem target_private (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hw : (orthGraph x).Adj v w) : mult F w ≤ 1 := by
  by_cases k : w = a
  · rw [k, s.mult]
  · have := target_neighbour h s hw k; omega

/-- **At most `T - 10` sources have the same target**. -/
theorem same_target (h : Listed x F) {S : Finset V} {A : V → Finset V} (hs : ∀ a ∈ S, Source x F (A a) a v) :
    S.card + 10 ≤ F.card := by
  have hn : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b := fun a ha b hb k => by
    have hb' : b ∈ A a := ((hs a ha).near b k).resolve_right (hs b hb).adj.1
    exact k.1 ((hs a ha).unique_in h hb' (hs b hb).adj.symm).symm
  have hF : ∀ t ∈ F \ S.image A, IsBase x t := fun t ht => h.base t (Finset.mem_sdiff.1 ht).1
  have h1 : ∀ c, Colours (orthGraph x) (F \ S.image A) c → v ∈ c := fun c hc => (restore h hs hn hc).elim fun _ k => k.2
  have h2 := card_dropped h hs hn
  by_contra hlt
  obtain ⟨c, hc, hv⟩ := zero_possible h.rays hF (by omega) v
  exact hv (h1 c hc)

/-- **The targets are distinct** (eleven bases). -/
theorem targets_distinct (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (s' : Source x F B b v) : a = b := by
  by_contra hab
  have := same_target h (S := {a, b}) (A := fun z => if z = a then A else B) (v := v) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · simpa using s
    · rw [Finset.mem_singleton.1 hz]; simpa [Ne.symm hab] using s')
  rw [Finset.card_pair hab] at this; omega

/-! ### The mates of a target -/

/-- **Deleting the source base and a base through the target forces the other two rays of that base to 0.**  Any number of bases. -/
theorem mate_never (h : Listed x F) (s : Source x F A a v) (hB : B ∈ F) (hv : v ∈ B) (hf : f ∈ B) (hfv : f ≠ v)
    (hc : Colours (orthGraph x) ((F.erase A).erase B) c) : f ∉ c := fun hfc =>
  hc.indep v (forced h s ⟨hc.indep, fun t ht => by
    by_cases k : t = B
    · exact ⟨f, k ▸ hf, hfc⟩
    · exact hc.meets t (Finset.mem_erase.2 ⟨k, ht⟩)⟩) f hfc (mates_adj h hB hv hf hfv.symm)

theorem not_source_base (s : Source x F A a v) (hv : v ∈ B) : B ≠ A := fun e => s.out (e ▸ hv)

/-- The step "assign that neighbour zero, then select `f`".  It needs that the target is 0 or is in no base except `B`. -/
theorem no_select (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hB : B ∈ F) (hv : v ∈ B) (hf : f ∈ B) (hfv : f ≠ v)
    (hc : Colours (orthGraph x) ((F.erase A).erase B) c) (h1 : ∀ w, (orthGraph x).Adj f w → w ∉ B → w ∉ c)
    (h2 : v ∉ c ∨ ∀ t ∈ F, v ∈ t → t = B) : False := by
  have hp : ∀ w ∈ B, w ∈ c → ∀ t ∈ F, w ∈ t → t = B := by
    intro w hw hwc t ht hwt
    by_cases k : w = v
    · subst k; exact h2.elim (fun m => (m hwc).elim) fun m => m t ht hwt
    · exact only_of_le (target_private h hT s (mates_adj h hB hv hw (Ne.symm k))) hB hw ht hwt
  have := forced h s (c := insert f (c \ ↑B)) ⟨?_, fun t ht => ?_⟩
  · rcases this with k | k
    · exact hfv k.symm
    · exact k.2 hv
  · rintro p (rfl | hp') q (rfl | hq') k
    · exact k.1 rfl
    · exact h1 q k hq'.2 hq'.1
    · exact h1 p k.symm hp'.2 hp'.1
    · exact hc.indep p hp'.1 q hq'.1 k
  · by_cases k : t = B
    · exact ⟨f, k ▸ hf, Or.inl rfl⟩
    · obtain ⟨w, hw, hwc⟩ := hc.meets t (Finset.mem_erase.2 ⟨k, ht⟩)
      exact ⟨w, hw, Or.inr ⟨hwc, fun m => k (hp w m hwc t (Finset.mem_of_mem_erase ht) hw)⟩⟩

theorem card_two (s : Source x F A a v) (hB : B ∈ F) (hv : v ∈ B) : ((F.erase A).erase B).card + 2 = F.card := by
  have h1 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨not_source_base s hv, hB⟩)
  have h2 := Finset.card_erase_add_one s.base
  omega

theorem base_two (h : Listed x F) : ∀ t ∈ (F.erase A).erase B, IsBase x t := fun t ht =>
  h.base t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))

/-- **A mate of a private target has at least two extra neighbours.** -/
theorem mate_two_extra (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hB : B ∈ F) (hv : v ∈ B) (hf : f ∈ B) (hfv : f ≠ v)
    (hone : mult F v = 1) (g : V) : ∃ g', (orthGraph x).Adj f g' ∧ g' ∉ B ∧ g' ≠ g := by
  by_contra hno
  push Not at hno
  obtain ⟨c, hc, hg⟩ := zero_possible h.rays (base_two (A := A) (B := B) h) (by have := card_two s hB hv; omega) g
  exact no_select h hT s hB hv hf hfv hc (fun w k1 k2 k3 => hg (hno w k1 k2 ▸ k3)) (Or.inr fun t ht => only_of_le hone.le hB hv ht)

/-- A mate of any target has at least one extra neighbour. -/
theorem mate_one_extra (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hB : B ∈ F) (hv : v ∈ B) (hf : f ∈ B) (hfv : f ≠ v) :
    ∃ g, (orthGraph x).Adj f g ∧ g ∉ B := by
  by_contra hno
  push Not at hno
  obtain ⟨c, hc, hg⟩ := zero_possible h.rays (base_two (A := A) (B := B) h) (by have := card_two s hB hv; omega) v
  exact no_select h hT s hB hv hf hfv hc (fun w k1 k2 => (k2 (hno w k1)).elim) (Or.inl hg)

/-- **What the argument of the text gives for every target**, private or centre: a mate `f` has two extra neighbours, or it is itself a
source in `B`, the target is in a second base, and then nine bases that miss `f` never let it be 1: the least number possible. -/
theorem mate_cases (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hB : B ∈ F) (hv : v ∈ B) (hf : f ∈ B) (hfv : f ≠ v) :
    (∀ g, ∃ g', (orthGraph x).Adj f g' ∧ g' ∉ B ∧ g' ≠ g) ∨
    (2 ≤ mult F v ∧ ∃ g, Source x F B f g ∧ ((F.erase A).erase B).card = 9 ∧ (∀ t ∈ (F.erase A).erase B, f ∉ t) ∧
      ∀ c, Colours (orthGraph x) ((F.erase A).erase B) c → f ∉ c ∧ (v ∈ c ∨ g ∈ c)) := by
  by_cases k : ∀ g, ∃ g', (orthGraph x).Adj f g' ∧ g' ∉ B ∧ g' ≠ g
  · exact Or.inl k
  push Not at k
  obtain ⟨g, hg⟩ := k
  obtain ⟨g', h1, h2⟩ := mate_one_extra h hT s hB hv hf hfv
  obtain rfl := hg g' h1 h2
  have hpos := (mult_pos (v := v)).2 ⟨B, hB, hv⟩
  have hfB : ∀ t ∈ F, f ∈ t → t = B := fun t ht => only_of_le (target_private h hT s (mates_adj h hB hv hf hfv.symm)) hB hf ht
  refine Or.inr ⟨?_, g', ⟨hB, hf, hfB, h1, h2, fun w hw => ?_⟩, ?_, fun t ht hft => ?_, fun c hc => ⟨mate_never h s hB hv hf hfv hc, ?_⟩⟩
  · by_contra hlt
    obtain ⟨g'', k1, k2, k3⟩ := mate_two_extra h hT s hB hv hf hfv (by omega) g'
    exact k3 (hg g'' k1 k2)
  · by_cases k : w ∈ B
    exacts [Or.inl k, Or.inr (hg w hw k)]
  · have := card_two s hB hv; have := h.eleven; omega
  · exact (Finset.mem_erase.1 ht).1 (hfB t (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)) hft)
  · by_contra hno
    push Not at hno
    exact no_select h hT s hB hv hf hfv hc (fun w k1 k2 k3 => hno.2 (hg w k1 k2 ▸ k3)) (Or.inl hno.1)

/-- If a forced 0 needed ten bases, there would be no centres at all at eleven bases. -/
theorem no_centre_of_ten (h10 : BasePrice 10) (h : Listed x F) (hT : F.card ≤ 11) (v : V) : mult F v ≤ 1 := by
  have := h10 x v (F.filter fun t => v ∉ t) h.rays (fun t ht => ⟨h.base t (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩)
    fun c hc hv => by
      by_contra hno
      push Not at hno
      refine h.none c (colours_iff.2 ⟨hc, fun t ht => ?_⟩)
      by_cases k : v ∈ t
      · exact ⟨v, k, hv⟩
      · exact hno t (by simpa using ⟨ht, k⟩)
  have h2 := Finset.card_filter_add_card_filter_not (s := F) fun t => v ∈ t
  unfold mult; omega

/-- **A target that is a centre has at least two extra neighbours.** -/
theorem centre_two_extra (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hm : 2 ≤ mult F v) (g : V) :
    ∃ g', (orthGraph x).Adj v g' ∧ (∀ t ∈ F, v ∈ t → g' ∉ t) ∧ g' ≠ g := by
  by_contra hno
  push Not at hno
  have hcard := Finset.card_filter_add_card_filter_not (s := F) fun t => v ∈ t
  have hm' : 2 ≤ (F.filter fun t => v ∈ t).card := hm
  obtain ⟨c, hc, hg⟩ := zero_possible (F' := F.filter fun t => v ∉ t) h.rays (fun t ht => h.base t (Finset.mem_filter.1 ht).1) (by omega) g
  let N : Set V := {w | ∃ t ∈ F, v ∈ t ∧ w ∈ t}
  refine h.none (insert v (c \ N)) ⟨?_, fun t ht => ?_⟩
  · have key : ∀ q ∈ c \ N, ¬(orthGraph x).Adj v q := fun q hq k => by
      refine hg (hno q k (fun t ht hv hqt => hq.2 ⟨t, ht, hv, hqt⟩) ▸ hq.1)
    rintro p (rfl | hp) q (rfl | hq) k
    · exact k.1 rfl
    · exact key q hq k
    · exact key p hp k.symm
    · exact hc.indep p hp.1 q hq.1 k
  · by_cases k : v ∈ t
    · exact ⟨v, k, Or.inl rfl⟩
    · obtain ⟨w, hw, hwc⟩ := hc.meets t (Finset.mem_filter.2 ⟨ht, k⟩)
      refine ⟨w, hw, Or.inr ⟨hwc, ?_⟩⟩
      rintro ⟨r, hr, hvr, hwr⟩
      have hvw : v ≠ w := fun e => k (e ▸ hw)
      exact k (only_of_le (target_private h hT s (mates_adj h hr hvr hwr hvw)) hr hwr ht hw ▸ hvr)

/-- A target that is a centre is in exactly two bases, and no other base meets these two. -/
theorem centre_isolated (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hm : 2 ≤ mult F v) :
    mult F v = 2 ∧ ∀ t ∈ F, v ∈ t → ∀ u ∈ t, u ≠ v → ∀ r ∈ F, u ∈ r → r = t := by
  refine ⟨by have := h.mult_le v; omega, fun t ht hv u hu huv r hr hur => ?_⟩
  exact only_of_le (target_private h hT s (mates_adj h ht hv hu huv.symm)) ht hu hr hur

/-! ### Degrees -/

section degrees
variable [Finite V]

theorem deg_ge (S : Finset V) (hS : ∀ w ∈ S, (orthGraph x).Adj v w) : S.card ≤ deg x v := by
  unfold deg; rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun w hw => hS w hw) (Set.toFinite _)

omit [Finite V] in
theorem source_deg (h : Listed x F) (s : Source x F A a v) : deg x a = 3 := by
  have e : {w | (orthGraph x).Adj a w} = ↑(insert v (A.erase a)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro k; rcases s.near w k with m | m
      exacts [Or.inr ⟨m, k.1.symm⟩, Or.inl m]
    · rintro (rfl | ⟨k1, k2⟩)
      exacts [s.adj, mates_adj h s.base s.mem k1 (Ne.symm k2)]
  unfold deg
  rw [e, Set.ncard_coe_finset, Finset.card_insert_of_notMem fun k => s.out (Finset.mem_of_mem_erase k), Finset.card_erase_of_mem s.mem,
    (h.base A s.base).card_eq]

theorem source_of (h : Listed x F) (hA : A ∈ F) (ha : a ∈ A) (h1 : mult F a = 1) (h3 : deg x a ≤ 3) (hv : (orthGraph x).Adj a v) (hvA : v ∉ A) :
    Source x F A a v := by
  refine ⟨hA, ha, fun t ht => only_of_le h1.le hA ha ht, hv, hvA, fun w hw => ?_⟩
  by_contra hno
  push Not at hno
  have := deg_ge (x := x) (v := a) (insert w (insert v (A.erase a))) (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_erase] at hz
    rcases hz with rfl | rfl | ⟨k1, k2⟩
    exacts [hw, hv, mates_adj h hA ha k2 (Ne.symm k1)])
  rw [Finset.card_insert_of_notMem (by simp [hno.1, hno.2]), Finset.card_insert_of_notMem (by simp [hvA]), Finset.card_erase_of_mem ha,
    (h.base A hA).card_eq] at this
  omega

/-- The definition in the words of the text: `a` is private with exactly three neighbours, and `v` is the neighbour outside its base. -/
theorem source_iff (h : Listed x F) : Source x F A a v ↔ A ∈ F ∧ a ∈ A ∧ mult F a = 1 ∧ deg x a = 3 ∧ (orthGraph x).Adj a v ∧ v ∉ A :=
  ⟨fun s => ⟨s.base, s.mem, s.mult, source_deg h s, s.adj, s.out⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => source_of h h1 h2 h3 h4.le h5 h6⟩

theorem four_of_two_extra (h : Listed x F) (hB : B ∈ F) (hf : f ∈ B) (h2 : ∀ g, ∃ g', (orthGraph x).Adj f g' ∧ g' ∉ B ∧ g' ≠ g) :
    4 ≤ deg x f := by
  obtain ⟨g, k1, k2, -⟩ := h2 f
  obtain ⟨g', k3, k4, k5⟩ := h2 g
  have := deg_ge (x := x) (v := f) (insert g' (insert g (B.erase f))) (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_erase] at hz
    rcases hz with rfl | rfl | ⟨m1, m2⟩
    exacts [k3, k1, mates_adj h hB hf m2 (Ne.symm m1)])
  rwa [Finset.card_insert_of_notMem (by simp [k4, k5]), Finset.card_insert_of_notMem (by simp [k2]), Finset.card_erase_of_mem hf,
    (h.base B hB).card_eq] at this

/-- **The mates of a private target have at least four neighbours.** -/
theorem mate_deg (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hone : mult F v = 1) (hB : B ∈ F) (hv : v ∈ B) (hf : f ∈ B)
    (hfv : f ≠ v) : 4 ≤ deg x f := four_of_two_extra h hB hf (mate_two_extra h hT s hB hv hf hfv hone)

/-- For every target: a mate has at least four neighbours, or the target is a centre and the mate is a source in the common base. -/
theorem mate_deg_or (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hB : B ∈ F) (hv : v ∈ B) (hf : f ∈ B) (hfv : f ≠ v) :
    4 ≤ deg x f ∨ mult F v = 2 ∧ ∃ g, Source x F B f g := by
  rcases mate_cases h hT s hB hv hf hfv with k | ⟨k1, g, k2, -⟩
  exacts [Or.inl (four_of_two_extra h hB hf k), Or.inr ⟨(centre_isolated h hT s k1).1, g, k2⟩]

/-- **A target that is a centre has at least six neighbours.** -/
theorem centre_deg (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hm : 2 ≤ mult F v) : 6 ≤ deg x v := by
  obtain ⟨B, hB, C, hC, hBC⟩ := Finset.one_lt_card.1 (show 1 < (F.filter fun t => v ∈ t).card from hm)
  rw [Finset.mem_filter] at hB hC
  obtain ⟨g, k1, k2, -⟩ := centre_two_extra h hT s hm v
  obtain ⟨g', k3, k4, k5⟩ := centre_two_extra h hT s hm g
  have hd : Disjoint (B.erase v) (C.erase v) := Finset.disjoint_left.2 fun w h1 h2 => by
    rw [Finset.mem_erase] at h1 h2
    exact hBC ((centre_isolated h hT s hm).2 C hC.1 hC.2 w h2.2 h2.1 B hB.1 h1.2)
  have := deg_ge (x := x) (v := v) (insert g' (insert g (B.erase v ∪ C.erase v))) (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at hz
    rcases hz with rfl | rfl | ⟨m1, m2⟩ | ⟨m1, m2⟩
    exacts [k3, k1, mates_adj h hB.1 hB.2 m2 (Ne.symm m1), mates_adj h hC.1 hC.2 m2 (Ne.symm m1)])
  rwa [Finset.card_insert_of_notMem (by simp [k5, k4 B hB.1 hB.2, k4 C hC.1 hC.2]),
    Finset.card_insert_of_notMem (by simp [k2 B hB.1 hB.2, k2 C hC.1 hC.2]), Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hB.2,
    Finset.card_erase_of_mem hC.2, (h.base B hB.1).card_eq, (h.base C hC.1).card_eq] at this

/-- **A target with at most three neighbours is private and points back to its source.** -/
theorem cubic_points_back (h : Listed x F) (hT : F.card ≤ 11) (s : Source x F A a v) (hB : B ∈ F) (hv : v ∈ B) (h3 : deg x v ≤ 3) :
    Source x F B v a := by
  have hpos := (mult_pos (v := v)).2 ⟨B, hB, hv⟩
  have hone : mult F v = 1 := by
    by_contra k
    have := centre_deg h hT s (by omega); omega
  exact source_of h hB hv hone h3 s.adj.symm fun k => s.out (s.only B hB k ▸ hv)

end degrees

end SeparatedTargets
