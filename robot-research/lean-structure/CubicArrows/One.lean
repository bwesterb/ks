import CubicArrows.Restore
import SeparatedTargets.One

/-! # Section 1: the predecessors of one target

`F` is any finite list of bases without a colouring; `V` may be infinite.  `T = F.card`. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical

namespace CubicArrows

variable {V : Type} {x : V → E} {F P : Finset (Finset V)} {S c : Set V} {A B D : Finset V} {a b u v w y z : V}

theorem mem_pred : A ∈ pred x F S ↔ Marked x F S A := by
  unfold pred
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro (⟨s, -⟩ | ⟨-, s, -⟩) <;> exact s.base

theorem pred_sub : pred x F S ⊆ F := Finset.filter_subset _ _

/-- Every marked base is the base of an arrow whose source is not in `S`. -/
theorem Marked.source (h : Marked x F S A) : ∃ a w, Source x F A a w ∧ a ∉ S := by
  rcases h with ⟨s, -, h⟩ | ⟨-, s, -, h⟩ <;> exact ⟨_, _, s, h⟩

/-- An arrow to a member of `S` marks its base, if `S` contains no source. -/
theorem Marked.mono_source (h : Marked x F S A) {S' : Set V} (hS : S ⊆ S') (hn : ∀ v ∈ S', ∀ B z, ¬Source x F B v z) : Marked x F S' A := by
  induction h with
  | direct s hy _ => exact .direct s (hS hy) fun k => hn _ k _ _ s
  | step _ s hw _ ih => exact .step ih s hw fun k => hn _ k _ _ s

/-- **The marked bases can be coloured again one after the other.** -/
theorem pred_discharged : Discharged (orthGraph x) F S (pred x F S) := by
  refine discharged_of_peel fun Q hQ => ?_
  by_contra hno
  push Not at hno
  refine hQ.not_subset fun A hA => ?_
  have hA' := mem_pred.1 hA
  clear hA
  induction hA' with
  | @direct A a y s hy ha =>
    by_contra hAQ
    obtain ⟨w, k, h1, h2, -⟩ := hno A (mem_pred.2 (.direct s hy ha)) hAQ s.base a s.mem s.only ha
    rcases s.near w k with m | rfl
    exacts [h1 m, h2 hy]
  | @step A B a w hB s hw ha ih =>
    by_contra hAQ
    obtain ⟨w', k, h1, -, t, ht, h3, h4⟩ := hno A (mem_pred.2 (.step hB s hw ha)) hAQ s.base a s.mem s.only ha
    rcases s.near w' k with m | rfl
    · exact h1 m
    · rw [hw.2 t ht h3] at h4; exact h4 ih

/-! ### Counting -/

theorem card_rest (hP : P ⊆ F) : (F \ P).card + P.card = F.card := Finset.card_sdiff_add_card_eq_card hP

theorem base_rest (h : Listed x F) : ∀ t ∈ F \ P, IsBase x t := fun t ht => h.base t (Finset.mem_sdiff.1 ht).1

/-- **At most `T - 10` bases can be deleted one after the other above one ray `y`**, sources of any degree. -/
theorem Discharged.card_le (h : Listed x F) (hP : Discharged (orthGraph x) F {y} P) : P.card + 10 ≤ F.card := by
  have h1 := card_rest hP.sub
  by_contra hlt
  obtain ⟨c, hc, hy⟩ := zero_possible h.rays (base_rest (P := P) h) (by omega) y
  obtain ⟨z, rfl, hz⟩ := hP.one_of h.none hc
  exact hy hz

/-- **At most `T - 9` above a set of rays in one plane.** -/
theorem Discharged.card_le_plane (h : Listed x F) (hP : Discharged (orthGraph x) F S P) {n : E} (hn : n ≠ 0) (hS : ∀ s ∈ S, ⟪n, x s⟫_ℝ = 0) :
    P.card + 9 ≤ F.card := by
  have h1 := card_rest hP.sub
  have := (forbid_zeros h.rays (base_rest (P := P) h) hn hS fun c hc => hP.one_of h.none hc).2
  omega

/-- The mutual count: a ray that is 0 whenever the bases outside `P` are coloured. -/
theorem never_rest (h : Listed x F) (hP : P ⊆ F) (h0 : ∀ c, Colours (orthGraph x) (F \ P) c → z ∉ c) :
    P.card + 9 + mult (F \ P) z ≤ F.card := by
  have h1 := card_rest hP
  have h2 := never h.rays (base_rest (P := P) h) h0
  omega

theorem mult_rest (hz : ∀ A ∈ P, z ∉ A) : mult (F \ P) z = mult F z := by
  unfold mult; congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, fun m => hz t m k.2⟩, k.2⟩⟩

theorem mult_rest_le : mult (F \ P) z ≤ mult F z := by
  unfold mult; exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)

/-! ### One target -/

/-- **The bases outside `P(y)` force `y` to 1.**  (True also if `P(y)` is empty: then there is no colouring at all.) -/
theorem pred_forces (h : Listed x F) (hc : Colours (orthGraph x) (F \ pred x F {y}) c) : y ∈ c := by
  obtain ⟨z, rfl, hz⟩ := pred_discharged.one_of h.none hc; exact hz

/-- **`|P(y)| ≤ T - 10`.** -/
theorem pred_card (h : Listed x F) (y : V) : (pred x F {y}).card + 10 ≤ F.card := pred_discharged.card_le h

/-- In a source-critical list a nonempty set of marked bases leaves a colouring. -/
theorem rest_colours (hs : SourceCritical x F) (hA : A ∈ P) (s : Source x F A a v) :
    ∃ c, Colours (orthGraph x) (F \ P) c := by
  obtain ⟨c, hc⟩ := hs A a v s
  refine ⟨c, colours_mono hc fun t ht => ?_⟩
  rw [Finset.mem_sdiff] at ht
  exact Finset.mem_erase.2 ⟨by rintro rfl; exact ht.2 hA, ht.1⟩

/-- **`y` lies in a residual base and is forced to 1 there**, if there is an arrow and the list is source-critical. -/
theorem pred_forcesOne (h : Listed x F) (hs : SourceCritical x F) (hne : (pred x F {y}).Nonempty) :
    ForcesOne (orthGraph x) (F \ pred x F {y}) y ∧ ∃ t ∈ F \ pred x F {y}, y ∈ t := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨a, w, s, -⟩ := (mem_pred.1 hA).source
  have k : ForcesOne (orthGraph x) (F \ pred x F {y}) y := ⟨rest_colours hs hA s, fun _ hc => pred_forces h hc⟩
  exact ⟨k, (one_ten h.rays (base_rest h) k).1⟩

/-- **`T - |P| ≥ 9 + r'(z)` for every neighbour `z` of `y`**, `r'` = number of residual bases with `z`. -/
theorem pred_neighbour (h : Listed x F) (hz : (orthGraph x).Adj y z) : (pred x F {y}).card + 9 + mult (F \ pred x F {y}) z ≤ F.card :=
  never_rest h pred_sub fun _ hc k => hc.indep y (pred_forces h hc) z k hz

/-! ### Equality `|P| = T - 10` (two marked bases at `T = 12`) -/

/-- **All neighbours of `y` are private in the residual list** (or in no residual base). -/
theorem pred_neighbour_eq (h : Listed x F) (he : (pred x F {y}).card + 10 = F.card) (hz : (orthGraph x).Adj y z) :
    mult (F \ pred x F {y}) z ≤ 1 := by
  have := pred_neighbour h hz; omega

/-- A neighbour of `y` that lies in no indirectly marked base is private in the whole list. -/
theorem private_of_direct (h : Listed x F) (he : (pred x F {y}).card + 10 = F.card) (hz : (orthGraph x).Adj y z)
    (hd : ∀ A ∈ pred x F {y}, z ∈ A → ∃ a, Source x F A a y) : mult F z ≤ 1 := by
  by_cases k : ∃ A ∈ pred x F {y}, z ∈ A
  · obtain ⟨A, hA, hzA⟩ := k
    obtain ⟨a, s⟩ := hd A hA hzA
    rw [s.unique_in h hzA hz, s.mult]
  · push Not at k
    rw [← mult_rest (P := pred x F {y}) k]; exact pred_neighbour_eq h he hz

/-- **If all marks point directly to `y`, every neighbour of `y` is private.** -/
theorem all_direct (h : Listed x F) (he : (pred x F {y}).card + 10 = F.card) (hd : ∀ A ∈ pred x F {y}, ∃ a, Source x F A a y)
    (hz : (orthGraph x).Adj y z) : mult F z ≤ 1 := private_of_direct h he hz fun A hA _ => hd A hA

/-- **A base with an arrow into a slot of a base with an arrow to `y` does not contain `y`** (any `T`; the slot need not be private). -/
theorem step_avoids (h : Listed x F) (s : Source x F A a y) (s' : Source x F B b w) (hw : w ∈ A) (hb : b ≠ y) : y ∉ B := by
  intro hy
  by_cases e : w = a
  · subst e
    rcases s.near b s'.adj.symm with k | k
    · exact s'.out (s'.only A s.base k ▸ hw)
    · exact hb k
  · have h1 := mates_adj h s'.base s'.mem hy hb
    have h2 := mates_adj h s.base hw s.mem e
    have hba : b = a := common h (fun e : w = y => s.out (e ▸ hw)) s'.adj.symm h1.symm h2 s.adj.symm
    subst hba
    exact s'.out (s'.only A s.base s.mem ▸ hw)

/-- At most one ray of a base without `y` is a neighbour of `y`. -/
theorem one_neighbour (h : Listed x F) (hB : B ∈ F) (hy : y ∉ B) (hz : z ∈ B) (hw : w ∈ B) (h1 : (orthGraph x).Adj y z)
    (h2 : (orthGraph x).Adj y w) : z = w := by
  by_contra k
  exact hy (in_base h hB hz hw k h1.symm h2.symm)

/-- `|P(y)| = 2`: the first base points to `y`; the second points to `y` too, or into a private slot of the first. -/
theorem two_marks (h2 : (pred x F {y}).card = 2) : ∃ A B a, A ≠ B ∧ pred x F {y} = {A, B} ∧ Source x F A a y ∧
    ((∃ b, Source x F B b y) ∨ ∃ b w, Source x F B b w ∧ PrivateSlot F A w ∧ b ≠ y) := by
  have first : ∃ A a, A ∈ pred x F {y} ∧ Source x F A a y := by
    obtain ⟨B, hB⟩ := Finset.card_pos.1 (by omega : 0 < (pred x F {y}).card)
    have hB' := mem_pred.1 hB
    clear hB
    induction hB' with
    | direct s hy ha => obtain rfl := hy; exact ⟨_, _, mem_pred.2 (.direct s rfl ha), s⟩
    | step _ _ _ _ ih => exact ih
  obtain ⟨A, a, hA, s⟩ := first
  obtain ⟨P, Q, hPQ, e⟩ := Finset.card_eq_two.1 h2
  obtain ⟨B, hAB, e⟩ : ∃ B, A ≠ B ∧ pred x F {y} = {A, B} := by
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    exacts [⟨Q, hPQ, e⟩, ⟨P, hPQ.symm, by rw [e, Finset.pair_comm]⟩]
  refine ⟨A, B, a, hAB, e, s, ?_⟩
  have hB : B ∈ pred x F {y} := by rw [e]; simp
  rcases mem_pred.1 hB with ⟨s', hy, hb⟩ | @⟨_, C, b, w, hC, s', hw, hb⟩
  · obtain rfl := hy; exact Or.inl ⟨_, s'⟩
  · have hC' := mem_pred.2 hC
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hC'
    rcases hC' with rfl | rfl
    · exact Or.inr ⟨b, w, s', hw, hb⟩
    · exact (s'.out hw.1).elim

/-- **Twelve bases, two marks** (any `T` with `|P| = 2 = T - 10`).  Either both arrows point to `y` and every neighbour of `y` is private; or
only the first does, the second base does not contain `y`, and at most one neighbour of `y` is not private; it lies in the second base. -/
theorem two_marks_twelve (h : Listed x F) (hT : F.card = 12) (h2 : (pred x F {y}).card = 2) :
    ∃ A B a, A ≠ B ∧ pred x F {y} = {A, B} ∧ Source x F A a y ∧
      ((∃ b, Source x F B b y) ∧ (∀ z, (orthGraph x).Adj y z → mult F z ≤ 1) ∨
        (∃ b w, Source x F B b w ∧ PrivateSlot F A w) ∧ y ∉ B ∧ (∀ z, (orthGraph x).Adj y z → 2 ≤ mult F z → z ∈ B) ∧
          ∀ z z', (orthGraph x).Adj y z → (orthGraph x).Adj y z' → 2 ≤ mult F z → 2 ≤ mult F z' → z = z') := by
  obtain ⟨A, B, a, hAB, e, s, k⟩ := two_marks h2
  refine ⟨A, B, a, hAB, e, s, ?_⟩
  rcases k with ⟨b, s'⟩ | ⟨b, w, s', hw, hb⟩
  · refine Or.inl ⟨⟨b, s'⟩, fun z => all_direct h (by omega) fun D hD => ?_⟩
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    exacts [⟨a, s⟩, ⟨b, s'⟩]
  · have hy := step_avoids h s s' hw.1 hb
    have hz : ∀ z, (orthGraph x).Adj y z → 2 ≤ mult F z → z ∈ B := fun z hz h2 => by
      by_contra hzB
      have := private_of_direct h (by omega) hz fun D hD hzD => ?_
      · omega
      · rw [e, Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with rfl | rfl
        exacts [⟨a, s⟩, (hzB hzD).elim]
    exact Or.inr ⟨⟨b, w, s', hw⟩, hy, hz, fun z z' h1 h2 m1 m2 => one_neighbour h s'.base hy (hz z h1 m1) (hz z' h2 m2) h1 h2⟩

end CubicArrows
