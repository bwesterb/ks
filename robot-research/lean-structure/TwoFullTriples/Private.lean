import TwoFullTriples.Cells

/-!
# Section 2: what it means that no contact can be left out

Any number of full and of binary contexts.  `G.deleteEdges {s(a, b)}` is `G` without the contact `a b`.
-/

namespace TwoFullTriples

open Slot

variable {κ ρ ι : Type} {G : SimpleGraph (Slot κ ρ ι)} {z : κ → ρ} {l : ι → Prop} {s u w a b : Slot κ ρ ι}

/-- `G` without the contact `a b`. -/
abbrev without (G : SimpleGraph (Slot κ ρ ι)) (a b : Slot κ ρ ι) : SimpleGraph (Slot κ ρ ι) := G.deleteEdges {s(a, b)}

theorem without_adj {a' b' : Slot κ ρ ι} : (without G a b).Adj a' b' ↔ G.Adj a' b' ∧ s(a', b') ≠ s(a, b) := by
  simp [without, SimpleGraph.deleteEdges_adj]

/-- **The test of the search for an essential contact** (section 4, "essential arrows"), and that it loses nothing.  Let the contacts prevent every
choice.  The contact `a b` cannot be left out if and only if, once it is deleted, some cell no longer reaches both ends of a contact. -/
theorem essential_iff (hS : ∀ i j, ¬G.Adj (short i) (short j)) (hO : Obstructs G) (hab : G.Adj a b) :
    (∃ (z : κ → ρ) (l : ι → Prop), Picked z l a ∧ Picked z l b ∧ ∀ a' b', G.Adj a' b' → Picked z l a' → Picked z l b' → s(a', b') = s(a, b)) ↔
      ∃ z, ¬Ends (without G a b) z := by
  constructor
  · rintro ⟨z, l, -, -, h⟩
    refine ⟨z, fun e => ?_⟩
    obtain ⟨a', b', g, ha, hb⟩ := (cell_iff (fun i j h => hS i j (without_adj.1 h).1) z).2 e l
    exact (without_adj.1 g).2 (h a' b' (without_adj.1 g).1 ha hb)
  · rintro ⟨z, h⟩
    rw [← cell_iff (fun i j h => hS i j (without_adj.1 h).1) z] at h
    push Not at h
    obtain ⟨l, h⟩ := h
    have key : ∀ a' b', G.Adj a' b' → Picked z l a' → Picked z l b' → s(a', b') = s(a, b) := fun a' b' g ha hb =>
      by_contra fun ne => h a' b' (without_adj.2 ⟨g, ne⟩) ha hb
    obtain ⟨a', b', g, ha, hb⟩ := hO z l
    rcases Sym2.eq_iff.1 (key a' b' g ha hb) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, l, ha, hb, key⟩
    · exact ⟨z, l, hb, ha, key⟩

/-- **A terminal contact has a private cell**: a cell that reaches both its ends, and both ends of no other contact. -/
theorem terminal_private (hS : ∀ i j, ¬G.Adj (short i) (short j)) (hO : Obstructs G) (hI : Irredundant G) (hab : G.Adj a b)
    (ha : ∀ i, a ≠ short i) (hb : ∀ i, b ≠ short i) :
    ∃ z, (z ∈ mask G a ∧ z ∈ mask G b) ∧ ∀ a' b', G.Adj a' b' → z ∈ mask G a' → z ∈ mask G b' → s(a', b') = s(a, b) := by
  obtain ⟨z, h⟩ := (essential_iff hS hO hab).1 (hI a b hab)
  have up : ∀ {s}, Reach G z s → Reach (without G a b) z s := by
    intro s hs
    induction hs with
    | root c => exact .root c
    | @step u i _ g ih =>
      refine ih.step (without_adj.2 ⟨g, fun e => ?_⟩)
      rcases Sym2.eq_iff.1 e with ⟨-, h⟩ | ⟨-, h⟩
      · exact hb i h.symm
      · exact ha i h.symm
  have key : ∀ a' b', G.Adj a' b' → z ∈ mask G a' → z ∈ mask G b' → s(a', b') = s(a, b) := fun a' b' g h1 h2 =>
    by_contra fun ne => h ⟨a', b', without_adj.2 ⟨g, ne⟩, up h1, up h2⟩
  obtain ⟨a', b', g, h1, h2⟩ := (obstructs_iff hS).1 hO z
  rcases Sym2.eq_iff.1 (key a' b' g h1 h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨z, ⟨h1, h2⟩, key⟩
  · exact ⟨z, ⟨h2, h1⟩, key⟩

section Order

variable [Preorder ι]

/-- **An arrow has a private cell**: a cell that reaches its source, and no other source of an arrow with the same target.  Here the arrows have to
go up in some order of the pairs. -/
theorem arrow_private (hS : ∀ i j, ¬G.Adj (short i) (short j)) (hO : Obstructs G) (hI : Irredundant G) (hU : ∀ i j, Arrow G (long i) j → i < j)
    {i : ι} (h : Arrow G u i) : ∃ z ∈ mask G u, ∀ w, Arrow G w i → w ≠ u → z ∉ mask G w := by
  obtain ⟨z, l, pu, pi, hp⟩ := hI _ _ h
  -- what is reached below `i` is taken
  have low : ∀ {s}, Reach G z s → (∀ j, s = long j → j < i) → Picked z l s := by
    intro s hs
    induction hs with
    | root c => exact fun _ => rfl
    | @step w j _ g ih =>
      intro hj
      have ji := hj j rfl
      have pw := ih fun k e => (hU k j (e ▸ g)).trans ji
      by_contra hn
      have := hp _ _ g pw hn
      rcases Sym2.eq_iff.1 this with ⟨-, e⟩ | ⟨rfl, e⟩
      · injection e with e; exact absurd ji (e ▸ lt_irrefl _)
      · exact hS i j g
  have below : ∀ w, Arrow G w i → ∀ j, w = long j → j < i := fun w g j e => hU j i (e ▸ g)
  refine ⟨z, ?_, fun w g ne hw => ne ?_⟩
  · by_contra hu
    have all : ∀ {s}, Reach G z s → Picked z l s := by
      intro s hs
      induction hs with
      | root c => rfl
      | @step w j hw g ih =>
        by_contra hn
        rcases Sym2.eq_iff.1 (hp _ _ g ih hn) with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · exact hu hw
        · exact hS i j g
    obtain ⟨a, b, g, ha, hb, na, nb⟩ := Ends.terminal ((obstructs_iff hS).1 hO z)
    rcases Sym2.eq_iff.1 (hp _ _ g (all ha) (all hb)) with ⟨-, e⟩ | ⟨e, -⟩
    · exact nb i e
    · exact na i e
  · rcases Sym2.eq_iff.1 (hp _ _ g (low hw (below w g)) pi) with ⟨e, -⟩ | ⟨rfl, -⟩
    · exact e
    · exact absurd g (hS i i)

/-- **Equal masks along an arrow**: then it is the only arrow to its target. -/
theorem single_of_mask_eq (hS : ∀ i j, ¬G.Adj (short i) (short j)) (hO : Obstructs G) (hI : Irredundant G)
    (hU : ∀ i j, Arrow G (long i) j → i < j) {i : ι} (h : Arrow G u i) (e : mask G u = mask G (long i)) (hw : Arrow G w i) : w = u := by
  by_contra ne
  obtain ⟨z, h1, h2⟩ := arrow_private hS hO hI hU hw
  exact h2 u h (Ne.symm ne) (e ▸ mask_mono hw h1)

/-- An arrow whose target has another arrow strictly increases the mask. -/
theorem mask_ssubset (hS : ∀ i j, ¬G.Adj (short i) (short j)) (hO : Obstructs G) (hI : Irredundant G) (hU : ∀ i j, Arrow G (long i) j → i < j)
    {i : ι} (h : Arrow G u i) (hw : Arrow G w i) (ne : w ≠ u) : mask G u ⊂ mask G (long i) :=
  (mask_mono h).ssubset_of_ne fun e => ne (single_of_mask_eq hS hO hI hU h e hw)

/-- Every longer option whose partner has a contact is reached from some cell. -/
theorem mask_nonempty (hS : ∀ i j, ¬G.Adj (short i) (short j)) (hO : Obstructs G) (hI : Irredundant G) (hU : ∀ i j, Arrow G (long i) j → i < j)
    {i : ι} (h : Arrow G u i) : (mask G (long i)).Nonempty := by
  obtain ⟨z, hz, -⟩ := arrow_private hS hO hI hU h
  exact ⟨z, mask_mono h hz⟩

end Order

/-- **The order of the search.**  The binary pairs can be ordered such that arrows go up, the masks do not decrease for any given strictly monotone
number `f` of a mask (in the text: the size, then the integer value), and among pairs with equal value of `f` those with a single arrow come last.
Nothing is assumed about how many pairs have a single arrow. -/
theorem exists_search_order [LinearOrder ι] [Finite ι] (hS : ∀ i j, ¬G.Adj (short i) (short j)) (hO : Obstructs G) (hI : Irredundant G)
    (hU : ∀ i j, Arrow G (long i) j → i < j) (f : Set (κ → ρ) → ℕ) (hf : StrictMono f) :
    ∃ r : ι → ι → Prop, IsStrictTotalOrder ι r ∧ (∀ i j, Arrow G (long i) j → r i j) ∧ (∀ i j, r i j → f (mask G (long i)) ≤ f (mask G (long j))) ∧
      ∀ i j, r i j → f (mask G (long i)) = f (mask G (long j)) → (∃ u, ∀ w, Arrow G w i → w = u) → ∃ u, ∀ w, Arrow G w j → w = u := by
  classical
  let one : ι → ℕ := fun i => if ∃ u, ∀ w, Arrow G w i → w = u then 1 else 0
  let k : ι → ℕ ×ₗ (ℕ ×ₗ ι) := fun i => toLex (f (mask G (long i)), toLex (one i, i))
  have ki : Function.Injective k := fun i j h => by
    have := congrArg (fun q => (ofLex (ofLex q).2).2) h
    exact this
  have lt : ∀ i j, k i < k j ↔ f (mask G (long i)) < f (mask G (long j)) ∨ f (mask G (long i)) = f (mask G (long j)) ∧
      (one i < one j ∨ one i = one j ∧ i < j) := fun i j => by
    simp only [k, Prod.Lex.toLex_lt_toLex]
  refine ⟨fun i j => k i < k j, ?_, fun i j h => ?_, fun i j h => ?_, fun i j h e s => ?_⟩
  · exact { irrefl := fun i => lt_irrefl _, trans := fun _ _ _ => lt_trans, trichotomous := fun i j h1 h2 => ki (le_antisymm (not_lt.1 h2) (not_lt.1 h1)) }
  · show k i < k j
    rw [lt]
    rcases (mask_mono h).eq_or_ssubset with e | e
    · refine .inr ⟨by rw [e], ?_⟩
      have : one j = 1 := ite_eq_left ⟨_, fun w hw => single_of_mask_eq hS hO hI hU h e hw⟩
      have i1 : one i ≤ 1 := by simp only [one]; split <;> omega
      rcases i1.lt_or_eq with h' | h'
      · exact .inl (by omega)
      · exact .inr ⟨by omega, hU i j h⟩
    · exact .inl (hf e)
  · rcases (lt i j).1 h with h | h
    · exact h.le
    · exact h.1.le
  · rcases (lt i j).1 h with h | ⟨-, h⟩
    · omega
    · have o : one i = 1 := ite_eq_left s
      by_contra hn
      have : one j = 0 := ite_eq_right hn
      omega

end TwoFullTriples
