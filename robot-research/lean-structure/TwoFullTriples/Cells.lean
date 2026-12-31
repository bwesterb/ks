import TwoFullTriples.Statement

/-!
# Section 1: each cell must reach both ends of a terminal contact

Any number of full contexts with any number of members, and any number of binary contexts, finite or not.  No order of the pairs is used:
the arrows may even have cycles.  The only hypothesis is that no two shorter options are in contact.
-/

namespace TwoFullTriples

open Slot

variable {κ ρ ι : Type} {G G' : SimpleGraph (Slot κ ρ ι)} {z : κ → ρ} {l : ι → Prop} {s u w a b : Slot κ ρ ι}

/-- A shorter option is never reached. -/
theorem Reach.not_short {i : ι} : ¬Reach G z (short i) := by rintro ⟨⟩

theorem Reach.mono (h : G ≤ G') (hs : Reach G z s) : Reach G' z s := by
  induction hs with
  | root c => exact .root c
  | step _ a ih => exact ih.step (h a)

/-- **The reached slots are forced**: a formal choice with the roots of the cell `z`, that never takes both ends of a contact, takes them all. -/
theorem Reach.picked (h : ∀ a b, G.Adj a b → Picked z l a → ¬Picked z l b) (hs : Reach G z s) : Picked z l s := by
  induction hs with
  | root c => rfl
  | @step u i _ a ih => exact by_contra fun hn => h _ _ a ih hn

/-- **The completion**: take the reached longer options and the shorter options of all other pairs.  Then both ends of a contact are taken only if
both are reached. -/
theorem completion (hS : ∀ i j, ¬G.Adj (short i) (short j)) (h : G.Adj a b) (ha : Picked z (fun i => Reach G z (long i)) a)
    (hb : Picked z (fun i => Reach G z (long i)) b) : Reach G z a ∧ Reach G z b := by
  have key : ∀ {s}, Picked z (fun i => Reach G z (long i)) s → Reach G z s ∨ ∃ i, s = short i := by
    intro s hs
    cases s with
    | root c k => obtain rfl : z c = k := hs; exact .inl (.root c)
    | long i => exact .inl hs
    | short i => exact .inr ⟨i, rfl⟩
  rcases key ha with ra | ⟨i, rfl⟩ <;> rcases key hb with rb | ⟨j, rfl⟩
  · exact ⟨ra, rb⟩
  · exact absurd (ra.step h) hb
  · exact absurd (rb.step h.symm) ha
  · exact absurd h (hS i j)

/-- For one cell: every formal choice with its roots takes both ends of a contact if and only if the cell reaches both ends of a contact. -/
theorem cell_iff (hS : ∀ i j, ¬G.Adj (short i) (short j)) (z : κ → ρ) :
    (∀ l : ι → Prop, ∃ a b, G.Adj a b ∧ Picked z l a ∧ Picked z l b) ↔ Ends G z := by
  constructor
  · intro h
    obtain ⟨a, b, g, ha, hb⟩ := h fun i => Reach G z (long i)
    exact ⟨a, b, g, completion hS g ha hb⟩
  · rintro ⟨a, b, g, ha, hb⟩ l
    by_contra hn
    push Not at hn
    exact hn a b g (ha.picked hn) (hb.picked hn)

/-- **Section 1.**  The contacts prevent every formal choice if and only if every cell reaches both ends of a (terminal) contact. -/
theorem obstructs_iff (hS : ∀ i j, ¬G.Adj (short i) (short j)) : Obstructs G ↔ ∀ z, Ends G z :=
  forall_congr' fun z => cell_iff hS z

/-- The ends of the contact in `Ends` are no shorter options: it is a terminal contact. -/
theorem Ends.terminal (h : Ends G z) : ∃ a b, G.Adj a b ∧ Reach G z a ∧ Reach G z b ∧ (∀ i, a ≠ short i) ∧ ∀ i, b ≠ short i := by
  obtain ⟨a, b, g, ha, hb⟩ := h
  exact ⟨a, b, g, ha, hb, fun i e => Reach.not_short (e ▸ ha), fun i e => Reach.not_short (e ▸ hb)⟩

/-! ### The masks -/

/-- **The mask** of a slot: the cells that reach it. -/
def mask (G : SimpleGraph (Slot κ ρ ι)) (s : Slot κ ρ ι) : Set (κ → ρ) := {z | Reach G z s}

/-- The masks of the roots: the cells that contain the root. -/
theorem mask_root (c : κ) (k : ρ) : mask G (root c k) = {z | z c = k} := by
  ext z
  constructor
  · intro h; cases (show Reach G z _ from h); rfl
  · rintro rfl; exact Reach.root c

/-- The mask of a longer option is the union of the masks of its inputs. -/
theorem mask_long (i : ι) : mask G (long i) = ⋃ u ∈ {u | Arrow G u i}, mask G u := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro h
    cases (show Reach G z _ from h) with
    | step h a => exact ⟨_, a, h⟩
  · rintro ⟨u, a, h⟩; exact Reach.step h a

/-- Along an arrow the masks do not decrease. -/
theorem mask_mono {i : ι} (h : Arrow G u i) : mask G u ⊆ mask G (long i) := fun _ hz => Reach.step hz h

/-- Section 1 with masks: the masks of the terminal contacts cover all cells. -/
theorem obstructs_iff_cover (hS : ∀ i j, ¬G.Adj (short i) (short j)) :
    Obstructs G ↔ ∀ z, ∃ a b, G.Adj a b ∧ z ∈ mask G a ∩ mask G b := obstructs_iff hS

end TwoFullTriples
