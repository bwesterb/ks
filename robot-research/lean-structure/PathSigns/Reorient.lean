import PathSigns.Rays

/-!
# Section 2: the n reorientations

`reorient_system`: reversing representatives maps solutions to solutions.  `reorient_injective`:
different reversals act differently, if every vertex has three neighbours.  `normal_unique`: every
solution has exactly one reorientation with the `n` chosen products positive.  `card_solutions`: so
the number of solutions is `2 ^ n` times the number of normalised ones.
-/

namespace PathSigns

variable {V : Type*} {G : SimpleGraph V}

/-- Reverse the representatives `v` with `ε v = 1`. -/
def reW (ε : V → ZMod 2) (w : V → V → V → ZMod 2) (x a b : V) : ZMod 2 := w x a b + (ε a + ε x + ε b)
def reD (ε : V → ZMod 2) (d : V → V → ZMod 2) (p q : V) : ZMod 2 := d p q + (ε p + ε q)

theorem two (z : ZMod 2) : z + z = 0 := by revert z; decide

theorem reorient_system {d : V → V → ZMod 2} {w : V → V → V → ZMod 2} (S : SignSystem G d w) (ε : V → ZMod 2) :
    SignSystem G (reD ε d) (reW ε w) where
  reverse x a b xa xb ab := by unfold reW; rw [S.reverse x a b xa xb ab]; ring
  symm p q := by unfold reD; rw [S.symm]; ring
  closed p := by unfold reD; rw [S.closed, two, zero_add]
  path p a b q W := by
    unfold reD reW; rw [S.path p a b q W]
    linear_combination -two (ε a) - two (ε b)

/-- Three neighbours of every vertex. -/
structure Three (G : SimpleGraph V) (i j k : V → V) : Prop where
  adj_i : ∀ x, G.Adj x (i x)
  adj_j : ∀ x, G.Adj x (j x)
  adj_k : ∀ x, G.Adj x (k x)
  ij : ∀ x, i x ≠ j x
  jk : ∀ x, j x ≠ k x
  ik : ∀ x, i x ≠ k x

variable {i j k : V → V}

/-- The sign of the product of the three wedges at `x`. -/
def prod3 (i j k : V → V) (w : V → V → V → ZMod 2) (x : V) : ZMod 2 :=
  w x (i x) (j x) + w x (j x) (k x) + w x (i x) (k x)

/-- It changes exactly when `x` is reversed. -/
theorem prod3_re (ε : V → ZMod 2) (w : V → V → V → ZMod 2) (x : V) :
    prod3 i j k (reW ε w) x = prod3 i j k w x + ε x := by
  unfold prod3 reW
  linear_combination two (ε (i x)) + two (ε (j x)) + two (ε (k x)) + two (ε x)

/-- **The `n` reversals are independent**: equal signs on all wedges only for equal reversals. -/
theorem reorient_injective (T : Three G i j k) {ε ε' : V → ZMod 2} {w : V → V → V → ZMod 2}
    (h : ∀ x a b, G.Adj x a → G.Adj x b → a ≠ b → reW ε w x a b = reW ε' w x a b) : ε = ε' := by
  funext x
  have e : prod3 i j k (reW ε w) x = prod3 i j k (reW ε' w) x := by
    unfold prod3
    rw [h x _ _ (T.adj_i x) (T.adj_j x) (T.ij x), h x _ _ (T.adj_j x) (T.adj_k x) (T.jk x), h x _ _ (T.adj_i x) (T.adj_k x) (T.ik x)]
  rw [prod3_re, prod3_re] at e
  exact add_left_cancel e

/-- **Exactly one reorientation makes the `n` products positive.** -/
theorem normal_unique (w : V → V → V → ZMod 2) : ∃! ε : V → ZMod 2, ∀ x, prod3 i j k (reW ε w) x = 0 := by
  have all : ∀ z e : ZMod 2, z + e = 0 ↔ e = z := by decide
  refine ⟨prod3 i j k w, fun x => by rw [prod3_re, two], fun ε h => funext fun x => ?_⟩
  have := h x
  rw [prod3_re, all] at this; exact this

/-! ### Counting -/

/-- The sign assignments on the wedges (0 elsewhere) that solve the system. -/
def Solutions (G : SimpleGraph V) : Set (V → V → V → ZMod 2) :=
  {w | (∃ d, SignSystem G d w) ∧ ∀ x a b, ¬(G.Adj x a ∧ G.Adj x b ∧ a ≠ b) → w x a b = 0}

open Classical in
/-- Reorientation, on wedges only. -/
noncomputable def reO (G : SimpleGraph V) (ε : V → ZMod 2) (w : V → V → V → ZMod 2) (x a b : V) : ZMod 2 :=
  if G.Adj x a ∧ G.Adj x b ∧ a ≠ b then reW ε w x a b else 0

theorem reO_on (ε : V → ZMod 2) (w : V → V → V → ZMod 2) {x a b : V} (h : G.Adj x a ∧ G.Adj x b ∧ a ≠ b) :
    reO G ε w x a b = reW ε w x a b := ite_eq_left h

theorem reO_mem (ε : V → ZMod 2) {w : V → V → V → ZMod 2} (h : w ∈ Solutions G) : reO G ε w ∈ Solutions G := by
  obtain ⟨⟨d, S⟩, -⟩ := h
  have S' := reorient_system S ε
  refine ⟨⟨reD ε d, fun x a b xa xb ab => ?_, S'.symm, S'.closed, fun p a b q W => ?_⟩, fun x a b n => ite_eq_right n⟩
  · rw [reO_on _ _ ⟨xb, xa, ab.symm⟩, reO_on _ _ ⟨xa, xb, ab⟩, S'.reverse _ _ _ xa xb ab]
  · rw [S'.path _ _ _ _ W, reO_on _ _ ⟨W.pa.symm, W.ab, W.pb⟩, reO_on _ _ ⟨W.ab.symm, W.bq, W.aq⟩]

theorem reO_reO (ε : V → ZMod 2) {w : V → V → V → ZMod 2} (h : w ∈ Solutions G) : reO G ε (reO G ε w) = w := by
  funext x a b
  by_cases c : G.Adj x a ∧ G.Adj x b ∧ a ≠ b
  · rw [reO_on _ _ c, reW, reO_on _ _ c, reW, add_assoc, two, add_zero]
  · rw [reO, ite_eq_right c, h.2 _ _ _ c]

theorem prod3_reO (T : Three G i j k) (ε : V → ZMod 2) (w : V → V → V → ZMod 2) (x : V) :
    prod3 i j k (reO G ε w) x = prod3 i j k w x + ε x := by
  rw [← prod3_re]; unfold prod3
  rw [reO_on _ _ ⟨T.adj_i x, T.adj_j x, T.ij x⟩, reO_on _ _ ⟨T.adj_j x, T.adj_k x, T.jk x⟩, reO_on _ _ ⟨T.adj_i x, T.adj_k x, T.ik x⟩]

/-- Solutions are pairs: a reorientation and a normalised solution. -/
noncomputable def split (T : Three G i j k) :
    Solutions G ≃ (V → ZMod 2) × {w // w ∈ Solutions G ∧ ∀ x, prod3 i j k w x = 0} where
  toFun w := (prod3 i j k w.1, ⟨reO G (prod3 i j k w.1) w.1, reO_mem _ w.2, fun x => by rw [prod3_reO T, two]⟩)
  invFun z := ⟨reO G z.1 z.2.1, reO_mem _ z.2.2.1⟩
  left_inv w := Subtype.ext (reO_reO _ w.2)
  right_inv z := by
    have e : prod3 i j k (reO G z.1 z.2.1) = z.1 := funext fun x => by rw [prod3_reO T, z.2.2.2, zero_add]
    refine Prod.ext e (Subtype.ext ?_)
    change reO G (prod3 i j k (reO G z.1 z.2.1)) (reO G z.1 z.2.1) = _
    rw [e, reO_reO _ z.2.2.1]

/-- **The count of section 2**: `2 ^ n` times the number of normalised solutions. -/
theorem card_solutions [Fintype V] [DecidableEq V] (T : Three G i j k) :
    Nat.card (Solutions G) = 2 ^ Fintype.card V * Nat.card {w // w ∈ Solutions G ∧ ∀ x, prod3 i j k w x = 0} := by
  rw [Nat.card_congr (split T), Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end PathSigns
