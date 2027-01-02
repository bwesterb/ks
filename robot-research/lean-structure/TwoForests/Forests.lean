import TwoForests.Setting
import IntegralTurns.Euler

/-!
# Both sides are forests, and a row and a column have at most one frame in common

`inc mem side b`: the incidences of the rays on one side (`true`: rows, `false`: columns) with all their frames.
-/

open Matrix IntegralTurns SimpleGraph

namespace TwoForests

variable {V Φ : Type}

/-- The incidences on the side `b`. -/
def inc (mem : V → Φ → Prop) (σ : V → Bool) (b : Bool) (v : V) (F : Φ) : Prop := σ v = b ∧ mem v F

/-- The graph of the side `b`: its rays, all frames, and their incidences. -/
abbrev sideGraph (mem : V → Φ → Prop) (σ : V → Bool) (b : Bool) : SimpleGraph (V ⊕ Φ) := keptGraph (inc mem σ b)

/-- The row (`b = true`) or column (`b = false`) of a frame, as a set of frames. -/
def block (mem : V → Φ → Prop) (σ : V → Bool) (b : Bool) (F : Φ) : Set Φ := {G | (sideGraph mem σ b).Reachable (.inr F) (.inr G)}

/-- The row or column of a ray of the side `b`, as a set of frames. -/
def blockOf (mem : V → Φ → Prop) (σ : V → Bool) (b : Bool) (v : V) : Set Φ := {G | (sideGraph mem σ b).Reachable (.inl v) (.inr G)}

/-- What the rest uses: two different frames have at most one ray in common; no path on one side is closed; no row and column have two frames in common. -/
structure Sides (mem : V → Φ → Prop) (σ : V → Bool) : Prop where
  once : ∀ F G, F ≠ G → ∀ v w, mem v F → mem v G → mem w F → mem w G → v = w
  closed : ∀ b p q F G, Chain (inc mem σ b) Eq p q F G → F ≠ G
  one : ∀ F G, (sideGraph mem σ true).Reachable (.inr F) (.inr G) → (sideGraph mem σ false).Reachable (.inr F) (.inr G) → F = G

section
variable {mem : V → Φ → Prop} {σ : V → Bool}

theorem thin (b : Bool) : Thin (inc mem σ b) Eq (inc mem σ b) := ⟨fun _ _ h => h, fun _ _ _ _ _ h => h⟩

theorem rigid_of (once : ∀ F G, F ≠ G → ∀ v w, mem v F → mem v G → mem w F → mem w G → v = w) {b : Bool} (h : ∀ p q F G, Chain (inc mem σ b) Eq p q F G → F ≠ G) :
    Rigid (inc mem σ b) Eq := ⟨eq_equivalence, h, fun F G ne v w a b c d => once F G ne v w a.2 b.2 c.2 d.2⟩

theorem acyclic_of (once : ∀ F G, F ≠ G → ∀ v w, mem v F → mem v G → mem w F → mem w G → v = w) {b : Bool} (h : ∀ p q F G, Chain (inc mem σ b) Eq p q F G → F ≠ G) :
    (sideGraph mem σ b).IsAcyclic := (thin b).acyclic (rigid_of once h)

/-- Two different frames of one tree are joined by a path of frames. -/
theorem chain_of {b : Bool} {F G : Φ} (h : (sideGraph mem σ b).Reachable (.inr F) (.inr G)) (ne : F ≠ G) : ∃ p q, Chain (inc mem σ b) Eq p q F G := by
  classical
  obtain ⟨p⟩ := h
  rcases ((thin b).walk p.bypass p.bypass_isPath G rfl).1 F rfl with e | ⟨a, c, -, -, k⟩
  · exact (ne e).elim
  · exact ⟨a, c, k⟩

theorem adj_side {b : Bool} {v : V} {F : Φ} (h : σ v = b) (k : mem v F) : (sideGraph mem σ b).Adj (.inl v) (.inr F) := ⟨h, k⟩

theorem reach_pivot {b : Bool} {v : V} {F G : Φ} (h : σ v = b) (k : mem v F) (k' : mem v G) : (sideGraph mem σ b).Reachable (.inr F) (.inr G) :=
  (adj_side h k).symm.reachable.trans (adj_side h k').reachable

theorem block_eq {b : Bool} {F G : Φ} : block mem σ b F = block mem σ b G ↔ (sideGraph mem σ b).Reachable (.inr F) (.inr G) := by
  constructor
  · intro h; exact (Set.ext_iff.1 h G).2 (Reachable.refl _)
  · intro h; ext H; exact ⟨fun k => h.symm.trans k, fun k => h.trans k⟩

theorem blockOf_eq {b : Bool} {v : V} {F : Φ} (h : σ v = b) (k : mem v F) : blockOf mem σ b v = block mem σ b F := by
  ext H; exact ⟨fun r => (adj_side h k).symm.reachable.trans r, fun r => (adj_side h k).reachable.trans r⟩

theorem Sides.acyclic (S : Sides mem σ) (b : Bool) : (sideGraph mem σ b).IsAcyclic := acyclic_of S.once (S.closed b)

/-- A frame is given by its row and its column. -/
theorem Sides.cell (S : Sides mem σ) {b : Bool} {F G : Φ} (h : block mem σ b F = block mem σ b G) (k : block mem σ (!b) F = block mem σ (!b) G) : F = G := by
  rw [block_eq] at h k
  cases b
  · exact S.one F G k h
  · exact S.one F G h k

end

/-! ### The setting gives the two sides -/

variable {K : Type*} [Field K] {Y : System K V Φ} {L : V → Lab} {O P : ValuationSubring K}

open Classical in
/-- The side of a ray. -/
noncomputable def side (L : V → Lab) (v : V) : Bool := decide (L v).IsRow

theorem side_true {v : V} : side L v = true ↔ (L v).IsRow := by simp [side]
theorem side_false {v : V} : side L v = false ↔ (L v).IsCol := by simp [side, Lab.row_iff]

/-- A chain of frames is a path with lengths. -/
theorem way_of_chain {σ : V → Bool} {b : Bool} {s : V → Prop} (hs : ∀ v, σ v = b → s v) {p q F G} (c : Chain (inc Y.mem σ b) Eq p q F G) :
    ∃ n g, Way Y s O n p q F G g := by
  induction c with
  | one a b ne => exact ⟨1, _, .one (hs _ a.1) a.2 b.2 ne⟩
  | snoc _ a b c ne ih => obtain ⟨n, g, w⟩ := ih; exact ⟨n + 1, _, .snoc w a (hs _ b.1) b.2 c.2 ne⟩

/-- **The theorem of 081h, first part**: no path inside a row or a column is closed, and no row and column have two frames in common. -/
theorem Setting.sides (S : Setting Y L O P) : Sides Y.mem (side L) where
  once := Y.once
  closed b p q F G c := by
    cases b
    · obtain ⟨n, g, w⟩ := way_of_chain (O := O) (fun _ => side_false.1) c
      obtain ⟨e, h⟩ := S.col_add w
      rintro rfl
      rw [dist_rel (Y.rel_equiv.refl F)] at e; exact h.ne e
    · obtain ⟨n, g, w⟩ := way_of_chain (O := P) (fun _ => side_true.1) c
      exact S.row_open w
  one F G h k := by
    by_contra ne
    obtain ⟨_, _, c⟩ := chain_of h ne
    obtain ⟨_, _, d⟩ := chain_of k ne
    obtain ⟨n, g, w⟩ := way_of_chain (O := O) (fun _ => side_true.1) c
    obtain ⟨m, g', w'⟩ := way_of_chain (O := O) (fun _ => side_false.1) d
    obtain ⟨e, l⟩ := S.col_add w'
    rw [dist_rel (S.row_three w)] at e; exact l.ne e

/-- Every path between two frames of a column has the same length at 3: their distance.  Every path between two frames of a row has the same length at `q`. -/
theorem Setting.rel_block (S : Setting Y L O P) {F G : Φ} :
    (block Y.mem (side L) true F = block Y.mem (side L) true G → Y.Rel O F G) ∧ (block Y.mem (side L) false F = block Y.mem (side L) false G → Y.Rel P F G) := by
  constructor <;> intro h <;> rw [block_eq] at h <;> by_cases ne : F = G <;> try (subst ne; exact Y.rel_equiv.refl F)
  · obtain ⟨_, _, c⟩ := chain_of h ne
    obtain ⟨_, _, w⟩ := way_of_chain (O := O) (fun _ => side_true.1) c; exact S.row_three w
  · obtain ⟨_, _, c⟩ := chain_of h ne
    obtain ⟨_, _, w⟩ := way_of_chain (O := P) (fun _ => side_false.1) c; exact S.col_q w

/-- **Opposite sides of a rectangle** `F G G' F'` (`F`, `G` in one column, `F'`, `G'` in one column, `F`, `F'` in one row, `G`, `G'` in one row):
the two column sides have equal distance at 3, the two row sides at `q`. -/
theorem Setting.opposite (S : Setting Y L O P) {F G F' G' : Φ} (c : block Y.mem (side L) false F = block Y.mem (side L) false G)
    (c' : block Y.mem (side L) false F' = block Y.mem (side L) false G') (r : block Y.mem (side L) true F = block Y.mem (side L) true F')
    (r' : block Y.mem (side L) true G = block Y.mem (side L) true G') : dist Y O F G = dist Y O F' G' ∧ dist Y P F F' = dist Y P G G' :=
  ⟨dist_opposite (S.rel_block.1 r) (S.rel_block.1 r'), dist_opposite (S.rel_block.2 c) (S.rel_block.2 c')⟩

end TwoForests
