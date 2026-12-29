import BowTies.Main

/-!
# Controls

The hypotheses can be met, the bounds 1, 2, 3 are attained, and the statements are false without the
key hypotheses.  All rays have whole coordinates; finite checks are `decide +kernel`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace BowTies.Examples

open BowTies

/-- Whole-number triples. -/
abbrev Z3 := ℤ × ℤ × ℤ

/-- Inner product of whole triples. -/
def idot (a b : Z3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The triple as a vector of ℝ³. -/
noncomputable def vec (a : Z3) : E := !₂[(a.1 : ℝ), (a.2.1 : ℝ), (a.2.2 : ℝ)]

theorem inner_vec (a b : Z3) : ⟪vec a, vec b⟫_ℝ = (idot a b : ℝ) := by
  rw [inner_coord]; simp [vec, idot]

theorem orth_iff {n : ℕ} {l : Fin n → Z3} {i j : Fin n} :
    Orth (fun i => vec (l i)) i j ↔ idot (l i) (l j) = 0 := by
  unfold Orth; rw [inner_vec]; exact Int.cast_eq_zero

theorem near_iff (p v : Z3) : Near (vec p) (vec v) ↔ idot p p * idot v v < 2 * idot p v ^ 2 := by
  unfold Near
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_vec, inner_vec, inner_vec]
  exact_mod_cast Iff.rfl

theorem isRays {n : ℕ} (l : Fin n → Z3) (h0 : ∀ i, idot (l i) (l i) ≠ 0)
    (h1 : ∀ i j, i ≠ j → (l i).1 * (l j).2.1 ≠ (l i).2.1 * (l j).1 ∨
      (l i).1 * (l j).2.2 ≠ (l i).2.2 * (l j).1 ∨ (l i).2.1 * (l j).2.2 ≠ (l i).2.2 * (l j).2.1) :
    IsRays (fun i => vec (l i)) where
  ne_zero := by
    intro i h
    apply h0 i
    have := inner_vec (l i) (l i)
    rw [show vec (l i) = 0 from h, inner_zero_left] at this
    exact_mod_cast this.symm
  not_parallel := by
    intro i j hij r h
    have e0 : ((l j).1 : ℝ) = r * (l i).1 := by simpa [vec] using congrArg (fun v : E => v 0) h
    have e1 : ((l j).2.1 : ℝ) = r * (l i).2.1 := by simpa [vec] using congrArg (fun v : E => v 1) h
    have e2 : ((l j).2.2 : ℝ) = r * (l i).2.2 := by simpa [vec] using congrArg (fun v : E => v 2) h
    rcases h1 i j hij with h | h | h <;> apply h
    · have : ((l i).1 : ℝ) * (l j).2.1 = (l i).2.1 * (l j).1 := by rw [e0, e1]; ring
      exact_mod_cast this
    · have : ((l i).1 : ℝ) * (l j).2.2 = (l i).2.2 * (l j).1 := by rw [e0, e2]; ring
      exact_mod_cast this
    · have : ((l i).2.1 : ℝ) * (l j).2.2 = (l i).2.2 * (l j).2.1 := by rw [e1, e2]; ring
      exact_mod_cast this

theorem isBase {n : ℕ} {l : Fin n → Z3} {B : Fin 3 → Fin n}
    (h : ∀ i j, i ≠ j → idot (l (B i)) (l (B j)) = 0) : IsBase (fun i => vec (l i)) B :=
  fun i j hij => orth_iff.2 (h i j hij)

theorem pairs_eq {n p q : ℕ} (l : Fin n → Z3) (P : Fin p → Fin n) (Q : Fin q → Fin n) :
    pairs (fun i => vec (l i)) P Q =
      Finset.univ.filter (fun ij : Fin p × Fin q => idot (l (P ij.1)) (l (Q ij.2)) = 0) := by
  ext ij; simp [pairs, orth_iff]

/-! ### The bounds 1, 2, 3 are attained -/

/-- Two bases. -/
def l6 : Fin 6 → Z3 := ![(1,0,0), (0,1,0), (0,0,1), (0,1,2), (1,2,-1), (-5,2,-1)]

/-- Two bases without a common ray and with exactly one right angle between them. -/
theorem two_bases_one : ∃ (x : Fin 6 → E) (A B : Fin 3 → Fin 6), IsRays x ∧ IsBase x A ∧
    IsBase x B ∧ Apart A B ∧ (pairs x A B).card = 1 := by
  refine ⟨fun i => vec (l6 i), ![0,1,2], ![3,4,5], isRays _ (by decide) (by decide),
    isBase (by decide), isBase (by decide), by unfold Apart; decide, ?_⟩
  rw [pairs_eq]; decide +kernel

/-- A base and a bow-tie. -/
def l8 : Fin 8 → Z3 := ![(0,1,1), (1,-1,1), (2,1,-1), (0,0,1), (1,0,0), (0,1,0), (1,1,0), (1,-1,0)]

/-- A base and a bow-tie without a common ray and with exactly two right angles between them. -/
theorem base_bowtie_two : ∃ (x : Fin 8 → E) (A : Fin 3 → Fin 8) (W : Fin 5 → Fin 8), IsRays x ∧
    IsBase x A ∧ IsBowTie x W ∧ Apart A W ∧ (pairs x A W).card = 2 := by
  refine ⟨fun i => vec (l8 i), ![0,1,2], ![3,4,5,6,7], isRays _ (by decide) (by decide),
    isBase (by decide), ⟨by decide, isBase (by decide), isBase (by decide)⟩,
    by unfold Apart; decide, ?_⟩
  rw [pairs_eq]; decide +kernel

/-- Two bow-ties. -/
def l10 : Fin 10 → Z3 := ![(0,0,1), (1,1,0), (1,-1,0), (9,-25,0), (25,9,0),
  (0,4,-3), (3,-3,-4), (25,9,12), (3,3,4), (25,-9,-12)]

/-- Two bow-ties, one arm of the second on the common line of the planes. -/
def l10c : Fin 10 → Z3 := ![(0,0,1), (1,1,0), (1,-1,0), (9,-25,0), (25,9,0),
  (0,4,-3), (1,0,0), (0,3,4), (3,-3,-4), (25,9,12)]

/-- Two bow-ties on ten different rays with exactly three right angles, all between arms. -/
theorem bowties_three : ∃ (x : Fin 10 → E) (W U : Fin 5 → Fin 10), IsRays x ∧ IsBowTie x W ∧
    IsBowTie x U ∧ Apart W U ∧ (pairs x W U).card = 3 ∧
    ∀ ij ∈ pairs x W U, ij.1 ≠ 0 ∧ ij.2 ≠ 0 := by
  refine ⟨fun i => vec (l10 i), ![0,1,2,3,4], ![5,6,7,8,9], isRays _ (by decide) (by decide +kernel),
    ⟨by decide, isBase (by decide), isBase (by decide)⟩,
    ⟨by decide, isBase (by decide), isBase (by decide)⟩, by unfold Apart; decide, ?_, ?_⟩
  · rw [pairs_eq]; decide +kernel
  · rw [pairs_eq]; decide +kernel

/-- The same with a centre in one of the three right angles. -/
theorem bowties_three_centre : ∃ (x : Fin 10 → E) (W U : Fin 5 → Fin 10), IsRays x ∧ IsBowTie x W ∧
    IsBowTie x U ∧ Apart W U ∧ (pairs x W U).card = 3 ∧ ∃ j, Orth x (W 0) (U j) := by
  refine ⟨fun i => vec (l10c i), ![0,1,2,3,4], ![5,6,7,8,9],
    isRays _ (by decide) (by decide +kernel),
    ⟨by decide, isBase (by decide), isBase (by decide)⟩,
    ⟨by decide, isBase (by decide), isBase (by decide)⟩, by unfold Apart; decide, ?_, 1, ?_⟩
  · rw [pairs_eq]; decide +kernel
  · exact orth_iff.2 (by decide)

/-- Without "ten different rays" the bound 3 is false (a bow-tie with itself: 12). -/
theorem bowties_same : ∃ (x : Fin 10 → E) (W U : Fin 5 → Fin 10), IsRays x ∧ IsBowTie x W ∧
    IsBowTie x U ∧ (pairs x W U).card = 12 := by
  refine ⟨fun i => vec (l10 i), ![0,1,2,3,4], ![0,1,2,3,4],
    isRays _ (by decide) (by decide +kernel),
    ⟨by decide, isBase (by decide), isBase (by decide)⟩,
    ⟨by decide, isBase (by decide), isBase (by decide)⟩, ?_⟩
  rw [pairs_eq]; decide +kernel

/-- Edges of the abstract graph: two bow-ties `0 1 2 3 4`, `5 6 7 8 9` and `1-6`, `2-8`, `3-7`, `4-9`. -/
def edges : List (Fin 10 × Fin 10) := [(0,1),(0,2),(1,2),(0,3),(0,4),(3,4),
  (5,6),(5,7),(6,7),(5,8),(5,9),(8,9),(1,6),(2,8),(3,7),(4,9)]

/-- Joined in the abstract graph. -/
def Adj (i j : Fin 10) : Prop := (i, j) ∈ edges ∨ (j, i) ∈ edges

instance (i j) : Decidable (Adj i j) := by unfold Adj; infer_instance

/-- **Space is needed for the bound 3**: this graph has no ring of four and contains two bow-ties with
four connections. -/
theorem graph_allows_four : ∀ a b, Adj a b → ∀ c, a ≠ c → Adj b c → ∀ d, b ≠ d → Adj c d →
    ¬Adj d a := by decide +kernel

/-! ### A base hung on three rays -/

/-- Three rays and a base hung on them. -/
def h6 : Fin 6 → Z3 := ![(1,0,0), (0,1,0), (0,0,1), (0,1,2), (1,0,3), (1,1,0)]

/-- `hung_base_stops` at work: the hypotheses are met, "all three 1" is a colouring of the three rays
and is stopped by the base. -/
theorem hung6 : ∃ c, IsColouring (fun i => vec (h6 i)) {3, 4, 5} c ∧
    ¬∃ c', IsColouring (fun i => vec (h6 i)) ({3, 4, 5} ∪ Set.range ![(0 : Fin 6), 1, 2]) c' ∧
      c' ∩ {3, 4, 5} = c := by
  have hx : IsRays (fun i => vec (h6 i)) := isRays _ (by decide) (by decide)
  have mem : ∀ v : Fin 6, v ∈ ({3, 4, 5} : Set (Fin 6)) ↔ v = 3 ∨ v = 4 ∨ v = 5 := by simp
  have hc : IsColouring (fun i => vec (h6 i)) {3, 4, 5} {3, 4, 5} := by
    refine ⟨subset_rfl, ?_, ?_⟩
    · intro v hv w hw hne o
      rw [mem] at hv hw
      have key : ∀ v w : Fin 6, (v = 3 ∨ v = 4 ∨ v = 5) → (w = 3 ∨ w = 4 ∨ w = 5) → v ≠ w →
          idot (h6 v) (h6 w) ≠ 0 := by decide
      exact key v w hv hw hne (orth_iff.1 o)
    · exact fun T _ h => ⟨0, h 0⟩
  refine ⟨_, hc, ?_⟩
  rw [hung_base_stops hx (B := ![0, 1, 2]) (w := ![3, 4, 5]) (isBase (by decide)) ?_ ?_ ?_ hc]
  · rw [not_not]; intro i; rw [mem]; revert i; decide
  · intro i; rw [mem]; revert i; decide
  · intro i; rw [mem]; revert i; decide
  · intro i v hv
    rw [orth_iff]; rw [mem] at hv
    revert i v; decide

end BowTies.Examples
