import SevenFrames.Contact
import Mathlib.Tactic

/-!
# Controls with whole-number rays

* `seven_without_contact`: seven disjoint bases without a mixed triple exist if three of the 21 pairs may have no contact: the hypothesis
  on the contacts cannot be dropped, and with it all other hypotheses can be met.
* `five_linked`: five disjoint bases, pairwise in contact, without a mixed triple.
* `six_linked_mixed`: six disjoint bases, pairwise in contact, with a mixed triple (three axes in three bases).

Six bases without a mixed triple, and the displayed pattern for seven, were found only numerically; see NOTES.txt.
-/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace SevenFrames

abbrev Z3 := ℤ × ℤ × ℤ
def dotZ (u v : Z3) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
/-- Not on one line. -/
def skew (u v : Z3) : Bool := u.1 * v.2.1 ≠ u.2.1 * v.1 || u.1 * v.2.2 ≠ u.2.2 * v.1 || u.2.1 * v.2.2 ≠ u.2.2 * v.2.1
noncomputable def ray3 (u : Z3) : E := WithLp.toLp 2 ![(u.1 : ℝ), (u.2.1 : ℝ), (u.2.2 : ℝ)]

lemma ray3_inner (u v : Z3) : ⟪ray3 u, ray3 v⟫_ℝ = (dotZ u v : ℝ) := by
  rw [inner_coord]; simp [ray3, dotZ]

lemma ray3_orth {u v : Z3} : ⟪ray3 u, ray3 v⟫_ℝ = 0 ↔ dotZ u v = 0 := by rw [ray3_inner]; exact Int.cast_eq_zero

lemma ray3_skew {u v : Z3} (h : skew u v = true) : ¬OnRay (ray3 u) (ray3 v) := by
  rintro ⟨r, hr⟩
  have h0 := congrArg (fun x : E => x 0) hr
  have h1 := congrArg (fun x : E => x 1) hr
  have h2 := congrArg (fun x : E => x 2) hr
  simp [ray3] at h0 h1 h2
  simp only [skew, ne_eq, Bool.or_eq_true, decide_eq_true_iff] at h
  rcases h with (h | h) | h <;> apply h <;> have : ∀ a b : ℤ, (a : ℝ) = b → a = b := fun a b => by exact_mod_cast id
  · apply this; push_cast; rw [h0, h1]; ring
  · apply this; push_cast; rw [h0, h2]; ring
  · apply this; push_cast; rw [h1, h2]; ring

variable {n : ℕ} (T : Fin n → Fin 3 → Z3)

noncomputable def fam (i : Fin n) (a : Fin 3) : E := ray3 (T i a)

lemma fam_base (h : ∀ i a b, a ≠ b → dotZ (T i a) (T i b) = 0) (h' : ∀ i a, dotZ (T i a) (T i a) ≠ 0) (i : Fin n) : IsBase (fam T i) :=
  ⟨fun a h0 => h' i a (by rw [← ray3_orth]; show ⟪fam T i a, fam T i a⟫_ℝ = 0; rw [h0, inner_zero_left]),
    fun a b hab => ray3_orth.2 (h i a b hab)⟩

lemma fam_apart (h : ∀ i j a b, i ≠ j → skew (T i a) (T j b) = true) (i j : Fin n) (hij : i ≠ j) : Apart (fam T i) (fam T j) :=
  fun a b => ray3_skew (h i j a b hij)

lemma fam_mixed (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b c, ¬(dotZ (T i a) (T j b) = 0 ∧ dotZ (T i a) (T k c) = 0 ∧
    dotZ (T j b) (T k c) = 0)) : NoMixedTriple (fam T) := by
  intro i j k h1 h2 h3 a b c hh
  have ne : ∀ {i j}, Apart (fam T i) (fam T j) → i ≠ j := by
    rintro i j h rfl; exact h 0 0 ⟨1, (one_smul _ _).symm⟩
  exact h i j k (ne h1) (ne h2) (ne h3) a b c ⟨ray3_orth.1 hh.1, ray3_orth.1 hh.2.1, ray3_orth.1 hh.2.2⟩

lemma fam_contact {i j : Fin n} (h : ∃ a b, dotZ (T i a) (T j b) = 0) : InContact (fam T i) (fam T j) := by
  obtain ⟨a, b, h⟩ := h; exact ⟨a, b, ray3_orth.2 h⟩

def seven : Fin 7 → Fin 3 → Z3 :=
  ![![(0, 0, 1), (1, -2, 0), (2, 1, 0)], ![(0, 1, -2), (0, 2, 1), (1, 0, 0)], ![(0, 1, -1), (1, -1, -1), (2, 1, 1)],
    ![(1, -2, -2), (2, -1, 2), (2, 2, -1)], ![(1, -2, -1), (1, 0, 1), (1, 1, -1)], ![(1, -2, 2), (2, -1, -2), (2, 2, 1)],
    ![(1, -1, 0), (1, 1, -2), (1, 1, 1)]]
def five : Fin 5 → Fin 3 → Z3 :=
  ![![(0, 0, 1), (1, -2, 0), (2, 1, 0)], ![(0, 1, -2), (0, 2, 1), (1, 0, 0)], ![(0, 1, -1), (1, -1, -1), (2, 1, 1)],
    ![(1, -2, -2), (2, -1, 2), (2, 2, -1)], ![(1, -1, 0), (1, 1, -2), (1, 1, 1)]]
def six : Fin 6 → Fin 3 → Z3 :=
  ![![(0, 0, 1), (1, -2, 0), (2, 1, 0)], ![(0, 1, -2), (0, 2, 1), (1, 0, 0)], ![(0, 1, -1), (1, -1, -1), (2, 1, 1)],
    ![(0, 1, 0), (1, 0, -2), (2, 0, 1)], ![(1, -2, -2), (2, -1, 2), (2, 2, -1)], ![(1, -1, 0), (1, 1, -2), (1, 1, 1)]]

/-- **Without the contacts the theorem is false**: seven disjoint bases, no mixed triple, and only three pairs have no contact. -/
theorem seven_without_contact : ∃ B : Fin 7 → Fin 3 → E, (∀ i, IsBase (B i)) ∧ (∀ i j, i ≠ j → Apart (B i) (B j)) ∧ NoMixedTriple B ∧
    ∀ i j, i ≠ j → ¬((i.val, j.val) ∈ [(4, 3), (3, 4), (5, 2), (2, 5), (5, 3), (3, 5)]) → InContact (B i) (B j) :=
  ⟨fam seven, fam_base _ (by decide +kernel) (by decide +kernel), fam_apart _ (by decide +kernel), fam_mixed _ (by decide +kernel),
    fun i j hij h => fam_contact _ ((by decide +kernel : ∀ i j : Fin 7, i ≠ j →
      ¬((i.val, j.val) ∈ [(4, 3), (3, 4), (5, 2), (2, 5), (5, 3), (3, 5)]) →
        ∃ a b, dotZ (seven i a) (seven j b) = 0) i j hij h)⟩

/-- **Five linked bases without a mixed triple.** -/
theorem five_linked : ∃ B : Fin 5 → Fin 3 → E, (∀ i, IsBase (B i)) ∧ (∀ i j, i ≠ j → Apart (B i) (B j) ∧ InContact (B i) (B j)) ∧
    NoMixedTriple B :=
  ⟨fam five, fam_base _ (by decide +kernel) (by decide +kernel), fun i j hij => ⟨fam_apart _ (by decide +kernel) i j hij,
    fam_contact _ ((by decide +kernel : ∀ i j : Fin 5, i ≠ j → ∃ a b, dotZ (five i a) (five j b) = 0) i j hij)⟩,
    fam_mixed _ (by decide +kernel)⟩

/-- **Six linked bases**, with a mixed triple. -/
theorem six_linked_mixed : ∃ B : Fin 6 → Fin 3 → E, (∀ i, IsBase (B i)) ∧
    (∀ i j, i ≠ j → Apart (B i) (B j) ∧ InContact (B i) (B j)) ∧ ¬NoMixedTriple B := by
  have ha := fam_apart six (by decide +kernel)
  refine ⟨fam six, fam_base _ (by decide +kernel) (by decide +kernel), fun i j hij => ⟨ha i j hij,
    fam_contact _ ((by decide +kernel : ∀ i j : Fin 6, i ≠ j → ∃ a b, dotZ (six i a) (six j b) = 0) i j hij)⟩, fun h => ?_⟩
  exact h 0 1 3 (ha _ _ (by decide)) (ha _ _ (by decide)) (ha _ _ (by decide)) 0 2 0
    ⟨ray3_orth.2 (by decide), ray3_orth.2 (by decide), ray3_orth.2 (by decide)⟩

/-- The displayed pattern has 84 - 2 = 82 positive unknowns: four for each of the 20 disjoint pairs, two for the sharing pair. -/
example : 4 * 20 + 2 = 82 ∧ 4 * 21 = 84 := by decide

end SevenFrames
