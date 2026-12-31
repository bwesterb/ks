import CommonMate.Main
import QuadrantSwitches.Examples

/-!
# Controls

* `ck_two`, `ck_one`: in the system on 31 rays of Conway and Kochen equality holds in the first inequality with `a = 2` and with `a = 1`:
  both units of `a` are needed (without them the inequality is false there).
* `none_sharp`: a set of 33 whole-number rays and a ray `v` that cannot be zero, with equality and no common perpendicular (`a = 0`).
* `forced_needed`: twelve rays for which the inequality fails: "`v` cannot be zero" is needed.
* `ck_four`: a ray of the 31 with four untouched bases: "at most two bases" in `five_of_low` is needed.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies TwoThreefold
open QuadrantSwitches (CannotBeZero ks_cannotBeZero allBases)
open QuadrantSwitches.Examples (Z3 sys pt ob good full raysOK fails sets mem_all isRays cannot sys_orth L0 T0 ok0)

set_option linter.deprecated false

namespace CommonMate.Examples

section generic
variable {n : ℕ} (L : List Z3) (T : List (Fin n × Fin n × Fin n))

lemma bases_eq (hg : good L T = true) (hf : full L T = true) : bases (orthGraph (sys L : Fin n → E)) = sets T := by
  ext t; exact mem_all L T hg hf t

lemma mul_eq (hg : good L T = true) (hf : full L T = true) (v : Fin n) :
    mul (orthGraph (sys L : Fin n → E)) v = ((sets T).filter fun t => v ∈ t).card := by
  unfold mul SixResidual.times; rw [bases_eq L T hg hf]; congr 1; ext t; simp

lemma free_eq (hg : good L T = true) (hf : full L T = true) (hr : raysOK L n = true) (v : Fin n) :
    (free (orthGraph (sys L : Fin n → E)) v).card = (QuadrantSwitches.Examples.free L T v).card := by
  rw [CommonMate.free_eq (isRays L hr), QuadrantSwitches.Examples.free_eq L T hg hf]

lemma adj (hr : raysOK L n = true) {v w : Fin n} : (orthGraph (sys L : Fin n → E)).Adj v w ↔ ob L v w = true := by
  rw [adj_iff (isRays L hr), ob, decide_eq_true_iff]; exact sys_orth L

lemma together (hg : good L T = true) (hf : full L T = true) {v w : Fin n} :
    Together (orthGraph (sys L : Fin n → E)) v w ↔ ∃ t ∈ sets T, v ∈ t ∧ w ∈ t := by
  unfold Together; rw [bases_eq L T hg hf]

lemma act (hr : raysOK L n = true) {v w : Fin n} : Act (orthGraph (sys L : Fin n → E)) v w ↔ w ≠ v ∧ ob L v w = false := by
  unfold Act; rw [adj L hr, Bool.not_eq_true]

end generic

/-! ### Conway and Kochen -/

def TC : List (Fin 31 × Fin 31 × Fin 31) := [(0, 3, 15), (0, 10, 20), (0, 24, 27), (1, 7, 15), (2, 4, 15), (2, 21, 26), (3, 13, 30), (3, 14, 16), (3, 17, 29), (4, 19, 28), (5, 6, 15), (8, 11, 20), (9, 12, 20), (9, 16, 23), (10, 18, 21), (10, 19, 22), (11, 14, 25)]

abbrev LC : List Z3 := Exchange.Examples.rays

lemma ck_eq : (sys LC : Fin 31 → E) = Exchange.Examples.ck := rfl

set_option maxRecDepth 100000 in
theorem okC : good LC TC = true ∧ full LC TC = true ∧ raysOK LC 31 = true := by decide +kernel

/-- **Equality with `a = 2`** in the system on 31 rays. -/
theorem ck_two : ∃ v z, Act (orthGraph Exchange.Examples.ck) v z ∧ both (orthGraph Exchange.Examples.ck) v z = 2 ∧
    Tight (orthGraph Exchange.Examples.ck) v z := by
  obtain ⟨g, f, r⟩ := okC
  rw [← ck_eq]
  have a : Act (orthGraph (sys LC : Fin 31 → E)) 0 2 := (act LC r).2 (by decide +kernel)
  have b : both (orthGraph (sys LC : Fin 31 → E)) 0 2 = 2 := by
    rw [(both_eq (isRays LC r) a).2 15 ((adj LC r).2 (by decide +kernel)) ((adj LC r).2 (by decide +kernel)),
      if_pos ((together LC TC g f).2 (by decide +kernel)), if_pos ((together LC TC g f).2 (by decide +kernel))]
  refine ⟨0, 2, a, b, ?_⟩
  unfold Tight
  rw [b, free_eq LC TC g f r, mul_eq LC TC g f]
  decide +kernel

/-- **Equality with `a = 1`** in the system on 31 rays. -/
theorem ck_one : ∃ v z, Act (orthGraph Exchange.Examples.ck) v z ∧ both (orthGraph Exchange.Examples.ck) v z = 1 ∧
    Tight (orthGraph Exchange.Examples.ck) v z := by
  obtain ⟨g, f, r⟩ := okC
  rw [← ck_eq]
  have a : Act (orthGraph (sys LC : Fin 31 → E)) 0 23 := (act LC r).2 (by decide +kernel)
  have b : both (orthGraph (sys LC : Fin 31 → E)) 0 23 = 1 := by
    rw [(both_eq (isRays LC r) a).2 27 ((adj LC r).2 (by decide +kernel)) ((adj LC r).2 (by decide +kernel)),
      if_pos ((together LC TC g f).2 (by decide +kernel)), if_neg (fun h => absurd ((together LC TC g f).1 h) (by decide +kernel))]
  refine ⟨0, 23, a, b, ?_⟩
  unfold Tight
  rw [b, free_eq LC TC g f r, mul_eq LC TC g f]
  decide +kernel

/-- **Four untouched bases occur**, for a ray in three bases. -/
theorem ck_four : ∃ v, (free (orthGraph Exchange.Examples.ck) v).card = 4 ∧ mul (orthGraph Exchange.Examples.ck) v = 3 := by
  obtain ⟨g, f, r⟩ := okC
  rw [← ck_eq]
  refine ⟨0, ?_, ?_⟩
  · rw [free_eq LC TC g f r]; decide +kernel
  · rw [mul_eq LC TC g f]; decide +kernel

/-! ### No common perpendicular -/

def LN : List Z3 := [(-2, -2, -2), (-2, -2, 0), (-2, -2, 2), (-2, -1, -1), (-2, -1, 0), (-2, -1, 2), (-2, 0, -2), (-2, 0, -1), (-2, 0, 0), (-2, 0, 2), (-2, 1, -1), (-2, 1, 0), (-2, 2, -2), (-2, 2, -1), (-2, 2, 0), (-2, 2, 2), (-1, -2, -2), (-1, -2, 0), (-1, -2, 1), (-1, -1, 2), (-1, 0, 2), (-1, 1, 2), (-1, 2, -1), (-1, 2, 0), (-1, 2, 1), (0, -2, -2), (0, -2, -1), (0, -2, 0), (0, -2, 1), (0, -2, 2), (0, -1, -2), (0, -1, 2), (0, 0, -2)]
def TN : List (Fin 33 × Fin 33 × Fin 33) := [(0, 9, 22), (0, 14, 19), (1, 12, 21), (1, 14, 32), (2, 6, 24), (2, 10, 25), (3, 15, 29), (4, 23, 32), (5, 13, 16), (6, 9, 27), (6, 15, 18), (7, 20, 27), (8, 25, 29), (8, 26, 31), (8, 27, 32), (8, 28, 30), (11, 17, 32)]

set_option maxRecDepth 100000 in
theorem okN : good LN TN = true ∧ full LN TN = true ∧ raysOK LN 33 = true ∧ fails LN 27 TN [] = true := by decide +kernel

/-- **Equality with `a = 0`.** -/
theorem none_sharp : IsRays (sys LN : Fin 33 → E) ∧ CannotBeZero (sys LN : Fin 33 → E) 27 ∧ Act (orthGraph (sys LN : Fin 33 → E)) 27 16 ∧
    both (orthGraph (sys LN : Fin 33 → E)) 27 16 = 0 ∧ Tight (orthGraph (sys LN : Fin 33 → E)) 27 16 := by
  obtain ⟨g, f, r, c⟩ := okN
  have a : Act (orthGraph (sys LN : Fin 33 → E)) 27 16 := (act LN r).2 (by decide +kernel)
  have b : both (orthGraph (sys LN : Fin 33 → E)) 27 16 = 0 := by
    refine (both_eq (isRays LN r) a).1 fun y h1 h2 => ?_
    rw [adj LN r] at h1 h2
    have : ∀ y : Fin 33, ob LN 27 y = true → ob LN 16 y = true → False := by decide +kernel
    exact this y h1 h2
  refine ⟨isRays LN r, cannot LN TN g f c, a, b, ?_⟩
  unfold Tight
  rw [b, free_eq LN TN g f r, mul_eq LN TN g f]
  decide +kernel

/-! ### Without the hypothesis on `v` -/

/-- **"`v` cannot be zero" is needed**: twelve rays, `t(v) = 5`, a ray `z` in five bases. -/
theorem forced_needed : IsRays (sys L0 : Fin 12 → E) ∧ Act (orthGraph (sys L0 : Fin 12 → E)) 0 1 ∧
    ¬mul (orthGraph (sys L0 : Fin 12 → E)) 1 + 4 ≤ (free (orthGraph (sys L0 : Fin 12 → E)) 0).card + both (orthGraph (sys L0 : Fin 12 → E)) 0 1 := by
  obtain ⟨g, f, r⟩ := ok0
  refine ⟨isRays L0 r, (act L0 r).2 (by decide +kernel), ?_⟩
  have a := share_le (x := (sys L0 : Fin 12 → E)) 0 1
  have b := share_le (x := (sys L0 : Fin 12 → E)) 1 0
  have c : (free (orthGraph (sys L0 : Fin 12 → E)) 0).card = 5 := by rw [free_eq L0 T0 g f r]; decide +kernel
  have d : mul (orthGraph (sys L0 : Fin 12 → E)) 1 = 5 := by rw [mul_eq L0 T0 g f]; decide +kernel
  unfold both
  omega

end CommonMate.Examples
