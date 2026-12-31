import CoincidentFailures.Data

/-!
# The two systems of 085d, section 1: definitions and statement

The whole-number triple `(a, b, c)` in the lists of `Data.lean` is the ray `(a, b √5, c)`.
-/

open scoped InnerProductSpace
open TriangleRules OneMistake Finset

namespace CoincidentFailures

/-- `(a, b √5, c)`. -/
noncomputable def vec5 (p : ℤ × ℤ × ℤ) : E := !₂[(p.1 : ℝ), (p.2.1 : ℝ) * √5, (p.2.2 : ℝ)]

/-- `(a, b, c)`. -/
noncomputable def vec1 (p : ℤ × ℤ × ℤ) : E := !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

/-- The rays of a list of rows. -/
noncomputable def ray (R : List (ℤ × ℤ × ℤ)) {n : ℕ} (i : Fin n) : E := vec5 (R.getD i (0, 0, 0))

/-- The three rays with the numbers in `t`. -/
def base (n : ℕ) (t : ℕ × ℕ × ℕ) : Finset (Fin n) := {v | v.1 = t.1 ∨ v.1 = t.2.1 ∨ v.1 = t.2.2}

/-- The bases of a list. -/
def list (n : ℕ) (L : List (ℕ × ℕ × ℕ)) : Finset (Finset (Fin n)) := (L.map (base n)).toFinset

/-- The three poles of 085d, times 555. -/
def poles : Fin 3 → ℤ × ℤ × ℤ := ![(505, 190, -130), (-178, 521, 70), (146, -22, 535)]

/-- **What 085d says of a system**: the rays `R`, all their bases `need` and `spare`, `m` right angles, three orthogonal poles that miss `F 0`, `F 1`, `F 2`, and the rays `gaps` in no cap. -/
structure Report (n m k : ℕ) (R : List (ℤ × ℤ × ℤ)) (need spare : List (ℕ × ℕ × ℕ)) (p : Fin 3 → ℤ × ℤ × ℤ) (F : Fin 3 → ℕ × ℕ × ℕ) (gaps : Finset (Fin n)) : Prop where
  setting : Setting (ray R : Fin n → E) (list n (need ++ spare))
  /-- the list contains every base -/
  all : ∀ t : Finset (Fin n), (orthGraph (ray R)).IsNClique 3 t ↔ t ∈ list n (need ++ spare)
  card : (list n (need ++ spare)).card = need.length + spare.length ∧ (list n need).card = k
  pairs : ∃ S : Finset (Fin n × Fin n), S.card = m ∧ ∀ i j, (i, j) ∈ S ↔ i < j ∧ ⟪ray R i, ray R j⟫_ℝ = 0
  /-- without any one ray there is a colouring -/
  critical : ∀ v : Fin n, ∃ c : Set (Fin n), v ∉ c ∧ (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph (ray R)).Adj a b) ∧ ∀ t ∈ list n (need ++ spare), v ∉ t → ∃ a ∈ t, a ∈ c
  /-- `need` is the only minimal uncolourable list -/
  minimal : ∀ L ⊆ list n (need ++ spare), GraphUncolourable (orthGraph (ray R : Fin n → E)) L ↔ list n need ⊆ L
  poles : (∀ i, vec1 (p i) ≠ 0) ∧ ∀ i j, i ≠ j → ⟪vec1 (p i), vec1 (p j)⟫_ℝ = 0
  /-- the failures, for every list between `need` and all bases -/
  misses : ∀ L ⊆ list n (need ++ spare), list n need ⊆ L → ∀ i, Misses (ray R) L (vec1 (p i)) (base n (F i))
  gaps : ∀ v, v ∈ gaps ↔ ∀ i, v ∉ cap (ray R) (vec1 (p i))

/-- **085d, section 1**: 33 rays, 78 right angles, 18 bases (17 needed), two of the three failures are the same; 44 rays, 108 right angles, 22 bases (20 needed), all three are the same. -/
def TwoSystems : Prop :=
  Report 33 78 17 rows33 need33 spare33 poles ![(6, 18, 25), (6, 18, 25), (19, 25, 29)] {6, 25} ∧
  Report 44 108 20 rows44 need44 spare44 poles ![(6, 35, 36), (6, 35, 36), (6, 35, 36)] {6, 35, 36}

end CoincidentFailures
