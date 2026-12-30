import NoFourfold.General
import BowTies.System36

/-!
# Controls

No uncolourable set with eleven bases is known, so the hypotheses of the main theorem cannot be met
together in an example.  Instead: each of the two main hypotheses is needed.
* `colourable`: eleven bases on 30 rays with a ray in four of them exist, so "uncolourable" is needed.
* `more_bases`: the Kochen-Specker system on 36 rays has a ray in four bases, so "eleven" is needed; it also
  shows that the hypotheses of selection and charging can be met (`charging36`).
-/

namespace NoFourfold.Examples

open TriangleRules NoFourfold
open BowTies.Examples (Z3 idot vec x36 orthB orth36 isRays36 isKS36)

/-- Four bases through `(0,0,1)` and seven loose bases: 30 rays. -/
def l30 : Fin 30 → Z3 := ![(0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 1, 0), (1, -1, 0), (1, 2, 0),
  (2, -1, 0), (1, 3, 0), (3, -1, 0), (1, -2, -2), (2, -1, 2), (2, 2, -1), (2, -1, -2), (1, -2, 2),
  (2, 2, 1), (9, -2, -6), (2, -9, 6), (6, 6, 7), (2, -2, -1), (2, 1, 2), (1, 2, -2), (7, -4, -4),
  (4, -1, 8), (4, 8, -1), (6, -2, -3), (2, -3, 6), (3, 6, 2), (9, -6, -2), (6, 7, 6), (2, 6, -9)]

def t30 : Fin 11 → Fin 3 → Fin 30 := ![![0, 1, 2], ![0, 3, 4], ![0, 5, 6], ![0, 7, 8], ![9, 10, 11],
  ![12, 13, 14], ![15, 16, 17], ![18, 19, 20], ![21, 22, 23], ![24, 25, 26], ![27, 28, 29]]

def T30 : Finset (Finset (Fin 30)) := Finset.univ.image fun i => {t30 i 0, t30 i 1, t30 i 2}

lemma triple {n : ℕ} {l : Fin n → Z3} {a b c : Fin n} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    idot (l a) (l b) = 0 ∧ idot (l a) (l c) = 0 ∧ idot (l b) (l c) = 0) :
    (orthGraph fun i => vec (l i)).IsNClique 3 {a, b, c} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact SimpleGraph.is3Clique_iff.2 ⟨a, b, c, ⟨h1, BowTies.Examples.orth_iff.2 h4⟩,
    ⟨h2, BowTies.Examples.orth_iff.2 h5⟩, ⟨h3, BowTies.Examples.orth_iff.2 h6⟩, rfl⟩

lemma card30 : T30.card = 11 := by decide +kernel
lemma union30 : (T30.biUnion id).card = 30 := by decide +kernel
lemma four30 : (T30.filter fun t => (0 : Fin 30) ∈ t).card = 4 := by decide +kernel

open Classical in
/-- Everything but "uncolourable" holds, and a ray lies in four bases. -/
theorem colourable : ∃ (x : Fin 30 → E) (T : Finset (Finset (Fin 30))), BowTies.IsRays x ∧
    T.card = 11 ∧ (∀ t ∈ T, (orthGraph x).IsNClique 3 t) ∧ 29 ≤ (T.biUnion id).card ∧
    ∃ v, 4 ≤ (through T v).card := by
  refine ⟨fun i => vec (l30 i), T30, BowTies.Examples.isRays l30 (by decide +kernel) (by decide +kernel),
    card30, ?_, ?_, 0, ?_⟩
  · have h : ∀ i, t30 i 0 ≠ t30 i 1 ∧ t30 i 0 ≠ t30 i 2 ∧ t30 i 1 ≠ t30 i 2 ∧
        idot (l30 (t30 i 0)) (l30 (t30 i 1)) = 0 ∧ idot (l30 (t30 i 0)) (l30 (t30 i 2)) = 0 ∧
        idot (l30 (t30 i 1)) (l30 (t30 i 2)) = 0 := by decide +kernel
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact triple (h i)
  · refine (by norm_num : 29 ≤ 30).trans (union30.symm.le.trans (le_of_eq ?_))
    congr!
  · refine four30.symm.le.trans (le_of_eq ?_)
    unfold through; congr!

open Classical in
/-- `x`: different rays, uncolourable with the list of all bases, and some ray lies in four bases. -/
def Fourfold {V : Type} [Fintype V] (x : V → E) : Prop :=
  BowTies.IsRays x ∧ GraphUncolourable (orthGraph x) ((orthGraph x).cliqueFinset 3) ∧
    ∃ v, 4 ≤ (through ((orthGraph x).cliqueFinset 3) v).card

lemma fourfold {V : Type} [Fintype V] {x : V → E} (hr : BowTies.IsRays x) (h : IsKS x) (v : V)
    {S : Finset (Finset V)} (hc : S.card = 4) (hS : ∀ t ∈ S, (orthGraph x).IsNClique 3 t ∧ v ∈ t) :
    Fourfold x := by
  classical
  refine ⟨hr, h.uncol, v, ?_⟩
  rw [← hc]
  exact Finset.card_le_card fun t ht =>
    NoFourfold.mem_through.2 ⟨SimpleGraph.mem_cliqueFinset_iff.2 (hS t ht).1, (hS t ht).2⟩

/-- Uncolourable, with a ray in four bases; not eleven bases. -/
theorem more_bases : Fourfold x36 := by
  let g : Fin 4 → Fin 36 × Fin 36 := ![(9, 12), (13, 14), (15, 18), (20, 28)]
  have inj : ∀ i j, (g i).1 = 17 ∨ (g i).1 = (g j).1 ∨ (g i).1 = (g j).2 → i = j := by decide +kernel
  have o : ∀ i, 17 ≠ (g i).1 ∧ 17 ≠ (g i).2 ∧ (g i).1 ≠ (g i).2 ∧ orthB 17 (g i).1 = true ∧
    orthB 17 (g i).2 = true ∧ orthB (g i).1 (g i).2 = true := by decide +kernel
  have c : (Finset.univ.image fun i => ({17, (g i).1, (g i).2} : Finset (Fin 36))).card = 4 := by
    rw [Finset.card_image_of_injective _ fun i j h => inj i j ?_]
    · simp
    · have : (g i).1 ∈ ({17, (g j).1, (g j).2} : Finset (Fin 36)) := by
        rw [← show ({17, (g i).1, (g i).2} : Finset (Fin 36)) = {17, (g j).1, (g j).2} from h]; simp
      simpa using this
  refine fourfold isRays36 isKS36 17 c fun t ht => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := o i
  exact ⟨SimpleGraph.is3Clique_iff.2 ⟨17, (g i).1, (g i).2, ⟨h1, orth36.2 h4⟩, ⟨h2, orth36.2 h5⟩,
    ⟨h3, orth36.2 h6⟩, rfl⟩, by simp⟩

/-- Charging at work: the hypotheses can be met by a Kochen-Specker system. -/
theorem charging36 : LossAtLeastOne x36 := ks_charging isKS36

end NoFourfold.Examples
