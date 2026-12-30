import Islands.Main
import OneMistake.Examples

/-!
# Controls

* `ck_uncolourable`, `ck_island`: the hypotheses can be met: the 31 rays of Conway and Kochen with all their
  orthogonal triples are `Uncolourable`, and the direction (2,1,0) lies on an island.
* `copies_none`: without "no colouring" the count is false: eleven copies of one base are eleven orthogonal
  triples of nonzero vectors, and there is no island at all.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake

namespace Islands.Examples

theorem ck_uncolourable : Uncolourable Exchange.Examples.ck (bases Exchange.Examples.ck) :=
  uncolourable_of_ks Exchange.Examples.ck_isKS

theorem ck_island : (islands Exchange.Examples.ck (bases Exchange.Examples.ck)).Nonempty :=
  ⟨_, _, OneMistake.Examples.ck_single, rfl⟩

/-- Eleven copies of the standard base. -/
noncomputable def copies : Fin 11 × Fin 3 → E := fun i => EuclideanSpace.single i.2 1

/-- The eleven bases. -/
def copyBases : Finset (Finset (Fin 11 × Fin 3)) :=
  Finset.univ.image fun i : Fin 11 => Finset.univ.image fun j : Fin 3 => (i, j)

theorem copies_none : (∀ v, copies v ≠ 0) ∧ (∀ t ∈ copyBases, (orthGraph copies).IsNClique 3 t) ∧
    copyBases.card = 11 ∧ islands copies copyBases = ∅ := by
  have c11 : copyBases.card = 11 := by
    unfold copyBases
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j h
    have : (i, (0 : Fin 3)) ∈ Finset.univ.image fun k : Fin 3 => (j, k) := by
      have h' : (Finset.univ.image fun k : Fin 3 => (i, k)) = Finset.univ.image fun k : Fin 3 => (j, k) := h
      rw [← h']; simp
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 this
    exact (congrArg Prod.fst hk).symm
  refine ⟨fun v => by simp [copies], ?_, c11, ?_⟩
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨?_, ?_⟩
    · intro v hv w hw hne
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hv hw
      obtain ⟨j, rfl⟩ := hv
      obtain ⟨k, rfl⟩ := hw
      refine ⟨hne, ?_⟩
      have : j ≠ k := fun e => hne (by rw [e])
      simp [copies, EuclideanSpace.inner_single_left, this]
    · rw [Finset.card_image_of_injective _ fun j k h => congrArg Prod.snd h]; rfl
  · refine eq_empty_of_forall_notMem ?_
    rintro P ⟨p, hp, -⟩
    have h1 : (failing copyBases (cap copies p)).card = 1 := hp
    by_cases h : ∀ j : Fin 3, ¬Exchange.Near p (EuclideanSpace.single j 1)
    · have : failing copyBases (cap copies p) = copyBases := by
        ext t
        rw [mem_failing]
        exact ⟨fun k => k.1, fun k => ⟨k, fun v _ => h v.2⟩⟩
      rw [this, c11] at h1; omega
    · push Not at h
      obtain ⟨j, hj⟩ := h
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (failing copyBases (cap copies p)).card)
      obtain ⟨h2, h3⟩ := mem_failing.1 ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h2
      exact h3 (i, j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hj

end Islands.Examples
