import SixResidual.Main
import SixResidual.Peres

/-!
# Controls

* `six_sharp`: the bound 6 is attained (33 rays of Peres, sixteen or thirteen bases).
* `needs_uncolourable`: with a colouring no base need remain.
* `selection_can_fail`: the test `Selectable` is not always passed: it fails for the six remaining bases of Peres.
* `words_exist`: the hypotheses of the three patterns can be met.
* `duplicate_pattern`: the first pattern is a case of the third (take the same base twice).
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior Cutting

namespace SixResidual.Examples

/-- **Six cannot be replaced by seven.** -/
theorem six_sharp : ∃ (x : Fin 33 → E) (T : Finset (Finset (Fin 33))) (e : Fin 3 → E), IsRays x ∧ Realizes x T ∧
    VectorUncolourable x T ∧ Orthonormal ℝ e ∧ T.card = 13 ∧ (residual x T e).card = 6 :=
  ⟨Peres.ray, Peres.T13, Peres.frame, Peres.rays, Peres.sharp_thirteen.2.1, Peres.sharp_thirteen.2.2.1,
    Peres.frame_orthonormal, Peres.sharp_thirteen.2.2.2.1, Peres.sharp_thirteen.2.2.2.2⟩

/-- **Without "no colouring" false**: one base, equal to the frame. -/
theorem needs_uncolourable : ∃ (x : Fin 3 → E) (T : Finset (Finset (Fin 3))) (e : Fin 3 → E), Realizes x T ∧
    T.card = 1 ∧ Orthonormal ℝ e ∧ (residual x T e).card = 0 := by
  classical
  refine ⟨Peres.frame, {Finset.univ}, Peres.frame, ?_, rfl, Peres.frame_orthonormal, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    exact ⟨rfl, fun v _ => Peres.ray_ne _, fun v _ w _ h => Peres.frame_orthonormal.2 h⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨h1, h2⟩ := mem_residual.1 ht
    rw [Finset.mem_singleton] at h1; subst h1
    exact h2 0 (Finset.mem_univ _) 0 ⟨1, (one_smul _ _).symm⟩

/-- **The test can fail**: for six bases it does not always succeed. -/
theorem selection_can_fail : ∃ c : Fin 6 → Fin 3 → Vec, (∀ k, ∃ w, HasKind (c k) w) ∧ ¬Selectable c := by
  classical
  have h6 := Peres.sharp.2.2.2.2.2
  obtain ⟨-, he, hT, hK, -, -⟩ := Peres.sharp
  set R := residual Peres.ray (allBases Peres.ray) Peres.frame with hR
  have h3 : ∀ t : R, t.1.card = 3 := fun t => (hT _ (mem_residual.1 t.2).1).1
  choose p hp hm hall using fun t : R => exists_enum (h3 t)
  have hn := residual_not hT hK he (R := R) (fun t ht => ⟨t, ht, fun v hv => ⟨v, hv, 1, (one_smul _ _).symm⟩⟩) p hm
  let s : Fin 6 ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h6)).symm
  refine ⟨fun k j => coords Peres.frame (Peres.ray (p (s k) j)), fun k => residual_kind hT he (s k).2 (hp _) (hm _), ?_⟩
  rintro ⟨a, f, h1, h2⟩
  refine hn ⟨a, fun k => f (s.symm k), fun k => ?_, fun k l => ?_⟩
  · simpa using h1 (s.symm k)
  · simpa using h2 (s.symm k) (s.symm l)

/-- **The words occur**: four triples with whole coordinates, and a side base. -/
theorem words_exist : (∃ A, Word 0 1 2 A) ∧ (∃ B, Word 0 1 3 B) ∧ (∃ C, Word 0 2 3 C) ∧ (∃ D, Word 1 2 3 D) ∧
    ∃ F, SideWord F := by
  refine ⟨⟨![![2, 2, 1], ![-2, 1, 2], ![1, -2, 2]], ?_, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨1, ?_⟩⟩,
    ⟨![![2, 1, 2], ![-2, 2, 1], ![1, 2, -2]], ?_, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨1, ?_⟩⟩,
    ⟨![![1, 2, 2], ![2, -2, 1], ![2, 1, -2]], ?_, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨1, ?_⟩⟩,
    ⟨![![-1, 2, 2], ![2, -1, 2], ![2, 2, -1]], ?_, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨1, ?_⟩⟩,
    ⟨![![1, 1, 1], ![-2, 1, 1], ![0, 1, -1]], ?_, ⟨1, ?_⟩, ⟨1, ?_⟩, ?_, ?_, ?_⟩⟩
  all_goals first
    | (intro j k hjk
       fin_cases j <;> fin_cases k <;> first
         | exact absurd rfl hjk
         | (norm_num [dot]; done))
    | (intro i; fin_cases i <;> norm_num [sg] <;> done)
    | (norm_num; done)

/-- The first pattern follows from the third. -/
theorem duplicate_pattern {A B C D : Fin 3 → Vec} (h : Selectable ![A, B, C, D, A]) : Selectable ![A, B, C, D] := by
  obtain ⟨a, f, h1, h2⟩ := h
  refine ⟨a, fun k => f k.castSucc, fun k => ?_, fun k l => ?_⟩
  · have := h1 k.castSucc; rwa [append5] at this
  · have := h2 k.castSucc l.castSucc; rwa [append5, append5] at this

end SixResidual.Examples
