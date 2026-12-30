import TenRequired.Main
import Exchange.Examples

/-!
# Controls

* `std_base`: there are bases (the hypothesis of `TenTheorem` can be met).
* `seventeen_fails`: the statement is false for 17 bases: the 17 bases of Conway and Kochen have no colouring.  So a bound on
  the number of bases is needed, and `IsColouring` is not a condition that can always be met.
* `ck_meets`: the hypotheses of `ElevenRequired` and `ElevenBases` can be met (31 rays of Conway and Kochen).
* `not_base_fails`: without right angles inside the triples the statement is false for one triple.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange.Examples

namespace TenRequired.Examples

theorem std_base : IsBase fun k : Fin 3 => (EuclideanSpace.single k 1 : E) :=
  ⟨fun k => by simp, fun k l h => by simp [EuclideanSpace.inner_single_left, h]⟩

/-- Three rays of Conway and Kochen. -/
noncomputable def row (t : Fin 31 × Fin 31 × Fin 31) : Fin 3 → E := ![ck t.1, ck t.2.1, ck t.2.2]

theorem row_base {t : Fin 31 × Fin 31 × Fin 31} (g : good t = true) : IsBase (row t) := by
  unfold row
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, h1⟩, h2⟩, h3⟩ := g
  have o1 := ck_orth.2 h1; have o2 := ck_orth.2 h2; have o3 := ck_orth.2 h3
  constructor
  · intro k; fin_cases k <;> exact ck_isKS.ne_zero _
  · intro k l h
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl h | assumption | rwa [real_inner_comm]

theorem no_row (c : E → Prop) (h1 : IsColouring c) : ∃ t ∈ tris, ∀ k, ¬c (row t k) := by
  obtain ⟨t, ht, n1, n2, n3⟩ := fails_sound (c := fun v => c (ck v))
    (fun v hv w hw _ h => h1.orth _ _ (ck_isKS.ne_zero v) (ck_isKS.ne_zero w) (ck_orth.2 h) ⟨hv, hw⟩) tris [] fails_tris
    (fun i hi => absurd hi List.not_mem_nil)
  refine ⟨t, ht, fun k => ?_⟩
  unfold row
  fin_cases k
  · exact n1
  · exact n2
  · exact n3

theorem len : tris.length = 17 := by decide +kernel

/-- The 17 bases of Conway and Kochen. -/
noncomputable def ckb (i : Fin 17) : Fin 3 → E := row (tris.get (i.cast len.symm))

theorem ckb_base (i : Fin 17) : IsBase (ckb i) := row_base (List.all_eq_true.1 tris_good _ (List.get_mem _ _))

theorem seventeen_fails : ¬∃ c : E → Prop, IsColouring c ∧ ∀ i, ∃! k, c (ckb i k) := by
  rintro ⟨c, h1, h2⟩
  obtain ⟨t, ht, no⟩ := no_row c h1
  obtain ⟨i, e⟩ := List.mem_iff_get.1 ht
  obtain ⟨k, hk, -⟩ := h2 (i.cast len)
  refine no k ?_
  rw [← e]
  exact hk

theorem ck_meets : IsKS ck ∧ (∀ v w, (orthGraph ck).Adj v w → ⟪ck v, ck w⟫_ℝ = 0) ∧
    GraphUncolourable (orthGraph ck) ((orthGraph ck).cliqueFinset 3) :=
  ⟨ck_isKS, fun _ _ e => e.2, by convert ck_isKS.uncol⟩

/-- Three times the same ray: no colouring gives exactly one of the three the value 1. -/
theorem not_base_fails (v : E) : ¬∃ c : E → Prop, IsColouring c ∧ ∃! k : Fin 3, c ((fun _ => v) k) := by
  rintro ⟨c, -, k, hk, h⟩
  exact absurd ((h 0 hk).trans (h 1 hk).symm) (by decide)

end TenRequired.Examples
