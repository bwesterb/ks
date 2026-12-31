import EveryDeletion.Main
import OneCut.Examples
import IslandField.Sharp

/-! # Controls for 064l -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs SignField AnyDeletion

namespace EveryDeletion

/-- **The hypotheses can be met**: a ray-critical system of at most 31 rays exists, and each of its rays has a deletion colouring. -/
theorem instance_exists : ∃ (V : Type) (_ : Fintype V) (x : V → E), OneCut.RayCritical x ∧ Fintype.card V ≤ 31 ∧ ∀ v, ∃ S, DeletionColouring (orthGraph x) S v := by
  obtain ⟨V, i, x, hc, n, -⟩ := OneCut.Examples.exists_critical
  exact ⟨V, i, x, hc, n, fun v => exists_deletion hc v⟩

/-- A set that misses just one base is a deletion colouring for each ray of that base. -/
theorem deletion_of_oneFailure {V : Type} {G : SimpleGraph V} {S : Set V} {F : Fin 3 → V} (h : IsOneFailure G S F) (i : Fin 3) : DeletionColouring G S (F i) :=
  ⟨h.out i, h.indep, fun a b c hb av bv cv => by
    rcases h.met a b c hb with m | m | m | m
    · exact Or.inl m
    · exact Or.inr (Or.inl m)
    · exact Or.inr (Or.inr m)
    · rcases m i with e | e | e
      exacts [absurd e.symm av, absurd e.symm bv, absurd e.symm cv]⟩

/-- **The ambiguity is genuine, no hypothesis**: a ray-critical system of 36 rays, a ray `v` and a deletion colouring `S` that generates every ray with `v` and not alone, `[F : L] = 2`, and
**exactly two completions with the rays of `S` fixed**, with different squared cosines.  So "at most two" and "one square root" cannot be improved in the theorems without the bound 31. -/
theorem two_completions_occur : ∃ (x : Fin 36 → E) (v : Fin 36) (S : Set (Fin 36)), OneCut.RayCritical x ∧ DeletionColouring (orthGraph x) S v ∧ reached x (insert v S) = Set.univ ∧
    reached x S ≠ Set.univ ∧ (partField x S).relfinrank (cosField x) = 2 ∧
    ∃ y, Completion x S y ∧ ¬SameRays x y ∧ (∃ u w, cosSq (y u) (y w) ≠ cosSq (x u) (x w)) ∧ ∀ y', Completion x S y' → SameRays x y' ∨ SameRays y y' := by
  obtain ⟨x, hc, S, F, h, -, hr, hn, deg⟩ := IslandField.Sharp.degree_two_attained
  have hd := deletion_of_oneFailure h 0
  obtain ⟨y, h1, h2, -, h3, h4⟩ := exactly_two hc.ks hd (hr 0) hn fun k => by
    have : (partField x S).relfinrank (cosField x) = 1 := Subfield.relfinrank_eq_one_iff.2 k.le
    rw [deg] at this; exact absurd this (by norm_num)
  exact ⟨x, F 0, S, hc, hd, hr 0, hn, deg, y, h1, h2, h3, h4⟩

/-- **`C·D ≠ 0` is needed for "at most two choices"**: for `A = C` at a right angle to `D` equation (1) holds on the whole plane `A⊥`, so for three different directions. -/
theorem oblique_needed : ∃ (A C D : E) (p : Fin 3 → E), A ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ (∀ i, p i ≠ 0 ∧ ⟪A, p i⟫_ℝ = 0 ∧ FourAngles.con C D (p i) = 0) ∧ ∀ k l, k ≠ l → ∀ r : ℝ, p l ≠ r • p k := by
  have nz : ∀ {q : E} (i : Fin 3), q i ≠ 0 → q ≠ 0 := fun i h k => h (by rw [k]; rfl)
  refine ⟨!₂[1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], ![!₂[0, 1, 0], !₂[0, 0, 1], !₂[0, 1, 1]], nz 0 (by simp), nz 0 (by simp), nz 1 (by simp), fun i => ⟨?_, ?_, ?_⟩, fun k l kl r h => ?_⟩
  · fin_cases i
    exacts [nz 1 (by simp), nz 2 (by simp), nz 1 (by simp)]
  · fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases i <;> simp [FourAngles.con, PiLp.inner_apply, Fin.sum_univ_three]
  · have h1 := congrArg (fun q : E => q 1) h
    have h2 := congrArg (fun q : E => q 2) h
    fin_cases k <;> fin_cases l <;> first | exact kl rfl | skip
    all_goals simp at h1 h2
    all_goals linarith

end EveryDeletion
