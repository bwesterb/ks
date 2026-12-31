import CubicSystem.Field
import CubicSystem.Central

/-! # Main theorems (math-model 056c; 056b sections 1 and 2)

`ray` is the list of 39 vectors of `Statement.lean`. -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings Boundary

namespace CubicSystem

/-- **056c, sections 1, 2, 4.**  39 rays with exactly 87 right angles, all of them listed; three pairwise orthogonal rays are
one of the sixteen bases; no colouring; every ray, every base and every one of the 39 right angles outside bases is needed. -/
theorem cubic_system :
    Fintype.card Ray = 39 ∧ bases.length = 16 ∧ extra.length = 39 ∧ pairs.length = 87 ∧
    (pairs ++ pairs.map Prod.swap).Nodup ∧
    (∀ v w, v ≠ w → (⟪ray v, ray w⟫_ℝ = 0 ↔ (v, w) ∈ pairs ∨ (w, v) ∈ pairs)) ∧
    (∀ u v w, Listed u v → Listed u w → Listed v w → ∃ b ∈ bases, (∃ i, b i = u) ∧ (∃ i, b i = v) ∧ ∃ i, b i = w) ∧
    IsKS ray ∧ Critical (orthGraph ray) ∧ MinimalList ray bases.toFinset ∧
    ∀ a ∈ extra, ∃ c : Set Ray, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪ray v, ray w⟫_ℝ = 0 → (v, w) = a ∨ (w, v) = a) ∧
      ∀ b ∈ bases, ∃ i, b i ∈ c :=
  ⟨counts.1, counts.2.1, counts.2.2.1, counts.2.2.2.1, pairs_nodup, fun _ _ h => orth_iff h, fun _ _ _ h1 h2 h3 => triangle h1 h2 h3,
    isKS, critical, minimal_list, fun _ ha => by
      obtain ⟨c, h1, h2⟩ := extra_needed ha
      exact ⟨c, fun v hv w hw ne h => h1 v hv w hw ((orth_iff ne).1 h), h2⟩⟩

/-- **056c, section 3, sharper**: `Rigid ray`, and 75 = 2·39 - 3 of the 87 right angles suffice; they force the twelve others and
exclude any further one.  No cyclic symmetry is assumed. -/
theorem cubic_rigid : Rigid ray ∧ core.length = 75 ∧ (∀ a ∈ core, Listed a.1 a.2) ∧
    ∀ x' : Ray → E, (∀ v w, v ≠ w → ∀ a : ℝ, x' w ≠ a • x' v) → (∀ a ∈ core, ⟪x' a.1, x' a.2⟫_ℝ = 0) →
      CosineField.Congruent ray x' ∧ ∀ v w, v ≠ w → (⟪x' v, x' w⟫_ℝ = 0 ↔ Listed v w) :=
  ⟨rigid, counts.2.2.2.2, core_sub.2, fun _ np o => ⟨rigid_core np o, fun _ _ vw => core_forces np o vw⟩⟩

/-- **The field** of the squared cosines is `ℚ(∛2)`, of degree 3. -/
theorem cubic_field : t ^ 3 = 2 ∧ cosField ray = Subfield.closure {t} ∧ Module.finrank ℚ (cosField ray) = 3 ∧
    cosSq (ray (p 0)) (ray (e 1)) = 1 / (1 + t ^ 2) := ⟨t_cube, field_eq, degree, cos_p_e⟩

/-- **The section on rigid systems of `RealEmbeddings` is not empty**: a finite rigid Kochen-Specker system exists whose field is
not `ℚ`, and which has no whole-number coordinates. -/
theorem rigid_exists : ∃ (V : Type) (_ : Finite V) (x : V → E), IsKS x ∧ Rigid x ∧ Module.finrank ℚ (cosField x) = 3 ∧
    ∀ z, ¬Fields.IntegerCoordinates x z := ⟨Ray, inferInstance, ray, isKS, rigid, degree, no_integer_coordinates⟩

/-- **056b, section 1, for rays in 3-space.**  `x`: rays on different lines, `T` any set of bases of `x`, `b` one of them.
There is no colouring for `T` exactly if every row of the type is blocked; then the requirement to hit `b` is essential exactly
if the row `ZZZ` occurs; there are at most 27 rows. -/
theorem criterion {V : Type} {x : V → E} {T : Set (Set V)} {b : Fin 3 → V} (np : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (hT : ∀ t ∈ T, ∃ b' : Fin 3 → V, t = Set.range b' ∧ IsAxes (x ∘ b')) (hb : Set.range b ∈ T) (ax : IsAxes (x ∘ b)) :
    (Uncol (orthGraph x) T ↔ ∀ r ∈ rows (orthGraph x) T b, Blocked r) ∧
    (Uncol (orthGraph x) T → (Essential (orthGraph x) T b ↔ (fun _ => St.Z) ∈ rows (orthGraph x) T b)) ∧
    (rows (orthGraph x) T b).ncard ≤ 27 :=
  ⟨uncol_iff (frame_of_rays np hT hb ax), fun h => essential_iff h, by simpa using rows_card (G := orthGraph x) (T := T) (b := b)⟩

/-- **056b, section 2.**  `P` a nonempty set of private rays of `b`, every ray needed: a colouring exists after deleting `P`; in
each one all rays of `b` are 0 and every deleted ray has a neighbour with value 1; `b` is essential.  For any graph and
hypergraph. -/
theorem private_rays {V ι : Type} {G : SimpleGraph V} {T : Set (Set V)} {b : ι → V} (hu : Uncol G T) (nd : VertexNeeded G T)
    {P : Set ι} (hP : P.Nonempty) (pr : ∀ i ∈ P, ¬Shared T b i) :
    (∃ c, ColOff G T (b '' P) c) ∧ (∀ c, ColOff G T (b '' P) c → (∀ i, b i ∉ c) ∧ ∀ i ∈ P, Sel G b c i) ∧ Essential G T b := by
  obtain ⟨i, hi⟩ := hP
  obtain ⟨c, hc⟩ := nd (b i)
  exact ⟨⟨_, hc.mono (Set.singleton_subset_iff.2 ⟨i, hi, rfl⟩)⟩, fun c hc => private_deleted hu pr hc,
    essential_of_private hu (pr i hi) ⟨c, hc⟩⟩

end CubicSystem
