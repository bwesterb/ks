import Dodecahedral.Unique
import Dodecahedral.Colours
import Dodecahedral.Rank

/-!
# Controls and consequences

`no_extra`: a placement has no right angle outside the bases, although further ones were allowed.  `not_zero`: with `s = 0` in the formula the 30 vectors are not a placement (an edge and its antipode give the
same line), so the condition on `s` is used.  `other_root`: the second root gives the first placement with the antipodal labels.
-/

open scoped InnerProductSpace
open TriangleRules hiding ray
open EvenBases.Dodecahedron

namespace Dodecahedral

theorem co_antipode : ∀ v w, (∃ n, mates (antipode v) n = antipode w) ↔ ∃ n, mates v n = w := by decide +kernel

/-- **No further right angles.** -/
theorem no_extra {x : Fin 30 → E} (hx : Placement x) (v w : Fin 30) : (orthGraph x).Adj v w ↔ v ≠ w ∧ Co v w := by
  obtain ⟨σ, hσ, g, -, h⟩ := unique x hx
  obtain ⟨r, r0, hr⟩ := h v; obtain ⟨t, t0, ht⟩ := h w
  have e : (orthGraph x).Adj v w ↔ v ≠ w ∧ ⟪place root (σ v), place root (σ w)⟫_ℝ = 0 := by
    refine and_congr_right fun _ => ?_
    rw [hr, ht, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map]; simp [r0, t0]
  rw [e]
  refine and_congr_right fun vw => ?_
  rcases hσ with rfl | rfl
  · exact ⟨fun z => ((place_adj root_sq _ _).1 ⟨vw, z⟩).2, fun c => ((place_adj root_sq _ _).2 ⟨vw, c⟩).2⟩
  · have n : antipode v ≠ antipode w := fun q => vw (by rw [← antipode_two v, q, antipode_two])
    rw [co_iff, ← co_antipode v w, ← co_iff]
    exact ⟨fun z => ((place_adj root_sq _ _).1 ⟨n, z⟩).2, fun c => ((place_adj root_sq _ _).2 ⟨n, c⟩).2⟩

/-- The squared cosine of the text. -/
theorem angle {x : Fin 30 → E} (hx : Placement x) (e : Fin 30) : cc (fun v => ‖x v‖⁻¹ • x v) e = (3 - √5) / 2 := (unit_of hx).forced e

theorem swap : ∀ v, ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ i, ray (antipode v) i = (c * (ray v i).1, c * (ray v i).2.1, -c * (ray v i).2.2.1, -c * (ray v i).2.2.2) := by
  have h : ∀ v, (∀ i, ray (antipode v) i = (1 * (ray v i).1, 1 * (ray v i).2.1, -1 * (ray v i).2.2.1, -1 * (ray v i).2.2.2)) ∨
      ∀ i, ray (antipode v) i = (-1 * (ray v i).1, -1 * (ray v i).2.1, - -1 * (ray v i).2.2.1, - -1 * (ray v i).2.2.2) := by decide +kernel
  exact fun v => (h v).elim (fun a => ⟨1, Or.inl rfl, a⟩) fun a => ⟨-1, Or.inr rfl, a⟩

/-- **The other root is the antipodal relabelling.** -/
theorem other_root (s : ℝ) (v : Fin 30) : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ place s (antipode v) = c • place (-s) v := by
  obtain ⟨c, hc, h⟩ := swap v
  refine ⟨c, by rcases hc with rfl | rfl <;> simp, ?_⟩
  ext i
  rw [PiLp.smul_apply, place_apply, place_apply, h, smul_eq_mul]
  simp only [ev]; push_cast; ring

/-- Control: `s = 0` gives no placement. -/
theorem not_zero : ¬ Placement (place 0) := fun h => by
  obtain ⟨c, -, e⟩ := other_root 0 0
  rw [neg_zero] at e
  exact h.1.2 0 (antipode 0) (by decide) c e

end Dodecahedral
