import TwoRings.Main
import OneCut.Examples

/-!
# Controls
-/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings

namespace TwoRings.Examples

/-- **The hypotheses can be met**: a finite system (at most 31 rays), a numbering of its axes and shortest turns. -/
theorem exists_system : ∃ (V : Type) (_ : Fintype V) (x : V → E), IsKS x ∧ OneCut.RayCritical x ∧ Fintype.card V ≤ 31 ∧
    ∃ (L : Axes x) (σ : Links (frameGraph (orthGraph x)) (Fin 3)), IsShortest L σ := by
  obtain ⟨V, i, x, hx, hc, -⟩ := OneCut.Examples.exists_critical
  obtain ⟨L⟩ := exists_axes hx.ks.isRays
  exact ⟨V, i, x, hx.ks, hx, hc, L, exists_shortest hx.ks.isRays L⟩

/-! ### The number seven in the graph theorem -/

/-- Three points joined to three others. -/
def k33 (a b : Fin 6) : ℕ := if (a.val < 3 ∧ 3 ≤ b.val) ∨ (b.val < 3 ∧ 3 ≤ a.val) then 1 else 0

/-- Decidable form of `IsCore` on six points. -/
def coreB (X : Finset (Fin 6)) : Bool := decide (X.Nonempty ∧ ∀ v ∈ X, 2 ≤ ∑ u ∈ X, k33 v u)

theorem coreB_iff (X : Finset (Fin 6)) : coreB X = true ↔ IsCore k33 X := by
  simp only [coreB, decide_eq_true_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.nonempty, h.two⟩⟩

/-- **Six points of degree three are not enough**: `K₃,₃` satisfies all other conditions of `Tight` and has no two disjoint cores; a core
avoids any one point.  So "at least seven" is needed (in the text: nine bases). -/
theorem six_not_enough : (∀ a b, k33 a b = k33 b a) ∧ (∀ a, k33 a a = 0) ∧ (∀ a b, k33 a b ≤ 1) ∧
    (∀ v, deg k33 Finset.univ v = 3) ∧ (∀ X Y, IsCore k33 X → IsCore k33 Y → ¬Disjoint X Y) ∧ ∀ y, ∃ X, IsCore k33 X ∧ y ∉ X := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by unfold deg; decide +kernel, fun X Y hX hY => ?_, fun y => ?_⟩
  · have key : ∀ X : Finset (Fin 6), coreB X = true → 4 ≤ X.card := by decide +kernel
    intro hd
    have h1 := key X ((coreB_iff X).2 hX)
    have h2 := key Y ((coreB_iff Y).2 hY)
    have h3 := Finset.card_le_univ (X ∪ Y)
    rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at h3
    omega
  · have key : ∀ y : Fin 6, ∃ X : Finset (Fin 6), coreB X = true ∧ y ∉ X := by decide +kernel
    obtain ⟨X, h, h'⟩ := key y
    exact ⟨X, (coreB_iff X).1 h, h'⟩

/-! ### Two switches can be needed -/

/-- **Two exceptions can be needed, wherever they are**: five turns with the letters A, A, B, B, B give the identity, and no change of one single
turn moves all three axes. -/
theorem two_needed : around (extend ![false, false, true, true, true]) 5 = 1 ∧
    ∀ (i : Fin 5) (b : Bool), ¬MovesAll (around (extend (Function.update ![false, false, true, true, true] i b)) 5) := by decide +kernel

/-- The count for pentagons: 11 of the 32 choices. -/
theorem eleven_of_32 : (Finset.univ.filter fun w : Fin 5 → Bool => MovesAll (around (extend w) 5)).card = 11 := by decide +kernel

/-- For a triangle 3 of 8, for a square 5 of 16. -/
theorem small_counts : (Finset.univ.filter fun w : Fin 3 → Bool => MovesAll (around (extend w) 3)).card = 3 ∧
    (Finset.univ.filter fun w : Fin 4 → Bool => MovesAll (around (extend w) 4)).card = 5 := by decide +kernel

/-! ### Section 1: some condition on the deleted set is needed -/

/-- Without the rays of an arbitrary set there need not be a cycle: deleting all rays leaves none. -/
theorem no_cycle_without_rays {V : Type} [Fintype V] {G : SimpleGraph V} {X : Finset (V ⊕ Frame G)} (cX : IsCore (tab (rayFrameGraph G)) X) :
    ∃ v, .inl v ∈ X := by
  classical
  obtain ⟨p, hp⟩ := cX.nonempty
  rcases p with v | F
  · exact ⟨v, hp⟩
  · have h := cX.two _ hp
    rw [deg_frame] at h
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h)
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩

end TwoRings.Examples
