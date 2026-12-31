import FrameCubics.Local
import FrameCubics.Forced
import FrameCubics.Gram
import Smallest.Reduction

/-! # The theorems for the definitions of `lean-rules`: listed families and Kochen-Specker systems -/

open scoped InnerProductSpace
open TriangleRules (E IsKS Realizes VectorUncolourable)

namespace FrameCubics

/-- Finite families: `Realizes` and `VectorUncolourable` of `TriangleRules.Statement`. -/
theorem listed_iff {V : Type*} {x : V → E} {T : Finset (Finset V)} :
    (Realizes x T ↔ Bases x (T : Set (Finset V))) ∧ (VectorUncolourable x T ↔ Uncolourable x (T : Set (Finset V))) := by
  refine ⟨Iff.rfl, forall_congr' fun c => ?_⟩
  rw [IsColouring, not_and]
  refine imp_congr_right fun _ => ?_
  push Not
  rfl

/-- All orthogonal triples of a system. -/
def allBases {V : Type*} (x : V → E) : Set (Finset V) :=
  {t | t.card = 3 ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ⟪x v, x w⟫_ℝ = 0}

variable {V : Type} {x : V → E}

theorem ks_family (h : IsKS x) : Bases x (allBases x) ∧ Uncolourable x (allBases x) := by
  classical
  refine ⟨fun t ht => ⟨ht.1, fun v _ => h.ne_zero v, ht.2⟩, fun c hc => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, ouv, ouw, ovw, nu, nv, nw⟩ := h.uncolourable c hc.1
  obtain ⟨m, hm, hmc⟩ := hc.2 {u, v, w} ⟨Finset.card_eq_three.2 ⟨u, v, w, uv, uw, vw, rfl⟩, by
    have a := fun p q : V => real_inner_comm (x p) (x q)
    intro p hp q hq pq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
      | exact absurd rfl pq
      | assumption
      | rwa [real_inner_comm]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  exacts [nu hmc, nv hmc, nw hmc]

/-- **067 for Kochen-Specker systems**, no hypothesis. -/
theorem ks_completed (h : IsKS x) : Submodule.span ℝ (pairPolys x (allBases x)) = harmonicCubics ∧
    ∃ f : Fin 7 → E → ℝ, (∀ i, f i ∈ pairPolys x (allBases x)) ∧ LinearIndependent ℝ f :=
  completed_frames (ks_family h).1 (ks_family h).2

/-- **067i for Kochen-Specker systems**, under the colouring statement. -/
theorem ks_listed (H : ZeroFramesColourable) (h : IsKS x) : FullRank x (allBases x) :=
  listed_bases H (ks_family h).1 (ks_family h).2

end FrameCubics
