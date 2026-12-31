import BlockedCandidates.Marks

/-!
# Three winners in a system of rays (section 3)

`win_eq`: a ray orthogonal to an axis of a base and one of its bases are the target and a base of `ThreeWinners`.  `three_win`: the bound for three targets.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules
open PatternRule (dir)
open TakeOver (share)
open Mates (at')
open Polygon (Frame)

lemma angle_of {a b c y : E} (h : Frame a b c) (ny : ‖y‖ = 1) (ha : ⟪a, y⟫_ℝ = 0) : ∃ φ, y = at' b c φ := by
  obtain ⟨c', hc, θ, -, e⟩ := quarter h ny ha
  rcases hc with rfl | rfl <;> rcases e with e | e
  · exact ⟨_, e⟩
  · exact ⟨θ + Real.pi, by rw [e]; unfold at'; rw [Real.cos_add_pi, Real.sin_add_pi]; module⟩
  · exact ⟨-θ, by rw [e]; unfold at'; rw [Real.cos_neg, Real.sin_neg]; module⟩
  · exact ⟨Real.pi - θ, by rw [e]; unfold at'; rw [Real.cos_pi_sub, Real.sin_pi_sub]; module⟩

/-- The two other rays of a base of the target. -/
lemma win_eq {L : E ≃ₗᵢ[ℝ] E} {i : Fin 3} {y : E} {φ : ℝ} (hy : y = L (target i φ)) {u u' : E} (h : Frame y u u') :
    ∃ ψ, ∀ p, (share (L p) u < share (L p) y ∧ share (L p) u' < share (L p) y) ↔ p ∈ Win i φ ψ := by
  have fr : Frame (ax i) (ax (i + 1)) (ax (i + 2)) := by
    fin_cases i
    · exact frame_ax
    · exact frame_swap (frame_rot frame_ax)
    · exact frame_rot (frame_swap frame_ax)
  have f1 := frame_rot (fr.turn φ)
  have f2 : Frame (L (target i φ)) (L (ax i)) (L (target i (φ + Real.pi / 2))) :=
    ⟨by rw [L.norm_map]; exact f1.na, by rw [L.norm_map]; exact f1.nb, by rw [L.norm_map]; exact f1.nc, by rw [L.inner_map_map]; exact f1.ab,
      by rw [L.inner_map_map]; exact f1.ac, by rw [L.inner_map_map]; exact f1.bc⟩
  obtain ⟨ψ, e1, e2⟩ := second_base f2 (hy ▸ h)
  refine ⟨ψ, fun p => ?_⟩
  have s1 : share (L p) u = share p (at' (ax i) (target i (φ + Real.pi / 2)) ψ) := by rw [e1, ← at_iso, share_iso]
  have s2 : share (L p) u' = share p (at' (ax i) (target i (φ + Real.pi / 2)) (ψ + Real.pi / 2)) := by
    rcases e2 with e | e <;> rw [e] <;> (try rw [share_neg']) <;> rw [← at_iso, share_iso]
  rw [s1, s2, hy, share_iso]; rfl

/-- **Three targets**, orthogonal to the three rays of a base: they win at the same time with probability at most `J k / 10⁷`. -/
theorem three_win {J : ℕ → ℝ} (hJ : ThreeWinners J) {z y u u' v v' : Fin 3 → E} (hz : Frame (z 0) (z 1) (z 2)) (ny : ∀ i, ‖y i‖ = 1) (zy : ∀ i, ⟪z i, y i⟫_ℝ = 0)
    (h : ∀ i, Frame (y i) (u i) (u' i)) (h' : ∀ i, Frame (y i) (v i) (v' i)) (S : Finset (Fin 3)) :
    10 ^ 7 * dir.real {p | ∀ i, (share p (u i) < share p (y i) ∧ share p (u' i) < share p (y i)) ∨
      (i ∈ S ∧ share p (v i) < share p (y i) ∧ share p (v' i) < share p (y i))} ≤ J S.card := by
  obtain ⟨L, h0, h1, h2⟩ := exists_iso hz
  have hL : ∀ i, L (ax i) = z i := fun i => by fin_cases i <;> assumption
  have key : ∀ i, ∃ φ, y i = L (target i φ) := fun i => by
    have fr : Frame (z i) (z (i + 1)) (z (i + 2)) := by
      fin_cases i
      · exact hz
      · exact frame_swap (frame_rot hz)
      · exact frame_rot (frame_swap hz)
    obtain ⟨φ, e⟩ := angle_of fr (ny i) (zy i)
    exact ⟨φ, by unfold target; rw [e, at_iso, hL, hL]⟩
  choose φ hφ using key
  choose ψ hψ using fun i => win_eq (hφ i) (h i)
  choose ψ' hψ' using fun i => win_eq (hφ i) (h' i)
  refine le_trans (le_of_eq ?_) (hJ φ ψ ψ' S)
  rw [← dir_iso L]
  congr 2; ext p
  simp only [Set.mem_ofPred_eq, hψ, hψ']

end BlockedCandidates
