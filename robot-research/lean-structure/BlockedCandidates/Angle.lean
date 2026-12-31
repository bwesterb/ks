import BlockedCandidates.Frames

/-!
# One private ray with one extra neighbour: everything depends on one angle

`BadS a v w z`: `a` wins the base `a v w`, has at most half of the square, and `v` is above `z` neither at `p` nor at its mirror image.
`bad_eq`, `lost_eq`, `mark_eq`: these events and the candidate event have the values `JJ`, `LL`, `CC` at the angle of `z`.
`half_bad`: only half of the bad directions are beaten by a given ray orthogonal to `a`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open TriangleRules
open PatternRule (dir)
open TakeOver (share)
open TwoAverages (Cand)
open Mates (at')
open Polygon (Frame)
open StarBases (refl)
open SinksCandidates (Blocked)
open ReflectedRepairs (Lost)

/-- `a` wins with at most half of the square, and the mirror image does not help `v`. -/
def BadS (a v w z : E) : Set E :=
  {p | (share p v < share p a ∧ share p w < share p a) ∧ 2 * share p a ≤ ‖p‖ ^ 2} ∩ Blocked a v z

section
variable {a v w w' z : E} {θ : ℝ}

lemma transport (h : Frame a v w) (hw : w' = w ∨ w' = -w) (hz : z = at' a w' θ ∨ z = -at' a w' θ) :
    ∃ L : E ≃ₗᵢ[ℝ] E, L (ax 0) = a ∧ L (ax 1) = v ∧ (∀ p, share (L p) w = share p (ax 2)) ∧ (∀ p, share (L p) z = share p (at' (ax 0) (ax 2) θ)) ∧
      (∀ p, Cand (L p) w ↔ Cand p (ax 2)) ∧ ∀ p, Cand (L p) z ↔ Cand p (at' (ax 0) (ax 2) θ) := by
  obtain ⟨L, h0, h1, h2⟩ := exists_iso (frame_neg h hw)
  have e : at' a w' θ = L (at' (ax 0) (ax 2) θ) := by rw [at_iso, h0, h2]
  refine ⟨L, h0, h1, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [← share_iso L p, h2]; rcases hw with rfl | rfl
    · rfl
    · rw [share_neg']
  · rw [← share_iso L p, ← e]; rcases hz with rfl | rfl
    · rfl
    · rw [share_neg']
  · rw [← cand_iso L p, h2]; rcases hw with rfl | rfl
    · rfl
    · rw [cand_neg']
  · rw [← cand_iso L p, ← e]; rcases hz with rfl | rfl
    · rfl
    · rw [cand_neg']

lemma bad_eq (h : Frame a v w) (hw : w' = w ∨ w' = -w) (hz : z = at' a w' θ ∨ z = -at' a w' θ) :
    10 ^ 7 * dir.real (BadS a v w z) = JJ θ := by
  obtain ⟨L, h0, h1, h2, h3, -, -⟩ := transport h hw hz
  unfold JJ
  rw [← dir_iso L (BadS a v w z)]
  congr 2; ext p
  have s0 : share (L p) a = share p (ax 0) := by rw [← h0, share_iso]
  have s1 : ∀ p, share (L p) v = share p (ax 1) := fun p => by rw [← h1, share_iso]
  have r : refl a (L p) = L (refl (ax 0) p) := by rw [← h0]; exact refl_iso L frame_ax.na p
  simp only [BadS, Blocked, Set.mem_inter_iff, Set.mem_ofPred_eq, r, s0, s1, h2, h3, L.norm_map]

lemma lost_eq (h : Frame a v w) (hw : w' = w ∨ w' = -w) (hz : z = at' a w' θ ∨ z = -at' a w' θ) :
    10 ^ 7 * dir.real (Lost v a w z) = LL θ := by
  obtain ⟨L, h0, h1, h2, h3, -, -⟩ := transport h hw hz
  unfold LL
  rw [← dir_iso L (Lost v a w z)]
  congr 2; ext p
  have s0 : share (L p) a = share p (ax 0) := by rw [← h0, share_iso]
  have s1 : share (L p) v = share p (ax 1) := by rw [← h1, share_iso]
  simp only [Lost, Set.mem_ofPred_eq, s0, s1, h2, h3]

lemma mark_eq (h : Frame a v w) (hw : w' = w ∨ w' = -w) (hz : z = at' a w' θ ∨ z = -at' a w' θ) :
    10 ^ 7 / 2 * dir.real {p | (Cand p v ∧ Cand p z) ∧ ¬(Cand p a ∨ Cand p w)} = CC θ := by
  obtain ⟨L, h0, h1, -, -, h2, h3⟩ := transport h hw hz
  unfold CC
  rw [← dir_iso L {p | (Cand p v ∧ Cand p z) ∧ ¬(Cand p a ∨ Cand p w)}]
  congr 2; ext p
  have s0 : Cand (L p) a ↔ Cand p (ax 0) := by rw [← h0, cand_iso]
  have s1 : Cand (L p) v ↔ Cand p (ax 1) := by rw [← h1, cand_iso]
  simp only [Set.mem_ofPred_eq, s0, s1, h2, h3]

lemma m_share (v : E) : Measurable fun p : E => share p v := by unfold TakeOver.share; fun_prop

lemma m_refl (a : E) : Measurable (refl a) := (refl a).continuous.measurable

lemma m_bad (a v w z : E) : MeasurableSet (BadS a v w z) := by
  have r := fun u => (m_share u).comp (m_refl a)
  refine (((measurableSet_lt (m_share v) (m_share a)).inter (measurableSet_lt (m_share w) (m_share a))).inter
    (measurableSet_le ((m_share a).const_mul 2) (measurable_norm.pow_const 2))).inter
    ((measurableSet_lt (m_share z) (m_share v)).compl.inter (measurableSet_lt (r z) (r v)).compl)

lemma share_sq {v : E} (h : ‖v‖ = 1) (p : E) : share p v = ⟪p, v⟫_ℝ ^ 2 := by unfold TakeOver.share; rw [h]; ring

/-- The mirror image in the plane orthogonal to `v`. -/
lemma bad_refl (h : Frame a v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) (p : E) (hp : p ∈ BadS a v w z) : refl v p ∈ BadS a v w z := by
  have i : ∀ u, ⟪v, u⟫_ℝ = 0 → ∀ p, ⟪refl v p, u⟫_ℝ = ⟪p, u⟫_ℝ := fun u hu p => by
    rw [refl_apply h.nb, inner_sub_left, real_inner_smul_left, hu, mul_zero, sub_zero]
  have va : ⟪v, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have s : ∀ u, ‖u‖ = 1 → ⟪v, u⟫_ℝ = 0 → ∀ p, share (refl v p) u = share p u := fun u nu hu p => by rw [share_sq nu, share_sq nu, i u hu]
  have sv : share (refl v p) v = share p v := by
    rw [share_sq h.nb, share_sq h.nb, refl_apply h.nb, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.nb, real_inner_comm v p]; ring
  have c : refl a (refl v p) = refl v (refl a p) := by
    rw [refl_apply h.na, refl_apply h.nb, refl_apply h.nb, refl_apply h.na, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, va, h.ab]
    module
  have sv' : share (refl v (refl a p)) v = share (refl a p) v := by
    rw [share_sq h.nb, share_sq h.nb, refl_apply h.nb, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.nb,
      real_inner_comm v (refl a p)]; ring
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hp
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [sv, s a h.na va]; exact h1
  · rw [s w h.nc h.bc, s a h.na va]; exact h2
  · rw [s a h.na va, (refl v).norm_map]; exact h3
  · rw [s z nz vz, sv]; exact h4
  · rw [c, s z nz vz, sv']; exact h5

/-- **At most half of the bad directions are beaten by a given ray.** -/
lemma half_bad (h : Frame a v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) {y : E} (ny : ‖y‖ = 1) (ay : ⟪a, y⟫_ℝ = 0) :
    2 * dir.real (BadS a v w z ∩ {p | share p a < share p y}) ≤ dir.real (BadS a v w z) := by
  have := ReflectedRepairs.half (a := v) (S := BadS a v w z ∩ {p | share p a < share p y}) (L := BadS a v w z) (B := ∅)
    ((m_bad a v w z).inter (measurableSet_lt (m_share a) (m_share y))) Set.inter_subset_left (bad_refl h nz vz) (by
      rintro p - - ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h3⟩ ⟨-, h4⟩
      simp only [Set.mem_ofPred_eq] at h3 h4
      have va : ⟪v, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
      obtain ⟨e, n⟩ := coords_of h ny ay
      rw [share_sq h.na, share_sq ny] at h3 h4
      rw [share_sq h.nb, share_sq h.na] at h1
      rw [share_sq h.nc, share_sq h.na] at h2
      have k : ∀ q, ⟪q, y⟫_ℝ = ⟪v, y⟫_ℝ * ⟪q, v⟫_ℝ + ⟪w, y⟫_ℝ * ⟪q, w⟫_ℝ := fun q => by
        conv_lhs => rw [e]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have r1 : ⟪refl v p, a⟫_ℝ = ⟪p, a⟫_ℝ := by rw [refl_apply h.nb, inner_sub_left, real_inner_smul_left, va, mul_zero, sub_zero]
      have r2 : ⟪refl v p, w⟫_ℝ = ⟪p, w⟫_ℝ := by rw [refl_apply h.nb, inner_sub_left, real_inner_smul_left, h.bc, mul_zero, sub_zero]
      have r3 : ⟪refl v p, v⟫_ℝ = -⟪p, v⟫_ℝ := by
        rw [refl_apply h.nb, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h.nb, real_inner_comm v p]; ring
      rw [k] at h3
      rw [k, r1, r2, r3] at h4
      generalize ⟪v, y⟫_ℝ = β at *
      generalize ⟪w, y⟫_ℝ = γ at *
      generalize ⟪p, v⟫_ℝ = B at *
      generalize ⟪p, w⟫_ℝ = C at *
      generalize ⟪p, a⟫_ℝ = A at *
      have g1 := mul_le_mul_of_nonneg_left h1.le (sq_nonneg β)
      have g2 := mul_le_mul_of_nonneg_left h2.le (sq_nonneg γ)
      have g3 : β ^ 2 * A ^ 2 + γ ^ 2 * A ^ 2 = A ^ 2 := by rw [← add_mul, n, one_mul]
      nlinarith)
  rw [Set.inter_empty, measureReal_empty, add_zero] at this
  exact this
end

end BlockedCandidates
