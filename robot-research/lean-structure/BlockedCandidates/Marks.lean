import BlockedCandidates.Frames

/-!
# Inequality (3) in a system of rays

`paired`: `v z w` a base of centres, `y` an extra neighbour of `v`; the two marks at `z` and `w` with mate `v`, less twice their parts where `y` is a candidate, have together
at most the probability `2 B / 10⁷`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget PatternRule
open TwoAverages (Cand)
open Turns (nx nx_norm nx_zero)
open SharedOnce (Al)
open Polygon (Frame)
open Mates (at')

lemma mark_iso {v z w w' y u u' : E} {β : ℝ} (h : Frame v z w) (hw : w' = w ∨ w' = -w) (hy : y = at' z w' β ∨ y = -at' z w' β)
    (h' : Frame z u u') : ∃ s, dir.real {p | (Cand p z ∧ Cand p v) ∧ ¬(Cand p u ∨ Cand p u')} -
      2 * dir.real ({p | (Cand p z ∧ Cand p v) ∧ ¬(Cand p u ∨ Cand p u')} ∩ {p | Cand p y}) = KK β s := by
  have fr := frame_neg h hw
  obtain ⟨L, h0, h1, h2⟩ := exists_iso fr
  obtain ⟨s, e1, e2⟩ := second_base (frame_rot fr) h'
  refine ⟨s, ?_⟩
  have cu : ∀ p, Cand (L p) u ↔ Cand p (at' (ax 0) (ax 2) s) := fun p => by rw [e1, ← h0, ← h2, ← at_iso, cand_iso]
  have cu' : ∀ p, Cand (L p) u' ↔ Cand p (at' (ax 0) (ax 2) (s + Real.pi / 2)) := fun p => by
    rcases e2 with e2 | e2 <;> rw [e2] <;> (try rw [cand_neg']) <;> rw [← h0, ← h2, ← at_iso, cand_iso]
  have cy : ∀ p, Cand (L p) y ↔ Cand p (at' (ax 1) (ax 2) β) := fun p => by
    rcases hy with e | e <;> rw [e] <;> (try rw [cand_neg']) <;> rw [← h1, ← h2, ← at_iso, cand_iso]
  have cz : ∀ p, Cand (L p) z ↔ Cand p (ax 1) := fun p => by rw [← h1, cand_iso]
  have cv : ∀ p, Cand (L p) v ↔ Cand p (ax 0) := fun p => by rw [← h0, cand_iso]
  unfold KK
  rw [← dir_iso L {p | (Cand p z ∧ Cand p v) ∧ ¬(Cand p u ∨ Cand p u')},
    ← dir_iso L ({p | (Cand p z ∧ Cand p v) ∧ ¬(Cand p u ∨ Cand p u')} ∩ {p | Cand p y})]
  congr 2
  · congr 1; ext p; simp only [Mark, Set.mem_ofPred_eq, cu, cu', cz, cv]; tauto
  · congr 1; ext p; simp only [Mark, Set.mem_inter_iff, Set.mem_ofPred_eq, cu, cu', cz, cv, cy]; tauto

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T)
include hx hT hF

omit [Fintype V] in
/-- The mark at `z` with the mate `v`, in terms of the other base of `z`. -/
lemma al_eq {A : Finset V} (hA : A ∈ T) {v z : V} (vA : v ∈ A) (zA : z ∈ A) (vz : v ≠ z) (sz : Shared T z) :
    ∃ u u', Frame (nx x z) (nx x u) (nx x u') ∧ Al T x z v = {p | (Cand p (nx x z) ∧ Cand p (nx x v)) ∧ ¬(Cand p (nx x u) ∨ Cand p (nx x u'))} ∧
      ∃ D ∈ T, z ∈ D ∧ D ≠ A ∧ u ∈ D ∧ u ≠ z := by
  obtain ⟨B, hB, zB, BA⟩ : ∃ B ∈ T, z ∈ B ∧ B ≠ A := by
    obtain ⟨s, h1, t, h2, st, vs, vt⟩ := sz
    by_cases e : s = A
    · exact ⟨t, h2, vt, fun e' => st (e.trans e'.symm)⟩
    · exact ⟨s, h1, vs, e⟩
  have hL := linear_of_embedding hx hT
  have vB : v ∉ B := fun h => BA (hL.eq hB hA vz h zB vA zA)
  obtain ⟨u, u', eB, uz, uz', uu', fr⟩ := TwoAverages.mates (rays_of hx) (SharedOnce.basesOf hx hT) hB zB
  refine ⟨u, u', fr, ?_, B, hB, zB, BA, by rw [eB]; simp, uz⟩
  ext p
  simp only [Al, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨D, hD, zD, vD, q, qD, qz, cq⟩
    have : D = B := by
      by_contra n
      have := (Finset.card_le_card (show ({A, B, D} : Finset (Finset V)) ⊆ through T z from fun X hX => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> exact mem_through.2 ⟨by assumption, by assumption⟩)).trans (hF z)
      rw [Finset.card_eq_three.2 ⟨A, B, D, BA.symm, fun e => vD (e ▸ vA), fun e => n e.symm, rfl⟩] at this
      omega
    subst this
    rw [eB] at qD; simp only [Finset.mem_insert, Finset.mem_singleton] at qD
    rcases qD with rfl | rfl | rfl
    exacts [absurd rfl qz, Or.inl cq, Or.inr cq]
  · rintro (h | h)
    · exact ⟨B, hB, zB, vB, u, by rw [eB]; simp, uz, h⟩
    · exact ⟨B, hB, zB, vB, u', by rw [eB]; simp, uz', h⟩

omit [Fintype V] in
/-- **(3).** -/
theorem paired {B : ℝ} (hB : PairedMarks B) {A : Finset V} (hA : A ∈ T) {v z w y : V} (e : A = {v, z, w}) (vz : v ≠ z) (vw : v ≠ w) (zw : z ≠ w)
    (sz : Shared T z) (sw : Shared T w) (vy : G.Adj v y) :
    dir.real (Al T x z v) - 2 * dir.real (Al T x z v ∩ {p | Cand p (nx x y)}) +
      (dir.real (Al T x w v) - 2 * dir.real (Al T x w v ∩ {p | Cand p (nx x y)})) ≤ 2 * B / 10 ^ 7 := by
  have vA : v ∈ A := by rw [e]; simp
  have zA : z ∈ A := by rw [e]; simp
  have wA : w ∈ A := by rw [e]; simp
  have cl := (hT A hA).isClique
  have hP := pos_of hx
  have fr : Frame (nx x v) (nx x z) (nx x w) := ReflectedRepairs.frame_of hP (cl vA zA vz) (cl vA wA vw) (cl zA wA zw)
  obtain ⟨u, u', f1, a1, -⟩ := al_eq hx hT hF hA vA zA vz sz
  obtain ⟨q, q', f2, a2, -⟩ := al_eq hx hT hF hA vA wA vw sw
  obtain ⟨w', hw, β, hβ, yy⟩ := quarter fr (nx_norm hx.ne_zero y) (nx_zero (hx.orth _ _ vy))
  have flip : ∃ z', (z' = nx x z ∨ z' = -nx x z) ∧ (nx x y = at' (nx x w) z' (Real.pi / 2 - β) ∨ nx x y = -at' (nx x w) z' (Real.pi / 2 - β)) := by
    rcases hw with rfl | rfl
    · exact ⟨_, Or.inl rfl, by rw [at_comp]; exact yy⟩
    · refine ⟨_, Or.inr rfl, ?_⟩
      have : at' (nx x z) (-nx x w) β = -at' (nx x w) (-nx x z) (Real.pi / 2 - β) := by
        rw [at_comp]; unfold at'; module
      rw [this, neg_neg] at yy; exact yy.symm
  obtain ⟨z', hz', yy'⟩ := flip
  obtain ⟨s, k1⟩ := mark_iso fr hw yy f1
  obtain ⟨s', k2⟩ := mark_iso (frame_swap fr) hz' yy' f2
  have := hB β hβ s s'
  rw [a1, a2, k1, k2, le_div_iff₀ (by norm_num)]
  linarith
end

end BlockedCandidates
