import Islands.Slice

/-! # One sector: the local bound -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Islands

open TriangleRules (E)
open StarBases Polygon CapRule Independent

lemma third_nonneg (k : ℕ) : 0 ≤ third k := third_zero ▸ third_mono (Nat.zero_le k)

lemma ne_of_norm_one {v : E} (h : ‖v‖ = 1) : v ≠ 0 := by rintro rfl; simp at h

/-- `sh_top` for blockers of any length. -/
lemma sh_top' {a b c : E} (h : Frame a b c) (K : Finset E) (hK : ∀ u ∈ K, u ≠ 0 ∧ ⟪u, a⟫_ℝ = 0) :
    sh {p | p ∈ Top a b c ∧ ∃ u ∈ K, Near p u} ≤ third K.card / 2 := by
  classical
  have := sh_top h (K.image un) (by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨norm_un (hK v hv).1, by simp [un, inner_smul_left, (hK v hv).2]⟩)
  refine (sh_mono ?_).trans (this.trans (by linarith [third_mono (Finset.card_image_le (s := K) (f := un))]))
  rintro p ⟨hp, u, hu, hn⟩
  exact ⟨hp, un u, Finset.mem_image_of_mem _ hu,
    (near_smul p u (inv_ne_zero (norm_ne_zero_iff.2 (hK u hu).1))).2 hn⟩

/-- The local bound in a frame that has the sector in the positive octant. -/
lemma local_frame {a b c : E} (h : Frame a b c) (A B C : Finset E)
    (hA : ∀ u ∈ A, u ≠ 0 ∧ ⟪u, a⟫_ℝ = 0) (hB : ∀ u ∈ B, u ≠ 0 ∧ ⟪u, b⟫_ℝ = 0)
    (hC : ∀ u ∈ C, u ≠ 0 ∧ ⟪u, c⟫_ℝ = 0) {R : Set E}
    (hR : ∀ p ∈ R, (¬Near p a ∧ ¬Near p b ∧ ¬Near p c) ∧ 0 < ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ ∧
      0 < ⟪p, a⟫_ℝ * ⟪p, c⟫_ℝ ∧ (∃ u ∈ A, Near p u) ∧ (∃ u ∈ B, Near p u) ∧ ∃ u ∈ C, Near p u) :
    sh R ≤ third A.card + third B.card + third C.card := by
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  have h1 := sh_top' h A hA
  have h2 := sh_top' (a := b) (b := a) (c := c) ⟨h.nb, h.na, h.nc, ba, h.bc, h.ac⟩ B hB
  have h3 := sh_top' (a := c) (b := a) (c := b) ⟨h.nc, h.na, h.nb, ca, cb, h.ab⟩ C hC
  set S1 := {p | p ∈ Top a b c ∧ ∃ u ∈ A, Near p u}
  set S2 := {p | p ∈ Top b a c ∧ ∃ u ∈ B, Near p u}
  set S3 := {p | p ∈ Top c a b ∧ ∃ u ∈ C, Near p u}
  have half : ∀ p, ((¬Near p a ∧ ¬Near p b ∧ ¬Near p c) ∧ 0 < ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ ∧
      0 < ⟪p, a⟫_ℝ * ⟪p, c⟫_ℝ ∧ (∃ u ∈ A, Near p u) ∧ (∃ u ∈ B, Near p u) ∧ ∃ u ∈ C, Near p u) →
      0 < ⟪p, a⟫_ℝ → p ∈ S1 ∪ S2 ∪ S3 := by
    rintro p ⟨⟨g1, g2, g3⟩, k1, k2, u1, u2, u3⟩ pa
    have pb := (mul_pos_iff_of_pos_left pa).1 k1
    have pc := (mul_pos_iff_of_pos_left pa).1 k2
    rw [near_unit h.na, not_lt] at g1
    rw [near_unit h.nb, not_lt] at g2
    rw [near_unit h.nc, not_lt] at g3
    rcases le_total ⟪p, b⟫_ℝ ⟪p, a⟫_ℝ with e | e
    · rcases le_total ⟪p, c⟫_ℝ ⟪p, a⟫_ℝ with f | f
      · exact Or.inl (Or.inl ⟨⟨⟨pa, pb, pc⟩, e, f, by linarith⟩, u1⟩)
      · exact Or.inr ⟨⟨⟨pc, pa, pb⟩, f, e.trans f, by linarith⟩, u3⟩
    · rcases le_total ⟪p, c⟫_ℝ ⟪p, b⟫_ℝ with f | f
      · exact Or.inl (Or.inr ⟨⟨⟨pb, pa, pc⟩, e, f, by linarith⟩, u2⟩)
      · exact Or.inr ⟨⟨⟨pc, pa, pb⟩, e.trans f, f, by linarith⟩, u3⟩
  have cov : R ⊆ (S1 ∪ S2 ∪ S3) ∪ {p | -p ∈ S1 ∪ S2 ∪ S3} := by
    intro p hp
    have q := hR p hp
    rcases lt_trichotomy ⟪p, a⟫_ℝ 0 with e | e | e
    · refine Or.inr (half (-p) ?_ (by rw [inner_neg_left]; linarith))
      have nn : ∀ v, Near (-p) v ↔ Near p v := fun v => by simp [Near]
      simpa only [nn, inner_neg_left, neg_mul_neg] using q
    · have := q.2.1; rw [e] at this; simp at this
    · exact Or.inl (half p q e)
  have := (sh_mono cov).trans (sh_union_le _ _)
  rw [sh_neg] at this
  linarith [sh_union_le (S1 ∪ S2) S3, sh_union_le S1 S2]

/-- **The local bound** (math-model 038, inequality (1)). -/
theorem localBound : LocalBound := by
  intro a b c r A B C a0 b0 c0 ab ac bc hA hB hC
  by_cases hr : ⟪r, a⟫_ℝ = 0 ∨ ⟪r, b⟫_ℝ = 0 ∨ ⟪r, c⟫_ℝ = 0
  · refine le_trans (le_of_eq ?_) (add_nonneg (add_nonneg (third_nonneg _) (third_nonneg _)) (third_nonneg C.card))
    rw [show {p | p ∈ gap a b c ∧ 0 < (⟪r, a⟫_ℝ * ⟪r, b⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ) ∧
      0 < (⟪r, a⟫_ℝ * ⟪r, c⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, c⟫_ℝ) ∧ (∃ u ∈ A, StarBases.Near p u) ∧
      (∃ u ∈ B, StarBases.Near p u) ∧ ∃ u ∈ C, StarBases.Near p u} = ∅ from
      eq_empty_of_forall_notMem fun p hp => by
        obtain ⟨-, h1, h2, -⟩ := hp
        rcases hr with h | h | h <;> simp [h] at h1 h2]
    simp [sh]
  push Not at hr
  obtain ⟨ra, rb, rc⟩ := hr
  obtain ⟨e, he, e0⟩ := sign_split _ ra
  obtain ⟨f, hf, f0⟩ := sign_split _ rb
  obtain ⟨d, hd, d0⟩ := sign_split _ rc
  have key : ∀ (s : ℝ) (v : E), (s = 1 ∨ s = -1) → v ≠ 0 → ‖s • un v‖ = 1 ∧ (∀ p, Near p (s • un v) ↔ Near p v) := by
    intro s v hs hv
    have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨by rw [norm_smul, norm_un hv]; rcases hs with rfl | rfl <;> simp, fun p => ?_⟩
    rw [near_smul p _ s0]; exact near_smul p v (inv_ne_zero (norm_ne_zero_iff.2 hv))
  obtain ⟨na, ka⟩ := key e a he a0
  obtain ⟨nb, kb⟩ := key f b hf b0
  obtain ⟨nc, kc⟩ := key d c hd c0
  have fr : Frame (e • un a) (f • un b) (d • un c) := ⟨na, nb, nc,
    by simp [inner_smul_left, inner_smul_right, inner_un ab], by simp [inner_smul_left, inner_smul_right, inner_un ac],
    by simp [inner_smul_left, inner_smul_right, inner_un bc]⟩
  refine local_frame fr A B C (fun u hu => ⟨(hA u hu).1, by simp [un, inner_smul_right, (hA u hu).2]⟩)
    (fun u hu => ⟨(hB u hu).1, by simp [un, inner_smul_right, (hB u hu).2]⟩)
    (fun u hu => ⟨(hC u hu).1, by simp [un, inner_smul_right, (hC u hu).2]⟩) ?_
  rintro p ⟨⟨g1, g2, g3⟩, s1, s2, u1, u2, u3⟩
  have pos : ∀ (e f : ℝ) (a b : E), a ≠ 0 → b ≠ 0 → 0 < e * ⟪r, a⟫_ℝ → 0 < f * ⟪r, b⟫_ℝ →
      0 < (⟪r, a⟫_ℝ * ⟪r, b⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ) → 0 < ⟪p, e • un a⟫_ℝ * ⟪p, f • un b⟫_ℝ := by
    intro e f a b a0 b0 h1 h2 h3
    have na := norm_pos_iff.2 a0
    have nb := norm_pos_iff.2 b0
    have h4 : 0 < (e * ⟪r, a⟫_ℝ) * (f * ⟪r, b⟫_ℝ) * (⟪p, e • un a⟫_ℝ * ⟪p, f • un b⟫_ℝ) := by
      have e1 : e ≠ 0 := by rintro rfl; simp at h1
      have f1 : f ≠ 0 := by rintro rfl; simp at h2
      have : (e * ⟪r, a⟫_ℝ) * (f * ⟪r, b⟫_ℝ) * (⟪p, e • un a⟫_ℝ * ⟪p, f • un b⟫_ℝ) =
          (e ^ 2 * f ^ 2 * ‖a‖⁻¹ * ‖b‖⁻¹) * ((⟪r, a⟫_ℝ * ⟪r, b⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ)) := by
        simp only [un, inner_smul_right]; ring
      rw [this]; exact mul_pos (by positivity) h3
    exact (mul_pos_iff_of_pos_left (mul_pos h1 h2)).1 h4
  exact ⟨⟨(ka p).not.2 g1, (kb p).not.2 g2, (kc p).not.2 g3⟩, pos e f a b a0 b0 e0 f0 s1,
    pos e d a c a0 c0 e0 d0 s2, u1, u2, u3⟩

end Islands
