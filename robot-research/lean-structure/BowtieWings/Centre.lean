import SharedWinner.Share

/-!
# The shared ray of a bow-tie with two extra neighbours

`s` the angle between its two bases, `0 ≤ s ≤ π/4`.  Bound `C(d)` of math-model 017, as two inequalities at
fixed heights: `centre_far` (good for large `s`) and `centre_near` (for small `s`).  `F`, `eta`, `z1`, `z2` from
`SharedWinner`: `eta z` = half the arc that one ray beats at height `z`, `F' = eta`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BowtieWings

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner

variable {a b c : E}

/-- One arc in the region where one of two bases at the angle `s` is won. -/
lemma arc_le {η φ s : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ Real.pi / 4) (d0 : 0 ≤ s) (d1 : s ≤ Real.pi / 4) (t : ℝ) :
    volume.real (Bt η t ∩ Two η φ s) ≤ 2 * η ∧ volume.real (Bt η t ∩ Two η φ s) ≤ Real.pi / 2 - s ∧
      volume.real (Bt η t ∩ Two η φ s) ≤ Real.pi / 2 + s - 2 * η := by
  obtain ⟨k1, k2⟩ := kinds (φ := φ) h0 h1 d0 d1 t
  refine ⟨(measureReal_mono inter_subset_left).trans (vol_Bt h0 _), k1, ?_⟩
  rcases k2 with h | h | h
  · linarith
  · exact (measureReal_mono h).trans (vol_half h1 d0 _).2
  · exact (measureReal_mono h).trans (vol_half h1 d0 _).2

lemma sum_arcs {κ : Type*} [Fintype κ] {η φ s M : ℝ} {Φ : Fin 2 → ℝ} {Θ : κ → ℝ}
    (hΦ : ∀ z, (∃ i, z ∈ Won η (Φ i)) → z ∈ Two η φ s) (hκ : Fintype.card κ ≤ 2)
    (hM : ∀ t, volume.real (Bt η t ∩ Two η φ s) ≤ M) : volume.real (Good η Φ Θ) ≤ 2 * M := by
  have M0 : 0 ≤ M := measureReal_nonneg.trans (hM 0)
  have hc : Good η Φ Θ ⊆ ⋃ k ∈ (Finset.univ : Finset κ), Bt η (Θ k) ∩ Two η φ s := by
    rintro z ⟨h1, k, hk⟩; simpa using ⟨⟨k, hk⟩, hΦ z h1⟩
  refine (measureReal_mono hc (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => hM (Θ k)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hκ) M0

/-- Three pieces of the height, with a middle bound `A + B eta z`. -/
lemma three_pieces {κ : Type*} [Fintype κ] (h : Frame a b c) {φ s : ℝ} {Φ : Fin 2 → ℝ} {Θ : κ → ℝ}
    (d0 : 0 ≤ s) (d1 : s ≤ Real.pi / 4)
    (hΦ : ∀ η z, (∃ i, z ∈ Won η (Φ i)) → z ∈ Two η φ s) (hκ : Fintype.card κ ≤ 2)
    {q r : ℝ} (h1 : z1 ≤ q) (h2 : q ≤ r) (h3 : r ≤ z2) (A B : ℝ)
    (H : ∀ η, 0 ≤ η → η ≤ Real.pi / 4 → ∀ t, 2 * volume.real (Bt η t ∩ Two η φ s) ≤ A + B * η) :
    Real.pi * dir.real (Loss a b c Φ Θ) ≤ 2 * (Real.pi * q - 4 * F q - 2 * Real.pi / 3) +
      (A * (r - q) + B * (F r - F q)) + -4 * F r := by
  have hπ := Real.pi_pos
  have p1 := z1_pos
  have s1 := z1_sq
  have s2 := z2_sq
  have p2 := z2_pos
  have hq : 0 < q := p1.trans_le h1
  have hr : 0 < r := hq.trans_le h2
  have r2 : 2 * r ^ 2 ≤ 1 := by nlinarith
  have q2 : 2 * q ^ 2 ≤ 1 := by nlinarith
  have := share_le h Φ Θ (n := 3) ![z1, q, r] ![q, r, z2]
    ![fun z => 2 * Real.pi + (-8) * eta z, fun z => A + B * eta z, fun z => 0 + 4 * eta z] ?_ ?_ ?_ ?_
  · refine this.trans_eq ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    rw [integral_eta p1 h1 q2, integral_eta hq h2 r2, integral_eta hr h3 (by linarith), F_z1, F_z2]; ring
  · intro i; fin_cases i <;> simpa
  · intro i
    fin_cases i
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta p1))
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta hq))
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta hr))
  · intro i z hz
    fin_cases i
    · have hz : z ∈ Icc z1 q := hz
      have := eta_le (p1.trans_le hz.1) (by nlinarith [hz.1])
      show 0 ≤ 2 * Real.pi + (-8) * eta z; linarith
    · have hz : z ∈ Icc q r := hz
      have := H (eta z) (eta_nonneg (hq.trans_le hz.1)) (eta_le (hq.trans_le hz.1) (by nlinarith [hz.1])) 0
      exact le_trans (by positivity) this
    · have hz : z ∈ Icc r z2 := hz
      have := eta_nonneg (hr.trans_le hz.1)
      show 0 ≤ 0 + 4 * eta z; linarith
  · intro z z0 h4 h5
    have e0 := eta_nonneg z0
    have e1 := eta_le z0 h4.le
    obtain ⟨-, g2⟩ := good_simple e0 e1 Φ Θ
    rcases le_total z q with h6 | h6
    · exact ⟨0, ⟨z1_le z0 h4, h6⟩, g2.trans_eq (by simp; ring)⟩
    rcases le_total z r with h7 | h7
    · refine ⟨1, ⟨h6, h7⟩, ?_⟩
      refine (sum_arcs (hΦ _) hκ (M := (A + B * eta z) / 2) fun t => ?_).trans_eq (by simp; ring)
      linarith [H _ e0 e1 t]
    · refine ⟨2, ⟨h7, le_z2 z0 h5⟩, ?_⟩
      exact (sum_arcs (hΦ _) hκ (M := 2 * eta z) fun t => (arc_le e0 e1 d0 d1 t).1).trans_eq (by simp; ring)

variable {κ : Type*} [Fintype κ] {φ s : ℝ} {Φ : Fin 2 → ℝ} {Θ : κ → ℝ}

/-- For large `s`: each arc is at most `π/2 - s`. -/
theorem centre_far (h : Frame a b c) (d0 : 0 ≤ s) (d1 : s ≤ Real.pi / 4)
    (hΦ : ∀ η z, (∃ i, z ∈ Won η (Φ i)) → z ∈ Two η φ s) (hκ : Fintype.card κ ≤ 2)
    {q r : ℝ} (h1 : z1 ≤ q) (h2 : q ≤ r) (h3 : r ≤ z2) :
    Real.pi * dir.real (Loss a b c Φ Θ) ≤ 2 * (Real.pi * q - 4 * F q - 2 * Real.pi / 3) +
      (Real.pi - 2 * s) * (r - q) - 4 * F r := by
  refine (three_pieces h d0 d1 hΦ hκ h1 h2 h3 (Real.pi - 2 * s) 0 fun η e0 e1 t => ?_).trans_eq (by ring)
  linarith [(arc_le (φ := φ) e0 e1 d0 d1 t).2.1]

/-- For small `s`: each arc is at most `π/2 + s - 2η`. -/
theorem centre_near (h : Frame a b c) (d0 : 0 ≤ s) (d1 : s ≤ Real.pi / 4)
    (hΦ : ∀ η z, (∃ i, z ∈ Won η (Φ i)) → z ∈ Two η φ s) (hκ : Fintype.card κ ≤ 2)
    {q r : ℝ} (h1 : z1 ≤ q) (h2 : q ≤ r) (h3 : r ≤ z2) :
    Real.pi * dir.real (Loss a b c Φ Θ) ≤ 2 * (Real.pi * q - 4 * F q - 2 * Real.pi / 3) +
      ((Real.pi + 2 * s) * (r - q) - 4 * (F r - F q)) - 4 * F r := by
  refine (three_pieces h d0 d1 hΦ hκ h1 h2 h3 (Real.pi + 2 * s) (-4) fun η e0 e1 t => ?_).trans_eq (by ring)
  linarith [(arc_le (φ := φ) e0 e1 d0 d1 t).2.2]

end BowtieWings
