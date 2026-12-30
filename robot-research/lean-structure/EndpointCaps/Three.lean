import EndpointCaps.Arcs

/-!
# Three blockers, one of them a mate (math-model 029b)

A ray wins one of two bases and is beaten by a mate in the first one or by one of two other rays: at most
the share `(3A + 2C) 10⁻⁷ = 0.0545992` of the directions (the true value of the bound is `0.0545984…`).
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace EndpointCaps

open Classical TriangleRules
open StarBases PatternRule Polygon Mates SharedWinner TakeOver FlatBudget

/-- The integral over the heights: `L ≤ 2π - 8η`, `π - 2η`, `6η` on three pieces. -/
lemma loss_mate {a b c : E} (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ) (h' : Θ 0 = Φ 0) :
    dir.real (Loss a b c Φ Θ) ≤ 545992 / 10 ^ 7 := by
  have hπ := Real.pi_pos
  have p1 := z1_pos
  have s1 := z1_sq
  have s2 := z2_sq
  obtain ⟨l6, u6⟩ := q6
  obtain ⟨l8, u8⟩ := q8
  have := share_le h Φ Θ (n := 3) ![z1, 760/1161, 21614/31851] ![760/1161, 21614/31851, z2]
    ![fun z => 2 * Real.pi + (-8 : ℝ) * eta z, fun z => Real.pi + (-2 : ℝ) * eta z,
      fun z => 0 + (6 : ℝ) * eta z] ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at this
    rw [integral_eta p1 l6 (by norm_num), integral_eta (by norm_num) (by norm_num) (by norm_num),
      integral_eta (by norm_num) u8 (by linarith), F_z1, F_z2] at this
    have n1 := num_six
    have n2 := num_eight
    have := Real.pi_gt_d20; have := Real.pi_lt_d20
    refine of_pi (‹_ ≤ _›.trans ?_)
    norm_num at *
    linarith
  · intro i; fin_cases i <;> simp <;> first | assumption | norm_num
  · intro i
    fin_cases i
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta p1))
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta (by norm_num)))
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta (by norm_num)))
  · intro i
    fin_cases i
    · intro z (hz : z ∈ Icc z1 (760/1161))
      have := eta_le (p1.trans_le hz.1) (by nlinarith [hz.1])
      show (0:ℝ) ≤ 2 * Real.pi + (-8 : ℝ) * eta z
      linarith
    · intro z (hz : z ∈ Icc (760/1161) (21614/31851))
      have := eta_le (p1.trans_le (l6.trans hz.1)) (by nlinarith [hz.1])
      show (0:ℝ) ≤ Real.pi + (-2 : ℝ) * eta z
      linarith
    · intro z (hz : z ∈ Icc (21614/31851) z2)
      have := eta_nonneg (p1.trans_le (l8.trans hz.1))
      show (0:ℝ) ≤ 0 + (6 : ℝ) * eta z
      linarith
  · intro z z0 h3 h4
    have e0 := eta_nonneg z0
    have e1 := eta_le z0 h3.le
    obtain ⟨g1, g2⟩ := good_simple e0 e1 Φ Θ
    have g3 := arcs e0 e1 Φ Θ h'
    simp only [Fintype.card_fin] at g1 g2
    push_cast at g1 g2
    rcases le_total z (760/1161) with h5 | h5
    · exact ⟨0, ⟨z1_le z0 h3, h5⟩, g2.trans_eq (by simp; ring)⟩
    rcases le_total z (21614/31851) with h6 | h6
    · exact ⟨1, ⟨h5, h6⟩, g3.trans_eq (by simp; ring)⟩
    · exact ⟨2, ⟨h6, le_z2 z0 h4⟩, g1.trans_eq (by simp; ring)⟩

/-- **Three blockers including one mate**, for rays in space. -/
theorem ls_mate {a : E} {B : Fin 2 → E × E} {U : Fin 3 → E} (h : Around a B U) (hm : U 0 = (B 0).1) :
    dir.real (LS a B U) ≤ 545992 / 10 ^ 7 := by
  have fr : ∀ i, Frame (un a) (un (B i).1) (un (B i).2) := fun i =>
    ⟨norm_un h.ne, norm_un (h.ne1 i), norm_un (h.ne2 i), inner_un (h.a1 i), inner_un (h.a2 i),
      inner_un (h.orth i)⟩
  choose Φ hΦ using fun i => exists_angle (fr 0) (norm_un (h.ne1 i)) (inner_un (h.a1 i))
  have : ∀ k, ∃ t : ℝ, (k = 0 → t = Φ 0) ∧ ∀ p : E, ⟪p, un (U k)⟫_ℝ = ⟪p, at' (un (B 0).1) (un (B 0).2) t⟫_ℝ := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact ⟨Φ 0, fun _ => rfl, fun p => by rw [hm]; exact hΦ 0 p⟩
    · obtain ⟨t, ht⟩ := exists_angle (fr 0) (norm_un (h.neU k)) (inner_un (h.aU k))
      exact ⟨t, fun e => absurd e hk, ht⟩
  choose Θ h0 hΘ using this
  refine (measureReal_mono ?_).trans (loss_mate (fr 0) Φ Θ (h0 0 rfl))
  rintro p ⟨⟨i, h1, h2⟩, k, h3⟩
  rw [share_un, share_un (v := a)] at h1 h2
  rw [share_un, share_un (v := U k)] at h3
  refine ⟨⟨i, by rwa [← hΦ], ?_⟩, k, by rwa [← hΘ]⟩
  have s1 := (fr i).norm_sq p
  have s2 := ((fr 0).turn (Φ i)).norm_sq p
  have e := hΦ i p
  rw [← e] at s2
  linarith

variable {V : Type} {G : SimpleGraph V} {x : V → E}

/-- The same for a ray `v` in two bases `s`, `t`: blockers `p ∈ s`, `u`, `w`. -/
theorem lf_mate (hx : TakeOver.Position G x) {v : V} {s t : Finset V} (hs : G.IsNClique 3 s)
    (ht : G.IsNClique 3 t) (vs : v ∈ s) (vt : v ∈ t) {p u w : V} (ps : p ∈ s) (pv : p ≠ v)
    (vu : G.Adj v u) (vw : G.Adj v w) : dir.real (LF x v {s, t} {p, u, w}) ≤ 545992 / 10 ^ 7 := by
  obtain ⟨p', h1, h2, e⟩ := TakeOver.third hs vs ps pv.symm
  obtain ⟨q, q', h3, h4, h5, e'⟩ := TakeOver.others ht vt
  have vp : G.Adj v p := hs.isClique vs ps pv.symm
  have ar : Around (x v) ![(x p, x p'), (x q, x q')] ![x p, x u, x w] := by
    refine ⟨hx.ne_zero v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i
    all_goals first | exact hx.ne_zero _ | exact hx.orth _ _ (by assumption)
  refine (measureReal_mono ?_).trans (ls_mate ar rfl)
  rintro y ⟨⟨r, hr, hw⟩, k, hk, hb⟩
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, hw _ ps pv, hw p' (by rw [e]; simp) (G.ne_of_adj (by assumption)).symm⟩
    · exact ⟨1, hw q (by rw [e']; simp) h3.ne', hw q' (by rw [e']; simp) h4.ne'⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨0, hb⟩
    · exact ⟨1, hb⟩
    · exact ⟨2, hb⟩

end EndpointCaps
