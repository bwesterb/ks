import ThirtySixContacts.Quarter

/-! # The deletion of a mark (057v, end of section 2), for any number of marks and any prices -/

open Set Real

namespace ThirtySixContacts

open TwoWinners (gapF)
open TwoAverages (h0)
open TenRequired (gapf)
open WeightedWinners (wave)

/-- "By concavity of `f` the increase is bounded": a mark that splits an interval of length at most `π/4`. -/
lemma gain {u v : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (h : u + v ≤ π / 4) :
    gapF u + gapF v - gapF (u + v) ≤ 2 * gapF (π / 8) - gapF (π / 4) := by
  have hπ := pi_pos
  rw [gapf_eq u0 (by linarith), gapf_eq v0 (by linarith), gapf_eq (by linarith) (by linarith), gapf_eq (by linarith) (by linarith),
    gapf_eq (by linarith) (by linarith)]
  have m := TwoAverages.gapf_mid (x := u) (y := v) ⟨u0, by linarith⟩ ⟨v0, by linarith⟩
  have dF : ∀ x, HasDerivAt (fun s => 2 * gapf (s / 2) - gapf s) ((wave 1 (x / 4) - wave 1 (x / 2)) / π) x := fun x => by
    have a := (TwoAverages.hasDerivAt_gapf (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
    refine ((a.const_mul 2).sub (TwoAverages.hasDerivAt_gapf x)).congr_deriv ?_
    rw [show x / 2 / 2 = x / 4 by ring]; ring
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 4)) (fun x _ => (dF x).continuousAt.continuousWithinAt)
    (fun x _ => (dF x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [interior_Icc] at hx
      rw [(dF x).deriv]
      exact div_nonneg (sub_nonneg.2 (TwoAverages.wave_anti (by linarith [hx.1]) (by linarith [hx.1]) (by linarith [hx.2]))) hπ.le)
    (⟨by linarith, h⟩ : u + v ∈ Icc 0 (π / 4)) ⟨by linarith, le_rfl⟩ h
  simp only at mono
  rw [show π / 4 / 2 = π / 8 by ring] at mono
  linarith

theorem deletion : Deletion := by
  intro κ k0 e C hC xs hx h3
  have hπ := pi_pos
  obtain ⟨x₁, x₂, x₃, rest, rfl⟩ : ∃ x₁ x₂ x₃ rest, xs = x₁ :: x₂ :: x₃ :: rest := by
    match xs, h3 with
    | a :: b :: c :: r, _ => exact ⟨a, b, c, r, rfl⟩
  obtain ⟨pw, ran⟩ := hx
  obtain ⟨p1, pw2⟩ := List.pairwise_cons.1 pw
  obtain ⟨p2, pw3⟩ := List.pairwise_cons.1 pw2
  obtain ⟨p3, -⟩ := List.pairwise_cons.1 pw3
  have r1 := ran x₁ (by simp)
  have r2 := ran x₂ (by simp)
  have r3 := ran x₃ (by simp)
  have l12 := p1 x₂ (by simp)
  have l23 := p2 x₃ (by simp)
  have c1 := hC x₁
  have c3 := hC x₃
  rcases le_or_gt x₂ (π / 4) with h | h
  · refine ⟨x₂ :: x₃ :: rest, List.sublist_cons_self _ _, by simp, ?_⟩
    have g := gain (u := x₁) (v := x₂ - x₁) r1.1.le (by linarith) (by linarith)
    rw [add_sub_cancel] at g
    have d := mul_le_mul_of_nonneg_left (dd_anti r1.1.le l12.le r2.2.le) k0
    unfold QQ
    rw [ite_eq_right (List.cons_ne_nil _ _), ite_eq_right (List.cons_ne_nil _ _)]
    simp only [gapSum, List.length_cons, List.headD_cons, List.getLastD_cons, List.map_cons, List.sum_cons, sub_zero]
    push_cast
    linarith
  · cases rest with
    | nil =>
      refine ⟨[x₁, x₂], by simp, by simp, ?_⟩
      have g := gain (u := x₃ - x₂) (v := π / 2 - x₃) (by linarith) (by linarith) (by linarith)
      rw [show x₃ - x₂ + (π / 2 - x₃) = π / 2 - x₂ by ring] at g
      have d := mul_le_mul_of_nonneg_left (dd_anti (u := π / 2 - x₃) (v := π / 2 - x₂) (by linarith) (by linarith) (by linarith)) k0
      unfold QQ
      rw [ite_eq_right (List.cons_ne_nil _ _), ite_eq_right (List.cons_ne_nil _ _)]
      simp only [gapSum, List.length_cons, List.length_nil, List.headD_cons, List.getLastD_cons, List.getLastD_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, sub_zero]
      push_cast
      linarith
    | cons x₄ rest =>
      have r4 := ran x₄ (by simp)
      have l34 := p3 x₄ (by simp)
      refine ⟨x₁ :: x₂ :: x₄ :: rest, ((List.sublist_cons_self _ _).cons_cons _).cons_cons _, by simp, ?_⟩
      have g := gain (u := x₃ - x₂) (v := x₄ - x₃) (by linarith) (by linarith) (by linarith)
      rw [show x₃ - x₂ + (x₄ - x₃) = x₄ - x₂ by ring] at g
      unfold QQ
      rw [ite_eq_right (List.cons_ne_nil _ _), ite_eq_right (List.cons_ne_nil _ _)]
      simp only [gapSum, List.length_cons, List.headD_cons, List.getLastD_cons, List.map_cons, List.sum_cons, sub_zero]
      push_cast
      linarith

end ThirtySixContacts
