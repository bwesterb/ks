import LensEstimate.Loss2

/-! # The loss of 057x, section 3, for a mark given by its angle -/

open MeasureTheory Set Real
open scoped InnerProductSpace
open TriangleRules (E)

namespace LensEstimate

open ThirtySixContacts (fold_angle)
open Polygon (Frame)
open TwoWinners (Win WA)
open PatternRule (dir)
open Mates (at')

/-- `a` beats `b`, `c`; the mark `y` beats `a` and does not win its base `y, n₁, n₂`; the mark `y'` does not beat `a`. -/
def Unique (a b c y n₁ n₂ y' : E) : Set E :=
  {p | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, y⟫_ℝ ^ 2 ∧
    ¬(⟪p, n₁⟫_ℝ ^ 2 < ⟪p, y⟫_ℝ ^ 2 ∧ ⟪p, n₂⟫_ℝ ^ 2 < ⟪p, y⟫_ℝ ^ 2) ∧ ⟪p, y'⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

lemma inner_at' (b c p : E) (t : ℝ) : ⟪p, at' b c t⟫_ℝ = cos t * ⟪p, b⟫_ℝ + sin t * ⟪p, c⟫_ℝ := Mates.inner_at b c p t

/-- The other mark at a larger angle. -/
theorem two_loss {a b c : E} (F : Frame a b c) {t t' : ℝ} (t0 : 0 < t) (tt : t < t') (t1 : t' < π / 2) {n₁ n₂ : E}
    (N : Frame (at' b c t) n₁ n₂) {β : ℝ} (b0 : 0 < β) (b1 : β ≤ π / 4) (hb : cos (2 * β) ^ 2 = (1 - 2 * ⟪a, n₁⟫_ℝ ^ 2) ^ 2) :
    loss2 (π / 2 - t) (t' - t) β ≤ dir.real (Unique a b c (at' b c t) n₁ n₂ (at' b c t')) := by
  have hπ := pi_pos
  have G := F.turn t
  have G' : Frame (at' b c t) a (at' b c (t + π / 2)) := ⟨G.nb, G.na, G.nc, by rw [real_inner_comm]; exact G.ab, G.bc, G.ac⟩
  obtain ⟨e, e1, e2, e3, -⟩ := TwoWinners.normal N G'
  rw [e3] at hb
  obtain ⟨eb, el⟩ := fold_angle b0 b1 e1 hb
  have K := two_ge G (d := π / 4 - t) (e := e) (δ := t' - t) (by rw [abs_lt]; constructor <;> linarith) el (by linarith) (by linarith)
  rw [show π / 4 + (π / 4 - t) = π / 2 - t by ring, show π / 4 - (π / 4 - t) = t by ring] at K
  refine le_trans (le_trans (le_of_eq ?_) K) (measureReal_mono ?_)
  · unfold loss2
    rw [show π / 2 - (π / 2 - t) = t by ring]
    rcases eb with rfl | rfl
    · rw [show π / 2 - (π / 4 - e) = π / 4 + e by ring]; ring
    · rw [show π / 2 - (π / 4 + e) = π / 4 - e by ring]
  · rintro p ⟨⟨h1, h2, h3⟩, h4⟩
    obtain ⟨h2, h2'⟩ := h2
    have cs := sin_sq_add_cos_sq t
    have i1 := inner_at' b c p t; have i2 := inner_at' b c p (t + π / 2)
    rw [cos_add_pi_div_two, sin_add_pi_div_two] at i2
    have i3 := inner_at' b c p t'
    have k1 : ⟪p, at' b c t⟫_ℝ * cos (π / 2 - t) + ⟪p, at' b c (t + π / 2)⟫_ℝ * sin (π / 2 - t) = ⟪p, c⟫_ℝ := by
      rw [cos_pi_div_two_sub, sin_pi_div_two_sub, i1, i2]; linear_combination ⟪p, c⟫_ℝ * cs
    have k2 : ⟪p, at' b c t⟫_ℝ * sin (π / 2 - t) - ⟪p, at' b c (t + π / 2)⟫_ℝ * cos (π / 2 - t) = ⟪p, b⟫_ℝ := by
      rw [cos_pi_div_two_sub, sin_pi_div_two_sub, i1, i2]; linear_combination ⟪p, b⟫_ℝ * cs
    have k3 : ⟪p, at' b c t⟫_ℝ * cos (t' - t) + ⟪p, at' b c (t + π / 2)⟫_ℝ * sin (t' - t) = ⟪p, at' b c t'⟫_ℝ := by
      have s1 : cos t' = cos t * cos (t' - t) - sin t * sin (t' - t) := by rw [← cos_add]; congr 1; ring
      have s2 : sin t' = sin t * cos (t' - t) + cos t * sin (t' - t) := by rw [← sin_add]; congr 1; ring
      rw [i1, i2, i3, s1, s2]; ring
    rw [k1] at h2; rw [k2] at h2'
    have h4' : (⟪p, at' b c t⟫_ℝ * cos (t' - t) + ⟪p, at' b c (t + π / 2)⟫_ℝ * sin (t' - t)) ^ 2 < ⟪p, a⟫_ℝ ^ 2 := h4
    rw [k3] at h4'
    refine ⟨h2', h2, h1, fun h => h3 ?_, h4'⟩
    rw [← e2]; exact h

/-- The other mark at a smaller angle. -/
theorem two_loss' {a b c : E} (F : Frame a b c) {t t' : ℝ} (t0 : 0 < t) (tt : t < t') (t1 : t' < π / 2) {n₁ n₂ : E}
    (N : Frame (at' b c t') n₁ n₂) {β : ℝ} (b0 : 0 < β) (b1 : β ≤ π / 4) (hb : cos (2 * β) ^ 2 = (1 - 2 * ⟪a, n₁⟫_ℝ ^ 2) ^ 2) :
    loss2 t' (t' - t) β ≤ dir.real (Unique a b c (at' b c t') n₁ n₂ (at' b c t)) := by
  have R : ∀ s, at' c b (π / 2 - s) = at' b c s := fun s => by unfold at'; rw [cos_pi_div_two_sub, sin_pi_div_two_sub, add_comm]
  have F' : Frame a c b := ⟨F.na, F.nc, F.nb, F.ac, F.ab, by rw [real_inner_comm]; exact F.bc⟩
  have K := two_loss F' (t := π / 2 - t') (t' := π / 2 - t) (by linarith) (by linarith) (by linarith) (by rw [R]; exact N) b0 b1 hb
  rw [R, R, show π / 2 - (π / 2 - t') = t' by ring, show π / 2 - t - (π / 2 - t') = t' - t by ring] at K
  refine K.trans (measureReal_mono ?_)
  rintro p ⟨h1, h2, h3⟩
  exact ⟨h2, h1, h3⟩

end LensEstimate
