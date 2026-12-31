import SixNeighbours.Paths
import FifthNeighbour.TwoLines

/-!
# Every pair on a path from its ends and the order of its lines (math-model 051r, section 2)

For **every** path of binary pairs, not only a shortest one, with any number of horizontals and rays; no signs are needed.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

namespace SixNeighbours

variable {V : Type} {x : V → E} {p a b : E} {S : Set V} {q q' : V} {m : ℕ} {g u w : ℕ → V}

/-- The projections of `z` on the lines of `e 0, e 1, ..., e (i-1)`, one after the other. -/
noncomputable def projections (e : ℕ → ℝ × ℝ) (z : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => z
  | i + 1 => onto (e i) (projections e z i)

namespace IsPath

theorem active (h : IsPath x p S q q' m g u w) (hq : Active x p q) : ∀ {i : ℕ}, i ≤ m → Active x p (w i)
  | 0, _ => by rw [h.start]; exact hq
  | _ + 1, hi => (h.pair _ hi).aw

/-- **The slopes on a path**: `w i` is the projection `b` of the first root through the first `i` lines; the pair number `i` is
`b`, `-b/|b|²` with `b` the projection through its own line. -/
theorem recover (h : IsPath x p S q q' m g u w) (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (hq : Active x p q) {e : ℕ → ℝ × ℝ}
    (he : ∀ i < m, e i ≠ 0 ∧ dot (flat a b (x (g i))) (e i) = 0) :
    (∀ i ≤ m, slope p a b (x (w i)) = projections e (slope p a b (x q)) i) ∧
    ∀ i < m, projections e (slope p a b (x q)) (i + 1) ≠ 0 ∧ slope p a b (x (u i)) =
      -((dot (projections e (slope p a b (x q)) (i + 1)) (projections e (slope p a b (x q)) (i + 1)))⁻¹ •
        projections e (slope p a b (x q)) (i + 1)) := by
  -- one pair
  have one : ∀ i < m, ∃ s t : ℝ, slope p a b (x (u i)) = s • e i ∧ slope p a b (x (w (i + 1))) = t • e i ∧
      s * dot (slope p a b (x (w i))) (e i) = -1 ∧ s * t * dot (e i) (e i) = -1 := by
    intro i hi
    have P := h.pair i hi
    obtain ⟨n0, n1⟩ := he i hi
    have fn := flat_ne hx hp X P.hor
    obtain ⟨r, hr⟩ := on_normal fn n1
    have r0 : r ≠ 0 := by rintro rfl; exact n0 (by rw [hr, zero_smul])
    obtain ⟨s, hs⟩ := on_normal fn ((flat_iff hp X P.hor P.au).1 P.gu)
    obtain ⟨t, ht⟩ := on_normal fn ((flat_iff hp X P.hor P.aw).1 P.gw)
    have hs' : slope p a b (x (u i)) = (s / r) • e i := by rw [hs, hr, smul_smul, div_mul_cancel₀ _ r0]
    have ht' : slope p a b (x (w (i + 1))) = (t / r) • e i := by rw [ht, hr, smul_smul, div_mul_cancel₀ _ r0]
    have e1 := (orth_iff hp X (h.active hq hi.le) P.au).1 (h.next i hi)
    have e2 := (orth_iff hp X P.au P.aw).1 P.uw
    rw [hs', dot_smul'] at e1
    rw [hs', ht', dot_smul, dot_smul'] at e2
    exact ⟨_, _, hs', ht', e1, by linarith⟩
  have step : ∀ i < m, slope p a b (x (w (i + 1))) = onto (e i) (slope p a b (x (w i))) := by
    intro i hi
    obtain ⟨s, t, -, ht, e1, e2⟩ := one i hi
    have E0 := (dot_self_pos (he i hi).1).ne'
    have s0 : s ≠ 0 := by rintro rfl; norm_num at e2
    rw [ht]; unfold onto; congr 1
    rw [eq_div_iff E0]
    apply mul_left_cancel₀ s0
    linarith
  have all : ∀ i ≤ m, slope p a b (x (w i)) = projections e (slope p a b (x q)) i := by
    intro i
    induction i with
    | zero => intro _; rw [h.start]; rfl
    | succ i ih => intro hi; rw [step i hi, ih (by omega)]; rfl
  refine ⟨all, fun i hi => ?_⟩
  obtain ⟨s, t, hs, ht, -, e2⟩ := one i hi
  have E0 := (dot_self_pos (he i hi).1).ne'
  have t0 : t ≠ 0 := by rintro rfl; norm_num at e2
  rw [← all (i + 1) hi, ht]
  refine ⟨smul_ne_zero t0 (he i hi).1, ?_⟩
  rw [hs, dot_smul, dot_smul', smul_smul, ← neg_smul]; congr 1
  field_simp; linear_combination e2

/-- **Equation (1)**: the projection of the first root through all lines has dot product -1 with the last root. -/
theorem conflict (h : IsPath x p S q q' m g u w) (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (hq : Active x p q) (hq' : Active x p q')
    {e : ℕ → ℝ × ℝ} (he : ∀ i < m, e i ≠ 0 ∧ dot (flat a b (x (g i))) (e i) = 0) :
    dot (projections e (slope p a b (x q)) m) (slope p a b (x q')) = -1 := by
  rw [← (h.recover hx hp X hq he).1 m le_rfl]
  exact (orth_iff hp X (h.active hq le_rfl) hq').1 h.stop

/-- **The rays themselves are determined** by the first root and the order of the horizontals: two such paths have the same pairs. -/
theorem determined (hx : IsRays x) (hq : Active x p q) {q₁ q₂ : V} {m₁ m₂ : ℕ} {g₁ g₂ u₁ u₂ w₁ w₂ : ℕ → V} (h₁ : IsPath x p S q q₁ m₁ g₁ u₁ w₁)
    (h₂ : IsPath x p S q q₂ m₂ g₂ u₂ w₂) {n : ℕ} (n1 : n ≤ m₁) (n2 : n ≤ m₂) (e : ∀ i < n, g₁ i = g₂ i) :
    w₁ n = w₂ n ∧ ∀ i < n, u₁ i = u₂ i := by
  induction n with
  | zero => exact ⟨by rw [h₁.start, h₂.start], by simp⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) (by omega) fun i hi => e i (by omega)
    have P := h₁.pair n n1
    have Q := h₂.pair n n2
    have o := h₁.next n n1
    have o' := h₂.next n n2
    rw [← e n (by omega)] at Q
    rw [← i1] at o'
    have ne : g₁ n ≠ w₁ n := fun c => (h₁.active hq (by omega : n ≤ m₁)).1 (c ▸ P.hor)
    have eu : u₁ n = u₂ n := common_unique hx ne P.gu o Q.gu o'
    refine ⟨common_unique hx (orth_ne hx P.gu) P.gw P.uw Q.gw (by rw [eu]; exact Q.uw), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    exacts [i2 i c, eu]

end IsPath

end SixNeighbours
