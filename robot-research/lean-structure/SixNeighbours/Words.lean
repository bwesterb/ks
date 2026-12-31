import SixNeighbours.Paths
import FifthNeighbour.TwoLines

/-! Formula (6) of 051p with the number of projections: the products on a shortest path of `m` pairs, when two horizontals are not selected. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

namespace SixNeighbours

variable {V : Type} {x : V → E} {p a b : E} {S P N : Set V} {d : V → ℝ × ℝ} {q q' : V} {m : ℕ} {g u w : ℕ → V}

namespace Shortest

/-- One forced step is one projection. -/
theorem step_onto (h : Shortest x p a b S P N d q q' m g u w) (hp : p ≠ 0) (X : Axes p a b) (hq : Active x p q) {i : ℕ} (hi : i < m) :
    slope p a b (x (w (i + 1))) = onto (d (g i)) (slope p a b (x (w i))) := by
  have F := h.path.pair i hi
  have aw : Active x p (w i) := by
    rcases i with - | i
    · rw [h.path.start]; exact hq
    · exact (h.path.pair i (by omega)).aw
  obtain ⟨t, t0, ht⟩ := h.pos i hi
  obtain ⟨s, s0, hs⟩ := h.neg i hi
  have e1 := (orth_iff hp X aw F.au).1 (h.path.next i hi)
  have e2 := (orth_iff hp X F.au F.aw).1 F.uw
  rw [hs, ← neg_smul, dot_smul'] at e1
  rw [hs, ht, ← neg_smul, dot_smul, dot_smul'] at e2
  have E0 : dot (d (g i)) (d (g i)) ≠ 0 := by intro z; rw [z] at e2; norm_num at e2
  rw [ht]; unfold onto; congr 1
  rw [eq_div_iff E0]
  apply mul_left_cancel₀ s0.ne'
  linarith

/-- **The products with their number of projections.**  Two horizontals are not selected; `F` is the first line of the path, `G` the other one.
`ratio` is the squared cosine of the angle between the two lines. -/
theorem products (h : Shortest x p a b S P N d q q' m g u w) (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (hq : Active x p q)
    (hq' : Active x p q') {g₁ g₂ : V} (two : ∀ g, Horizontal x p g → g ∉ S → g = g₁ ∨ g = g₂)
    (hd : ∀ g, Horizontal x p g → g ∉ S → d g ≠ 0) :
    m = 0 ∧ dot (slope p a b (x q)) (slope p a b (x q')) = -1 ∨
    ∃ F G, (F = g₁ ∧ G = g₂ ∨ F = g₂ ∧ G = g₁) ∧ ¬Orth x F q ∧ ∃ k,
      m = 2 * k + 1 ∧ ¬Orth x F q' ∧ ratio (d F) (d G) ^ k *
        (dot (slope p a b (x q)) (d F) * dot (slope p a b (x q')) (d F) * (dot (d F) (d F))⁻¹) = -1 ∨
      m = 2 * k + 2 ∧ ¬Orth x G q' ∧ ratio (d F) (d G) ^ k *
        (dot (slope p a b (x q)) (d F) * dot (d F) (d G) * dot (slope p a b (x q')) (d G) * (dot (d F) (d F))⁻¹ * (dot (d G) (d G))⁻¹) = -1 := by
  rcases Nat.eq_zero_or_pos m with m0 | m0
  · left
    have o := h.path.stop
    rw [m0, h.path.start] at o
    exact ⟨m0, (orth_iff hp X hq hq').1 o⟩
  right
  obtain ⟨G, FG⟩ : ∃ G, g 0 = g₁ ∧ G = g₂ ∨ g 0 = g₂ ∧ G = g₁ := by
    rcases two (g 0) (h.path.pair 0 m0).hor (h.path.pair 0 m0).free with e | e
    · exact ⟨g₂, Or.inl ⟨e, rfl⟩⟩
    · exact ⟨g₁, Or.inr ⟨e, rfl⟩⟩
  have other : ∀ i, i + 1 < m → (g i = g 0 → g (i + 1) = G) ∧ (g i = G → g (i + 1) = g 0) := by
    intro i hi
    have t := h.turn hx hi
    have c := two (g (i + 1)) (h.path.pair _ hi).hor (h.path.pair _ hi).free
    constructor <;> intro e <;> rw [e] at t <;> rcases FG with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases c with c | c <;> rw [c] at t ⊢ <;>
      simp_all
  set F := g 0
  have F0 := dot_self_pos (hd F (h.path.pair 0 m0).hor (h.path.pair 0 m0).free)
  have st := fun {i} (hi : i < m) => h.step_onto hp X hq hi
  have key : ∀ k, (2 * k + 1 ≤ m → g (2 * k) = F ∧ slope p a b (x (w (2 * k + 1))) =
        (ratio (d F) (d G) ^ k * (dot (slope p a b (x q)) (d F) * (dot (d F) (d F))⁻¹)) • d F) ∧
      (2 * k + 2 ≤ m → g (2 * k + 1) = G ∧ slope p a b (x (w (2 * k + 2))) =
        (ratio (d F) (d G) ^ k * (dot (slope p a b (x q)) (d F) * dot (d F) (d G) * (dot (d F) (d F))⁻¹ * (dot (d G) (d G))⁻¹)) • d G) := by
    have second : ∀ k, (2 * k + 1 ≤ m → g (2 * k) = F ∧ slope p a b (x (w (2 * k + 1))) =
        (ratio (d F) (d G) ^ k * (dot (slope p a b (x q)) (d F) * (dot (d F) (d F))⁻¹)) • d F) →
      (2 * k + 2 ≤ m → g (2 * k + 1) = G ∧ slope p a b (x (w (2 * k + 2))) =
        (ratio (d F) (d G) ^ k * (dot (slope p a b (x q)) (d F) * dot (d F) (d G) * (dot (d F) (d F))⁻¹ * (dot (d G) (d G))⁻¹)) • d G) := by
      intro k ih hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      have e := (other (2 * k) (by omega)).1 i1
      refine ⟨e, ?_⟩
      rw [st (i := 2 * k + 1) (by omega), i2, e]
      unfold onto; rw [dot_smul, div_eq_mul_inv]; congr 1; ring
    intro k
    induction k with
    | zero =>
      have z : 2 * 0 + 1 ≤ m → g (2 * 0) = F ∧ slope p a b (x (w (2 * 0 + 1))) =
          (ratio (d F) (d G) ^ 0 * (dot (slope p a b (x q)) (d F) * (dot (d F) (d F))⁻¹)) • d F := by
        intro _
        refine ⟨rfl, ?_⟩
        rw [show 2 * 0 + 1 = 0 + 1 from rfl, st (i := 0) m0, h.path.start, pow_zero, one_mul]; rfl
      exact ⟨z, second 0 z⟩
    | succ k ih =>
      have z : 2 * (k + 1) + 1 ≤ m → g (2 * (k + 1)) = F ∧ slope p a b (x (w (2 * (k + 1) + 1))) =
          (ratio (d F) (d G) ^ (k + 1) * (dot (slope p a b (x q)) (d F) * (dot (d F) (d F))⁻¹)) • d F := by
        intro hk
        obtain ⟨i1, i2⟩ := ih.2 (by omega)
        have e := (other (2 * k + 1) (by omega)).2 i1
        refine ⟨e, ?_⟩
        rw [st (i := 2 * (k + 1)) (by omega), show 2 * (k + 1) = 2 * k + 2 by ring, i2, show 2 * k + 2 = 2 * k + 1 + 1 from rfl, e]
        unfold onto; rw [dot_smul, div_eq_mul_inv, dot_comm (d G) (d F)]; congr 1; rw [pow_succ]; unfold ratio; ring
      exact ⟨z, second (k + 1) z⟩
  refine ⟨F, G, FG, h.turn_first hx m0, ?_⟩
  have aw : Active x p (w m) := by
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    exact (h.path.pair i (by omega)).aw
  have o := (orth_iff hp X aw hq').1 h.path.stop
  obtain ⟨k, hk | hk⟩ : ∃ k, m = 2 * k + 1 ∨ m = 2 * k + 2 := ⟨(m - 1) / 2, by omega⟩
  · obtain ⟨i1, i2⟩ := (key k).1 hk.ge
    refine ⟨k, Or.inl ⟨hk, i1 ▸ h.turn_last hx hk.symm, ?_⟩⟩
    rw [hk, i2, dot_smul, dot_comm _ (slope p a b (x q'))] at o
    rw [← o]; ring
  · obtain ⟨i1, i2⟩ := (key k).2 hk.ge
    refine ⟨k, Or.inr ⟨hk, i1 ▸ h.turn_last hx (i := 2 * k + 1) hk.symm, ?_⟩⟩
    rw [hk, i2, dot_smul, dot_comm _ (slope p a b (x q'))] at o
    rw [← o]; ring

end Shortest

end SixNeighbours
