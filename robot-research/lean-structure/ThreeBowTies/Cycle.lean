import ThreeBowTies.Rows
import WeightedWinners.PairGeo
import Pentagon.General
import TriangleRules.FrameGraph

/-!
# Rings of five and six rays

The relations between the squared cosines of rays at distance two on a ring of right angles.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace ThreeBowTies

open WeightedWinners Boxes
open TriangleRules (cross)

lemma cosq_eq_csqK (v w : E) : cosq v w = Pentagon.csqK ℝ v w := by
  unfold cosq Pentagon.csqK; rw [Real.norm_eq_abs, sq_abs]

lemma cosq_le (v w : E) : cosq v w ≤ 1 := by rw [cosq_eq_csqK]; exact Pentagon.csqK_le_one v w

lemma cosq_lt {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) (h : ∀ r : ℝ, w ≠ r • v) : cosq v w < 1 := by
  refine (cosq_le v w).lt_of_ne fun e => ?_
  obtain ⟨t, ht⟩ := Pentagon.parallel_of_csq hv hw e
  exact h t ht

lemma path {p a b q : E} (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (pa : ⟪p, a⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0)
    (bq : ⟪b, q⟫_ℝ = 0) : cosq p q = (1 - cosq p b) * (1 - cosq a q) := by
  simp only [cosq_eq_csqK]
  exact Pentagon.pathK (by simp) hp ha hb hq pa ab bq

/-- **Five rays, each orthogonal to the next**, `r₁` and `r₄` different. -/
theorem five {r0 r1 r2 r3 r4 : E} (h0 : r0 ≠ 0) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : r3 ≠ 0) (h4 : r4 ≠ 0)
    (o0 : ⟪r0, r1⟫_ℝ = 0) (o1 : ⟪r1, r2⟫_ℝ = 0) (o2 : ⟪r2, r3⟫_ℝ = 0) (o3 : ⟪r3, r4⟫_ℝ = 0) (o4 : ⟪r4, r0⟫_ℝ = 0)
    (hne : ∀ r : ℝ, r4 ≠ r • r1) :
    Five (cosq r1 r4) (cosq r0 r2) (cosq r1 r3) (cosq r2 r4) (cosq r3 r0) := by
  have e0 := path h1 h2 h3 h4 o1 o2 o3
  have e1 := path h2 h3 h4 h0 o2 o3 o4
  have e4 := path h0 h1 h2 h3 o0 o1 o2
  rw [cosq_comm r2 r0] at e1
  rw [cosq_comm r0 r3] at e4
  have l0 := cosq_lt h1 h4 hne
  refine ⟨cosq_nonneg _ _, cosq_le _ _, cosq_nonneg _ _, cosq_le _ _, by nlinarith, e0, ?_, ?_, cosq_le _ _, cosq_le _ _⟩
  · linear_combination e1 - (1 - cosq r2 r4) * e4
  · linear_combination e4 - (1 - cosq r1 r3) * e1

lemma inner_E (v w : E) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma cosq_smul (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (a b : E) : cosq (s • a) (t • b) = cosq a b := by
  simp only [cosq_eq_csqK]; exact Pentagon.csqK_smul hs ht

/-- The angle at `b` in the triangle of the unit vectors `a, b, c`: `p ⟂ a, b` and `q ⟂ b, c`. -/
lemma angle {a b c p q : E} (na : ⟪a, a⟫_ℝ = 1) (nb : ⟪b, b⟫_ℝ = 1) (nc : ⟪c, c⟫_ℝ = 1) (hp : p ≠ 0) (hq : q ≠ 0)
    (pa : ⟪a, p⟫_ℝ = 0) (pb : ⟪b, p⟫_ℝ = 0) (qb : ⟪b, q⟫_ℝ = 0) (qc : ⟪c, q⟫_ℝ = 0) (h1 : ⟪a, b⟫_ℝ ^ 2 < 1)
    (h2 : ⟪b, c⟫_ℝ ^ 2 < 1) :
    cosq p q * ((1 - ⟪a, b⟫_ℝ ^ 2) * (1 - ⟪b, c⟫_ℝ ^ 2)) = (⟪c, a⟫_ℝ - ⟪a, b⟫_ℝ * ⟪b, c⟫_ℝ) ^ 2 := by
  have lag : ∀ u v : E, ⟪cross u v, cross u v⟫_ℝ = ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ ^ 2 := fun u v => by
    simp only [inner_E, TriangleRules.cross0, TriangleRules.cross1, TriangleRules.cross2]; ring
  have n1 : ⟪cross a b, cross a b⟫_ℝ = 1 - ⟪a, b⟫_ℝ ^ 2 := by rw [lag, na, nb]; ring
  have n2 : ⟪cross b c, cross b c⟫_ℝ = 1 - ⟪b, c⟫_ℝ ^ 2 := by rw [lag, nb, nc]; ring
  have z1 : cross a b ≠ 0 := fun h => by rw [h, inner_zero_left] at n1; linarith
  have z2 : cross b c ≠ 0 := fun h => by rw [h, inner_zero_left] at n2; linarith
  obtain ⟨s, rfl⟩ := TriangleRules.along_cross pa pb z1
  obtain ⟨t, rfl⟩ := TriangleRules.along_cross qb qc z2
  have hs : s ≠ 0 := fun h => hp (by rw [h, zero_smul])
  have ht : t ≠ 0 := fun h => hq (by rw [h, zero_smul])
  rw [cosq_smul s t hs ht]
  unfold cosq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, n1, n2, div_mul_cancel₀ _ (by
    have : 0 < 1 - ⟪a, b⟫_ℝ ^ 2 := by linarith
    have : 0 < 1 - ⟪b, c⟫_ℝ ^ 2 := by linarith
    positivity)]
  have e : ⟪cross a b, cross b c⟫_ℝ = ⟪a, b⟫_ℝ * ⟪b, c⟫_ℝ - ⟪c, a⟫_ℝ * ⟪b, b⟫_ℝ := by
    simp only [inner_E, TriangleRules.cross0, TriangleRules.cross1, TriangleRules.cross2]; ring
  rw [e, nb]; ring

open StarBases Polygon SharedWinner PatternRule Mates in
/-- **Six rays, each orthogonal to the next**, those at distance two different. -/
theorem six {r0 r1 r2 r3 r4 r5 : E} (h0 : r0 ≠ 0) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h3 : r3 ≠ 0) (h4 : r4 ≠ 0) (h5 : r5 ≠ 0)
    (o0 : ⟪r0, r1⟫_ℝ = 0) (o1 : ⟪r1, r2⟫_ℝ = 0) (o2 : ⟪r2, r3⟫_ℝ = 0) (o3 : ⟪r3, r4⟫_ℝ = 0) (o4 : ⟪r4, r5⟫_ℝ = 0)
    (o5 : ⟪r5, r0⟫_ℝ = 0) (n1 : ∀ r : ℝ, r2 ≠ r • r0) (n2 : ∀ r : ℝ, r4 ≠ r • r2) (n3 : ∀ r : ℝ, r0 ≠ r • r4) :
    ∃ a b c : ℝ, a ^ 2 = cosq r0 r2 ∧ b ^ 2 = cosq r2 r4 ∧ c ^ 2 = cosq r4 r0 ∧
      Six a b c (cosq r5 r1) (cosq r1 r3) (cosq r3 r5) := by
  have u0 := inner_self_one (norm_un h0)
  have u2 := inner_self_one (norm_un h2)
  have u4 := inner_self_one (norm_un h4)
  have l1 := cosq_lt h0 h2 n1
  have l2 := cosq_lt h2 h4 n2
  have l3 := cosq_lt h4 h0 n3
  have ort : ∀ {a p : E}, ⟪a, p⟫_ℝ = 0 → ⟪un a, p⟫_ℝ = 0 := fun h => by rw [un, real_inner_smul_left, h, mul_zero]
  have cm : ∀ {a p : E}, ⟪a, p⟫_ℝ = 0 → ⟪p, a⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  rw [← cosq_un] at l1 l2 l3
  refine ⟨⟪un r0, un r2⟫_ℝ, ⟪un r2, un r4⟫_ℝ, ⟪un r4, un r0⟫_ℝ, cosq_un _ _, cosq_un _ _, cosq_un _ _,
    l1, l2, l3, ?_, ?_, ?_, cosq_le _ _, cosq_le _ _, cosq_le _ _⟩
  · exact angle u0 u2 u4 h1 h3 (ort o0) (ort (cm o1)) (ort o2) (ort (cm o3)) l1 l2
  · exact angle u2 u4 u0 h3 h5 (ort o2) (ort (cm o3)) (ort o4) (ort (cm o5)) l2 l3
  · have := angle u4 u0 u2 h5 h1 (ort o4) (ort (cm o5)) (ort o0) (ort (cm o1)) l3 l1
    rw [mul_comm (1 - _ ^ 2), this]; ring

/-! ### The losses in a graph

`r₀, …` are vertices, each joined to the next, those at distance two different.  The term at a vertex is
`Fd (blocker) (mate)`, for its two neighbours on the ring in either order. -/

lemma Fd_F (a b : E) : Fd a b = F (cosq a b) := rfl
lemma Fd_comm (a b : E) : Fd a b = Fd b a := by rw [Fd_F, Fd_F, cosq_comm]

section
variable {V : Type} {G : SimpleGraph V} {x : V → E} (hx : TriangleRules.IsEmbedding G x)
include hx

lemma five_g {r0 r1 r2 r3 r4 : V} (o0 : G.Adj r0 r1) (o1 : G.Adj r1 r2) (o2 : G.Adj r2 r3) (o3 : G.Adj r3 r4)
    (o4 : G.Adj r4 r0) (hne : r1 ≠ r4) : Five (cosq (x r1) (x r4)) (cosq (x r0) (x r2)) (cosq (x r1) (x r3))
      (cosq (x r2) (x r4)) (cosq (x r3) (x r0)) :=
  five (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero _) (hx.orth _ _ o0) (hx.orth _ _ o1)
    (hx.orth _ _ o2) (hx.orth _ _ o3) (hx.orth _ _ o4) (hx.not_parallel _ _ hne)

/-- Six rays: all six terms, and without the term at `r₀`. -/
lemma six_g {r0 r1 r2 r3 r4 r5 : V} (o0 : G.Adj r0 r1) (o1 : G.Adj r1 r2) (o2 : G.Adj r2 r3) (o3 : G.Adj r3 r4)
    (o4 : G.Adj r4 r5) (o5 : G.Adj r5 r0) (n1 : r0 ≠ r2) (n2 : r2 ≠ r4) (n3 : r4 ≠ r0) :
    530 / 1000 ≤ Fd (x r5) (x r1) + Fd (x r0) (x r2) + Fd (x r1) (x r3) + Fd (x r2) (x r4) + Fd (x r3) (x r5) +
      Fd (x r4) (x r0) ∧
    200 / 1000 ≤ Fd (x r0) (x r2) + Fd (x r1) (x r3) + Fd (x r2) (x r4) + Fd (x r3) (x r5) + Fd (x r4) (x r0) := by
  obtain ⟨a, b, c, ha, hb, hc, H⟩ := six (hx.ne_zero r0) (hx.ne_zero r1) (hx.ne_zero r2) (hx.ne_zero r3) (hx.ne_zero r4)
    (hx.ne_zero r5) (hx.orth _ _ o0) (hx.orth _ _ o1) (hx.orth _ _ o2) (hx.orth _ _ o3) (hx.orth _ _ o4) (hx.orth _ _ o5)
    (hx.not_parallel _ _ n1) (hx.not_parallel _ _ n2) (hx.not_parallel _ _ n3)
  have h1 := six_all H
  have h2 := six_five H
  rw [ha, hb, hc] at h1 h2
  simp only [Fd_F]
  constructor <;> linarith

end

end ThreeBowTies
