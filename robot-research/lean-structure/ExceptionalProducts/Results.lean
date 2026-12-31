import ExceptionalProducts.Params
import ExceptionalProducts.Placements
import ExceptionalProducts.CosField
import ExceptionalProducts.CKStiff
import ExceptionalProducts.Matrix
/-!
# The statements of math-model 050b for a system of minimum cardinality

Proved elsewhere and used as they are: `relation_or_ck`, `relation_xor_ck`, `quantitative` (4), `certificate`, `homog_const`, `rank_mat`, `ratio_powers` (2),
`common_denominator`, `placement_unique`, `at_most_two`, `finite_oneValue`, `no_motion`, `exc_mem_cosField`, `cosField_eq`.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type} [Fintype V] {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-- A minimum of at most 30 rays, every frame: relation (1), `k ≥ 1`, multiplicative rank `≤ 2k`, transcendence degree `≤ k - 1`. -/
theorem minimum_30 (h : IsSmallestKS x) (h30 : Fintype.card V ≤ 30) :
    Relation (Exc b x) ∧ 1 ≤ (Exc b x).ncard ∧ multRank b x ≤ 2 * (Exc b x).ncard ∧
      Algebra.trdeg ℚ (CosineField.coordField x b) < (Exc b x).ncard := by
  have r := relation_30 b h.ks h30
  have S := stiff_of_smallest h
  exact ⟨r, r.pos, multRank_le b S r, trdeg_coordField b S r⟩

/-- A multiplicative rank `r` needs at least `⌈r/2⌉` exceptional values. -/
theorem rank_needs (h : IsSmallestKS x) (h30 : Fintype.card V ≤ 30) : (multRank b x + 1) / 2 ≤ (Exc b x).ncard := by
  have := (minimum_30 b h h30).2.2.1; omega

/-- Actual basis, `k = 1`, connected interior graph with an odd closed walk: the field of squared cosines is `ℚ(a)` with `a` algebraic. -/
theorem field_of_one (h : IsSmallestKS x) (h30 : Fintype.card V ≤ 30) (hb : ActualBasis b x) (hc : (interiorGraph b x).Preconnected)
    {c : {v // Interior b (x v)}} (p : (interiorGraph b x).Walk c c) (odd : Odd p.length) {a : ℝ} (ha : Exc b x = {a}) :
    CosineField.cosField x = Subfield.closure {a} ∧ IsAlgebraic ℚ a := by
  have r := relation_30 b h.ks h30
  refine ⟨by rw [cosField_eq b h.ks h.needed hb hc p odd, ha]; rfl, ?_⟩
  rw [ha] at r
  have d := not_algInd (A := {a}) (fun c hc => by
    have := exc_range b (ha ▸ hc : c ∈ Exc b x); exact ⟨this.1, by linarith⟩) r
  by_contra t
  exact d ((algebraicIndependent_unique_type_iff (ι := ({a} : Set ℝ))).2 t)

/-- **Conway-Kochen in any frame**: all splits are 1/2, or relation (1) holds and the bounds of section 4 with it. -/
theorem ck_every_frame (b₀ : OrthonormalBasis (Fin 3) ℝ E) (hk : IsKS (ckRays b₀)) : Exc b (ckRays b₀) = ∅ ∨
    (Relation (Exc b (ckRays b₀)) ∧ multRank b (ckRays b₀) ≤ 2 * (Exc b (ckRays b₀)).ncard ∧
      Algebra.trdeg ℚ (CosineField.coordField (ckRays b₀) b) < (Exc b (ckRays b₀)).ncard) := by
  rcases relation_or_ck b hk (by simp) with r | ⟨h, h'⟩
  · exact .inr ⟨r, multRank_le b (ck_stiff b₀) r, trdeg_coordField b (ck_stiff b₀) r⟩
  · exact .inl (ck_no_exc b h h')

end ExceptionalProducts
