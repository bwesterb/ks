import TwelveThroughThirty.Edge

/-!
# Every uncolourable family of at most thirty rays has at least twelve bases (056x)

Hypotheses: the earlier computer-assisted results (`Earlier`) and the three searches of 056k, 056l, 056m.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwelveThroughThirty

open EndPrices

/-- **The theorem of 056x.** -/
theorem twelve_bases (H : Earlier) (h1 : PathSearch) (h2 : EdgeSearch) (h3 : ThreeSearch) : TwelveBases :=
  twelve_of H (noPath H.nine h1) (noEdge H.nine h2) (noThree H.eight h3)

/-- The same with all words: nonzero vectors on different lines, at most thirty, at most eleven bases; then there is a set of rays without two at a
right angle that meets every base. -/
theorem colouring (H : Earlier) (h1 : PathSearch) (h2 : EdgeSearch) (h3 : ThreeSearch) {V : Type} [Fintype V] (x : V → E) (h0 : ∀ v, x v ≠ 0)
    (hp : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (h30 : Fintype.card V ≤ 30) (h11 : (bases (orthGraph x)).card ≤ 11) :
    ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) ∧ ∀ t ∈ bases (orthGraph x), ∃ v ∈ t, v ∈ c := by
  by_contra hno
  push Not at hno
  have hx : IsKS x := by
    refine ⟨h0, hp, fun c hc => ?_⟩
    by_contra hu
    obtain ⟨t, ht, miss⟩ := hno c hc
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
    exact hu ⟨p, q, r, pq.1, pr.1, qr.1, pq.2, pr.2, qr.2, miss p (by simp), miss q (by simp), miss r (by simp)⟩
  have := twelve_bases H h1 h2 h3 x hx h30
  omega

end TwelveThroughThirty
