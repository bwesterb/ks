import TwoAxes.Odd

/-! # Heights from products on edges: explicit formulas and their degrees (049g, section 3)

`g p q`, on the edges of a graph, are polynomials in `T` over `K` of degree at most `k p + k q`.  At `T₀` there are heights `H`
with `H p * H q = g p q`.  The text compares alternating products along even closed walks.  Here every vertex `p` gets one formula
`H p = N p / L p * H r` or `H p = N p / (L p * H r)`, `r` a vertex of a triangle, from a path to `r`; an edge `p`-`q` then gives
one polynomial that vanishes at `T₀`.  If `T₀` satisfies no equation of that degree, the same formulas give heights at every `T`. -/

open Polynomial

namespace TwoAxes

variable {W : Type*} {G : SimpleGraph W} {K : Subfield ℝ}

theorem sub_deg {f g : K[X]} {B : ℕ} (hf : f.natDegree ≤ B) (hg : g.natDegree ≤ B) : (f - g).natDegree ≤ B :=
  (natDegree_sub_le f g).trans (max_le hf hg)

/-- `Chain G k r p n`: a walk from `p` to `r`; `n` is the sum of `k` over its vertices except the last, `r`. -/
inductive Chain (G : SimpleGraph W) (k : W → ℕ) (r : W) : W → ℕ → Prop
  | root : Chain G k r r 0
  | step {p q : W} {n : ℕ} : Chain G k r p n → G.Adj q p → Chain G k r q (n + k q)

/-- On a path no vertex is counted twice. -/
theorem chain_of_path {k : W → ℕ} [DecidableEq W] {p r : W} (w : G.Walk p r) (hw : w.IsPath) :
    ∃ n, Chain G k r p n ∧ ∀ S : Finset W, (∀ q ∈ w.support, q ∈ S) → n + k r ≤ ∑ q ∈ S, k q := by
  induction w with
  | nil => exact ⟨0, .root, fun S hS => by rw [zero_add]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hS _ (by simp))⟩
  | @cons p q r e w ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    obtain ⟨n, hn, le⟩ := ih hw.1
    refine ⟨n + k p, .step hn e, fun S hS => ?_⟩
    have pS : p ∈ S := hS p (by simp)
    have := le (S.erase p) fun q' hq' => Finset.mem_erase.2 ⟨fun h => hw.2 (h ▸ hq'), hS q' (by simp [hq'])⟩
    rw [← Finset.add_sum_erase S k pS]; omega

/-- The formula for the height of `p` in terms of the height of `r`, with its degrees. -/
theorem chain_formula {k : W → ℕ} {g : W → W → K[X]} (dg : ∀ p q, G.Adj p q → (g p q).natDegree ≤ k p + k q) {T₀ : ℝ} {H : W → ℝ}
    (H0 : ∀ p, H p ≠ 0) (hH : ∀ p q, G.Adj p q → H p * H q = aeval T₀ (g p q)) {r p : W} {n : ℕ} (hc : Chain G k r p n) :
    ∃ (ε : Bool) (N L : K[X]), (∀ T : ℝ, (∀ p q, G.Adj p q → aeval T (g p q) ≠ 0) → aeval T N ≠ 0 ∧ aeval T L ≠ 0) ∧
      (ε = true → H p * aeval T₀ L = aeval T₀ N * H r ∧ N.natDegree ≤ n ∧ L.natDegree + k p ≤ n + k r) ∧
      (ε = false → H p * H r * aeval T₀ L = aeval T₀ N ∧ N.natDegree ≤ n + k r ∧ L.natDegree + k p ≤ n) := by
  induction hc with
  | root => exact ⟨true, 1, 1, fun T _ => by simp, fun _ => by simp, fun h => by cases h⟩
  | @step p q n hc e ih =>
    obtain ⟨ε, N, L, nz, h1, h2⟩ := ih
    have eq := hH q p e
    have hp := H0 p
    have dgL : (g q p * L).natDegree ≤ k q + k p + L.natDegree := natDegree_mul_le_of_le (dg q p e) le_rfl
    refine ⟨!ε, g q p * L, N, fun T hT => ⟨by rw [map_mul]; exact mul_ne_zero (hT q p e) (nz T hT).2, (nz T hT).1⟩, fun hε => ?_,
      fun hε => ?_⟩
    · obtain ⟨e2, a, b⟩ := h2 (by simpa using hε)
      refine ⟨?_, by omega, by omega⟩
      rw [map_mul, ← eq, ← e2]; ring
    · obtain ⟨e1, a, b⟩ := h1 (by simpa using hε)
      refine ⟨?_, by omega, by omega⟩
      rw [map_mul, ← eq]; linear_combination -H q * e1

/-- **If `T₀` is a root of no nonzero polynomial over `K` of degree at most `B`, heights exist at every `T`** at which no product is
0 and the triangles have the right sign. -/
theorem heights_everywhere {k : W → ℕ} {g : W → W → K[X]} (dg : ∀ p q, G.Adj p q → (g p q).natDegree ≤ k p + k q) {T₀ : ℝ}
    {H : W → ℝ} (H0 : ∀ p, H p ≠ 0) (hH : ∀ p q, G.Adj p q → H p * H q = aeval T₀ (g p q))
    {r u w : W → W} (tri : ∀ p, G.Adj (r p) (u p) ∧ G.Adj (r p) (w p) ∧ G.Adj (u p) (w p)) (ku : ∀ p, k (u p) = 0)
    (kw : ∀ p, k (w p) = 0) (same : ∀ p q, G.Adj p q → r p = r q ∧ u p = u q ∧ w p = w q)
    {β : W → ℕ} (hβ : ∀ p, ∃ n ≤ β p, Chain G k (r p) p n) {B : ℕ} (hB : ∀ p q, G.Adj p q → β p + β q + 2 * k (r p) ≤ B)
    (no : ∀ f : K[X], f.natDegree ≤ B → aeval T₀ f = 0 → f = 0) (T : ℝ) (nz : ∀ p q, G.Adj p q → aeval T (g p q) ≠ 0)
    (pos : ∀ p q s, G.Adj p q → G.Adj p s → G.Adj q s → 0 < aeval T (g p q) * aeval T (g p s) * aeval T (g q s)) :
    ∃ h : W → ℝ, ∀ p q, G.Adj p q → h p * h q = aeval T (g p q) := by
  have ex : ∀ p, ∃ (ε : Bool) (N L : K[X]), (aeval T N ≠ 0 ∧ aeval T L ≠ 0) ∧
      (ε = true → H p * aeval T₀ L = aeval T₀ N * H (r p) ∧ N.natDegree ≤ β p ∧ L.natDegree + k p ≤ β p + k (r p)) ∧
      (ε = false → H p * H (r p) * aeval T₀ L = aeval T₀ N ∧ N.natDegree ≤ β p + k (r p) ∧ L.natDegree + k p ≤ β p) := fun p => by
    obtain ⟨n, hn, hc⟩ := hβ p
    obtain ⟨ε, N, L, h0, h1, h2⟩ := chain_formula dg H0 hH hc
    exact ⟨ε, N, L, h0 T nz, fun e => ⟨(h1 e).1, by have := (h1 e).2; omega, by have := (h1 e).2; omega⟩,
      fun e => ⟨(h2 e).1, by have := (h2 e).2; omega, by have := (h2 e).2; omega⟩⟩
  choose ε N L n0 h1 h2 using ex
  -- the height of the root
  let R : W → ℝ := fun p => aeval T (g (r p) (u p)) * aeval T (g (r p) (w p)) / aeval T (g (u p) (w p))
  have Rpos : ∀ p, 0 < R p := fun p => by
    obtain ⟨a, b, c⟩ := tri p
    have := pos _ _ _ a b c
    have n := nz _ _ c
    have e : R p = aeval T (g (r p) (u p)) * aeval T (g (r p) (w p)) * aeval T (g (u p) (w p)) / aeval T (g (u p) (w p)) ^ 2 := by
      simp only [R]; field_simp
    rw [e]; positivity
  let ρ : W → ℝ := fun p => √(R p)
  have ρ0 : ∀ p, ρ p ≠ 0 := fun p => (Real.sqrt_pos.2 (Rpos p)).ne'
  have ρ2 : ∀ p, ρ p ^ 2 * aeval T (g (u p) (w p)) = aeval T (g (r p) (u p)) * aeval T (g (r p) (w p)) := fun p => by
    have n := nz _ _ (tri p).2.2
    simp only [ρ]; rw [Real.sq_sqrt (Rpos p).le]; simp only [R]; field_simp
  refine ⟨fun p => if ε p = true then aeval T (N p) / aeval T (L p) * ρ p else aeval T (N p) / (aeval T (L p) * ρ p), fun p q e => ?_⟩
  obtain ⟨sr, su, sw⟩ := same p q e
  have ρs : ρ q = ρ p := by simp only [ρ, R]; rw [sr, su, sw]
  obtain ⟨t1, t2, t3⟩ := tri p
  have bB := hB p q e
  have d0 := dg p q e
  have d1 : (g (r p) (u p)).natDegree ≤ k (r p) := by have := dg _ _ t1; rwa [ku, add_zero] at this
  have d2 : (g (r p) (w p)).natDegree ≤ k (r p) := by have := dg _ _ t2; rwa [kw, add_zero] at this
  have d3 : (g (u p) (w p)).natDegree ≤ 0 := by have := dg _ _ t3; rwa [ku, kw, add_zero] at this
  have e0 := hH p q e
  have hr2 : H (r p) ^ 2 * aeval T₀ (g (u p) (w p)) = aeval T₀ (g (r p) (u p)) * aeval T₀ (g (r p) (w p)) := by
    rw [← hH _ _ t1, ← hH _ _ t2, ← hH _ _ t3]; ring
  obtain ⟨p1, p2⟩ := n0 p
  obtain ⟨q1, q2⟩ := n0 q
  have r2 := ρ2 p
  have r0 := ρ0 p
  have n3 := nz _ _ t3
  have mul := fun {a b : K[X]} {i j : ℕ} (h : a.natDegree ≤ i) (h' : b.natDegree ≤ j) => natDegree_mul_le_of_le h h'
  rcases hp : ε p with - | - <;> rcases hq : ε q with - | - <;> simp only [hp, hq, Bool.false_eq_true, ite_true, ite_false, ρs]
  · -- both odd
    obtain ⟨a1, a2, a3⟩ := h2 p hp
    obtain ⟨b1, b2, b3⟩ := h2 q hq
    rw [← sr] at b1 b2
    have f0 := no (N p * N q * g (u p) (w p) - g p q * (L p * L q * (g (r p) (u p) * g (r p) (w p))))
      (sub_deg ((mul (mul a2 b2) d3).trans (by omega))
        ((mul d0 (mul (mul le_rfl le_rfl) (mul d1 d2))).trans (by omega))) (by
        simp only [map_sub, map_mul]; rw [← a1, ← b1, ← e0, ← hr2]; ring)
    have f1 := congrArg (aeval T) f0
    simp only [map_sub, map_mul, map_zero] at f1
    rw [← r2] at f1
    field_simp
    apply mul_right_cancel₀ n3
    linear_combination f1
  · obtain ⟨a1, a2, a3⟩ := h2 p hp
    obtain ⟨b1, b2, b3⟩ := h1 q hq
    rw [← sr] at b1 b3
    have hr0 := H0 (r p)
    have f0 := no (N p * N q - g p q * (L p * L q)) (sub_deg ((mul a2 b2).trans (by omega))
        ((mul d0 (mul le_rfl le_rfl)).trans (by omega))) (by
        simp only [map_sub, map_mul]; rw [← a1, ← e0]; linear_combination -H p * aeval T₀ (L p) * b1)
    have f1 := congrArg (aeval T) f0
    simp only [map_sub, map_mul, map_zero] at f1
    field_simp
    linear_combination f1
  · obtain ⟨a1, a2, a3⟩ := h1 p hp
    obtain ⟨b1, b2, b3⟩ := h2 q hq
    rw [← sr] at b1 b2
    have f0 := no (N p * N q - g p q * (L p * L q)) (sub_deg ((mul a2 b2).trans (by omega))
        ((mul d0 (mul le_rfl le_rfl)).trans (by omega))) (by
        simp only [map_sub, map_mul]; rw [← b1, ← e0]; linear_combination -H q * aeval T₀ (L q) * a1)
    have f1 := congrArg (aeval T) f0
    simp only [map_sub, map_mul, map_zero] at f1
    field_simp
    linear_combination f1
  · -- both even
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    obtain ⟨b1, b2, b3⟩ := h1 q hq
    rw [← sr] at b1 b3
    have f0 := no (N p * N q * (g (r p) (u p) * g (r p) (w p)) - g p q * (L p * L q * g (u p) (w p)))
      (sub_deg ((mul (mul a2 b2) (mul d1 d2)).trans (by omega))
        ((mul d0 (mul (mul le_rfl le_rfl) d3)).trans (by omega))) (by
        simp only [map_sub, map_mul]; rw [← hr2, ← e0]
        linear_combination -(aeval T₀ (N q) * H (r p) * aeval T₀ (g (u p) (w p))) * a1 -
          H p * aeval T₀ (L p) * aeval T₀ (g (u p) (w p)) * b1)
    have f1 := congrArg (aeval T) f0
    simp only [map_sub, map_mul, map_zero] at f1
    rw [← r2] at f1
    field_simp
    apply mul_right_cancel₀ n3
    linear_combination f1

end TwoAxes
