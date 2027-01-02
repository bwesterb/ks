import EdgeAdditions.Local

/-!
# The comparison estimate (math-model 077, sections 2 and 3): READ THIS
-/

open scoped InnerProductSpace
open Classical

namespace EdgeAdditions

open TriangleRules (E)
open Independent Polygon StarBases WeightedCircle

variable {V : Type} [Fintype V] {x : V → E} {K : Set V} {b c : V → E} {ψ : V → ℕ → ℝ} {σ : V → ℕ → V} {n : V → ℕ} {lab : V → ℕ → Bool} {w : V → ℕ}

omit [Fintype V] in
theorem gap_mem {v : V} {b c : E} {ψ : ℕ → ℝ} {σ : ℕ → V} {n : ℕ} (R : Ring x v b c ψ σ n) (i : ℕ) : 0 ≤ ψ (i + 1) - ψ i ∧ ψ (i + 1) - ψ i ≤ Real.pi := by
  have h1 := R.strict.monotone (show i ≤ i + 1 by omega)
  have h2 := R.strict.monotone (show i + 1 ≤ i + n by have := R.pos; omega)
  rw [R.turn] at h2
  exact ⟨by linarith, by linarith⟩

/-- **The comparison estimate.**  `K`: rays of weight one with the cyclic lists of their neighbours, every gap with a label (long: target 45 degrees, short: target 30
degrees).  `C`: comparisons of a long gap at one end of a right angle with a short gap at the other end; the gap next to the long one, across the right angle, is at least
seven degrees.  Then some independent set has weight at least the sum of 077f plus, for every comparison, 46 millionths minus a quarter of the charges of its two gaps. -/
theorem comparison_estimate (hx : BowTies.IsRays x) (R : Rings x K b c ψ σ n) (w1 : ∀ v ∈ K, w v = 1) (wp : ∀ v, 1 ≤ w v)
    (b' c' : V → E) (ψ' : V → ℕ → ℝ) (σ' : V → ℕ → V) (L : ∀ v, CircleList x w v (b' v) (c' v) (ψ' v) (σ' v))
    (C : Finset (Cmp V)) (hC : ∀ q ∈ C, Good K σ n lab q) (hO : ∀ q ∈ C, 7 * Real.pi / 180 ≤ other (ψ q.v) (n q.v) q.i q.ε) :
    ∃ S : Finset V, WeightedCircle.Indep x S ∧ ∑ v, ((w v : ℝ) - loss (ψ' v) (len x w v) (w v)) +
      ∑ q ∈ C, (0.000046 - (charge (gap ψ q.v q.i) (Real.pi / 4) + charge (gap ψ q.y q.j) (Real.pi / 6)) / 4) ≤ ∑ v ∈ S, (w v : ℝ) := by
  let T : Cmp V → ℝ := fun q => (charge (gap ψ q.v q.i) (Real.pi / 4) + charge (gap ψ q.y q.j) (Real.pi / 6)) / 4
  let P : Cmp V → ℝ × ℝ → Prop := fun q p => Adm p.1 p.2 ∧ p.1 ≤ gap ψ q.v q.i ∧ gap ψ q.y q.j ≤ p.2 ∧ p.1 ≤ 2 * gap ψ q.y q.j ∧ ∀ f₁ f₂ f₃ : E, Frame f₁ f₂ f₃ →
    0.000046 ≤ T q + sh (Region f₁ f₂ f₃ (Real.tan (p.1 / 2)) (Real.tan (p.2 / 2)) (Real.cos p.1 / Real.sin p.1) (1 / Real.sin p.2))
  let ang : Cmp V → ℝ × ℝ := fun q => if h : ∃ p, P q p then h.choose else (0, 0)
  have hang : ∀ q, (∃ p, P q p) → P q (ang q) := fun q h => by simp only [ang]; rw [dite_eq_left h]; exact h.choose_spec
  have dich : ∀ q ∈ C, 0.000046 ≤ T q ∨ ∃ p, P q p := by
    intro q hq
    have g1 := gap_mem (R.ring _ (hC q hq).v) q.i
    have g2 := gap_mem (R.ring _ (hC q hq).y) q.j
    rcases local_bound g1.1 g1.2 g2.1 g2.2 with h | ⟨α, β, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨(α, β), h⟩
  obtain ⟨S, iS, hS⟩ := winners_and_additions hx R w1 wp b' c' ψ' σ' L (C.filter fun q => ∃ p, P q p) (fun q hq => hC q (Finset.mem_filter.1 hq).1)
    (α := fun q => (ang q).1) (β := fun q => (ang q).2) fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      have h := hang q h2
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hO q h1⟩
  refine ⟨S, iS, le_trans (add_le_add le_rfl ?_) hS⟩
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun q hq => ?_
  split_ifs with h
  · have G := hC q hq
    have Cv := (R.ring _ G.v).corner q.i q.ε
    have Cy := (R.ring _ G.y).corner q.j q.δ
    rw [G.endv] at Cv
    rw [G.endy] at Cy
    have := (hang q h).2.2.2.2 _ _ _ (normals Cv Cy).2.2
    simp only [T] at this
    unfold adds; linarith
  · have := (dich q hq).resolve_right h
    simp only [T] at this; linarith

end EdgeAdditions
