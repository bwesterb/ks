import FrameForest.Eleven
import FrameForest.Test
import Smallest.System

/-!
# Main theorems (math-model 033 and 033b)

`E`: Euclidean 3-space.  `orthGraph x`: the graph of all right angles between the rays `x v`.  A base
is a triangle of this graph.  `b 0, b 1, b 2` is a base, used as coordinate axes.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace FrameForest

variable {V : Type} {x : V → E} {b : Fin 3 → V}

/-- **1. The forest** (033).  Different rays in space, any base as axes.  Join two rays without a zero
coordinate if they form a base with a ray of the system that has a zero coordinate.  This graph has no
cycle.  Nothing is assumed about colourings, and `V` may be infinite. -/
theorem main_forest (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) :
    (sideEdges (orthGraph x) b).IsAcyclic := forest_real hx hb

/-- **1'. The forest, general form**: `ℝ` or `ℂ`, any inner product space, any finite orthonormal family
of at least three axes (it need not span), edges as in `Flip`. -/
theorem main_forest_general {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {ι W : Type*} [Fintype ι] {e : ι → H} (he : Orthonormal 𝕜 e)
    (h3 : 3 ≤ Fintype.card ι) (y : W → H) (hy : ∀ v w, v ≠ w → ∀ r : 𝕜, y w ≠ r • y v) :
    (sideGraph 𝕜 e y).IsAcyclic := forest he h3 y hy

/-- **1''. The forest in complex 3-space**, with the third ray of the base explicit. -/
theorem main_forest_complex {W : Type*} {e : Fin 3 → EuclideanSpace ℂ (Fin 3)} (he : Orthonormal ℂ e)
    (y : W → EuclideanSpace ℂ (Fin 3)) (hy : ∀ v w, v ≠ w → ∀ r : ℂ, y w ≠ r • y v)
    (G : SimpleGraph W) (hG : ∀ v w, G.Adj v w → ∃ i, Side ℂ e i (y v) (y w)) : G.IsAcyclic :=
  (forest he (by simp) y hy).anti fun v w h => by
    obtain ⟨i, hi⟩ := hG v w h
    exact ⟨h.ne, Or.inl ⟨i, (side_iff_flip (by simp) he).1 hi⟩⟩

variable [Fintype V]

/-- **2a. Reconstruction** (033): in a system whose rays are all needed, a ray `h` with a zero
coordinate that is no axis is the only common perpendicular of one axis and an interior ray. -/
theorem main_reconstruct (hx : BowTies.IsRays x) (hc : Critical (orthGraph x))
    (hb : IsFrame (orthGraph x) b) {h : V} (h0 : ¬∀ i, ⟪x (b i), x h⟫_ℝ ≠ 0) (ha : ∀ i, h ≠ b i) :
    ∃ i v, (∀ j, ⟪x (b j), x v⟫_ℝ ≠ 0) ∧ ⟪x h, x (b i)⟫_ℝ = 0 ∧ ⟪x h, x v⟫_ℝ = 0 ∧
      ∀ g, (orthGraph x).Adj g (b i) → (orthGraph x).Adj g v → g = h := by
  obtain ⟨i, v, h1, h2, h3, -, h4⟩ := reconstruct hb (noSquare hx) hc.three_le_degree
    (fun q => h0 ((inner_iff hb).1 q)) ha
  exact ⟨i, v, (inner_iff hb).1 h1, h2.2, h3.2, h4⟩

/-- **2b. The counts** (033) for any finite set of different rays: `r = n + 3 - ∑ (2 k + m)`,
`b = T + 2 - ∑ k` over the three axes, and `r - b = n - 2 - T - D(B)`. -/
theorem main_counts (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) :
    (inner (orthGraph x) b).card + ∑ i, (2 * k (orthGraph x) (b i) + m (orthGraph x) (b i)) =
        Fintype.card V + 3 ∧
    (residual (orthGraph x) b).card + ∑ i, k (orthGraph x) (b i) = (bases (orthGraph x)).card + 2 ∧
    (inner (orthGraph x) b).card + 2 + (bases (orthGraph x)).card +
        D (orthGraph x) (Finset.univ.image b) = Fintype.card V + (residual (orthGraph x) b).card := by
  refine ⟨?_, card_residual hb (noSquare hx), peel_identity hb (noSquare hx)⟩
  rw [← card_inner hb (noSquare hx)]
  simp only [degree_eq (noSquare hx)]

/-- **2c. Peeling** (033): if no set of bases outside `I` is stuck, then `n - 2 - T - D(B) + |I|` interior
rays and the axes give everything. -/
theorem main_peeling (hx : BowTies.IsRays x) (hc : Critical (orthGraph x))
    (hb : IsFrame (orthGraph x) b) (I : Finset (Finset V)) (hI : I ⊆ residual (orthGraph x) b)
    (hs : ∀ C ⊆ residual (orthGraph x) b \ I, ¬Stuck (orthGraph x) b C) :
    ∃ S : Finset V, (∀ v ∈ S, ∀ i, ⟪x (b i), x v⟫_ℝ ≠ 0) ∧
      S.card + 2 + (bases (orthGraph x)).card + D (orthGraph x) (Finset.univ.image b) =
        Fintype.card V + I.card ∧ ∀ v, Gen (orthGraph x) (Set.range b ∪ S) v := by
  obtain ⟨S, h1, h2, h3⟩ := starting_rays hb (noSquare hx) hc.three_le_degree I hI hs
  exact ⟨S, fun v hv => (inner_iff hb).1 (h1 v hv), h2, h3⟩

/-- **3. The exact colouring test** (033), both directions; the rays need not be needed. -/
theorem main_test (hx : BowTies.IsRays x) (hb : IsFrame (orthGraph x) b) (j : Fin 3) (S : Set V)
    (hS : ∀ v ∈ S, Inner (orthGraph x) b v) :
    (∃ c, IsColouring (orthGraph x) c ∧ b j ∈ c ∧ ∀ v, Inner (orthGraph x) b v → (v ∈ c ↔ v ∈ S)) ↔
      Passes (orthGraph x) b j S := test_exact hb (noSquare hx) j S hS

/-- **4a. Inequality (1)** (033b): `65 ≤ ∑ D(B) + 2 (W - w)`, for any number of bases; `d` = number of
shared rays of a base, `2 (W - w) = ∑ d (d - 2)`. -/
theorem main_inequality (hx : IsKS x) (hc : ∀ q, Needed (orthGraph x) q)
    (hF : ∀ v, k (orthGraph x) v ≤ 2) :
    65 ≤ ∑ t ∈ bases (orthGraph x), ((D (orthGraph x) t : ℤ) +
      (({v ∈ t | k (orthGraph x) v = 2}.card : ℤ) * ({v ∈ t | k (orthGraph x) v = 2}.card - 2))) := by
  have h : Sys x := ⟨⟨hx.ne_zero, hx.not_parallel⟩, ⟨hx.uncol, hc⟩, hF⟩
  refine h.sixty_five.trans_eq ?_
  rw [← Finset.sum_add_distrib, ← sum_bases]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [degree_H h.rays h.flat]
  have : FlatBudget.sharedIn (bases (orthGraph x)) t.1 = {v ∈ t.1 | k (orthGraph x) v = 2} := by
    refine Finset.filter_congr fun v _ => ?_
    have a : NoFourfold.Shared (bases (orthGraph x)) v ↔ 2 ≤ k (orthGraph x) v := FlatBudget.shared_iff
    have := hF v
    rw [a]; omega
  rw [this]; ring

/-- **4b. Few starting rays** (033b).  `x` a Kochen-Specker system in space, every ray needed, every ray
in at most two bases, 29 or 30 rays, 11, 12 or 13 bases.  There are a base `a, b, c` and a set `S` of at
most `n - 20` rays, none at a right angle to `a`, `b` or `c`, such that every ray is obtained from `a, b, c`
and `S` by repeatedly taking the common perpendicular of two different rays. -/
theorem main_few (hx : IsKS x) (hc : ∀ q, Needed (orthGraph x) q) (hF : ∀ v, k (orthGraph x) v ≤ 2)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30)
    (hT : (bases (orthGraph x)).card = 11 ∨ (bases (orthGraph x)).card = 12 ∨
      (bases (orthGraph x)).card = 13) :
    ∃ a b c : V, ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0 ∧ ∃ S : Finset V,
      S.card + 20 ≤ Fintype.card V ∧
      (∀ v ∈ S, ⟪x a, x v⟫_ℝ ≠ 0 ∧ ⟪x b, x v⟫_ℝ ≠ 0 ∧ ⟪x c, x v⟫_ℝ ≠ 0) ∧
      ∀ v, Gen (orthGraph x) ({a, b, c} ∪ S) v := by
  obtain ⟨b, hb, S, h1, h2, h3⟩ := few_frame ⟨hx.ne_zero, hx.not_parallel⟩ ⟨hx.uncol, hc⟩ hF hn hT
  refine ⟨b 0, b 1, b 2, (hb _ _ (by decide)).2, (hb _ _ (by decide)).2, (hb _ _ (by decide)).2, S, h2,
    fun v hv => ?_, fun v => ?_⟩
  · have := (inner_iff hb).1 (h1 v hv); exact ⟨this 0, this 1, this 2⟩
  · have e : Set.range b = {b 0, b 1, b 2} := by
      ext v; simp [Fin.exists_fin_succ, eq_comm]
    rw [← e]; exact h3 v

/-- **4b for a smallest system**: every ray is then needed. -/
theorem main_few_smallest (hx : IsSmallestKS x) (hF : ∀ v, k (orthGraph x) v ≤ 2)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30)
    (hT : (bases (orthGraph x)).card = 11 ∨ (bases (orthGraph x)).card = 12 ∨
      (bases (orthGraph x)).card = 13) :
    ∃ a b c : V, ⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0 ∧ ∃ S : Finset V,
      S.card + 20 ≤ Fintype.card V ∧
      (∀ v ∈ S, ⟪x a, x v⟫_ℝ ≠ 0 ∧ ⟪x b, x v⟫_ℝ ≠ 0 ∧ ⟪x c, x v⟫_ℝ ≠ 0) ∧
      ∀ v, Gen (orthGraph x) ({a, b, c} ∪ S) v := main_few hx.ks hx.needed hF hn hT

end FrameForest
