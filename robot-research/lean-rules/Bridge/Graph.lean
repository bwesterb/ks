import Smallest.System
import Tight.Main

/-!
# Bridge from the graphs of check-L1 (`Ring.Graph`: vertices `0..n-1`, list of edges, vectors
`Fin 3 → ℝ`) to the graphs of check-V2 / V19 (`SimpleGraph V`, vectors in `EuclideanSpace`)   (Y4)

* `embeddable_of_map`: a `Ring.Graph` whose vertices are mapped injectively to rays, edges to
  orthogonal pairs, is `Ring.Embeddable`.  So the ring test passes on it.
* `rule1'`: rule 1' for `SimpleGraph`s, from `Ring.rule_one_prime`.
-/

open scoped InnerProductSpace
open Classical Matrix

namespace TriangleRules

variable {V : Type}

/-- Coordinates of a vector. -/
def coords (v : E) : Ring.V := fun k => v k

theorem coords_dot (v w : E) : coords v ⬝ᵥ coords w = ⟪v, w⟫_ℝ := by
  simp [coords, dotProduct, Fin.sum_univ_three, PiLp.inner_apply, mul_comm]

theorem coords_eq_zero {v : E} (h : coords v = 0) : v = 0 := by
  ext k; exact congrFun h k

theorem coords_smul {v w : E} {t : ℝ} (h : coords w = t • coords v) : w = t • v := by
  ext k; exact congrFun h k

/-- **Embeddable in the sense of check-L1.**  `H` a graph on `0..n-1` with a list of edges,
`g` a map of its vertices to different rays that are nonzero and pairwise not parallel, every
edge of `H` going to an orthogonal pair.  Then `H` is embedded by the coordinates. -/
theorem isEmbedding_of_map {x : V → E} (hz : ∀ v, x v ≠ 0)
    (hp : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (H : Ring.Graph) (g : ℕ → V)
    (hg : ∀ i < H.n, ∀ j < H.n, g i = g j → i = j)
    (he : ∀ e ∈ H.edges, ⟪x (g e.1), x (g e.2)⟫_ℝ = 0) :
    Ring.IsEmbedding H (fun i => coords (x (g i))) :=
  ⟨fun i _ h => hz _ (coords_eq_zero h),
   fun i hi j hj hij t h => hp (g i) (g j) (fun e => hij (hg i hi j hj e)) t (coords_smul h),
   fun e h => by rw [coords_dot]; exact he e h⟩

end TriangleRules
