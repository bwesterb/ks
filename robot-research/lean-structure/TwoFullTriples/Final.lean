import TwoFullTriples.Main
import TwoFullTriples.Repairs

/-!
# Two full triples and seven binary pairs always extend: final form (math-model 056am)

The only open hypothesis is `SearchEmpty 1` (`Statement.lean`): the outcome of the program `two_full.cpp`, a statement about finite graphs and numbers.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace TwoFullTriples

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

open Classical in
/-- **056am**, from the search: at most nine bases, at most two of them full, do not forbid `v` at one.  Any number of rays; the bases may share rays,
and bases through `v` are allowed. -/
theorem not_forces (hs : SearchEmpty 1) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9)
    (h2 : (F.filter (OneFullTriple.IsFull x v)).card ≤ 2) : ¬Forces x F v := not_forces_of hs lowPairs_one hx hF h9 h2

open Classical in
/-- **Corollary**, from the search: nine bases (or fewer) that forbid `v` at one contain at least three full ones. -/
theorem three_full (hs : SearchEmpty 1) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hf : Forces x F v) :
    3 ≤ (F.filter (OneFullTriple.IsFull x v)).card := three_full_of hs lowPairs_one hx hF h9 hf

open Classical in
/-- **Corollary**, from the search: bases that forbid `v` at one, with exactly two full ones, contain at least eight others that are not full and
miss `v`. -/
theorem eight_pairs (hs : SearchEmpty 1) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hf : Forces x F v)
    (h2 : (F.filter (OneFullTriple.IsFull x v)).card = 2) : 8 ≤ (F.filter fun t => ¬OneFullTriple.IsFull x v t ∧ v ∉ t).card :=
  eight_pairs_of hs lowPairs_one hx hF hf h2

/-- **The theorem of 056am in the words of the text**, from the search.  A ray `v` of ℝ³ and a list of at most nine orthogonal triples (they may share
rays or coincide), of which at most two consist entirely of rays distinct from `v` and not orthogonal to `v`.  Then there is a colouring of all rays of
ℝ³, no two orthogonal rays selected, in which `v` is selected and exactly one ray of every listed triple is. -/
theorem two_full_triples (hs : SearchEmpty 1) {v : E} (hv : v ≠ 0) {n : ℕ} (hn : n ≤ 9) (b : Fin n → Fin 3 → E) (hb : ∀ i, TenRequired.IsBase (b i))
    (h2 : {i | ∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v}.ncard ≤ 2) :
    ∃ c : E → Prop, TenRequired.IsColouring c ∧ c v ∧ ∀ i, ∃! k, c (b i k) := two_full_triples_of hs lowPairs_one hv hn b hb h2

end TwoFullTriples
