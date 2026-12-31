import TwelveEquality.Conditional
import TwelveEquality.Critical
import TwelveEquality.Search

/-!
# Main theorems (math-model 047b): twelve interior rays force Conway-Kochen or Peres

`E`: Euclidean 3-space.  `Interior ℝ e v`: no coordinate `⟨e i, v⟩` is zero.  `SignedPerm e e'`: the frame `e'` is `e`
with the axes permuted and some reversed.  `HasCopy x T e' L`: every ray of the list `L`, placed in the frame `e'`, is
up to a factor a ray `x v` with `v` in a base of `T`.

`Missing` (Search.lean) is the ONE hypothesis: the finite search for the octant sizes that are not proved.
-/

open scoped InnerProductSpace
open TriangleRules FrameForest TwelveInterior

namespace TwelveEquality

/-- **The theorem**, general form.  `T`: any list of bases among the vectors `x v`, with no colouring (one 1 in every
base of the list, no two 1s at a right angle).  `e`: any orthonormal frame; its axes need not belong to the system.
If every `x v` with three nonzero coordinates is a multiple of a member of `R`, and `R` has at most twelve members,
then the rays in the listed bases contain all 31 rays of Conway and Kochen or all 33 rays of Peres, after a signed
permutation of the axes, and every `x v` with three nonzero coordinates is a ray of this copy.  The axes and all other
rays of the copy on the planes are part of the conclusion; `x` may have more rays on the planes. -/
theorem main_copy (hM : Missing) {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T)
    (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) (R : Finset E) (hc : R.card ≤ 12)
    (hR : ∀ v, Interior ℝ e (x v) → ∃ r ∈ R, ∃ c : ℝ, x v = c • r) :
    ∃ e', SignedPerm e e' ∧ ∃ L, (L = ck31 ∨ L = peres33) ∧ HasCopy x T e' L ∧
      ∀ v, Interior ℝ e (x v) → ∃ z ∈ L, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e' z :=
  copy_of_search (search hM) hT hK he R hc hR

variable {V : Type} [Fintype V] {x : V → E}

open Classical in
/-- **The theorem for a Kochen-Specker system** with (at most) twelve rays off the three coordinate planes. -/
theorem main_system (hM : Missing) (hK : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e)
    (h12 : ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card ≤ 12) :
    ∃ e', SignedPerm e e' ∧ ∃ L, (L = ck31 ∨ L = peres33) ∧ HasCopy x ((orthGraph x).cliqueFinset 3) e' L ∧
      ∀ v, (∀ i, ⟪e i, x v⟫_ℝ ≠ 0) → ∃ z ∈ L, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e' z :=
  copy_system (search hM) hK he h12

open Classical in
/-- **The only ray-critical systems at equality**: if no ray can be left out, the system is exactly the one of Conway
and Kochen or the one of Peres. -/
theorem main_critical (hM : Missing) (hK : IsKS x) (hN : ∀ v, Needed (orthGraph x) v) {e : Fin 3 → E} (he : Orthonormal ℝ e)
    (h12 : ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card ≤ 12) :
    ∃ e', SignedPerm e e' ∧ ∃ L, (L = ck31 ∨ L = peres33) ∧ ∃ f : V ≃ Fin L.length,
      ∀ v, ∃ c : ℝ, c ≠ 0 ∧ x v = c • place e' L[f v] :=
  critical_system (search hM) hK hN he h12

open Classical in
/-- **At most 30 rays: at least thirteen interior rays in every frame.** -/
theorem main_thirteen (hM : Missing) (hK : IsKS x) (hn : Fintype.card V ≤ 30) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    13 ≤ ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card := thirteen_system (search hM) hK hn he

open Classical in
/-- `deg x + deg y + deg z ≤ n - 10` for a base, `n ≤ 30`. -/
theorem main_degree_base (hM : Missing) (hK : IsKS x) (hn : Fintype.card V ≤ 30) {b : Fin 3 → V} (hb : IsFrame (orthGraph x) b) :
    (orthGraph x).degree (b 0) + (orthGraph x).degree (b 1) + (orthGraph x).degree (b 2) + 10 ≤ Fintype.card V :=
  degree_base (search hM) hK hn hb

open Classical in
/-- `deg p + deg q + h ≤ n - 13` for `p ⟂ q` without a common neighbour, `n ≤ 30`; `h`: the number of further rays
in the plane of `p` and `q`. -/
theorem main_degree_pair (hM : Missing) (hK : IsKS x) (hn : Fintype.card V ≤ 30) {p q : V} (hpq : (orthGraph x).Adj p q)
    (hc : ¬∃ w, (orthGraph x).Adj p w ∧ (orthGraph x).Adj q w) :
    (orthGraph x).degree p + (orthGraph x).degree q +
      ({v | v ≠ p ∧ v ≠ q ∧ ∃ r s : ℝ, x v = r • x p + s • x q} : Finset V).card + 13 ≤ Fintype.card V :=
  degree_pair (search hM) hK hn hpq hc

open Classical in
/-- `Σ r(v) deg(v) ≤ (n - 10) |T|` for any set `T` of bases, `n ≤ 30`; `r(v)`: the number of bases in `T` with `v`. -/
theorem main_degree_sum (hM : Missing) (hK : IsKS x) (hn : Fintype.card V ≤ 30) (T : Finset (Finset V))
    (hT : T ⊆ (orthGraph x).cliqueFinset 3) :
    ∑ v, (T.filter fun t => v ∈ t).card * (orthGraph x).degree v + 10 * T.card ≤ Fintype.card V * T.card :=
  degree_sum (search hM) hK hn T hT

end TwelveEquality
