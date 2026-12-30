import StrictOrder.General
import StrictOrder.Eleven
import StrictOrder.Order25
import StrictOrder.Order26
import StrictOrder.Order27
import StrictOrder.Others

/-!
# Main theorems

Part 1 (`Order.lean`): `matesSum`, `crossSum`, `arrowLt`, `noCycle`, `mateUnique` (statements in
`Statement.lean`), for ℝ and ℂ; the lists of graphs below.
Part 2 (`Touched.lean`): `forcingUp`, `touchedNeverForce`.
Part 3 (`One.lean`): `oneUntouched`.   General forms: `General.lean`.
-/

open TriangleRules ThreeSquares

namespace StrictOrder

/-- For ℝ³ and the definition of `lean-rules`: a closed walk of arrows excludes an embedding. -/
theorem noCycle_real {V : Type} (G : SimpleGraph V) (v u : V)
    (h : Relation.TransGen (Arrow G v) u u) : ¬∃ x : V → E, IsEmbedding G x := by
  have := noCycle ℝ (F := E) G v u (by simp) h
  simpa only [embeds_iff] using this

/-- 227 of the 232 graphs of `experiments/interval-test/eleven.g6` (11 bases, 29 rays): not embeddable in
ℝ³, nor in ℂ³. -/
theorem eleven : (Eleven.certs.map Cert.graph).length = 227 ∧
    ∀ s ∈ Eleven.certs.map Cert.graph, NotEmbeddable s ∧ NotEmbeddableOver ℂ s :=
  ⟨by rw [List.length_map]; exact Eleven.ok.1, all_sound Eleven.ok.2⟩

/-- 30 of the 31 candidates of order 25. -/
theorem order25 : (Order25.certs.map Cert.graph).length = 30 ∧
    ∀ s ∈ Order25.certs.map Cert.graph, NotEmbeddable s ∧ NotEmbeddableOver ℂ s :=
  ⟨by rw [List.length_map]; exact Order25.ok.1, all_sound Order25.ok.2⟩

/-- 196 of the 1067 candidates of order 26. -/
theorem order26 : (Order26.certs.map Cert.graph).length = 196 ∧
    ∀ s ∈ Order26.certs.map Cert.graph, NotEmbeddable s ∧ NotEmbeddableOver ℂ s :=
  ⟨by rw [List.length_map]; exact Order26.ok.1, all_sound Order26.ok.2⟩

/-- 32 of the 524 candidates of order 27. -/
theorem order27 : (Order27.certs.map Cert.graph).length = 32 ∧
    ∀ s ∈ Order27.certs.map Cert.graph, NotEmbeddable s ∧ NotEmbeddableOver ℂ s :=
  ⟨by rw [List.length_map]; exact Order27.ok.1, all_sound Order27.ok.2⟩

/-- 36 more: 17 of `angle-passes.g6`, 10 of `built.g6`, 4 of `cap-passes.g6`, 5 of `order28-linear.g6`. -/
theorem others : (Others.certs.map Cert.graph).length = 36 ∧
    ∀ s ∈ Others.certs.map Cert.graph, NotEmbeddable s ∧ NotEmbeddableOver ℂ s :=
  ⟨by rw [List.length_map]; exact Others.ok.1, all_sound Others.ok.2⟩

end StrictOrder
