import OddTransversal.Hubs
import OddTransversal.Main1

/-!
# Sections 2 and 3 of 070a: main theorems

`F = cosField x`, `L = partField x S`.  Nothing is assumed beyond the text.  "At most one root" is `OneRoot L F`: `F = L(s)` with `s² ∈ L`; in degrees: `[F : L]` is 1 or 2.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField SignField SevenPairs

namespace OddTransversal

variable {V : Type} {x : V → E} {S A : Set V}

/-! ### Section 2: any set with a perpendicular pair -/

/-- **A perpendicular pair leaves at most one sign root.**  `S` any set of nonzero vectors, finite or not, two of them at a right angle.  There is a field `K = L(s)`, `s² ∈ L`, of degree at
most two over `L`, such that all rays of `S` have coordinates in `K` in a common orthogonal frame whose squared lengths are in `K`. -/
theorem perpendicular_pair (h0 : ∀ v ∈ S, x v ≠ 0) {p q : V} (hp : p ∈ S) (hq : q ∈ S) (pq : ⟪x p, x q⟫_ℝ = 0) :
    ∃ K : Subfield ℝ, OneRoot (partField x S) K ∧ ((partField x S).relfinrank K = 1 ∨ (partField x S).relfinrank K = 2) ∧ Over K x S := by
  obtain ⟨s, s2, o⟩ := one_root h0 hp hq pq
  have r : OneRoot (partField x S) (adjoinTwo (partField x S) s 1) := ⟨s, s2, rfl⟩
  exact ⟨_, r, r.degree, o⟩

/-! ### The field of the whole system -/

/-- Every set that meets all bases contains a perpendicular pair. -/
theorem pair_of_meets (hx : IsKS x) (hS : ∀ t : Finset V, (orthGraph x).IsNClique 3 t → ∃ v ∈ t, v ∈ S) : ∃ p ∈ S, ∃ q ∈ S, (orthGraph x).Adj p q := by
  classical
  refine exists_pair hx fun a b d h => ?_
  obtain ⟨v, hv, hS⟩ := hS {a, b, d} (SimpleGraph.is3Clique_triple_iff.2 h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  exacts [Or.inl hS, Or.inr (Or.inl hS), Or.inr (Or.inr hS)]

/-- **Any Kochen-Specker system, finite or not, any generating set that meets all bases: at most one root.** -/
theorem generating_one_root (hx : IsKS x) (hS : ∀ t : Finset V, (orthGraph x).IsNClique 3 t → ∃ v ∈ t, v ∈ S) (hr : reached x S = Set.univ) :
    OneRoot (partField x S) (cosField x) ∧ ((partField x S).relfinrank (cosField x) = 1 ∨ (partField x S).relfinrank (cosField x) = 2) := by
  obtain ⟨p, hp, q, hq, pq⟩ := pair_of_meets hx hS
  have r := field_one_root hx hr hp hq pq.2
  exact ⟨r, r.degree⟩

variable [Fintype V]

theorem meets_of_oddCycles (hx : OneCut.RayCritical x) (h : MeetsOddCycles (orthGraph x) S) : ∀ t : Finset V, (orthGraph x).IsNClique 3 t → ∃ v ∈ t, v ∈ S := by
  obtain ⟨f⟩ := meets_iff.1 h
  exact fun t ht => (helped_of_bipartite (criticalList hx).clique f).meets t ht

/-- **The theorem of 070a.**  `x` a finite ray-critical system, any number of rays; `S` meets every odd cycle.  Then `S` generates all rays by common perpendiculars, and `[F : L] ≤ 2`. -/
theorem main_theorem (hx : OneCut.RayCritical x) (h : MeetsOddCycles (orthGraph x) S) :
    reached x S = Set.univ ∧ OneRoot (partField x S) (cosField x) ∧ ((partField x S).relfinrank (cosField x) = 1 ∨ (partField x S).relfinrank (cosField x) = 2) :=
  ⟨generation hx h, generating_one_root hx.ks (meets_of_oddCycles hx h) (generation hx h)⟩

/-- **The same for the weakening.** -/
theorem main_theorem_helped (hx : OneCut.RayCritical x) (h : Helped (orthGraph x) {t | (orthGraph x).IsNClique 3 t} S A) :
    reached x S = Set.univ ∧ OneRoot (partField x S) (cosField x) ∧ ((partField x S).relfinrank (cosField x) = 1 ∨ (partField x S).relfinrank (cosField x) = 2) :=
  ⟨generation_helped hx h, generating_one_root hx.ks h.meets (generation_helped hx h)⟩

/-! ### Section 3: removing the last root -/

omit [Fintype V] in
/-- **`F = L`** if `S` generates, contains a perpendicular pair and passes one of the three tests.  Any Kochen-Specker system, finite or not. -/
theorem three_tests (hx : IsKS x) (hr : reached x S = Set.univ) (hp : ∃ p ∈ S, ∃ q ∈ S, (orthGraph x).Adj p q)
    (t : LongCycle (orthGraph x) S ∨ TwoForks (orthGraph x) S ∨ ThreeDegrees (orthGraph x) S) : cosField x = partField x S := by
  obtain ⟨p, hp, q, hq, pq⟩ := hp
  exact field_eq_of_test hx hr hp hq pq.2 t

/-- **Odd cycle transversals**: `F = L` with one of the three tests. -/
theorem odd_cycles_tests (hx : OneCut.RayCritical x) (h : MeetsOddCycles (orthGraph x) S) (t : LongCycle (orthGraph x) S ∨ TwoForks (orthGraph x) S ∨ ThreeDegrees (orthGraph x) S) :
    cosField x = partField x S :=
  three_tests hx.ks (generation hx h) (pair_of_meets hx.ks (meets_of_oddCycles hx h)) t

omit [Fintype V] in
theorem triangleFree_colours {G : SimpleGraph V} (l : G.Coloring (Fin 4)) (i j : Fin 4) : TriangleFree G {v | l v = i ∨ l v = j} := fun a ha b hb c hc ab bc ac => by
  have h1 := l.valid ab; have h2 := l.valid bc; have h3 := l.valid ac
  change l a = i ∨ l a = j at ha; change l b = i ∨ l b = j at hb; change l c = i ∨ l c = j at hc
  rcases ha with a' | a' <;> rcases hb with b' | b' <;> rcases hc with c' | c' <;> simp_all

/-- **Two colours of a proper four-colouring**: at most one root; and `F = L` if their union has three members of internal degree at least two, or two such members that are not
adjacent. -/
theorem two_colours (hx : OneCut.RayCritical x) (l : (orthGraph x).Coloring (Fin 4)) {i j : Fin 4} (ij : i ≠ j) :
    let S := {v | l v = i ∨ l v = j}
    reached x S = Set.univ ∧ OneRoot (partField x S) (cosField x) ∧
    ((∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ DegreeTwo (orthGraph x) S a ∧ DegreeTwo (orthGraph x) S b ∧ DegreeTwo (orthGraph x) S c) → cosField x = partField x S) ∧
    ((∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬(orthGraph x).Adj a b ∧ DegreeTwo (orthGraph x) S a ∧ DegreeTwo (orthGraph x) S b) → cosField x = partField x S) := by
  intro S
  have tf : TriangleFree (orthGraph x) S := triangleFree_colours l i j
  have m : MeetsOddCycles (orthGraph x) S := by
    obtain ⟨m, n, h⟩ : ∃ m n : Fin 4, ∀ k, (k = i ∨ k = j) ↔ ¬(k = m ∨ k = n) := by clear * - ij; revert i j; decide
    have e : S = ({v | l v = m} ∪ {v | l v = n})ᶜ := by ext v; exact h (l v)
    rw [e]
    exact meets_iff.2 (bipartite_of_two (fun v hv w hw k => l.valid k (hv.trans hw.symm)) fun v hv w hw k => l.valid k (hv.trans hw.symm))
  have fork : ∀ v ∈ S, DegreeTwo (orthGraph x) S v → Fork (orthGraph x) S v := fun v hv ⟨a, ha, b, hb, ab, va, vb⟩ => ⟨a, ha, b, hb, ab, tf a ha v hv b hb va.symm vb, va, vb⟩
  refine ⟨generation_colours hx l ij, (main_theorem hx m).2.1, fun t => odd_cycles_tests hx m (Or.inr (Or.inr ⟨tf, t⟩)), fun ⟨a, ha, b, hb, ab, n, da, db⟩ => ?_⟩
  exact odd_cycles_tests hx m (Or.inr (Or.inl ⟨a, ha, b, hb, ab, n, fork a ha da, fork b hb db⟩))

end OddTransversal
