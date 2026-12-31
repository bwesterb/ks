import IntegralRank.Main

/-!
# Controls

`dodeca_no_inverse`: the 20 bases of the dodecahedron are real bases with independent rows over ℝ and over every field of characteristic not two, and there is no integer right inverse: the exception is not empty.
`four_triples`: without geometry the statement on odd primes is false: the four triples of four points are independent over ℝ and dependent modulo 3.
`copy_of_place`: the hypotheses of `no_more` and the first part of `OneFactor` are met.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used)
open EvenBases.Dodecahedron (twenty)
open ModularRank

namespace IntegralRank

theorem image_id' : twenty.image (Finset.image (id : Fin 30 → Fin 30)) = twenty := by
  rw [show Finset.image (id : Fin 30 → Fin 30) = id from funext fun s => image_id]; exact image_id

/-- **The exception**: rows independent over ℝ, no integer right inverse. -/
theorem dodeca_no_inverse : (∃ x : Fin 30 → E, RealRays x ∧ Bases x twenty) ∧ rowRank ℝ twenty = twenty.card ∧ (∀ (K : Type) [Field K], (2 : K) ≠ 0 → rowRank K twenty = 20) ∧
    ¬∃ B : Fin 30 → Finset (Fin 30) → ℤ, ∀ s ∈ twenty, ∀ t ∈ twenty, ∑ v ∈ s, B v t = if s = t then 1 else 0 := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have inj : Function.Injective (id : Fin 30 → Fin 30) := Function.injective_id
  have a := Dodecahedral.theArrangement _ Dodecahedral.root_sq
  have r := copy_real inj; have r2 := copy_two inj
  rw [image_id'] at r r2
  refine ⟨⟨_, a.1.1, fun t ht => (a.2.2.1 t).2 ht⟩, by rw [r, EvenBases.Dodecahedron.card_twenty], fun K _ k => ?_, fun B => ?_⟩
  · have := copy_rank inj K; rw [image_id'] at this; rw [this]; exact (Dodecahedral.ranks K).2 k
  · have := rank_full (ZMod 2) ((rightInverse _ twenty).2 B 2 Nat.prime_two)
    rw [r2, EvenBases.Dodecahedron.card_twenty] at this; norm_num at this

/-- The four triples of four points. -/
def four : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

theorem at_point {R : Type} [Ring R] (c : Finset (Fin 4) → R) : rel four c 0 = c {0, 1, 2} + (c {0, 1, 3} + c {0, 2, 3}) ∧ rel four c 1 = c {0, 1, 2} + (c {0, 1, 3} + c {1, 2, 3}) ∧
    rel four c 2 = c {0, 1, 2} + (c {0, 2, 3} + c {1, 2, 3}) ∧ rel four c 3 = c {0, 1, 3} + (c {0, 2, 3} + c {1, 2, 3}) := by
  have three : ∀ {a b d : Finset (Fin 4)} (v : Fin 4), four.filter (fun t => v ∈ t) = {a, b, d} → a ∉ ({b, d} : Finset (Finset (Fin 4))) → b ∉ ({d} : Finset (Finset (Fin 4))) → rel four c v = c a + (c b + c d) :=
    fun v e h1 h2 => by rw [rel, e, sum_insert h1, sum_insert h2, sum_singleton]
  exact ⟨three 0 (by decide) (by decide) (by decide), three 1 (by decide) (by decide) (by decide), three 2 (by decide) (by decide) (by decide), three 3 (by decide) (by decide) (by decide)⟩

/-- **Geometry is needed**: independent over ℝ, dependent modulo 3. -/
theorem four_triples : Indep ℝ four ∧ ¬Indep (ZMod 3) four := by
  constructor
  · intro c hc t ht
    obtain ⟨h0, h1, h2, h3⟩ := at_point c
    rw [hc] at h0 h1 h2 h3
    simp only [four, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> linarith
  · intro h
    have := h (fun _ => 1) (fun v => ?_) {0, 1, 2} (by decide)
    · exact absurd this (by decide)
    · obtain ⟨h0, h1, h2, h3⟩ := at_point fun _ => (1 : ZMod 3)
      fin_cases v
      · exact h0.trans (by decide)
      · exact h1.trans (by decide)
      · exact h2.trans (by decide)
      · exact h3.trans (by decide)

/-- The 30 rays with their 20 bases: exactly one factor 2. -/
theorem copy_of_place : IsDodecahedral twenty ∧ ∃ (n : ℕ) (S : Module.Basis.SmithNormalForm (lattice twenty) (Fin 30) n), n = 20 ∧ ∃ i, |S.a i| = 2 ∧ ∀ j, j ≠ i → |S.a j| = 1 := by
  have d : IsDodecahedral twenty := ⟨id, Function.injective_id, image_id'.symm⟩
  obtain ⟨n, ⟨S⟩⟩ := exists_smith twenty
  exact ⟨d, n, S, dodecahedralFactor _ twenty d n S⟩

end IntegralRank
