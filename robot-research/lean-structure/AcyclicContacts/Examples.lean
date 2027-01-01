import AcyclicContacts.Main

/-!
# Controls

`ring_of_contacts`: without the choice of one contact for each witness the graph of all contacts can have a cycle: two bases on `a` and two on `b` with `a ⟂ b`, all four contacts by the pair `a b`.
So `Represents.once` is needed.  `not_four`: two bases and two bases with four ordinary contacts do not exist for marks not at a right angle.  `attained`: three occur; `rectangle`: four occur with an exceptional base.
-/

open scoped Classical
open TriangleRules hiding cross
open BowTies BalancedCuts

namespace AcyclicContacts

/-- Three contacts between two and two ordinary bases occur ... -/
theorem attained : ∃ (V : Type) (x : V → E) (a b : V) (X Y : Finset (Finset V)), TwoStars x a b X Y ∧ X.card = 2 ∧ Y.card = 2 ∧ (exceptional x b X).card = 0 ∧ (exceptional x a Y).card = 0 ∧ (contacts x X Y).card = 3 := by
  obtain ⟨V, x, a, b, X, Y, t, e, e', c, c', j, -⟩ := main_sharp 2 2 0 0 (by norm_num) le_rfl (by norm_num) (by norm_num)
  exact ⟨V, x, a, b, X, Y, t, c, c', e, e', j⟩

/-- ... and four do not: two bases at each of two rays cannot be fully joined. -/
theorem not_four {V : Type} {x : V → E} {a b : V} {X Y : Finset (Finset V)} (t : TwoStars x a b X Y) (h : X.card = 2) (h' : Y.card = 2) (e : (exceptional x b X).card = 0) (e' : (exceptional x a Y).card = 0) :
    (contacts x X Y).card ≤ 3 := by
  have := (main_capacities V x a b X Y t 2 2 0 0 e.symm e'.symm h.symm h'.symm).2.2.1
  simpa [cap] using this

/-- With an exceptional base the full rectangle is possible. -/
theorem rectangle : ∃ (V : Type) (x : V → E) (a b : V) (X Y : Finset (Finset V)), TwoStars x a b X Y ∧ X.card = 2 ∧ Y.card = 2 ∧ (contacts x X Y).card = 4 := by
  obtain ⟨V, x, b, a, Y, X, t, -, -, c, c', j, -⟩ := main_sharp 2 1 0 1 le_rfl (by norm_num) (by norm_num) le_rfl
  exact ⟨V, x, b, a, Y, X, t, c, c', j⟩

/-! ### One contact for each witness is needed -/

/-- `a = (1,0,0)`, `b = (0,1,0)`; two bases on each. -/
noncomputable def y : Fin 10 → E := ![!₂[1, 0, 0], !₂[0, 1, 2], !₂[0, 2, -1], !₂[0, 1, 3], !₂[0, 3, -1], !₂[0, 1, 0], !₂[1, 0, 2], !₂[2, 0, -1], !₂[1, 0, 3], !₂[3, 0, -1]]
def bs : Fin 4 → Finset (Fin 10) := ![{0, 1, 2}, {5, 6, 7}, {0, 3, 4}, {5, 8, 9}]

theorem y_rays : IsRays y := by
  constructor
  · intro i e
    have e0 := congrArg (fun z : E => z 0) e; have e1 := congrArg (fun z : E => z 1) e
    fin_cases i <;> simp [y] at e0 e1
  · intro i j n c e
    have e0 := congrArg (fun z : E => z 0) e; have e1 := congrArg (fun z : E => z 1) e; have e2 := congrArg (fun z : E => z 2) e
    fin_cases i <;> fin_cases j <;> simp [y] at e0 e1 e2 n <;> linarith

theorem bs_basis (i : Fin 4) : IsBasis y (bs i) := by
  refine ⟨by revert i; decide, fun u hu v hv n => ?_⟩
  rw [Orth, inner_coord]
  fin_cases i <;> simp [bs] at hu hv <;> rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first | exact absurd rfl n | (simp [y]; done) | (simp [y]; norm_num)

/-- **All contacts together may contain a cycle**: here a ring of four bases, each in contact with the next, all by the same right angle; the marks `a`, `b` alternate. -/
theorem ring_of_contacts : IsRays y ∧ (∀ i, IsBasis y (bs i)) ∧ Function.Injective bs ∧ (∀ i, Contact y (bs i) (bs (i + 1))) ∧ ∀ i, (![0, 5, 0, 5] : Fin 4 → Fin 10) i ∈ bs i := by
  refine ⟨y_rays, bs_basis, by decide, fun i => ⟨by revert i; decide, ![0, 5, 0, 5] i, by revert i; decide, ![5, 0, 5, 0] i, by revert i; decide, ?_⟩, by decide⟩
  rw [Orth, inner_coord]; fin_cases i <;> simp [y]

end AcyclicContacts
