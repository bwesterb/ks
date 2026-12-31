import SharedRaySix.Main

/-! Controls: the four arrangements exist, so four is attained and the hypotheses can be met; three bases are not
rigid in this way (`NoMateTriple` is needed for uniqueness). -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace SharedRaySix

/-- The seventeen rays: `X`, two mates in `A`, two in `B`, twelve in the four bases. -/
abbrev R := Fin 3 ⊕ Fin 2 ⊕ (Fin 4 × Fin 3)

def coord (k : Fin 4) : R → Fin 3 → ℤ
  | .inl a => iA a
  | .inr (.inl b) => iB k (b.castSucc)
  | .inr (.inr (i, a)) => iC k i a

def rA : Fin 3 → R := fun a => .inl a
def rB : Fin 3 → R := ![.inr (.inl 0), .inr (.inl 1), .inl 2]
def rC : Fin 4 → Fin 3 → R := fun i a => .inr (.inr (i, a))

/-- The integer inner product. -/
def dot (k : Fin 4) (r s : Fin 3 → ℤ) : ℤ := met k 0 * r 0 * s 0 + met k 1 * r 1 * s 1 + met k 2 * r 2 * s 2

noncomputable def pos (k : Fin 4) (r : R) : E := real k (coord k r)

theorem pos_inner (k : Fin 4) (r s : R) : ⟪pos k r, pos k s⟫_ℝ = 0 ↔ dot k (coord k r) (coord k s) = 0 := by
  unfold pos; rw [inner_real]; exact Int.cast_eq_zero

theorem no_prop : ∀ k r s, r ≠ s → ¬(coord k s 0 * coord k r 1 = coord k s 1 * coord k r 0 ∧
    coord k s 0 * coord k r 2 = coord k s 2 * coord k r 0 ∧ coord k s 1 * coord k r 2 = coord k s 2 * coord k r 1) := by
  decide +kernel

theorem dot_self : ∀ k r, dot k (coord k r) (coord k r) ≠ 0 := by decide

theorem rays (k : Fin 4) : RealRays (pos k) := by
  constructor
  · intro r h
    have := (pos_inner k r r).1 (by rw [h, inner_zero_left])
    exact dot_self k r this
  · intro r s hrs c h
    exact no_prop k r s hrs (real_prop h)

theorem pair (k : Fin 4) : SharedPair (pos k) rA rB := by
  refine ⟨rays k, fun a b h => (pos_inner ..).2 ?_, fun a b h => (pos_inner ..).2 ?_, rfl, by decide⟩
  · revert k a b; decide
  · revert k a b; decide

theorem four_further (k : Fin 4) : Further (pos k) rA rB rC := by
  refine ⟨fun i a b h => (pos_inner ..).2 ?_, by unfold Apart; decide, by unfold Apart; decide, by unfold Apart; decide,
    fun i => ?_, fun i => ?_, fun i j h => ?_⟩
  · revert k i a b; decide
  · simp only [Meet, pos_inner]; revert k i; decide
  · simp only [Meet, pos_inner]; revert k i; decide
  · simp only [Meet, pos_inner]; revert k i j; decide

theorem avoid (k i : Fin 4) : ¬UsesX (pos k) rA (rC i) := by
  simp only [UsesX, pos_inner]; revert k i; decide

theorem coord_B : ∀ k a, coord k (rB a) = iB k a := by decide

theorem is_arrangement (k : Fin 4) : Arrangement (pos k) rA rB rC k := by
  have h := int_model k
  have e : (fun a => pos k (rB a)) = fun a => real k (iB k a) := by
    funext a
    have := coord_B k a
    simp only [pos, this]
  unfold Arrangement
  rw [e]
  exact h

/-- **All four arrangements occur.** -/
theorem realised : Realised := fun k => ⟨R, pos k, rA, rB, rC, pair k, four_further k, avoid k, is_arrangement k⟩

/-- The first arrangement has no triple through a mate of `X`, so the hypotheses of `Rigidity` can be met. -/
theorem first_no_triple : NoMateTriple (pos 0) rA rB rC := by
  intro m c hc hm i j hij a b
  rw [pos_inner, pos_inner, pos_inner]
  rcases hm with rfl | rfl
  · revert c i j a b; decide
  · revert c i j a b; decide

/-- The first arrangement has no triple across three of the four bases either. -/
theorem first_no_triple' : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ a b c,
    ¬(⟪pos 0 (rC i a), pos 0 (rC j b)⟫_ℝ = 0 ∧ ⟪pos 0 (rC i a), pos 0 (rC l c)⟫_ℝ = 0 ∧
      ⟪pos 0 (rC j b), pos 0 (rC l c)⟫_ℝ = 0) := by
  simp only [pos_inner]; decide

/-- Without `NoMateTriple` the conclusion of `Rigidity` is false. -/
theorem triple_needed : ¬∀ {V : Type} (x : V → E) (A B : Fin 3 → V), SharedPair x A B → ∀ C : Fin 4 → Fin 3 → V,
    Further x A B C → (∀ i, ¬UsesX x A (C i)) → Nearest x A B (9 / 10) := by
  intro h
  have h1 := h _ _ _ (pair 1) rC (four_further 1) (avoid 1)
  obtain ⟨U, σ, M⟩ := (is_arrangement 1).int.matched (pair 1)
  have := h1.unique M.near
  simp [nearest] at this
  norm_num at this

/-- The bound four is attained. -/
theorem attained (k : Fin 4) : {i | ¬UsesX (pos k) rA (rC i)}.ncard = 4 := by
  have h : {i | ¬UsesX (pos k) rA (rC i)} = Set.univ := Set.eq_univ_of_forall (avoid k)
  rw [h, Set.ncard_univ]; simp

end SharedRaySix
