import SevenApart30.Seven

/-!
# Seven bases remain after the deletion of any frame, on at most thirty rays (math-model 056e)
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

variable {V : Type} {x : V → E} {L : Finset (Finset V)} {e : Fin 3 → E}

/-- The remaining bases have no choice that passes the test of 056. -/
lemma Listing.not_selectable {κ : Type*} {b : κ → Fin 3 → V} (B : Listing x L e b) (hT : Realizes x L)
    (hK : VectorUncolourable x L) (he : Orthonormal ℝ e) : ¬Selectable (fam x e b) := by
  refine SixResidual.not_selectable hT hK he _ fun t ht hax => ?_
  obtain ⟨k, rfl⟩ := B.all t (mem_residual.2 ⟨ht, fun v hv i h => hax v hv i (ax_of_onLine he ((hT _ ht).2.1 v hv) h)⟩)
  exact ⟨k, fun j => ⟨b k j, B.mem_base k j, 1, one_ne_zero, (one_smul _ _).symm⟩⟩

lemma interior_of_kind {t : Fin 3 → Vec} {m : Fin 4} (h : HasKind t (.inl m)) (j : Fin 3) : Interior (t j) := by
  have hs : Function.Surjective fun q : {q : Fin 4 // q ≠ m} => (h.2 q.1 q.2).choose := by
    refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun p q hpq => ?_, ?_⟩).2
    · have a := (h.2 p.1 p.2).choose_spec
      have b := (h.2 q.1 q.2).choose_spec
      have hpq : (h.2 p.1 p.2).choose = (h.2 q.1 q.2).choose := hpq
      rw [hpq] at a
      exact Subtype.ext (a.unique b)
    · rw [Fintype.card_subtype_compl]; simp
  obtain ⟨q, hq⟩ := hs j
  have := (h.2 q.1 q.2).choose_spec
  have hq : (h.2 q.1 q.2).choose = j := hq
  rw [hq] at this
  intro i h0
  obtain ⟨s, hs⟩ := this
  have := hs i
  rw [h0] at this; simp at this

lemma plane_of_kind {t : Fin 3 → Vec} {i : Fin 3} {b : Bool} (h : HasKind t (.inr (i, b))) : ∃ j, Pl i (t j) := h.2.1

variable [Fintype V]

/-- **Seven bases survive every frame deletion through order thirty** (056e): `e` any orthonormal frame, present or not, `L`
any list of bases without a colouring; at least seven listed bases have no ray on an axis of `e`.
Hypotheses that are not proved in Lean: 047c, and the search over six bases with four or more interior triples. -/
theorem seven_remain (H : FourteenInterior) (S : SevenSearch) (hx : Cutting.IsRays x) (hT : Realizes x L)
    (hK : VectorUncolourable x L) (hn : Fintype.card V ≤ 30) (he : Orthonormal ℝ e) : 7 ≤ (residual x L e).card := by
  have h6 := at_least_six hT hK he
  by_contra h7
  have h6 : (residual x L e).card = 6 := by omega
  obtain ⟨b, B⟩ := exists_listing hT h6
  choose w hw using B.has_kind hT he
  by_cases hc : ∀ i, EssentialBases.Contact x L e i
  · have h33 : 33 ≤ Fintype.card V := by
      rcases EssentialBases.classification hx hT hK he h6 hc with ⟨f, h⟩ | ⟨f, h⟩
      · simpa using Fintype.card_le_of_injective f h.injective
      · have := Fintype.card_le_of_injective f h.injective
        have c : Fintype.card CubicSystem.Ray = 39 := by simp
        omega
    omega
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  have all : ∀ m, ∃ k, w k = .inl m := fun m => by
    rcases blockers hw (B.not_selectable hT hK he) m i with h | ⟨k, hk⟩
    · exact h
    · exfalso
      have := hw k; rw [hk] at this
      obtain ⟨j, hj⟩ := plane_of_kind this
      exact hi ⟨_, B.mem k, b k j, B.mem_base k j, hj.1⟩
  obtain ⟨π, r, n, s, hs⟩ := words_six w all
  have he' := moved_orthonormal π r he
  have B' := (B.moved π r).reorder s
  have hw' : ∀ a, HasKind (fam x (moved π r e) (b ∘ s) a) (kind (sixWords n a)) := fun a => by
    rw [← hs]; exact moved_kind π r he (t := fun j => x (b (s a) j)) (hw (s a))
  have four : ∀ m : Fin 4, ∃ o, kind (sixWords n (Fin.castLE (by norm_num) m)) = .inl o := by
    clear hw' hs; revert n; decide +kernel
  obtain ⟨N, m, k, h⟩ := six_of H hx hT hK hn he' B' (g := Fin.castLE (by norm_num)) (Fin.castLE_injective _) fun m j => by
    obtain ⟨o, ho⟩ := four m
    have := hw' (Fin.castLE (by norm_num) m); rw [ho] at this
    exact interior_of_kind this j
  exact S n _ N m k hw' h

/-- **In a system without colouring on at most thirty rays, seven listed bases are disjoint from each listed base.** -/
theorem seven_away (H : FourteenInterior) (S : SevenSearch) (hx : Cutting.IsRays x) (hT : Realizes x L)
    (hK : VectorUncolourable x L) (hn : Fintype.card V ≤ 30) {t : Finset V} (ht : t ∈ L) : 7 ≤ (EssentialBases.away L t).card := by
  obtain ⟨p, -, -, -, he, -, h⟩ := EssentialBases.as_frame hx hT ht
  rw [h]; exact seven_remain H S hx hT hK hn he

end SevenApart30
