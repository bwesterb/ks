import SixResidual.Few

/-!
# From a system to the family of its remaining bases
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior

namespace SixResidual

variable {V : Type*} {x : V → E} {T : Finset (Finset V)} {e : Fin 3 → E}

lemma coords_smul (r : ℝ) (v : E) : coords e (r • v) = r • coords e v := by
  ext i; simp [coords, inner_smul_right]

/-- A vector on an axis of the coordinates is on the line of the axis. -/
lemma onLine_of_ax (he : Orthonormal ℝ e) {v : V} {b : Fin 3} (h : Ax b (coords e (x v))) : OnLine x (e b) v := by
  refine ⟨coords e (x v) b, ?_⟩
  by_contra hne
  refine coords_ne he (sub_ne_zero.2 hne) ?_
  ext i
  simp only [coords, inner_sub_right, inner_smul_right, orthonormal_iff_ite.1 he, Pi.zero_apply]
  by_cases hi : i = b
  · subst hi; simp
  · have := h.2 i hi
    simp only [coords] at this
    simp [this, hi]

lemma ax_of_onLine (he : Orthonormal ℝ e) {v : V} (h0 : x v ≠ 0) {b : Fin 3} (h : OnLine x (e b) v) :
    Ax b (coords e (x v)) := by
  obtain ⟨r, hr⟩ := h
  have r0 : r ≠ 0 := by rintro rfl; exact h0 (by rw [hr, zero_smul])
  constructor
  · simp [hr, coords, inner_smul_right, r0, he.ne_zero b]
  · intro j hj; simp [hr, coords, inner_smul_right, orthonormal_iff_ite.1 he, hj]

/-- The three members of a base. -/
lemma exists_enum {t : Finset V} (h : t.card = 3) : ∃ p : Fin 3 → V, Function.Injective p ∧
    (∀ j, p j ∈ t) ∧ ∀ v ∈ t, ∃ j, v = p j := by
  have s := (t.equivFinOfCardEq h).symm
  exact ⟨fun j => s j, fun j k h => s.injective (Subtype.ext h), fun j => (s j).2, fun v hv =>
    ⟨s.symm ⟨v, hv⟩, by simp⟩⟩

lemma mem_residual {t : Finset V} : t ∈ residual x T e ↔ t ∈ T ∧ ∀ v ∈ t, ∀ i, ¬OnLine x (e i) v := by
  classical
  simp [residual]

/-- The kinds of the remaining bases. -/
lemma residual_kind (hT : Realizes x T) (he : Orthonormal ℝ e) {t : Finset V} (ht : t ∈ residual x T e)
    {p : Fin 3 → V} (hp : Function.Injective p) (hm : ∀ j, p j ∈ t) :
    ∃ w, HasKind (fun j => coords e (x (p j))) w := by
  obtain ⟨h1, h2⟩ := mem_residual.1 ht
  obtain ⟨-, h0, ho⟩ := hT t h1
  refine kinds (fun j k hjk => ?_) (fun j => coords_ne he (h0 _ (hm j))) (fun j b hb => ?_)
  · rw [← inner_eq_dot he]; exact ho _ (hm j) _ (hm k) (hp.ne hjk)
  · exact h2 _ (hm j) b (onLine_of_ax he hb)

/-- In a system without a colouring the remaining bases have no choice that passes the test.  `R` may be smaller
than the whole set, if it contains every remaining base as a triple of lines. -/
theorem residual_not (hT : Realizes x T) (hK : VectorUncolourable x T) (he : Orthonormal ℝ e)
    {R : Finset (Finset V)} (hR : ∀ t ∈ residual x T e, ∃ t' ∈ R, ∀ v' ∈ t', ∃ v ∈ t, OnLine x (x v') v)
    (p : R → Fin 3 → V) (hp : ∀ k j, p k j ∈ k.1) : ¬Selectable fun k j => coords e (x (p k j)) := by
  refine not_selectable hT hK he _ fun t ht hax => ?_
  have h0 := (hT t ht).2.1
  obtain ⟨t', ht', h⟩ := hR t (mem_residual.2 ⟨ht, fun v hv i h => hax v hv i (ax_of_onLine he (h0 v hv) h)⟩)
  refine ⟨⟨t', ht'⟩, fun j => ?_⟩
  obtain ⟨v, hv, r, hr⟩ := h _ (hp ⟨t', ht'⟩ j)
  exact ⟨v, hv, r, by rintro rfl; exact h0 v hv (by rw [hr, zero_smul]), by rw [hr, coords_smul]⟩

/-- **The theorem from the finite check**, for the number of different triples of lines. -/
theorem six_of_patterns (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T)
    (he : Orthonormal ℝ e) {R : Finset (Finset V)} (hs : R ⊆ residual x T e)
    (hR : ∀ t ∈ residual x T e, ∃ t' ∈ R, ∀ v' ∈ t', ∃ v ∈ t, OnLine x (x v') v) : 6 ≤ R.card := by
  by_contra hn
  have h3 : ∀ t : R, t.1.card = 3 := fun t => (hT _ (mem_residual.1 (hs t.2)).1).1
  choose p hp hm hall using fun t : R => exists_enum (h3 t)
  exact residual_not hT hK he hR p hm
    (few H (by rw [Fintype.card_coe]; omega) fun k => residual_kind hT he (hs k.2) (hp k) (hm k))

end SixResidual
