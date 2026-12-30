import FifteenActive.Coords

/-! # Only active rays matter, and a Kochen-Specker system is a GHZ proof for every state -/

open scoped InnerProductSpace
open TriangleRules

namespace FifteenActive

variable {W : Type}

/-- The contexts that remain on the active rays: contexts with a ray on the line of the state are
dropped, and the rays at a right angle to the state are deleted from the others. -/
def activeContexts (y : W → E) (p : E) (C : Set (Finset W)) :
    Set (Finset {w // Active y p w}) :=
  {t' | ∃ t ∈ C, (∀ w ∈ t, ∀ r : ℝ, y w ≠ r • p) ∧
    ∀ w : {w // Active y p w}, w ∈ t' ↔ w.1 ∈ t}

/-- A vector in the span of pairwise orthogonal nonzero vectors is in the span of those that are not
at a right angle to it. -/
theorem span_active {y : W → E} {p : E} {t : Finset W} (h0 : ∀ w, y w ≠ 0)
    (ho : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪y a, y b⟫_ℝ = 0)
    (hp : p ∈ Submodule.span ℝ (y '' (t : Set W))) :
    p ∈ Submodule.span ℝ (y '' {w | w ∈ t ∧ ⟪y w, p⟫_ℝ ≠ 0}) := by
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hp
  have hc : ∀ a : t, ⟪y a, p⟫_ℝ = f a * ⟪y a, y a⟫_ℝ := by
    intro a
    rw [← hf, inner_sum, Finset.sum_eq_single a]
    · rw [real_inner_smul_right]
    · intro b _ hba
      rw [real_inner_smul_right, ho a a.2 b b.2 (fun e => hba (Subtype.ext e.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs : ∑ a, f a • y a ∈ Submodule.span ℝ (y '' {w | w ∈ t ∧ ⟪y w, p⟫_ℝ ≠ 0}) := by
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases h : ⟪y a, p⟫_ℝ = 0
    · have : f a = 0 := by
        have h1 := hc a
        rw [h] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_right (inner_self_ne_zero.2 (h0 a))
      rw [this, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ⟨a.2, h⟩, rfl⟩)
  rwa [hf] at hs

/-- **The reduction**: the active rays of a GHZ proof, with the contexts that remain, are a GHZ proof
for the same state. -/
theorem IsGHZ.active {y : W → E} {p : E} {C : Set (Finset W)} (h : IsGHZ y p C) :
    IsGHZ (fun w : {w // Active y p w} => y w.1) p (activeContexts y p C) where
  state := h.state
  ne_zero w := h.ne_zero _
  not_parallel v w hvw r := h.not_parallel _ _ (fun e => hvw (Subtype.ext e)) r
  orth := by
    rintro t' ⟨t, ht, -, hm⟩ a ha b hb hab
    exact h.orth t ht _ ((hm a).1 ha) _ ((hm b).1 hb) fun e => hab (Subtype.ext e)
  spans := by
    rintro t' ⟨t, ht, hn, hm⟩
    refine Submodule.span_mono ?_ (span_active h.ne_zero (h.orth t ht) (h.spans t ht))
    rintro _ ⟨w, ⟨hw, hwp⟩, rfl⟩
    exact ⟨⟨w, hwp, hn w hw⟩, (hm _).2 hw, rfl⟩
  no_choice := by
    classical
    intro c hc
    have par : ∀ {a b : W} {r : ℝ}, y a = r • p → ⟪y a, y b⟫_ℝ = r * ⟪y b, p⟫_ℝ := by
      intro a b r e; rw [e, real_inner_smul_left, real_inner_comm]
    have hr : ∀ {a : W} {r : ℝ}, y a = r • p → r ≠ 0 := by
      rintro a r e rfl; exact h.ne_zero a (by rw [e, zero_smul])
    -- the choice on the active rays, and every ray on the line of the state
    obtain ⟨t, ht, hmiss⟩ := h.no_choice
      {w | (∃ r : ℝ, y w = r • p) ∨ ∃ ha : Active y p w, (⟨w, ha⟩ : {w // Active y p w}) ∈ c} (by
        rintro a ha b hb hab
        rcases ha with ⟨r, e⟩ | ⟨ha, hac⟩ <;> rcases hb with ⟨s, e'⟩ | ⟨hb, hbc⟩
        · refine absurd ?_ (h.not_parallel a b hab (s / r))
          rw [e, e', smul_smul, div_mul_cancel₀ _ (hr e)]
        · rw [par e]; exact mul_ne_zero (hr e) hb.1
        · rw [real_inner_comm, par e']; exact mul_ne_zero (hr e') ha.1
        · exact hc _ hac _ hbc fun e => hab (congrArg Subtype.val e))
    refine ⟨t.subtype _, ⟨t, ht, fun w hw r e => hmiss w hw (Or.inl ⟨r, e⟩),
      fun w => Finset.mem_subtype⟩, fun a ha hac => ?_⟩
    exact hmiss a.1 (Finset.mem_subtype.1 ha) (Or.inr ⟨a.2, hac⟩)

/-- The bases among the rays `x`: sets of three pairwise orthogonal rays. -/
def bases (x : W → E) : Set (Finset W) :=
  {t | t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪x a, x b⟫_ℝ = 0}

/-- Three pairwise orthogonal nonzero vectors span the space. -/
theorem mem_span_base {x : W → E} (h0 : ∀ w, x w ≠ 0) {t : Finset W} (ht : t ∈ bases x) (p : E) :
    p ∈ Submodule.span ℝ (x '' (t : Set W)) := by
  have hli : LinearIndependent ℝ (fun a : t => x a.1) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun a => h0 _)
      fun a b hab => ht.2 _ a.2 _ b.2 fun e => hab (Subtype.ext e)
  have h1 := hli.span_eq_top_of_card_eq_finrank' (by
    simp [ht.1, finrank_euclideanSpace])
  have h2 : Set.range (fun a : t => x a.1) = x '' (t : Set W) := by
    ext z; simp
  rw [← h2, h1]; trivial

/-- A Kochen-Specker system is a GHZ proof for *every* state: its bases are the contexts.  The state
need not be one of the rays. -/
theorem ghz_of_isKS {x : W → E} (h : IsKS x) {p : E} (hp : p ≠ 0) : IsGHZ x p (bases x) where
  state := hp
  ne_zero := h.ne_zero
  not_parallel := h.not_parallel
  orth t ht := ht.2
  spans t ht := mem_span_base h.ne_zero ht p
  no_choice := by
    classical
    intro c hc
    obtain ⟨u, v, w, huv, huw, hvw, h1, h2, h3, hu, hv, hw⟩ := h.uncolourable c hc
    refine ⟨{u, v, w}, ⟨Finset.card_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩, ?_⟩, ?_⟩
    · have h1' : ⟪x v, x u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
      have h2' : ⟪x w, x u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h2
      have h3' : ⟪x w, x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact h3
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab <;> first | exact absurd rfl hab | assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro a (rfl | rfl | rfl) <;> assumption

end FifteenActive
