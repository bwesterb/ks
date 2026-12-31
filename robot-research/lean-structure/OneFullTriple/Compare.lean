import OneFullTriple.Examples
import StrictOrder.Statement
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Comparison with `StrictOrder` (math-model 006), and a shorter list with one full base

* `oneUntouched_again`: the main theorem of 056ah contains `StrictOrder.OneUntouched`, the theorem of math-model 006, which is already in Lean with
  another proof (`StrictOrder.oneUntouched`).
* `forces_nineteen`: at most 19 bases, one of them untouched, that force a ray to 0.  (`StrictOrder.Force22` has 22.)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace OneFullTriple

/-- **Math-model 006 again**, from the main theorem of 056ah. -/
theorem oneUntouched_again : StrictOrder.OneUntouched := by
  classical
  intro V x v F hx hF h1 hf
  by_contra h
  refine not_forces hx (fun t ht => (hF t ht).1) (by omega) (le_trans (Finset.card_le_card fun t ht => ?_) h1) hf
  obtain ⟨ht, hh⟩ := Finset.mem_filter.1 ht
  exact Finset.mem_filter.2 ⟨ht, fun ⟨a, ha, h0⟩ => (hh a ha).2 (by rw [real_inner_comm]; exact h0)⟩

/-- The lines of ℝ³ as an index set of rays. -/
noncomputable def lineVec (l : Projectivization ℝ E) : E := l.rep

theorem lineVec_rays : IsRays lineVec := by
  refine ⟨fun l => l.rep_nonzero, fun l m ne r h => ne ?_⟩
  rw [← l.mk_rep, ← m.mk_rep]
  have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact m.rep_nonzero h
  exact ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, h.symm⟩).symm

/-- The representative of the line of `y` is a multiple of `y`. -/
theorem lineVec_mk {y : E} (hy : y ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ lineVec (Projectivization.mk ℝ y hy) = r • y := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ y hy
  exact ⟨a, a.ne_zero, ha.symm⟩

open Classical in
/-- **At most 19 bases, only one of them untouched, that force a ray to 0.** -/
theorem forces_nineteen : ∃ (V : Type) (x : V → E) (v : V) (F : Finset (Finset V)), IsRays x ∧ (∀ t ∈ F, IsBase x t ∧ v ∉ t) ∧ Forces x F v ∧
    (F.filter (IsFull x v)).card ≤ 1 ∧ F.card ≤ 19 := by
  obtain ⟨v, t, n, B, hn, h1, h2, h3, h4, h5⟩ := nineteen
  have v0 : v ≠ 0 := by rintro rfl; exact h2 0 (inner_zero_left _)
  let L : ∀ y : E, y ≠ 0 → Projectivization ℝ E := fun y hy => Projectivization.mk ℝ y hy
  -- right angles between lines
  have ort : ∀ y z (hy : y ≠ 0) (hz : z ≠ 0), ⟪lineVec (L y hy), lineVec (L z hz)⟫_ℝ = 0 ↔ ⟪y, z⟫_ℝ = 0 := by
    intro y z hy hz
    obtain ⟨r, r0, hr⟩ := lineVec_mk hy
    obtain ⟨s, s0, hs⟩ := lineVec_mk hz
    simp only [L]
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right]
    simp [r0, s0]
  have lne : ∀ y z (hy : y ≠ 0) (hz : z ≠ 0), ⟪y, z⟫_ℝ = 0 → L y hy ≠ L z hz := by
    intro y z hy hz h e
    have := (ort y z hy hz).2 h
    rw [e, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
    exact Projectivization.rep_nonzero _ this
  let S : ∀ b : Fin 3 → E, TenRequired.IsBase b → Finset (Projectivization ℝ E) := fun b hb => Finset.univ.image fun k => L (b k) (hb.ne_zero k)
  have memS : ∀ b hb l, l ∈ S b hb ↔ ∃ k, L (b k) (hb.ne_zero k) = l := fun b hb l => by simp [S]
  have base : ∀ b hb, IsBase lineVec (S b hb) := by
    intro b hb
    refine ⟨fun l hl m hm ne => ⟨ne, ?_⟩, ?_⟩
    · obtain ⟨i, rfl⟩ := (memS b hb l).1 hl
      obtain ⟨j, rfl⟩ := (memS b hb m).1 hm
      exact (ort _ _ _ _).2 (hb.orth i j fun e => ne (by subst e; rfl))
    · rw [Finset.card_image_of_injective _ fun i j e => ?_]
      · simp
      · by_contra hne
        exact lne _ _ (hb.ne_zero i) (hb.ne_zero j) (hb.orth i j hne) e
  set F := insert (S t h1) (Finset.univ.image fun i => S (B i) (h3 i)) with hF
  have cF : F.card ≤ n + 1 := (Finset.card_insert_le _ _).trans (by have : _ ≤ _ := Finset.card_image_le (s := Finset.univ) (f := fun i => S (B i) (h3 i)); simp at this; omega)
  have notfull : ∀ i, ¬IsFull lineVec (L v v0) (S (B i) (h3 i)) := by
    intro i h
    obtain ⟨k, hk⟩ := h4 i
    exact (h _ ((memS (B i) (h3 i) _).2 ⟨k, rfl⟩)).2 ((ort _ _ v0 ((h3 i).ne_zero k)).2 hk)
  -- bases through `v` are met by `v` and can be left out
  refine ⟨_, lineVec, L v v0, F.filter fun s => L v v0 ∉ s, lineVec_rays, fun s hs => ?_, fun c hc hv => ?_, ?_,
    (Finset.card_filter_le _ _).trans (by omega)⟩
  · obtain ⟨hs, hv⟩ := Finset.mem_filter.1 hs
    refine ⟨?_, hv⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact base t h1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      exact base (B i) (h3 i)
  · suffices ∃ s ∈ F, ∀ l ∈ s, l ∉ c by
      obtain ⟨s, hs, hm⟩ := this
      exact ⟨s, by simpa using ⟨hs, fun h => hm _ h hv⟩, hm⟩
    have col : TenRequired.IsColouring fun y => ∃ hy : y ≠ 0, L y hy ∈ c := by
      refine ⟨fun r y hr => ⟨fun ⟨h, m⟩ => ?_, fun ⟨h, m⟩ => ?_⟩, fun y z hy hz h => ?_⟩
      · have hy : y ≠ 0 := fun e => h (by rw [e, smul_zero])
        refine ⟨hy, ?_⟩
        rwa [show L y hy = L (r • y) h from ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, rfl⟩).symm]
      · have hy : r • y ≠ 0 := smul_ne_zero hr h
        refine ⟨hy, ?_⟩
        rwa [show L (r • y) hy = L y h from (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨r, rfl⟩]
      · rintro ⟨⟨_, m1⟩, _, m2⟩
        exact hc _ m1 _ m2 (lne y z hy hz h) ((ort y z hy hz).2 h)
    rcases h5 _ col ⟨v0, hv⟩ with h | ⟨i, h⟩
    · refine ⟨_, Finset.mem_insert_self _ _, fun l hl hl' => ?_⟩
      obtain ⟨k, rfl⟩ := (memS t h1 l).1 hl
      exact h k ⟨_, hl'⟩
    · refine ⟨S (B i) (h3 i), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)), fun l hl hl' => ?_⟩
      obtain ⟨k, rfl⟩ := (memS (B i) (h3 i) l).1 hl
      exact h k ⟨_, hl'⟩
  · refine Finset.card_le_one.2 fun s hs s' hs' => ?_
    have : ∀ s ∈ (F.filter fun s => L v v0 ∉ s).filter (IsFull lineVec (L v v0)), s = S t h1 := by
      intro s hs
      obtain ⟨hs, hh⟩ := Finset.mem_filter.1 hs
      rcases Finset.mem_insert.1 (Finset.mem_filter.1 hs).1 with rfl | hs
      · rfl
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
        exact absurd hh (notfull i)
    rw [this s hs, this s' hs']

/-- A forced 0 does not need 20 bases.  (`NineRequired.not_23`: not 23.) -/
theorem not_basePrice_20 : ¬BasePrice 20 := fun h => by
  obtain ⟨V, x, v, F, h1, h2, h3, -, h5⟩ := forces_nineteen
  have := h x v F h1 h2 h3
  omega

end OneFullTriple
