import IndividualDescents.Main

/-!
# An external direction

`y : W → E` is a family without a colouring and `X` a direction that is not one of its rays.  Adjoin `X` as `none`.  Then `none` cannot receive
zero, so the results apply to the family `adj y X` with the same triples.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares NineRequired

namespace IndividualDescents

variable {W : Type}

/-- The family with the direction `X`. -/
def adj (y : W → E) (X : E) : Option W → E := fun o => o.elim X y

/-- The same triples. -/
def lift (T : Finset (Finset W)) : Finset (Finset (Option W)) := T.map (Finset.mapEmbedding Function.Embedding.some).toEmbedding

/-- No colouring: no set of rays without a right angle meets every triple. -/
def Uncolourable (y : W → E) (T : Finset (Finset W)) : Prop :=
  ¬∃ S : Set W, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪y a, y b⟫_ℝ ≠ 0) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ S

theorem mem_lift {T : Finset (Finset W)} {s : Finset (Option W)} : s ∈ lift T ↔ ∃ t ∈ T, t.map Function.Embedding.some = s := by
  simp [lift]

/-- **An external direction of an uncolourable family.** -/
theorem external {y : W → E} {X : E} {T : Finset (Finset W)} (hy : IsRays y) (hT : ∀ t ∈ T, IsBase y t) (un : Uncolourable y T) (X0 : X ≠ 0)
    (ext : ∀ a, ∀ r : ℝ, y a ≠ r • X) (np : ∀ h k, ⟪X, y h⟫_ℝ = 0 → ⟪X, y k⟫_ℝ = 0 → ⟪y h, y k⟫_ℝ ≠ 0) : Family (adj y X) none (lift T) where
  rays := by
    refine ⟨fun o => ?_, fun a b n r => ?_⟩
    · cases o
      exacts [X0, hy.ne_zero _]
    · rcases a with _ | a <;> rcases b with _ | b
      · exact absurd rfl n
      · exact ext b r
      · intro e
        have e : X = r • y a := e
        have r0 : r ≠ 0 := fun k => X0 (by rw [e, k, zero_smul])
        exact ext a r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
      · exact hy.not_parallel a b (fun e => n (e ▸ rfl)) r
  bases s hs := by
    obtain ⟨t, ht, rfl⟩ := mem_lift.1 hs
    have tb := hT t ht
    refine (SimpleGraph.isNClique_iff _).2 ⟨fun a ha b hb n => ?_, by rw [Finset.card_map, tb.card_eq]⟩
    obtain ⟨a, a1, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨b, b1, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    exact ⟨n, (tb.isClique (Finset.mem_coe.2 a1) (Finset.mem_coe.2 b1) fun e => n (congrArg _ e)).2⟩
  noPerp h k hh hk := by
    rcases h with _ | h
    · exact absurd (inner_self_eq_zero.1 hh) X0
    rcases k with _ | k
    · exact absurd (inner_self_eq_zero.1 hk) X0
    exact np h k hh hk
  noZero := by
    rintro ⟨S, -, h1, h2⟩
    refine un ⟨{a | some a ∈ S}, fun a ha b hb n => h1 _ ha _ hb fun e => n (Option.some.inj e), fun t ht => ?_⟩
    obtain ⟨a, ha, aS⟩ := h2 _ (mem_lift.2 ⟨t, ht, rfl⟩)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨b, hb, aS⟩

open Classical in
/-- The untouched triples are those without a ray at a right angle to `X`. -/
theorem untouched_lift (y : W → E) (X : E) (T : Finset (Finset W)) :
    (untouched (adj y X) none (lift T)).card = (T.filter fun t => ∀ a ∈ t, ⟪X, y a⟫_ℝ ≠ 0).card := by
  have : untouched (adj y X) none (lift T) = lift (T.filter fun t => ∀ a ∈ t, ⟪X, y a⟫_ℝ ≠ 0) := by
    ext s
    rw [mem_untouched, mem_lift, mem_lift]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      exact ⟨t, Finset.mem_filter.2 ⟨ht, fun a ha o => h ⟨some a, Finset.mem_map.2 ⟨a, ha, rfl⟩, o⟩⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      refine ⟨⟨t, h1, rfl⟩, ?_⟩
      rintro ⟨o, ho, k⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ho
      exact h2 a ha k
  rw [this]; exact Finset.card_map _

end IndividualDescents
