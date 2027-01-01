import ThreeNeighbours.Statement

/-!
# The surviving neighbours span all three dimensions (090, section 1)

READ THIS.  `not_planar`: after an independent selection with at most eight unhit bases, no direction is at a right angle to all of `H`; `span_top`: `H` spans the space; `three_le`, `two_origins`:
so `H` has three members, and they are not all neighbours of one ray.  General: with `BasePrice (m+1)` for `m` unhit bases.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules Exchange

namespace ThreeNeighbours

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {S : Finset V}

theorem mem_survivors {G : SimpleGraph V} {y : V} : y ∈ survivors G F S ↔ (∃ t ∈ F, (∀ s ∈ S, s ∉ t) ∧ y ∈ t) ∧ ∃ s ∈ S, G.Adj s y := by
  simp only [survivors, raysOf, unhit, Finset.mem_filter, Finset.mem_biUnion, id, and_assoc]

theorem mem_unhit {t : Finset V} : t ∈ unhit F S ↔ t ∈ F ∧ ∀ s ∈ S, s ∉ t := Finset.mem_filter

/-- **No direction is at a right angle to all of `H`.**  If `n` is no ray of the family it is added to it. -/
theorem not_planar_of {k : ℕ} (P : Cutting.BasePrice k) (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : NineRequired.Uncolourable x F)
    (hS : Cutting.NoRightAngle x (S : Set V)) (h8 : (unhit F S).card < k) {n : E} (hn : n ≠ 0) : ∃ y ∈ survivors (orthGraph x) F S, ⟪n, x y⟫_ℝ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  -- a colouring `c` of the unhit bases that is compatible with `n` colours the whole list
  have main : ∀ c : Set V, Cutting.NoRightAngle x c → (∀ a ∈ c, ⟪n, x a⟫_ℝ ≠ 0) → (∀ t ∈ unhit F S, ∃ a ∈ t, a ∈ c) → False := by
    intro c h1 h2 h3
    have cross : ∀ a ∈ c, a ∈ raysOf (unhit F S) → ∀ s ∈ S, s ≠ a → ⟪x s, x a⟫_ℝ ≠ 0 := fun a ha har s hs e h0 =>
      h2 a ha (hcon a (Finset.mem_filter.2 ⟨har, s, hs, e, h0⟩))
    obtain ⟨t, ht, miss⟩ := hU ((S : Set V) ∪ {a | a ∈ c ∧ a ∈ raysOf (unhit F S)}) (by
      rintro a (ha | ⟨ha, ha'⟩) b (hb | ⟨hb, hb'⟩) e
      · exact hS a ha b hb e
      · exact cross b hb hb' a ha e
      · rw [real_inner_comm]; exact cross a ha ha' b hb e.symm
      · exact h1 a ha b hb e)
    have hu : t ∈ unhit F S := Finset.mem_filter.2 ⟨ht, fun s hs hst => miss s hst (Or.inl hs)⟩
    obtain ⟨a, hat, hac⟩ := h3 t hu
    exact miss a hat (Or.inr ⟨hac, Finset.mem_biUnion.2 ⟨t, hu, hat⟩⟩)
  by_cases hv : ∃ v, ∃ r : ℝ, x v = r • n
  · -- `n` is on the line of a ray `v`
    obtain ⟨v, r, hr⟩ := hv
    have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero v (by rw [hr, zero_smul])
    have h := mt (P x v ((unhit F S).filter fun t => v ∉ t) hx fun t ht => ⟨hF t (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1, (Finset.mem_filter.1 ht).2⟩)
      (not_le.2 (lt_of_le_of_lt (Finset.card_filter_le _ _) h8))
    unfold Cutting.Forces at h
    push Not at h
    obtain ⟨c, h1, h2, h3⟩ := h
    refine main c h1 (fun a ha h0 => ?_) fun t ht => ?_
    · by_cases e : v = a
      · subst e; rw [hr, inner_smul_right, mul_eq_zero] at h0
        rcases h0 with h0 | h0
        exacts [r0 h0, hn (inner_self_eq_zero.1 h0)]
      · exact h1 v h2 a ha e (by rw [hr, inner_smul_left, h0, mul_zero])
    · by_cases e : v ∈ t
      · exact ⟨v, e, h2⟩
      · exact h3 t (by simpa using ⟨ht, e⟩)
  · -- `n` is added to the family
    push Not at hv
    let x' : Option V → E := fun o => o.elim n x
    have hx' : Cutting.IsRays x' := by
      refine ⟨fun v => by cases v; exacts [hn, hx.ne_zero _], fun v w e r => ?_⟩
      cases v <;> cases w
      · exact absurd rfl e
      · exact hv _ r
      · intro h
        have h : n = r • x _ := h
        have r0 : r ≠ 0 := by rintro rfl; exact hn (by rw [h, zero_smul])
        exact hv _ r⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul])
      · exact hx.not_parallel _ _ (fun h => e (congrArg some h)) r
    let up : Finset V ↪ Finset (Option V) := Finset.mapEmbedding Function.Embedding.some |>.toEmbedding
    have mem_up : ∀ {t : Finset V} {o}, o ∈ up t ↔ ∃ a ∈ t, some a = o := fun {t o} => by
      change o ∈ t.map Function.Embedding.some ↔ _
      simp
    have h := mt (P x' none ((unhit F S).map up) hx' fun t ht => ?_) (by rw [Finset.card_map]; exact not_le.2 h8)
    · unfold Cutting.Forces at h
      push Not at h
      obtain ⟨c, h1, h2, h3⟩ := h
      refine main {a | some a ∈ c} (fun a ha b hb e => h1 _ ha _ hb fun h => e (Option.some.inj h)) (fun a ha => h1 none h2 (some a) ha (by simp)) fun t ht => ?_
      obtain ⟨o, h4, h5⟩ := h3 (up t) (by simpa using ht)
      obtain ⟨a, ha, rfl⟩ := mem_up.1 h4
      exact ⟨a, ha, h5⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
      have b := hF s (Finset.mem_filter.1 hs).1
      refine ⟨⟨fun o ho o' ho' e => ?_, ?_⟩, fun h => by obtain ⟨a, -, h⟩ := mem_up.1 h; cases h⟩
      · obtain ⟨a, ha, rfl⟩ := mem_up.1 ho; obtain ⟨a', ha', rfl⟩ := mem_up.1 ho'
        have e' : a ≠ a' := fun h => e (by rw [h])
        exact ⟨e, (b.1 ha ha' e').2⟩
      · change (s.map Function.Embedding.some).card = 3
        rw [Finset.card_map]; exact b.2

section
variable (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : NineRequired.Uncolourable x F) (hS : Cutting.NoRightAngle x (S : Set V)) (h8 : (unhit F S).card ≤ 8)
include hx hF hU hS h8

theorem not_planar {n : E} (hn : n ≠ 0) : ∃ y ∈ survivors (orthGraph x) F S, ⟪n, x y⟫_ℝ ≠ 0 := not_planar_of NineRequired.basePrice_nine hx hF hU hS (by omega) hn

/-- **090, section 1**: the neighbours of the selection on the unhit bases span all three dimensions. -/
theorem span_top : Submodule.span ℝ (x '' (survivors (orthGraph x) F S : Set V)) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro n hn
  by_contra h0
  obtain ⟨y, hy, h⟩ := not_planar hx hF hU hS h8 h0
  exact h (by rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hn _ (Submodule.subset_span ⟨y, hy, rfl⟩))

theorem three_le : 3 ≤ (survivors (orthGraph x) F S).card := by
  have h := finrank_span_finset_le_card (R := ℝ) ((survivors (orthGraph x) F S).image x)
  have e : (((survivors (orthGraph x) F S).image x : Finset E) : Set E) = x '' (survivors (orthGraph x) F S : Set V) := by simp
  rw [Set.finrank, e, span_top hx hF hU hS h8, finrank_top, finrank_euclideanSpace_fin] at h
  exact h.trans Finset.card_image_le

/-- **At least two members of `S` contribute**: no ray at all, selected or not, is at a right angle to all of `H`. -/
theorem two_origins (v : V) : ∃ y ∈ survivors (orthGraph x) F S, ∃ s ∈ S, s ≠ v ∧ (orthGraph x).Adj s y ∧ ¬(orthGraph x).Adj v y := by
  obtain ⟨y, hy, h⟩ := not_planar hx hF hU hS h8 (hx.ne_zero v)
  obtain ⟨-, s, hs, a⟩ := mem_survivors.1 hy
  exact ⟨y, hy, s, hs, fun e => h (by rw [← e]; exact a.2), a, fun b => h b.2⟩

end

end ThreeNeighbours
