import IntegralTurns.Space

/-! # A ring in the sense of `IsRing` is a simple cycle of the graph of rays and frames -/

open SimpleGraph TriangleRules FrameRings

namespace IntegralTurns

variable {V : Type} {G : SimpleGraph V}

/-- The points of a walk in the graph of rays and frames are rays and frames in turn. -/
theorem alternate {a b : V ⊕ Frame G} (c : (rayFrameGraph G).Walk a b) (ha : a.isLeft) : ∀ i ≤ c.length, (c.getVert i).isLeft = decide (i % 2 = 0) := by
  intro i
  induction i with
  | zero => intro _; simpa using ha
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    have k := c.adj_getVert_succ (i := i) (by omega)
    generalize c.getVert i = p at h k
    generalize c.getVert (i + 1) = q at k
    rcases p with p | p <;> rcases q with q | q
    · exact k.elim
    · have : i % 2 = 0 := by simpa using h
      have : (i + 1) % 2 ≠ 0 := by omega
      simp [this]
    · have : ¬i % 2 = 0 := by simpa using h
      have : (i + 1) % 2 = 0 := by omega
      simp [this]
    · exact k.elim

/-- **Every simple cycle of the graph of rays and frames is a ring**: a cycle with `2 m` edges that starts at a ray gives `m` frames and `m` rays. -/
theorem ring_of_cycle {a : V} (c : (rayFrameGraph G).Walk (.inl a) (.inl a)) (hc : c.IsCycle) :
    ∃ m, c.length = 2 * m ∧ ∃ (F : ZMod m → Frame G) (v : ZMod m → V), IsRing (fun v F => v ∈ F) m F v ∧
      (∀ k, .inl (v k) ∈ c.support) ∧ ∀ k, .inr (F k) ∈ c.support := by
  have alt := alternate c rfl
  have h3 := hc.three_le_length
  have even : c.length % 2 = 0 := by
    have := alt c.length le_rfl; rw [c.getVert_length] at this; simpa using this
  obtain ⟨m, hm⟩ : ∃ m, c.length = 2 * m := ⟨c.length / 2, by omega⟩
  have hF : ∀ i, ∃ F : Frame G, i < m → c.getVert (2 * i + 1) = .inr F := fun i => by
    by_cases hi : i < m
    · have := alt (2 * i + 1) (by omega)
      have e : ¬(2 * i + 1) % 2 = 0 := by omega
      simp only [e, decide_false] at this
      obtain ⟨F, hF⟩ := Sum.isRight_iff.1 (by simpa using this)
      exact ⟨F, fun _ => hF⟩
    · have := alt 1 (by omega)
      obtain ⟨F, hF⟩ := Sum.isRight_iff.1 (by simpa using this)
      exact ⟨F, fun k => absurd k hi⟩
  have hv : ∀ i, ∃ v : V, i < m → c.getVert (2 * i + 2) = .inl v := fun i => by
    by_cases hi : i < m
    · have := alt (2 * i + 2) (by omega)
      have e : (2 * i + 2) % 2 = 0 := by omega
      simp only [e, decide_true] at this
      obtain ⟨F, hF⟩ := Sum.isLeft_iff.1 this
      exact ⟨F, fun _ => hF⟩
    · exact ⟨a, fun k => absurd k hi⟩
  choose F hF using hF
  choose v hv using hv
  have : NeZero m := ⟨by omega⟩
  have inj := hc.getVert_injOn
  refine ⟨m, hm, fun k => F k.val, fun k => v k.val, ⟨by omega, fun k l e => ?_, fun k l e => ?_, fun k => ?_, fun k => ?_⟩, fun k => ?_, fun k => ?_⟩
  · have hk := k.val_lt; have hl := l.val_lt
    have := inj (show 2 * k.val + 1 ∈ _ from ⟨by omega, by omega⟩) (show 2 * l.val + 1 ∈ _ from ⟨by omega, by omega⟩) (by
      rw [hF _ hk, hF _ hl]; exact congrArg _ e)
    exact ZMod.val_injective m (by omega)
  · have hk := k.val_lt; have hl := l.val_lt
    have := inj (show 2 * k.val + 2 ∈ _ from ⟨by omega, by omega⟩) (show 2 * l.val + 2 ∈ _ from ⟨by omega, by omega⟩) (by
      rw [hv _ hk, hv _ hl]; exact congrArg _ e)
    exact ZMod.val_injective m (by omega)
  · have hk := k.val_lt
    have h := c.adj_getVert_succ (i := 2 * k.val + 1) (by omega)
    rw [hF _ hk, hv _ hk] at h; exact h
  · have hk := k.val_lt
    by_cases hl : k.val + 1 < m
    · have h := c.adj_getVert_succ (i := 2 * k.val + 2) (by omega)
      have e : (k + 1).val = k.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt hl]
      have := hF _ hl
      rw [show 2 * (k.val + 1) + 1 = 2 * k.val + 2 + 1 by ring] at this
      rw [hv _ hk, this] at h
      change v k.val ∈ F (k + 1).val
      rw [e]; exact h
    · have e : (k + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega), show k.val + 1 = m by omega, Nat.mod_self]
      have h := c.adj_getVert_succ (i := 0) (by omega)
      have h1 := hF 0 (by omega)
      have h2 := hv _ hk
      rw [show 2 * k.val + 2 = c.length by omega, c.getVert_length] at h2
      rw [show 0 + 1 = 2 * 0 + 1 from rfl, h1, c.getVert_zero] at h
      change v k.val ∈ F (k + 1).val
      rw [e, ← Sum.inl.inj h2]; exact h
  · rw [← hv _ k.val_lt]; exact c.getVert_mem_support _
  · rw [← hF _ k.val_lt]; exact c.getVert_mem_support _

end IntegralTurns
