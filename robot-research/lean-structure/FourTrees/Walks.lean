import FourTrees.Statement

/-! # Walks and paths that avoid a vertex -/

open SimpleGraph IntegralTurns

namespace FourTrees

section
variable {W : Type*} {G : SimpleGraph W}

/-- An edge of a path cuts it in two: from each end of the edge a walk to an end of the path avoids the other end of the edge. -/
theorem edge_sides {a b : W} (p : G.Walk a b) : p.IsPath → ∀ u w, s(u, w) ∈ p.edges →
    (∃ (q : G.Walk u a) (r : G.Walk w b), w ∉ q.support ∧ u ∉ r.support) ∨ (∃ (q : G.Walk w a) (r : G.Walk u b), u ∉ q.support ∧ w ∉ r.support) := by
  induction p with
  | nil => intro _ u w h; simp at h
  | @cons a c b h p ih =>
    intro hp u w he
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with e | e
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨.nil, p, by simp [h.ne'], hp.2⟩
      · exact Or.inr ⟨.nil, p, by simp [h.ne'], hp.2⟩
    · have hu := p.fst_mem_support_of_mem_edges e
      have hw := p.snd_mem_support_of_mem_edges e
      rcases ih hp.1 u w e with ⟨q, r, h1, h2⟩ | ⟨q, r, h1, h2⟩
      · refine Or.inl ⟨q.concat h.symm, r, ?_, h2⟩
        rw [Walk.support_concat]; simp only [List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
        exact ⟨h1, fun e => hp.2 (e ▸ hw)⟩
      · refine Or.inr ⟨q.concat h.symm, r, ?_, h2⟩
        rw [Walk.support_concat]; simp only [List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
        exact ⟨h1, fun e => hp.2 (e ▸ hu)⟩

/-- An inner vertex of a path has two neighbours on it, one towards each end. -/
theorem inner_sides {a b : W} (p : G.Walk a b) : p.IsPath → ∀ u ∈ p.support, u ≠ a → u ≠ b →
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ s(u, w₁) ∈ p.edges ∧ s(u, w₂) ∈ p.edges ∧ (∃ q : G.Walk w₁ a, u ∉ q.support) ∧ ∃ q : G.Walk w₂ b, u ∉ q.support := by
  induction p with
  | nil => intro _ u h ha _; simp at h; exact absurd h ha
  | @cons a c b h p ih =>
    intro hp u hu ha hb
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.support_cons, List.mem_cons] at hu
    have hu := hu.resolve_left ha
    by_cases e : u = c
    · subst e
      cases p with
      | nil => exact absurd rfl hb
      | @cons _ d _ h' p =>
        rw [Walk.cons_isPath_iff] at hp
        refine ⟨a, d, ?_, ?_, ?_, ⟨.nil, by simp [ha]⟩, p, hp.1.2⟩
        · rintro rfl; exact hp.2 (by simp)
        · simp [Sym2.eq_swap]
        · simp
    · obtain ⟨w₁, w₂, h1, h2, h3, ⟨q, h4⟩, h5⟩ := ih hp.1 u hu e hb
      refine ⟨w₁, w₂, h1, ?_, ?_, ⟨q.concat h.symm, ?_⟩, h5⟩
      · rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ h2
      · rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ h3
      · rw [Walk.support_concat]; simp only [List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
        exact ⟨h4, ha⟩

end

variable {V Φ : Type} {mem : V → Φ → Prop} {S : Φ → Φ → Prop} {K K' : V → Φ → Prop}

/-- A walk that avoids the ray `v` stays if only incidences of `v` are changed. -/
theorem reach_change {v : V} (h : ∀ w F, w ≠ v → K w F → K' w F) {a b : V ⊕ Φ} (q : (keptGraph K).Walk a b) :
    .inl v ∉ q.support → (keptGraph K').Reachable a b := by
  induction q with
  | nil => intro _; exact Reachable.refl _
  | @cons a c b e q ih =>
    intro hv
    rw [Walk.support_cons, List.mem_cons, not_or] at hv
    refine Reachable.trans (Adj.reachable ?_) (ih hv.2)
    rcases a with w | F <;> rcases c with w' | F'
    · exact e.elim
    · exact h w F' (fun k => hv.1 (k ▸ rfl)) e
    · exact h w' F (fun k => hv.2 (k ▸ q.start_mem_support)) e
    · exact e.elim

/-- The first step of a walk from a ray to a frame. -/
theorem first_step {v : V} {G : Φ} (h : (keptGraph K).Reachable (.inl v) (.inr G)) :
    ∃ F, K v F ∧ ∃ q : (keptGraph K).Walk (.inr F) (.inr G), .inl v ∉ q.support := by
  classical
  obtain ⟨p⟩ := h
  have hp := p.bypass_isPath
  generalize p.bypass = p at hp
  cases p with
  | @cons _ c _ e p =>
    rw [Walk.cons_isPath_iff] at hp
    rcases c with w | F
    · exact e.elim
    · exact ⟨F, e, p, hp.2⟩

/-- The first step of a walk from a frame to another one. -/
theorem first_ray {F G : Φ} (hne : F ≠ G) (h : (keptGraph K).Reachable (.inr F) (.inr G)) :
    ∃ v, K v F ∧ ∃ q : (keptGraph K).Walk (.inl v) (.inr G), .inr F ∉ q.support := by
  classical
  obtain ⟨p⟩ := h
  have hp := p.bypass_isPath
  generalize p.bypass = p at hp
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ c _ e p =>
    rw [Walk.cons_isPath_iff] at hp
    rcases c with w | F'
    · exact ⟨w, e, p, hp.2⟩
    · exact e.elim

/-- A walk from the frame `F` that starts with the ray `v` and does not come back to `F` is a chain with the first pivot `v`. -/
theorem chain_start (hK : Thin mem S K) {v : V} {F G : Φ} (h : K v F) (q : (keptGraph K).Walk (.inl v) (.inr G)) (hq : .inr F ∉ q.support) :
    ∃ b, Chain mem S v b F G := by
  classical
  obtain ⟨F', k1, k2, k3⟩ := (hK.walk q.bypass q.bypass_isPath G rfl).2 v rfl
  have ne : ¬S F F' := fun s => hq (hK.only v F F' h k1 s ▸ q.support_bypass_subset k2)
  rcases k3 with rfl | ⟨a, b, -, a2, -, a4⟩
  · exact ⟨v, .one (hK.sub _ _ h) (hK.sub _ _ k1) ne⟩
  · exact ⟨b, a4.cons a2.symm (hK.sub _ _ h) (hK.sub _ _ k1) ne⟩

end FourTrees
