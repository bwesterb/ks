import Ring.Main

/-! A control and the axioms.  The square `0-1-3-2-0` is refuted by the ring test at the
centre 0 with neighbours 1 and 2, by a finite check; so it is not embeddable. -/

namespace Ring

/-- The square. -/
def square : Graph := ⟨4, [(0, 1), (0, 2), (1, 3), (2, 3)]⟩

theorem square_fails : ¬ RingPasses square 0 1 2 := by
  have k2 : ∀ l < 24, ¬ (Compat 2 16 l ∧ Compat 2 18 l) := by decide
  have k1 : ∀ l < 12, ¬ (Compat 1 8 l ∧ Compat 1 10 l) := by decide
  rintro (⟨lab, h⟩ | ⟨lab, h⟩)
  · have ha := h.chosen_dir (1, 0) (by simp)
    have hb := h.chosen_dir (2, 2) (by simp)
    have c1 := h.compat (1, 3) (by simp [square]) (by simp [square]) (by simp [square])
      (by simp) (by simp)
    have c2 := h.compat (2, 3) (by simp [square]) (by simp [square]) (by simp [square])
      (by simp) (by simp)
    simp only at ha hb c1 c2
    rw [ha] at c1; rw [hb] at c2
    exact k2 (lab 3) (h.lt 3 (by simp [square]) (by simp)) ⟨c1, c2⟩
  · have ha := h.chosen_dir (1, 0) (by simp)
    have hb := h.chosen_dir (2, 2) (by simp)
    have c1 := h.compat (1, 3) (by simp [square]) (by simp [square]) (by simp [square])
      (by simp) (by simp)
    have c2 := h.compat (2, 3) (by simp [square]) (by simp [square]) (by simp [square])
      (by simp) (by simp)
    simp only at ha hb c1 c2
    rw [ha] at c1; rw [hb] at c2
    exact k1 (lab 3) (h.lt 3 (by simp [square]) (by simp)) ⟨c1, c2⟩

theorem square_not_embeddable : ¬ Embeddable square :=
  ring_refutes (by simp [square]) (by simp [square]) (by simp [square]) (by simp)
    (Or.inl (by simp [square])) (Or.inl (by simp [square])) square_fails

/-- The path `1-0-2` passes: the test does not refute everything. -/
theorem path_passes : RingPasses ⟨3, [(0, 1), (0, 2)]⟩ 0 1 2 := by
  show RingPasses ⟨3, [(0, 1), (0, 2)]⟩ 0 1 2
  refine Or.inl ⟨fun v => if v = 1 then 16 else 18, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv h0; simp only at hv; have : v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl <;> simp
  · intro v hv h; split_ifs <;> simp
  · simp
  · intro c hc w hw h1 h2
    simp [Graph.Adj] at hc h1 h2
    rcases hc with rfl | rfl <;> simp at h2 <;> omega
  · intro e he; simp at he; rcases he with rfl | rfl <;> simp
  · intro v hv w hw h1 h2 h3; simp only at hv hw; have : v = 1 ∨ v = 2 := by omega
    have : w = 1 ∨ w = 2 := by omega
    intro h; split_ifs at h <;> omega

end Ring

#print axioms Ring.ring_sound
#print axioms Ring.ring_sound'
#print axioms Ring.ring_refutes
#print axioms Ring.ring1_sound
#print axioms Ring.square_not_embeddable
#print axioms Ring.path_passes
-- the table, to compare with ring.cpp
#eval (List.range 12).map fun l => (List.range 12).map fun m => if Ring.Compat 1 l m then 1 else 0
#eval (List.range 24).map fun l => (List.range 24).map fun m => if Ring.Compat 2 l m then 1 else 0
