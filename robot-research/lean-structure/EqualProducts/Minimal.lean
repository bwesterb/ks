import EqualProducts.Vec
/-! A minimal uncolourable subsystem: every ray is in a base, and has a third neighbour. -/
namespace EqualProducts

variable {V : Type}

/-- No colouring, in coordinates. -/
def Unc (y : V → R3) (X : Finset V) : Prop :=
  ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → dot (y v) (y w) ≠ 0) →
    ∃ u ∈ X, ∃ v ∈ X, ∃ w ∈ X, dot (y u) (y v) = 0 ∧ dot (y u) (y w) = 0 ∧ dot (y v) (y w) = 0 ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c

theorem dot_self_ne {v : R3} (h : v ≠ 0) : dot v v ≠ 0 := by
  intro e; apply h
  unfold dot at e
  have : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  ext i; fin_cases i <;> simp [this]

theorem exists_min {y : V → R3} {X : Finset V} (h : Unc y X) : ∃ Y ⊆ X, Unc y Y ∧ ∀ Z ⊂ Y, ¬Unc y Z := by
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases q : ∃ Z ⊂ X, Unc y Z
    · obtain ⟨Z, h1, h2⟩ := q
      obtain ⟨Y, k1, k2⟩ := ih Z h1 h2
      exact ⟨Y, k1.trans h1.subset, k2⟩
    · push Not at q; exact ⟨X, subset_rfl, h, q⟩

variable {y : V → R3} {Y : Finset V}

open Classical in
/-- Without the ray `q` there is a colouring, `q` itself not selected. -/
theorem drop (hY : ∀ Z ⊂ Y, ¬Unc y Z) {q : V} (hq : q ∈ Y) :
    ∃ c : Set V, q ∉ c ∧ (∀ v ∈ c, v ∈ Y) ∧ (∀ v ∈ c, ∀ w ∈ c, v ≠ w → dot (y v) (y w) ≠ 0) ∧
      ∀ u ∈ Y, ∀ v ∈ Y, ∀ w ∈ Y, u ≠ q → v ≠ q → w ≠ q → dot (y u) (y v) = 0 → dot (y u) (y w) = 0 → dot (y v) (y w) = 0 →
        u ∈ c ∨ v ∈ c ∨ w ∈ c := by
  have := hY _ (Finset.erase_ssubset hq)
  unfold Unc at this; push Not at this
  obtain ⟨c, hc, h⟩ := this
  refine ⟨{v | v ∈ c ∧ v ∈ Y ∧ v ≠ q}, fun t => t.2.2 rfl, fun v t => t.2.1, fun v hv w hw => hc v hv.1 w hw.1, ?_⟩
  intro u hu v hv w hw u1 v1 w1 a b d
  have k := h u (Finset.mem_erase.2 ⟨u1, hu⟩) v (Finset.mem_erase.2 ⟨v1, hv⟩) w (Finset.mem_erase.2 ⟨w1, hw⟩) a b d
  by_cases p1 : u ∈ c
  · exact .inl ⟨p1, hu, u1⟩
  by_cases p2 : v ∈ c
  · exact .inr (.inl ⟨p2, hv, v1⟩)
  · exact .inr (.inr ⟨k p1 p2, hw, w1⟩)

theorem min_base (h : Unc y Y) (hY : ∀ Z ⊂ Y, ¬Unc y Z) {q : V} (hq : q ∈ Y) :
    ∃ a ∈ Y, ∃ b ∈ Y, dot (y q) (y a) = 0 ∧ dot (y q) (y b) = 0 ∧ dot (y a) (y b) = 0 := by
  obtain ⟨c, h1, h2, h3, h4⟩ := drop hY hq
  obtain ⟨u, hu, v, hv, w, hw, a, b, d, p1, p2, p3⟩ := h c h3
  by_cases q1 : u = q
  · subst q1; exact ⟨v, hv, w, hw, a, b, d⟩
  by_cases q2 : v = q
  · subst q2; exact ⟨u, hu, w, hw, by rw [dot_comm]; exact a, d, b⟩
  by_cases q3 : w = q
  · subst q3; exact ⟨u, hu, v, hv, by rw [dot_comm]; exact b, by rw [dot_comm]; exact d, a⟩
  have := h4 u hu v hv w hw q1 q2 q3 a b d; tauto

theorem min_third (h0 : ∀ v, y v ≠ 0) (h : Unc y Y) (hY : ∀ Z ⊂ Y, ¬Unc y Z) {q a b : V} (hq : q ∈ Y) :
    ∃ u ∈ Y, dot (y q) (y u) = 0 ∧ u ≠ a ∧ u ≠ b := by
  by_contra no
  push Not at no
  obtain ⟨c, h1, h2, h3, h4⟩ := drop hY hq
  -- a base through `q` is `q, a, b`
  have key : ∀ v ∈ Y, ∀ w ∈ Y, dot (y q) (y v) = 0 → dot (y q) (y w) = 0 → dot (y v) (y w) = 0 → v ∉ c → w ∉ c → a ∉ c ∧ b ∉ c := by
    intro v hv w hw p1 p2 p3 n1 n2
    have ne : v ≠ w := by rintro rfl; exact dot_self_ne (h0 v) p3
    have k1 := no v hv p1; have k2 := no w hw p2
    by_cases e1 : v = a
    · subst e1
      have := k2 (Ne.symm ne); subst this; exact ⟨n1, n2⟩
    · have := k1 e1; subst this
      have : w = a := by by_contra e; exact ne (k2 e).symm
      subst this; exact ⟨n2, n1⟩
  by_cases ab : a ∈ c ∨ b ∈ c
  · obtain ⟨u, hu, v, hv, w, hw, p, r, s, n1, n2, n3⟩ := h c h3
    by_cases q1 : u = q
    · subst q1; have := key v hv w hw p r s n2 n3; tauto
    by_cases q2 : v = q
    · subst q2; have := key u hu w hw (by rw [dot_comm]; exact p) s r n1 n3; tauto
    by_cases q3 : w = q
    · subst q3; have := key u hu v hv (by rw [dot_comm]; exact r) (by rw [dot_comm]; exact s) p n1 n2; tauto
    have := h4 u hu v hv w hw q1 q2 q3 p r s; tauto
  · have nb : ∀ v ∈ c, dot (y q) (y v) ≠ 0 := by
      intro v hv e
      have := no v (h2 v hv) e
      by_cases e1 : v = a
      · subst e1; exact ab (.inl hv)
      · exact ab (.inr (this e1 ▸ hv))
    obtain ⟨u, hu, v, hv, w, hw, p, r, s, n1, n2, n3⟩ := h (insert q c) (by
      rintro v (rfl | hv) w (rfl | hw) ne
      · exact absurd rfl ne
      · exact nb w hw
      · rw [dot_comm]; exact nb v hv
      · exact h3 v hv w hw ne)
    simp only [Set.mem_insert_iff, not_or] at n1 n2 n3
    have := h4 u hu v hv w hw n1.1 n2.1 n3.1 p r s; tauto

end EqualProducts
