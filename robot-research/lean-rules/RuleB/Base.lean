import TriangleRules.Frame
import RuleB.Coord
import RuleB.Statement

/-! The base lemma: twelve colourings. -/

open scoped InnerProductSpace

namespace TriangleRules

theorem IsFrame.swap12 {a b c : E} (h : IsFrame a b c) : IsFrame b a c := by
  obtain ⟨na, nb, nc, ab, ac, bc⟩ := h
  exact ⟨nb, na, nc, by rw [real_inner_comm]; exact ab, bc, ac⟩

theorem IsFrame.swap13 {a b c : E} (h : IsFrame a b c) : IsFrame c b a := by
  obtain ⟨na, nb, nc, ab, ac, bc⟩ := h
  exact ⟨nc, nb, na, by rw [real_inner_comm]; exact bc, by rw [real_inner_comm]; exact ac,
    by rw [real_inner_comm]; exact ab⟩

theorem Kind2.swap {V : Type} {x : V → E} {T : Finset (Finset V)} {a b c : E} {s : ℝ}
    (h : Kind2 x T a b c s) : Kind2 x T a c b s := by
  obtain ⟨t, ht, u, hu, h1, h2, h3⟩ := h
  exact ⟨t, ht, u, hu, h1, by rwa [mul_comm ⟪x u, c⟫_ℝ], fun v hv hne =>
    ⟨(h3 v hv hne).1, (h3 v hv hne).2.2, (h3 v hv hne).2.1⟩⟩

/-- One colouring: the closed octant with signs `s₁, s₂, s₃`, without the plane orthogonal
to `a`. -/
theorem base_signs {V : Type} (x : V → E) (T : Finset (Finset V)) {a b c : E}
    (hT : Realizes x T) (hU : VectorUncolourable x T) (h : IsFrame a b c) {s1 s2 s3 : ℝ}
    (h1 : s1 * s1 = 1) (h2 : s2 * s2 = 1) (h3 : s3 * s3 = 1) :
    (∃ t ∈ T, (∀ v ∈ t, OffPlanes a b c (x v)) ∧
      ∀ v ∈ t, ¬Pos (s1 * ⟪x v, a⟫_ℝ) (s2 * ⟪x v, b⟫_ℝ) (s3 * ⟪x v, c⟫_ℝ)) ∨
    Kind2 x T a b c (s2 * s3) := by
  classical
  have n1 : s1 ≠ 0 := by rintro rfl; simp at h1
  have n2 : s2 ≠ 0 := by rintro rfl; simp at h2
  have n3 : s3 ≠ 0 := by rintro rfl; simp at h3
  have e : ∀ {p q : E}, ⟪p, q⟫_ℝ = 0 → s1 * ⟪p, a⟫_ℝ * (s1 * ⟪q, a⟫_ℝ)
      + s2 * ⟪p, b⟫_ℝ * (s2 * ⟪q, b⟫_ℝ) + s3 * ⟪p, c⟫_ℝ * (s3 * ⟪q, c⟫_ℝ) = 0 := by
    intro p q hpq
    rw [h.inner] at hpq
    linear_combination hpq + (⟪p, a⟫_ℝ * ⟪q, a⟫_ℝ) * h1 + (⟪p, b⟫_ℝ * ⟪q, b⟫_ℝ) * h2
      + (⟪p, c⟫_ℝ * ⟪q, c⟫_ℝ) * h3
  obtain ⟨t, ht, hm⟩ := hU {v | InA (s1 * ⟪x v, a⟫_ℝ) (s2 * ⟪x v, b⟫_ℝ) (s3 * ⟪x v, c⟫_ℝ)}
    (fun v hv w hw _ h0 => inA_not_orth hv hw (e h0))
  obtain ⟨c3, h0, ho⟩ := hT t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 c3
  simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq] at hm h0
  have uv := ho u (by simp) v (by simp) huv
  have uw := ho u (by simp) w (by simp) huw
  have vw := ho v (by simp) w (by simp) hvw
  have nz : ∀ {p : E}, p ≠ 0 → ¬(s1 * ⟪p, a⟫_ℝ = 0 ∧ s2 * ⟪p, b⟫_ℝ = 0 ∧ s3 * ⟪p, c⟫_ℝ = 0) := by
    intro p hp; simpa [n1, n2, n3] using h.ne hp
  have off : ∀ {p : E}, (s1 * ⟪p, a⟫_ℝ ≠ 0 ∧ s2 * ⟪p, b⟫_ℝ ≠ 0 ∧ s3 * ⟪p, c⟫_ℝ ≠ 0) →
      OffPlanes a b c p := by
    intro p hp; simpa [OffPlanes, n1, n2, n3] using hp
  have face : ∀ {p : E}, 0 < s2 * ⟪p, b⟫_ℝ * (s3 * ⟪p, c⟫_ℝ) →
      0 < s2 * s3 * (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) := by
    intro p hp; linarith
  have zero : ∀ {p : E}, s1 * ⟪p, a⟫_ℝ = 0 → ⟪p, a⟫_ℝ = 0 := by
    intro p hp; simpa [n1] using hp
  rcases base_coord (nz h0.1) (nz h0.2.1) (nz h0.2.2) (e uv) (e uw) (e vw) hm.1 hm.2.1 hm.2.2 with
    ⟨ou, ov, ow, pu, pv, pw⟩ | ⟨z, f, o1, o2⟩ | ⟨z, f, o1, o2⟩ | ⟨z, f, o1, o2⟩
  · exact Or.inl ⟨_, ht, by simp [off ou, off ov, off ow], by simp [pu, pv, pw]⟩
  · refine Or.inr ⟨_, ht, u, by simp, zero z, face f, ?_⟩
    intro y hy hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact off o1
    · exact off o2
  · refine Or.inr ⟨_, ht, v, by simp, zero z, face f, ?_⟩
    intro y hy hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact off o1
    · exact absurd rfl hne
    · exact off o2
  · refine Or.inr ⟨_, ht, w, by simp, zero z, face f, ?_⟩
    intro y hy hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact off o1
    · exact off o2
    · exact absurd rfl hne

theorem baseLemma : BaseLemma := by
  intro V x T a b c hT hU h k
  refine ⟨?_, ?_, ?_⟩
  · rcases base_signs x T hT hU h (sg_sq k 0) (sg_sq k 1) (sg_sq k 2) with ⟨t, ht, o, m⟩ | h2
    · exact Or.inl ⟨t, ht, o, m⟩
    · exact Or.inr h2
  · rcases base_signs x T hT hU h.swap12 (sg_sq k 1) (sg_sq k 0) (sg_sq k 2) with ⟨t, ht, o, m⟩ | h2
    · exact Or.inl ⟨t, ht, fun v hv => ⟨(o v hv).2.1, (o v hv).1, (o v hv).2.2⟩,
        fun v hv hc => m v hv (pos_swap12.2 hc)⟩
    · exact Or.inr h2
  · rcases base_signs x T hT hU h.swap13 (sg_sq k 2) (sg_sq k 1) (sg_sq k 0) with ⟨t, ht, o, m⟩ | h2
    · exact Or.inl ⟨t, ht, fun v hv => ⟨(o v hv).2.2, (o v hv).2.1, (o v hv).1⟩,
        fun v hv hc => m v hv (pos_swap13.2 hc)⟩
    · right
      have := h2.swap
      rwa [mul_comm] at this

end TriangleRules
