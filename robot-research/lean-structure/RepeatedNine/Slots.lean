import RepeatedNine.Sources

/-!
# 056bp41, sections 1 and 2: shared slots, and all right angles

READ THIS.  `same_slot`: change 2; `same_target_iff`: change 3; `all_angles`: section 2, bases with a common ray have no further right angles, so all right angles are those of the bases and the contacts;
`counts_of_graph`: section 3, the numbers `J`, `E` and the shared rays depend on the right angles only.  Nothing is assumed.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks NineContacts ExtremeEights Finset

namespace RepeatedNine

variable {V : Type} {x : V → E} {n : ℕ} {e : Fin n → Fin 3 → V}

/-- A ray outside the base `N` has a right angle with at most one ray of `N`. -/
theorem one_slot (h : Bases x e) {N : Fin n} {t : V} (out : ∀ a, e N a ≠ t) {a b : Fin 3} (ha : ⟪x (e N a), x t⟫_ℝ = 0) (hb : ⟪x (e N b), x t⟫_ℝ = 0) : a = b := by
  by_contra ab
  have sq := noSquare h.rays.1 h.rays.2
  have := third sq (h.clique N) (mem_setOf.2 ⟨a, rfl⟩) (mem_setOf.2 ⟨b, rfl⟩) ((h.inj N).ne ab) ⟨out a, ha⟩ ⟨out b, hb⟩
  obtain ⟨c, hc⟩ := mem_setOf.1 this
  exact out c hc

/-- **Change 2.**  Two old bases `B`, `C` with the common ray `t` (or `B = C`), both disjoint from the new base `N`: if `t` is the target of both contacts, they use the same slot of `N`. -/
theorem same_slot (h : Bases x e) {N B C : Fin n} (nB : ¬Share e N B) {a a' b c : Fin 3} (t : e B b = e C c) (h1 : ⟪x (e N a), x (e B b)⟫_ℝ = 0) (h2 : ⟪x (e N a'), x (e C c)⟫_ℝ = 0) : a = a' :=
  one_slot h (fun s q => nB ⟨s, b, q⟩) h1 (by rw [t]; exact h2)

/-- If two bases with a common ray `v = e N a₀ = e B b₀` are different, it is their only common ray. -/
theorem one_common (h : Bases x e) {N B : Fin n} (nb : N ≠ B) {a₀ b₀ a b : Fin 3} (v : e N a₀ = e B b₀) (w : e N a = e B b) : a = a₀ := by
  by_contra ne
  have sq := noSquare h.rays.1 h.rays.2
  exact nb (h.different (same sq (h.clique N) (h.clique B) ((h.inj N).ne ne) (mem_setOf.2 ⟨a, rfl⟩) (mem_setOf.2 ⟨a₀, rfl⟩) (mem_setOf.2 ⟨b, w.symm⟩) (mem_setOf.2 ⟨b₀, v.symm⟩)))

/-- **Change 3.**  The new base `N` shares the ray `v` with the old base `B`, and both are in contact with a third base `C`, at the slots `a` of `N` and `b` of `B`.  The two contacts hit the same ray of `C` exactly when
both use `v`; and if one uses `v` then so does the other. -/
theorem same_target_iff (h : Bases x e) {N B C : Fin n} (nb : N ≠ B) (nC : ¬Share e N C) (bC : ¬Share e B C) {a₀ b₀ a b c c' : Fin 3} (v : e N a₀ = e B b₀) (h1 : ⟪x (e N a), x (e C c)⟫_ℝ = 0)
    (h2 : ⟪x (e B b), x (e C c')⟫_ℝ = 0) : (c = c' ↔ a = a₀ ∧ b = b₀) ∧ (a = a₀ ↔ b = b₀) := by
  have sq := noSquare h.rays.1 h.rays.2
  have one : a = a₀ → b = b₀ ∧ c = c' := fun q => by
    subst q; rw [v] at h1
    obtain ⟨r1, r2⟩ := h.unique bC h1 h2
    exact ⟨(h.inj B r1).symm, h.inj C r2⟩
  have two : b = b₀ → a = a₀ := fun q => by
    subst q; rw [← v] at h2
    exact h.inj N (h.unique nC h1 h2).1
  refine ⟨⟨fun cc => ?_, fun q => (one q.1).2⟩, fun q => (one q).1, two⟩
  subst cc
  by_contra ne
  have a0 : a ≠ a₀ := fun q => ne ⟨q, (one q).1⟩
  have b0 : b ≠ b₀ := fun q => a0 (two q)
  -- two common perpendiculars `v` and the target of two different rays
  have d : e N a ≠ e B b := fun q => a0 (one_common h nb v q)
  exact nC ⟨a₀, c, sq (e N a) (e B b) (e N a₀) (e C c) d ⟨(h.inj N).ne a0, h.base N _ _ a0⟩ ⟨by rw [v]; exact (h.inj B).ne b0, by rw [v]; exact h.base B _ _ b0⟩ ⟨fun q => nC ⟨a, c, q⟩, h1⟩ ⟨fun q => bC ⟨b, c, q⟩, h2⟩⟩

/-- **Section 2**: a right angle between rays of two bases with a common ray is inside one of the bases. -/
theorem no_cross (h : Bases x e) {i j : Fin n} (s : Share e i j) {a b : Fin 3} (z : ⟪x (e i a), x (e j b)⟫_ℝ = 0) : (∃ c, e j c = e i a) ∨ ∃ c, e i c = e j b := by
  obtain ⟨a₀, b₀, v⟩ := s
  by_contra k; push Not at k
  have sq := noSquare h.rays.1 h.rays.2
  have a0 : a ≠ a₀ := fun q => k.1 b₀ (by rw [q, v])
  have b0 : b ≠ b₀ := fun q => k.2 a₀ (by rw [q, v])
  -- `e j b` and the common ray are both orthogonal to `e i a`; so `e j b` is orthogonal to two rays of the base `i`
  exact a0 (one_slot h (fun c => k.2 c) z (by rw [v]; exact h.base j _ _ b0.symm))

/-- **All right angles** among the rays of the bases: inside a base, or a contact of two disjoint bases. -/
theorem all_angles (h : Bases x e) {v w : V} (hv : v ∈ old e) (hw : w ∈ old e) (vw : v ≠ w) : ⟪x v, x w⟫_ℝ = 0 ↔ (∃ i a b, e i a = v ∧ e i b = w) ∨ s(v, w) ∈ contacts x e := by
  constructor
  · intro z
    obtain ⟨i, a, rfl⟩ := mem_old.1 hv; obtain ⟨j, b, rfl⟩ := mem_old.1 hw
    by_cases s : Share e i j
    · left
      rcases no_cross h s z with ⟨c, hc⟩ | ⟨c, hc⟩
      exacts [⟨j, c, b, hc, rfl⟩, ⟨i, a, c, rfl, hc⟩]
    · exact Or.inr (witness_of (fun q => s (by rw [q]; exact ⟨0, 0, rfl⟩)) s z)
  · rintro (⟨i, a, b, rfl, rfl⟩ | m)
    · exact h.base i a b fun q => vw (by rw [q])
    · obtain ⟨p, -, -, a, b, q, z⟩ := mem_contacts.1 m
      rcases Sym2.eq_iff.1 q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [z, by rw [real_inner_comm]; exact z]

/-- **Section 3**: the counts depend on the right angles only. -/
theorem counts_of_graph {W : Type} {y : W → E} {q : W → V} (hq : Function.Injective q) (e : Fin n → Fin 3 → W) (g : ∀ i j, ⟪y i, y j⟫_ℝ = 0 ↔ ⟪x (q i), x (q j)⟫_ℝ = 0) :
    (∀ i j, Share (fun i a => q (e i a)) i j ↔ Share e i j) ∧ (∀ i j, Marked x (fun i a => q (e i a)) i j ↔ Marked y e i j) ∧ touching x (fun i a => q (e i a)) = touching y e ∧
      (contacts x fun i a => q (e i a)).card = (contacts y e).card := by
  have s : ∀ i j, Share (fun i a => q (e i a)) i j ↔ Share e i j := fun i j => ⟨fun ⟨a, b, k⟩ => ⟨a, b, hq k⟩, fun ⟨a, b, k⟩ => ⟨a, b, congrArg q k⟩⟩
  have m : ∀ i j, Marked x (fun i a => q (e i a)) i j ↔ Marked y e i j := fun i j => by unfold Marked; rw [s]; simp only [ne_eq, g]
  refine ⟨s, m, by ext p; rw [mem_touching, mem_touching, m], ?_⟩
  rw [← card_image_of_injective (contacts y e) (Sym2.map.injective hq)]
  congr 1; ext z
  rw [mem_contacts, mem_image]
  constructor
  · rintro ⟨p, h1, h2, a, b, rfl, h3⟩
    exact ⟨s(e p.1 a, e p.2 b), mem_contacts.2 ⟨p, h1, fun k => h2 ((s _ _).2 k), a, b, rfl, (g _ _).2 h3⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p, h1, h2, a, b, rfl, h3⟩ := mem_contacts.1 hw
    exact ⟨p, h1, fun k => h2 ((s _ _).1 k), a, b, rfl, (g _ _).1 h3⟩

end RepeatedNine
