import CubicSystem.Main

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules CosineField RealEmbeddings Boundary

namespace CubicSystem.Examples

/-- Over the rational numbers the 39 rays cannot be placed with the axes at `e₀ e₁ e₂`. -/
theorem not_rational : ¬∃ X : Ray → Fin 3 → ℚ, Places X := by
  rw [placeable_iff]
  rintro ⟨a, ha⟩
  exact (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_three).1 irr a ha

/-- The hypotheses of `private_rays` can be met: the base `A₀ B₀ C₁` has three private rays. -/
theorem private_example : (∀ i, ¬Shared baseSets ![A 0, B 0, C 1] i) ∧ Uncol (orthGraph ray) baseSets ∧
    VertexNeeded (orthGraph ray) baseSets := by
  refine ⟨?_, uncol, fun v => ?_⟩
  · have h : ∀ x ∈ baseBits, ∀ i : Fin 3, x.testBit (code (![A 0, B 0, C 1] i)) = true → x = bmask ![A 0, B 0, C 1] := by decide +kernel
    rintro i ⟨_, ⟨b, hb, rfl⟩, m, ne⟩
    exact ne (range_eq (h _ (bmask_mem hb) i ((bmask_bit b _).2 m)))
  · obtain ⟨c, h1, h2, h3⟩ := ray_needed v
    refine ⟨c, fun w hw e => h1 (by rw [← Set.mem_singleton_iff.1 e]; exact hw),
      fun v hv w hw h => h2 v hv w hw (orthGraph_adj_iff.1 h), ?_⟩
    rintro _ ⟨b, hb, rfl⟩ o
    obtain ⟨i, hi⟩ := h3 b hb fun i e => o _ ⟨i, rfl⟩ (by rw [e]; rfl)
    exact ⟨_, ⟨i, rfl⟩, hi⟩

/-- Four vertices, all joined but 2 and 3. -/
def G4 : SimpleGraph (Fin 4) where
  Adj v w := v ≠ w ∧ v.val + w.val ≠ 5
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The criterion needs "a listed base with two rays of `b` is `b`"** (true in 3-space, false for abstract hypergraphs and for bases
of 4-space): `b = 012` and one more base `013`.  The empty colouring of the vertex 3 extends (give 0 the value 1), but its row
has two `O`. -/
theorem single_needed : let T : Set (Set (Fin 4)) := {Set.range ![0, 1, 2], Set.range ![0, 1, 3]}
    ColOff G4 T (Set.range ![0, 1, 2]) ∅ ∧ Col G4 T {0} ∧ Blocked (state G4 T ![0, 1, 2] ∅) := by
  intro T
  have ne : Set.range ![(0 : Fin 4), 1, 3] ≠ Set.range ![0, 1, 2] := by
    intro h
    have : (3 : Fin 4) ∈ Set.range ![(0 : Fin 4), 1, 2] := h ▸ ⟨2, rfl⟩
    obtain ⟨i, hi⟩ := this
    fin_cases i <;> exact absurd hi (by decide)
  refine ⟨⟨by simp, by simp, ?_⟩, ⟨?_, ?_⟩, Or.inr (Or.inl ⟨0, 1, by decide, ?_, ?_⟩)⟩
  · rintro _ (rfl | rfl) o
    · exact absurd ⟨0, rfl⟩ (o 0 ⟨0, rfl⟩)
    · exact absurd ⟨0, rfl⟩ (o 0 ⟨0, rfl⟩)
  · rintro v rfl w rfl; exact G4.loopless.irrefl _
  · rintro _ (rfl | rfl)
    · exact ⟨0, ⟨0, rfl⟩, rfl⟩
    · exact ⟨0, ⟨0, rfl⟩, rfl⟩
  · exact (state_O ..).2 ⟨by rintro ⟨v, hv, -⟩; exact hv, _, Or.inr rfl, ⟨0, rfl⟩, ne⟩
  · exact (state_O ..).2 ⟨by rintro ⟨v, hv, -⟩; exact hv, _, Or.inr rfl, ⟨1, rfl⟩, ne⟩

/-- Without "no colouring" the row `ZZZ` is not needed for `Essential`: one base and nothing else; its only row is `FFF`, and the
requirement can be dropped. -/
theorem uncol_needed : ∃ (G : SimpleGraph (Fin 3)) (T : Set (Set (Fin 3))) (b : Fin 3 → Fin 3), Frame G T b ∧ Essential G T b ∧
    (fun _ => St.Z) ∉ rows G T b := by
  refine ⟨⊤, {Set.range id}, id, ⟨Function.injective_id, rfl, fun t _ v _ w _ h => h, fun t ht _ _ _ _ _ => ht⟩,
    ⟨∅, by simp, fun t ht => absurd ht.1 ht.2⟩, ?_⟩
  rintro ⟨c, hc, e⟩
  obtain ⟨v, hv, -⟩ := ((state_Z ..).1 (congrFun e 0).symm).1
  exact hc.off v hv ⟨v, rfl⟩

end CubicSystem.Examples
