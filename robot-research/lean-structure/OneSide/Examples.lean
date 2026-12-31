import OneSide.Final
import OneCut.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace OneSide.Examples

/-- **The hypotheses can be met**: there is a ray-critical system with at most 31 rays, so with the searches it has the
side with 23 rays at every ray. -/
theorem exists_side (h : FifteenActive.Enumeration) (h16 : SeventeenActive.OnlyOne16) (h1 : ForcedOne.OneNeeds 23) :
    ∃ (V : Type) (_ : Fintype V) (x : V → E), RayCritical x ∧ Fintype.card V ≤ 31 ∧
      ∀ v, ∃ K : (outside x v).ConnectedComponent, 23 ≤ (side x v (part K)).ncard := by
  obtain ⟨V, i, x, hx, hn, -⟩ := OneCut.Examples.exists_critical
  refine ⟨V, i, x, hx, hn, fun v => ?_⟩
  obtain ⟨⟨K, -, h2, -⟩, -⟩ := twenty_three_on_one_side' h h16 h1 hx hn v
  exact ⟨K, by rw [ncard_side hx.ks.isRays ((split_parts hx.ks.isRays).sub K)]; exact h2⟩

/-- **"Critical" is needed for the triangles**: 31 rays and one ray at a right angle to none of them; that ray is a
component without a triangle. -/
theorem critical_needed : ∃ x : Option (Fin 31) → E, IsKS x ∧ ∀ v ≠ none,
    ∃ K : (outside x v).ConnectedComponent, ¬HasTriangle x (part K) := by
  obtain ⟨y, hk⟩ : ∃ y : Fin 31 → E, IsKS y := ⟨_, Exchange.Examples.ck_isKS⟩
  obtain ⟨a, a0, ha⟩ := FlatFits.exists_generic (Set.range y) (Set.finite_range y)
    (by rintro _ ⟨i, rfl⟩; exact hk.ne_zero i)
  let x : Option (Fin 31) → E := fun o => o.elim a y
  have iso : ∀ w, ¬Orth x none w := by
    intro w h
    cases w with
    | none => exact a0 (inner_self_eq_zero.1 h)
    | some k => exact (ha _ ⟨k, rfl⟩).1 h
  refine ⟨x, ⟨fun o => ?_, fun o o' hne r => ?_, fun c hc => ?_⟩, fun v hv => ?_⟩
  · cases o
    exacts [a0, hk.ne_zero _]
  · cases o <;> cases o'
    · exact absurd rfl hne
    · exact (ha _ ⟨_, rfl⟩).2 r
    · rename_i j
      intro e
      have e : a = r • y j := e
      have r0 : r ≠ 0 := by rintro rfl; exact a0 (by rw [e, zero_smul])
      exact (ha _ ⟨j, rfl⟩).2 r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])
    · exact hk.not_parallel _ _ (fun e => hne (congrArg some e)) r
  · obtain ⟨u, v, w, h1, h2, h3, h⟩ := hk.uncolourable (some ⁻¹' c) fun v hv w hw hvw =>
      hc (some v) hv (some w) hw (by simpa using hvw)
    exact ⟨some u, some v, some w, by simpa using h1, by simpa using h2, by simpa using h3, h⟩
  · have hn : none ∈ active x v := ⟨fun e => hv e.symm, fun h => iso v (orth_symm h)⟩
    refine ⟨(outside x v).connectedComponentMk ⟨none, hn⟩, ?_⟩
    rintro ⟨p, hp, q, -, -, -, pq, -, -⟩
    obtain ⟨hp, e⟩ := mem_part.1 hp
    by_cases h0 : p = none
    · subst h0; exact iso q pq
    · obtain ⟨w⟩ := (SimpleGraph.ConnectedComponent.exact e).symm
      cases w with
      | nil => exact h0 rfl
      | cons h _ => exact iso _ h.2

/-- Nine points; the labels are 2 1 1 2 4 3 3 4 0. -/
def rowsX : Fin 9 → ℕ := ![80, 160, 320, 384, 65, 130, 277, 298, 204]
def labX : Fin 9 → ℕ := ![2, 1, 1, 2, 4, 3, 3, 4, 0]
def gX : SimpleGraph (Fin 9) where
  Adj i j := Nat.testBit (rowsX i) j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel gX.Adj := fun i j => inferInstanceAs (Decidable (Nat.testBit (rowsX i) j = true))

/-- **The geometry is needed for four horizontal rays**: without the sign test and the two other facts the choices `ab`
and `a'c` can both be bad for nine points (labels 1, 2, 3, 4 = a, a', b, c). -/
theorem geo_needed : ¬Boards { c4d with geo := false } 9 := by
  intro h
  have hb : IsBoard gX labX { c4d with geo := false } := by
    refine ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide)⟩
    · unfold NoSquare; decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold Cfg.mate; decide +kernel
  obtain ⟨S, hS, I, hI⟩ := h (Fin 9) gX labX (by simp) hb
  have ad : ∀ i j : Fin 9, Nat.testBit (rowsX i) j = true → gX.Adj i j := fun _ _ h => h
  have out : ∀ i, labX i ≠ 0 → labX i ∈ S → i ∉ I := fun i h0 hi h => hI.free i h h0 hi
  simp only [c4d, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · have h1 := hI.tri 1 5 7 (ad 1 5 (by decide)) (ad 5 7 (by decide)) (ad 1 7 (by decide))
    have h2 := hI.tri 2 6 8 (ad 2 6 (by decide)) (ad 6 8 (by decide)) (ad 2 8 (by decide))
    have h7 := (h1.resolve_left (out 1 (by decide) (by decide))).resolve_left (out 5 (by decide) (by decide))
    have h8 := (h2.resolve_left (out 2 (by decide) (by decide))).resolve_left (out 6 (by decide) (by decide))
    exact hI.indep 7 h7 8 h8 (ad 7 8 (by decide))
  · have h1 := hI.tri 0 4 6 (ad 0 4 (by decide)) (ad 4 6 (by decide)) (ad 0 6 (by decide))
    have h2 := hI.tri 3 7 8 (ad 3 7 (by decide)) (ad 7 8 (by decide)) (ad 3 8 (by decide))
    have h6 := (h1.resolve_left (out 0 (by decide) (by decide))).resolve_left (out 4 (by decide) (by decide))
    have h8 := (h2.resolve_left (out 3 (by decide) (by decide))).resolve_left (out 7 (by decide) (by decide))
    exact hI.indep 6 h6 8 h8 (ad 6 8 (by decide))

end OneSide.Examples
