import NineTriples.Statement

/-! # The contradiction by hand (056ao, section 1) -/

open TriangleRules

namespace NineTriples

/-- **056ao, section 1.**  `n` puts the 28 positions on the vertices of a graph, coincidences allowed; the triples, the table and `X ⟂ H_U` are right angles,
and `m₂ ⟂ D`.  Then no set without two joined vertices contains `X` and meets the nine triples.  Only independence and one member in each triple are used. -/
theorem no_choice {V : Type*} {G : SimpleGraph V} (n : Fin 28 → V)
    (ht : ∀ t ∈ triples, G.Adj (n t.1) (n t.2.1) ∧ G.Adj (n t.1) (n t.2.2) ∧ G.Adj (n t.2.1) (n t.2.2))
    (hc : ∀ e ∈ contacts ++ polar, G.Adj (n e.1) (n e.2)) (h5 : G.Adj (n 5) (n 12)) (c : Set V)
    (ind : ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) (met : ∀ t ∈ triples, n t.1 ∈ c ∨ n t.2.1 ∈ c ∨ n t.2.2 ∈ c) : n 27 ∉ c := by
  intro hX
  have no : ∀ e ∈ contacts ++ polar, ¬(n e.1 ∈ c ∧ n e.2 ∈ c) := fun e he h => ind _ h.1 _ h.2 (hc e he)
  have n5 : ¬(n 5 ∈ c ∧ n 12 ∈ c) := fun h => ind _ h.1 _ h.2 h5
  have nt : ∀ t ∈ triples, ¬(n t.1 ∈ c ∧ n t.2.1 ∈ c) := fun t h h' => ind _ h'.1 _ h'.2 (ht t h).1
  simp only [contacts, polar, triples, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at no nt met
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, p1, p2, p3, p4, p5, p6⟩ := no
  obtain ⟨-, -, -, tA, tB, tC, tD, tE, tF⟩ := nt
  obtain ⟨mf, mm, mg, mA, mB, mC, mD, mE, mF⟩ := met
  have hA := mA.imp_right (Or.resolve_right · fun h => p1 ⟨h, hX⟩)
  have hB := mB.imp_right (Or.resolve_right · fun h => p2 ⟨h, hX⟩)
  have hC := mC.imp_right (Or.resolve_right · fun h => p3 ⟨h, hX⟩)
  have hD := mD.imp_right (Or.resolve_right · fun h => p4 ⟨h, hX⟩)
  have hE := mE.imp_right (Or.resolve_right · fun h => p5 ⟨h, hX⟩)
  have hF := mF.imp_right (Or.resolve_right · fun h => p6 ⟨h, hX⟩)
  -- with `B̄` or `B`: if `Ā`, `C̄`, `D̄` are one, then `f₂` and `g₂` are
  have notBar : n 15 ∈ c → n 17 ∈ c → n 18 ∉ c := fun a b d =>
    k6 ⟨(mf.resolve_left fun h => k0 ⟨h, a⟩).resolve_left fun h => k4 ⟨h, d⟩, (mg.resolve_left fun h => k3 ⟨h, b⟩).resolve_left fun h => k5 ⟨h, d⟩⟩
  have hB' : n 16 ∈ c := by
    refine hB.resolve_left fun b => ?_
    have e := hE.resolve_right fun h => k11 ⟨b, h⟩
    have f := hF.resolve_right fun h => k12 ⟨b, h⟩
    exact notBar (hA.resolve_left fun h => k10 ⟨h, f⟩) (hC.resolve_left fun h => k13 ⟨h, e⟩) (hD.resolve_left fun h => k15 ⟨h, e⟩)
  have d : n 12 ∈ c := hD.resolve_right fun d =>
    k6 ⟨(mf.resolve_left fun h => k1 ⟨h, hB'⟩).resolve_left fun h => k4 ⟨h, d⟩, (mg.resolve_left fun h => k2 ⟨h, hB'⟩).resolve_left fun h => k5 ⟨h, d⟩⟩
  have e := hE.resolve_left fun h => k15 ⟨d, h⟩
  have f := hF.resolve_left fun h => k16 ⟨d, h⟩
  have a := hA.resolve_left fun h => k9 ⟨h, e⟩
  have c' := hC.resolve_left fun h => k14 ⟨h, f⟩
  rcases mm with h | h | h
  exacts [k7 ⟨h, a⟩, k8 ⟨h, c'⟩, n5 ⟨h, d⟩]

end NineTriples
