import AlternatingPaths.Main

/-!
# Generalisations, and section 6

`lengths` (Main) is already general: any four interior bases with different missing octants, any set of rays.
`chain_general` (Chain) is the chain argument for any number of omissions in any graph.
-/

open scoped InnerProductSpace symmDiff
open TriangleRules

namespace AlternatingPaths

variable {V : Type*} {x : V → E} {a b c : E} {T : Finset (Finset V)} {p : Fin 4 → Fin 4 → V}

/-- **Any number of interior bases.**  Uncolourable, frame not required: for every two octants `i ≠ j` some interior
base `s` that misses `i` and some interior base `t` that misses `j` are joined by an alternating path. -/
theorem any_number (hT : Realizes x T) (unc : VectorUncolourable x T) (h : IsFrame a b c)
    (hF : ∀ t ∈ T, ∃ v ∈ t, ¬OnAxis a b c (x v)) {i j : Fin 4} (ij : i ≠ j) :
    ∃ s ∈ interiorBases x T a b c, ∃ t ∈ interiorBases x T a b c,
      (∀ v ∈ s, v ∉ selected x a b c i) ∧ (∀ v ∈ t, v ∉ selected x a b c j) ∧
      ∃ u ∈ s, u ∈ selected x a b c j ∧ ∃ v ∈ t, v ∈ selected x a b c i ∧
        (pairGraph x a b c i j).Reachable u v := by
  have em : ∀ (t : Finset V) (S : Set V), (t : Set V) ∩ S = ∅ ↔ ∀ v ∈ t, v ∉ S := fun t S => by
    rw [Set.eq_empty_iff_forall_notMem]; simp [Set.mem_inter_iff]
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, h1, h2, u, hu, v, hv, r⟩ :=
    chain_general (𝒯 := {s : Set V | ∃ t ∈ T, s = ↑t}) (G := rightAngles x)
      (by rintro _ ⟨t, ht, rfl⟩ u hu v hv ne; exact ⟨ne, (hT t ht).2.2 u hu v hv ne⟩)
      (by
        intro S hS
        obtain ⟨t, ht, hn⟩ := unc S fun u hu v hv ne o => hS u hu v hv ⟨ne, o⟩
        exact ⟨_, ⟨t, ht, rfl⟩, (em t S).2 hn⟩)
      (selected_independent h i) (selected_independent h j)
      (by
        rintro _ ⟨t, ht, rfl⟩
        by_contra hno
        push Not at hno
        rw [em, em] at hno
        have hI := missed_interior h hT ht (hF t ht) hno.1
        exact ij ((interior_misses_one h hT ht hI).unique hno.1 hno.2))
  rw [em] at h1 h2
  exact ⟨s, ⟨hs, missed_interior h hT hs (hF s hs) h1⟩, t, ⟨ht, missed_interior h hT ht (hF t ht) h2⟩, h1, h2,
    u, hu.1, hu.2, v, hv.1, hv.2, r⟩

/-! ### Section 6 -/

/-- More right angles, shorter distances. -/
theorem edist_le_of_le {G H : SimpleGraph V} (h : G ≤ H) (u v : V) : H.edist u v ≤ G.edist u v := by
  by_cases r : G.Reachable u v
  · obtain ⟨w, hw⟩ := r.exists_walk_length_eq_edist
    rw [← hw, ← SimpleGraph.Walk.length_map (SimpleGraph.Hom.ofLE h) w]
    exact SimpleGraph.edist_le _
  · rw [SimpleGraph.edist_eq_top_of_not_reachable r]; exact le_top

/-- A graph `K` that contains all still possible right angles gives lower bounds for the six lengths; if it does not
join the end points, they are not joined at all. -/
theorem possible_angles {i j : Fin 4} {K : SimpleGraph V} (h : pairGraph x a b c i j ≤ K) :
    K.edist (p i j) (p j i) ≤ len x a b c p i j ∧
    (¬K.Reachable (p i j) (p j i) → ¬(pairGraph x a b c i j).Reachable (p i j) (p j i)) :=
  ⟨edist_le_of_le h _ _, fun n r => n (r.mono h)⟩

/-- Right angles already present, `F i j`, reject the form whatever is added: when all six distances are
at most three, ... -/
theorem forced_short (h : IsFrame a b c) (H : IsQuad x a b c p) {F : Fin 4 → Fin 4 → SimpleGraph V}
    (hF : ∀ i j, F i j ≤ pairGraph x a b c i j) (hs : ∀ i j, i ≠ j → (F i j).edist (p i j) (p j i) ≤ 3) : False := by
  obtain ⟨i, j, ij, h5⟩ := (lengths h H).exists_long
  exact absurd (h5.trans ((edist_le_of_le (hF i j) _ _).trans (hs i j ij))) (by decide)

/-- ... or when two successive pairs are direct and the third pair has distance at most three (in particular for a
triangle of direct pairs), ... -/
theorem forced_two (h : IsFrame a b c) (H : IsQuad x a b c p) {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h1 : (pairGraph x a b c i j).Adj (p i j) (p j i)) (h2 : (pairGraph x a b c j k).Adj (p j k) (p k j))
    {F : SimpleGraph V} (hF : F ≤ pairGraph x a b c i k) (hs : F.edist (p i k) (p k i) ≤ 3) : False := by
  have B := lengths h H
  have hl := (edist_le_of_le hF _ _).trans hs
  have e1 : len x a b c p i j = 1 := SimpleGraph.edist_eq_one_iff_adj.2 h1
  have e2 : len x a b c p j k = 1 := SimpleGraph.edist_eq_one_iff_adj.2 h2
  have a1 : (directGraph (len x a b c p)).Adj i j := ⟨ij, Or.inl e1⟩
  have a2 : (directGraph (len x a b c p)).Adj j k := ⟨jk, Or.inl e2⟩
  by_cases e3 : len x a b c p i k = 1
  · have a3 : (directGraph (len x a b c p)).Adj k i := ⟨ik.symm, Or.inr e3⟩
    refine B.forest (.cons a1 (.cons a2 (.cons a3 .nil))) ?_
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, by simp, ?_⟩
    · simp [ij, ik, jk, ij.symm, ik.symm]
    · simp [ij.symm, ik.symm, jk]
  · exact absurd ((B.tree i k ik (a1.reachable.trans a2.reachable) e3).trans hl) (by decide)

/-- ... or when four pairs form a ring and three of them are direct and the fourth is at most three. -/
theorem forced_three (h : IsFrame a b c) (H : IsQuad x a b c p) {i j k l : Fin 4} (ij : i ≠ j) (jk : j ≠ k)
    (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jl : j ≠ l) (h1 : ⟪x (p i j), x (p j i)⟫_ℝ = 0)
    (h2 : ⟪x (p j k), x (p k j)⟫_ℝ = 0) (h3 : ⟪x (p k l), x (p l k)⟫_ℝ = 0) : 5 ≤ len x a b c p i l := by
  have B := lengths h H
  have adj : ∀ {i j}, i ≠ j → ⟪x (p i j), x (p j i)⟫_ℝ = 0 → (directGraph (len x a b c p)).Adj i j := by
    intro i j ij o
    refine ⟨ij, Or.inl (SimpleGraph.edist_eq_one_iff_adj.2 ⟨⟨?_, o⟩, Or.inr ⟨H.mem i j ij, H.not_mem ij⟩,
      Or.inl ⟨H.mem j i ij.symm, H.not_mem ij.symm⟩⟩)⟩
    intro e; exact H.not_mem ij (e ▸ H.mem j i ij.symm)
  have r := ((adj ij h1).reachable.trans (adj jk h2).reachable).trans (adj kl h3).reachable
  refine B.tree i l il r fun e => ?_
  exact three_direct (H.ratios h) ij ik il jk jl kl (H.direct h ij h1) (H.direct h jk h2) (H.direct h kl h3)
    ⟨col i k, col_ne i k l ik il kl, H.direct h il (SimpleGraph.edist_eq_one_iff_adj.1 e).1.2 _
      (col_ne i k l ik il kl)⟩

end AlternatingPaths
