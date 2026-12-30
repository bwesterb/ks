import FlatFits.Obstructions

/-!
# From the four lists of edges to every flat system that contains one of them
-/

open scoped InnerProductSpace
open TriangleRules SimpleGraph

namespace FlatFits

/-- A graph given by a list: the edges of the list as edges of the graph. -/
theorem core_to_graph {n : ℕ} {L : List (ℕ × ℕ)} (hL : ∀ i : Fin L.length, L[i].1 < n ∧ L[i].2 < n)
    (hne : ∀ i : Fin L.length, L[i].1 ≠ L[i].2)
    (hinj : ∀ i j : Fin L.length, i ≠ j → ¬(L[i].1 = L[j].1 ∧ L[i].2 = L[j].2) ∧
      ¬(L[i].1 = L[j].2 ∧ L[i].2 = L[j].1))
    (hc : ∀ r : Fin L.length → E, ¬EdgePlacement L r)
    (x : (graphOf n L).edgeSet → E) : ¬IsEmbedding (graphOf n L).lineGraph x := by
  intro h
  let e : Fin L.length → (graphOf n L).edgeSet := fun i =>
    ⟨s(⟨L[i].1, (hL i).1⟩, ⟨L[i].2, (hL i).2⟩), by
      rw [mem_edgeSet]
      exact ⟨fun q => hne i (congrArg Fin.val q), Or.inl (List.getElem_mem _)⟩⟩
  have he : ∀ i j, i ≠ j → e i ≠ e j := by
    intro i j hij q
    have q := congrArg Subtype.val q
    simp only [e, Sym2.eq_iff, Fin.mk.injEq] at q
    rcases q with q | q
    · exact (hinj i j hij).1 q
    · exact (hinj i j hij).2 q
  refine hc (fun i => x (e i)) ⟨fun i => h.ne_zero _, fun i j hij => h.not_parallel _ _ (he i j hij),
    fun i j hij q => h.orth _ _ ?_⟩
  rw [lineGraph_adj_iff_exists]
  refine ⟨he i j hij, ?_⟩
  rcases q with q | q | q | q
  · exact ⟨⟨L[i].1, (hL i).1⟩, by simp [e], by simpa [e] using Or.inl q⟩
  · exact ⟨⟨L[i].1, (hL i).1⟩, by simp [e], by simpa [e] using Or.inr q⟩
  · exact ⟨⟨L[i].2, (hL i).2⟩, by simp [e], by simpa [e] using Or.inl q⟩
  · exact ⟨⟨L[i].2, (hL i).2⟩, by simp [e], by simpa [e] using Or.inr q⟩

/-- **The four obstructions** (math-model 022).  If the graph `H` contains A, B, C or D, then the
edges of `H` cannot be placed as nonzero vectors on different lines such that edges with a common
end are orthogonal.  Further right angles are allowed. -/
theorem no_placement_of_obstruction {B : Type*} {H : SimpleGraph B} (h : HasObstruction H)
    (x : H.edgeSet → E) : ¬IsEmbedding H.lineGraph x := by
  intro hx
  have pull : ∀ {n : ℕ} {K : SimpleGraph (Fin n)}, K ⊑ H → ∃ y, IsEmbedding K.lineGraph y := by
    rintro n K ⟨f⟩
    have g := f.lineGraph
    exact ⟨fun i => x (g i), fun i => hx.ne_zero _,
      fun i j hij => hx.not_parallel _ _ fun q => hij (g.injective q),
      fun i j hij => hx.orth _ _ (g.toHom.map_adj hij)⟩
  rcases h with h | h | h | h <;> obtain ⟨y, hy⟩ := pull h
  · exact core_to_graph (by decide) (by decide) (by decide) coreA y hy
  · exact core_to_graph (by decide) (by decide) (by decide) coreB y hy
  · exact core_to_graph (by decide) (by decide) (by decide) coreC y hy
  · exact core_to_graph (by decide) (by decide) (by decide) coreD y hy

variable {V : Type*}

theorem exists_ray {T : Finset (Finset V)} (e : (baseGraph T).edgeSet) :
    ∃ v, ∀ t ∈ e.1, v ∈ t.1 := by
  obtain ⟨e, he⟩ := e
  induction e with
  | _ s t =>
    obtain ⟨-, v, h1, h2⟩ := he
    exact ⟨v, by simp [h1, h2]⟩

/-- The ray shared by the two ends of an edge of the graph of bases. -/
noncomputable def ray {T : Finset (Finset V)} (e : (baseGraph T).edgeSet) : V := (exists_ray e).choose

theorem ray_mem {T : Finset (Finset V)} (e : (baseGraph T).edgeSet) {t} (h : t ∈ e.1) :
    ray e ∈ t.1 := (exists_ray e).choose_spec t h

theorem ray_injective {T : Finset (Finset V)} (hT : Flat T) :
    Function.Injective (ray (T := T)) := by
  intro e e' h
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  induction e with
  | _ s t =>
  induction e' with
  | _ s' t' =>
    have h1 := ray_mem ⟨s(s, t), he⟩ (t := s) (by simp)
    have h2 := ray_mem ⟨s(s, t), he⟩ (t := t) (by simp)
    have h3 := ray_mem ⟨s(s', t'), he'⟩ (t := s') (by simp)
    have h4 := ray_mem ⟨s(s', t'), he'⟩ (t := t') (by simp)
    rw [← h] at h3 h4
    have n1 : s ≠ t := he.1
    have n2 : s' ≠ t' := he'.1
    have k1 := hT _ _ s.2 _ t.2 _ s'.2 h1 h2 h3
    have k2 := hT _ _ s.2 _ t.2 _ t'.2 h1 h2 h4
    simp only [← Subtype.ext_iff] at k1 k2
    apply Subtype.ext
    simp only [Sym2.eq_iff]
    rcases k1 with k1 | k1 | k1 <;> rcases k2 with k2 | k2 | k2 <;> subst_vars <;> simp_all

/-- The shared rays of a flat system form an embedding of the line graph of its graph of bases. -/
theorem Places.lineGraph {x : V → E} {T : Finset (Finset V)} (h : Places x T) (hT : Flat T) :
    IsEmbedding (baseGraph T).lineGraph fun e => x (ray e) where
  ne_zero e := h.ne_zero _
  not_parallel e e' hee := h.not_parallel _ _ fun q => hee (ray_injective hT q)
  orth e e' hee := by
    rw [lineGraph_adj_iff_exists] at hee
    obtain ⟨hne, t, h1, h2⟩ := hee
    exact (h.bases t.1 t.2).2.2 _ (ray_mem e h1) _ (ray_mem e' h2)
      fun q => hne (ray_injective hT q)

/-- **Theorem** (math-model 022, impossible part).  A flat system of bases whose graph of bases
contains one of the four obstructions A to D has no placement in space with all rays different. -/
theorem no_flat_system {T : Finset (Finset V)} (hT : Flat T) (h : HasObstruction (baseGraph T))
    (x : V → E) : ¬Places x T :=
  fun hx => no_placement_of_obstruction h _ (hx.lineGraph hT)

end FlatFits
