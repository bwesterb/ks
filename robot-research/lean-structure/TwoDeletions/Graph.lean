import TwoDeletions.Statement

/-!
# Theorems for every graph (049zzm, head and section 2)

READ THIS.  `three_le_weight`: `w ≥ 3` for every KS-uncolourable graph; `covers`: an obstruction covers every edge of `H`; `ends_apart`, `bipartite`: two disjoint obstructions split every edge of `H`, so `H` is
bipartite; `triangle_two`, `triangle_meet`: a triangle of `H` is met twice by each obstruction, so no two are disjoint; `no_common`: no vertex is in all obstructions if one deletion does not suffice; `one_deletion`:
with `d = 1` no two obstructions are disjoint.
-/

open Classical
open TriangleRules

namespace TwoDeletions

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
/-- A colouring of a part, as a function on all vertices. -/
theorem colorable_iff {S : Set V} : (G.induce S).Colorable 3 ↔ ∃ f : V → Fin 3, ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f v ≠ f w := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => if h : v ∈ S then c ⟨v, h⟩ else 0, fun v hv w hw a => ?_⟩
    simp only [dif_pos hv, dif_pos hw]
    exact c.valid (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) a
  · rintro ⟨f, hf⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => f v) fun {v w} a => hf v v.2 w w.2 a⟩

theorem mem_bases {t : Finset V} : t ∈ bases G ↔ G.IsNClique 3 t := by unfold bases; exact SimpleGraph.mem_cliqueFinset_iff

theorem Deletes.mono {D D' : Finset V} (h : Deletes G D) (s : D ⊆ D') : Deletes G D' := by
  obtain ⟨f, hf⟩ := colorable_iff.1 h
  exact colorable_iff.2 ⟨f, fun v hv w hw => hf v (fun k => hv (s k)) w fun k => hw (s k)⟩

/-- **`w ≥ 3`**: each of the three colour classes misses a base, and the numbers of missed bases add up to the deleted weight. -/
theorem three_le_weight (hG : GraphUncolourable G (bases G)) {D : Finset V} (hD : Deletes G D) : 3 ≤ weight G D := by
  obtain ⟨f, hf⟩ := colorable_iff.1 hD
  have miss : ∀ i : Fin 3, 1 ≤ ((bases G).filter fun t => ∀ v ∈ t, v ∉ D → f v ≠ i).card := fun i => by
    obtain ⟨t, ht, h⟩ := hG {v | v ∉ D ∧ f v = i} fun v hv w hw a => hf v hv.1 w hw.1 a (hv.2.trans hw.2.symm)
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, fun v hv hD e => h v hv ⟨hD, e⟩⟩⟩
  -- a base meets `D` as often as it misses a colour
  have base : ∀ t ∈ bases G, ∑ i : Fin 3, (if ∀ v ∈ t, v ∉ D → f v ≠ i then 1 else 0) ≤ (t.filter (· ∈ D)).card := fun t ht => by
    have cl := SimpleGraph.mem_cliqueFinset_iff.1 ht
    have inj : Set.InjOn f (t.filter (· ∉ D)) := fun v hv w hw e => by
      by_contra vw
      have hv := Finset.mem_filter.1 hv; have hw := Finset.mem_filter.1 hw
      exact hf v hv.2 w hw.2 (cl.1 hv.1 hw.1 vw) e
    have c1 := Finset.card_image_of_injOn inj
    have c2 := Finset.card_filter_add_card_filter_not (s := t) (fun v => v ∈ D)
    rw [cl.card_eq] at c2
    have c3 : ∑ i : Fin 3, (if ∀ v ∈ t, v ∉ D → f v ≠ i then 1 else 0) = (Finset.univ \ (t.filter (· ∉ D)).image f).card := by
      rw [← Finset.card_filter]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image, not_exists, not_and]
      exact ⟨fun h v hv => h v hv.1 hv.2, fun h v hv hD => h v ⟨hv, hD⟩⟩
    rw [c3, Finset.card_sdiff_of_subset (Finset.subset_univ _), c1, Finset.card_univ, Fintype.card_fin]
    omega
  have e : weight G D = ∑ t ∈ bases G, (t.filter (· ∈ D)).card := by
    unfold weight through
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.card_filter, ← Finset.card_filter]
    congr 1; ext v; simp only [Finset.mem_filter]; exact and_comm
  rw [e]
  refine le_trans ?_ (Finset.sum_le_sum base)
  rw [Finset.sum_comm]
  have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => miss i
  simp only [Finset.card_filter] at this
  simpa using this

theorem three_le_minWeight (hG : GraphUncolourable G (bases G)) {w : ℕ} (h : MinWeight G w) : 3 ≤ w := by
  obtain ⟨D, hD, rfl⟩ := h.1; exact three_le_weight hG hD

/-- Every obstruction meets every deletion set. -/
theorem meets {S D : Finset V} (hS : Obstruction G S) (hD : Deletes G D) : ∃ v ∈ D, v ∈ S := by
  by_contra hn
  push Not at hn
  obtain ⟨f, hf⟩ := colorable_iff.1 hD
  exact hS (colorable_iff.2 ⟨f, fun v hv w hw => hf v (fun k => hn v k hv) w fun k => hn w k hw⟩)

/-- **An obstruction is a vertex cover of `H`.** -/
theorem covers {S : Finset V} (hS : Obstruction G S) {x y : V} (h : (pairGraph G).Adj x y) : x ∈ S ∨ y ∈ S := by
  obtain ⟨v, hv, vS⟩ := meets hS h.2
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact Or.inl vS
  · rw [Finset.mem_singleton.1 hv] at vS; exact Or.inr vS

/-- **Two disjoint obstructions split every edge of `H`**; so they prescribe a whole component as soon as one vertex is given. -/
theorem ends_apart {A B : Finset V} (hA : Obstruction G A) (hB : Obstruction G B) (d : Disjoint A B) {x y : V} (h : (pairGraph G).Adj x y) :
    x ∈ A ∧ y ∈ B ∧ x ∉ B ∧ y ∉ A ∨ x ∈ B ∧ y ∈ A ∧ x ∉ A ∧ y ∉ B := by
  have n : ∀ v, v ∈ A → v ∉ B := fun _ h => Finset.disjoint_left.1 d h
  have a := covers hA h; have b := covers hB h
  have := n x; have := n y; tauto

/-- **Two disjoint obstructions force `H` to be bipartite.** -/
theorem bipartite {A B : Finset V} (hA : Obstruction G A) (hB : Obstruction G B) (d : Disjoint A B) : (pairGraph G).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ A then 0 else 1) fun {x y} h => by
    rcases ends_apart hA hB d h with ⟨a, -, -, b⟩ | ⟨-, a, b, -⟩ <;> simp [a, b]⟩

/-- **Each obstruction contains two vertices of a triangle of `H`.** -/
theorem triangle_two {a b c : V} (h1 : (pairGraph G).Adj a b) (h2 : (pairGraph G).Adj a c) (h3 : (pairGraph G).Adj b c) {S : Finset V} (hS : Obstruction G S) :
    a ∈ S ∧ b ∈ S ∨ a ∈ S ∧ c ∈ S ∨ b ∈ S ∧ c ∈ S := by
  have := covers hS h1; have := covers hS h2; have := covers hS h3; tauto

/-- So any two obstructions have a common vertex. -/
theorem triangle_meet {a b c : V} (h1 : (pairGraph G).Adj a b) (h2 : (pairGraph G).Adj a c) (h3 : (pairGraph G).Adj b c) {A B : Finset V} (hA : Obstruction G A) (hB : Obstruction G B) :
    ¬Disjoint A B := fun d => by
  have n : ∀ v, v ∈ A → v ∉ B := fun _ h => Finset.disjoint_left.1 d h
  have := triangle_two h1 h2 h3 hA; have := triangle_two h1 h2 h3 hB
  have := n a; have := n b; have := n c; tauto

/-- **No vertex is in all obstructions** if no single deletion suffices. -/
theorem no_common (h : ∀ v, ¬Deletes G {v}) (v : V) : ∃ S, Obstruction G S ∧ v ∉ S := by
  refine ⟨Finset.univ.erase v, fun k => h v ?_, Finset.notMem_erase _ _⟩
  obtain ⟨f, hf⟩ := colorable_iff.1 k
  exact colorable_iff.2 ⟨f, fun a ha b hb => hf a (by simpa using ha) b (by simpa using hb)⟩

/-- With one deletion any two obstructions have a common vertex. -/
theorem one_deletion {v : V} (h : Deletes G {v}) {A B : Finset V} (hA : Obstruction G A) (hB : Obstruction G B) : ¬Disjoint A B := fun d => by
  obtain ⟨a, ha, aA⟩ := meets hA h; obtain ⟨b, hb, bB⟩ := meets hB h
  rw [Finset.mem_singleton.1 ha] at aA; rw [Finset.mem_singleton.1 hb] at bB
  exact Finset.disjoint_left.1 d aA bB

end TwoDeletions
