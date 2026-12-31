import TwoHoles.Graph

/-! # A ring of five that meets every odd hole: prescribing ones (052d, section 1) -/

open Classical TriangleRules OddHoles StarBases
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-! ### Rings of five -/

lemma ix (i : Fin 5) : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i + 3 ∧ i + 1 + 3 = i + 4 ∧ i + 1 + 4 = i ∧ i + 2 + 1 = i + 3 ∧ i + 2 + 2 = i + 4 ∧
    i + 2 + 3 = i ∧ i + 2 + 4 = i + 1 ∧ i + 3 + 1 = i + 4 ∧ i + 3 + 2 = i ∧ i + 3 + 3 = i + 1 ∧ i + 3 + 4 = i + 2 ∧ i + 4 + 1 = i ∧
    i + 4 + 2 = i + 1 ∧ i + 4 + 3 = i + 2 ∧ i + 4 + 4 = i + 3 := by revert i; decide

lemma ix_ne (i : Fin 5) : i ≠ i + 1 ∧ i ≠ i + 2 ∧ i ≠ i + 3 ∧ i ≠ i + 4 ∧ i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 1 ≠ i + 4 ∧ i + 2 ≠ i + 3 ∧
    i + 2 ≠ i + 4 ∧ i + 3 ≠ i + 4 := by revert i; decide

lemma ix_cases (i j : Fin 5) : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by revert i j; decide

lemma sum5 {M : Type*} [AddCommMonoid M] (g : Fin 5 → M) (i : Fin 5) : ∑ j, g j = g i + g (i + 1) + g (i + 2) + g (i + 3) + g (i + 4) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) g, Fin.sum_univ_five]; simp

variable {c : Fin 5 → V}

/-- The five edges, read from `i`. -/
lemma Ring.edges (hc : Ring G c) (i : Fin 5) : G.Adj (c i) (c (i + 1)) ∧ G.Adj (c (i + 1)) (c (i + 2)) ∧ G.Adj (c (i + 2)) (c (i + 3)) ∧
    G.Adj (c (i + 3)) (c (i + 4)) ∧ G.Adj (c (i + 4)) (c i) := by
  obtain ⟨h1, -, -, -, h2, -, -, -, h3, -, -, -, h4, -⟩ := ix i
  exact ⟨hc.adj i, by simpa [h1] using hc.adj (i + 1), by simpa [h2] using hc.adj (i + 2), by simpa [h3] using hc.adj (i + 3),
    by simpa [h4] using hc.adj (i + 4)⟩

/-- No chords. -/
lemma Ring.chord (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) : ¬G.Adj (c i) (c (i + 2)) ∧ ¬G.Adj (c i) (c (i + 3)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  obtain ⟨-, -, n3, -, -, n13, -, -, n24, -⟩ := ix_ne i
  exact ⟨fun h => n24 (hc.inj (h4 _ _ (fun e => n3 (hc.inj e)) _ _ h a3.symm a5.symm a4)),
    fun h => n13 (hc.inj (h4 _ _ (fun e => (ix_ne i).2.1 (hc.inj e)) _ _ a1 a2.symm h a3))⟩

lemma Ring.adj_iff (h4 : NoFourCycle G) (hc : Ring G c) (i j : Fin 5) : G.Adj (c i) (c j) ↔ j = i + 1 ∨ j = i + 4 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  obtain ⟨n1, n2, n3, n4, n12, n13, n14, n23, n24, n34⟩ := ix_ne i
  rcases ix_cases i j with rfl | rfl | rfl | rfl | rfl
  · simp [n1, n4]
  · simp [a1]
  · simp [(hc.chord h4 i).1, n12.symm, n24]
  · simp [(hc.chord h4 i).2, n13.symm, n34]
  · simp [a5.symm]

/-- A pentagon is an odd hole. -/
theorem Ring.hole (h4 : NoFourCycle G) (hc : Ring G c) : IsOddHole G (Finset.univ.image c) := by
  have key : ∀ i j, G.Adj (c i) (c j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
    intro i j
    rw [hc.adj_iff h4, cyc (le_refl 5)]
    revert i j; decide
  exact ⟨5, le_refl 5, by decide, ⟨⟨c, hc.inj⟩, fun {i j} => key i j⟩, fun v => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact Iff.rfl⟩

/-- A vertex outside the ring is joined to at most two members, and two of them are consecutive. -/
lemma Ring.outside (h4 : NoFourCycle G) (hc : Ring G c) {u : V} (hu : u ∉ Finset.univ.image c) (i : Fin 5) (h : G.Adj u (c i)) :
    ¬G.Adj u (c (i + 2)) ∧ ¬G.Adj u (c (i + 3)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  obtain ⟨-, n2, n3, -⟩ := ix_ne i
  have hu' : ∀ j, c j ≠ u := by simpa using hu
  exact ⟨fun g => hu' _ (h4 _ _ (fun e => n2 (hc.inj e)) _ _ a1 a2.symm h.symm g.symm),
    fun g => hu' _ (h4 _ _ (fun e => n3 (hc.inj e)) _ _ a5.symm a4 h.symm g.symm)⟩

/-! ### Prescribed ones -/

/-- **The cost with blockers**, any graph: if every independent set outside `S` and `B` misses a member of `F`, the weight of `S`, counted
with multiplicity, plus the weight of `B`, counted once, is at least one. -/
theorem cost_block {w : V → ℝ} (hw : CliqueWeights G w) {F : Finset (Finset V)} (hF : ∀ t ∈ F, G.IsClique t ∧ ∑ v ∈ t, w v = 1)
    (S B : Finset V) (hP : PerfectOn G {v | v ∉ S})
    (unc : ∀ A, Indep G A → (∀ v ∈ A, v ∉ S ∧ v ∉ B) → ∃ t ∈ F, ∀ v ∈ t, v ∉ A) :
    1 ≤ ∑ v ∈ S, (mult F v : ℝ) * w v + ∑ v ∈ B, w v := by
  by_contra hlt
  push Not at hlt
  let w' : V → ℝ := fun v => if v ∈ S then 0 else w v
  have w'0 : ∀ v, 0 ≤ w' v := fun v => by simp only [w']; split_ifs; exacts [le_refl _, hw.nonneg v]
  have w'le : ∀ v, w' v ≤ w v := fun v => by simp only [w']; split_ifs; exacts [hw.nonneg v, le_refl _]
  have hw' : CliqueWeights G w' := ⟨w'0, fun K hK => (Finset.sum_le_sum fun v _ => w'le v).trans (hw.clique K hK)⟩
  have hm := marginal hP hw' (fun v hv => by
    simp only [w'] at hv
    split_ifs at hv with h
    · exact absurd rfl hv
    · exact h)
  let L : (V → ℝ) →ₗ[ℝ] ℝ := (∑ v ∈ S, LinearMap.proj v) + (∑ v ∈ B, LinearMap.proj v) - hits F
  have L_app : ∀ f, L f = ∑ v ∈ S, f v + ∑ v ∈ B, f v - hits F f := fun f => by simp [L, LinearMap.sum_apply]
  obtain ⟨A, hA, hL⟩ := hm.exists_le L
  have h1 : ∑ v ∈ S, w' v = 0 := Finset.sum_eq_zero fun v hv => by simp [w', hv]
  have h1' : ∑ v ∈ B, w' v ≤ ∑ v ∈ B, w v := Finset.sum_le_sum fun v _ => w'le v
  have h2 : hits F w' = F.card - ∑ v ∈ S, (mult F v : ℝ) * w v := by
    rw [hits_apply, ← sum_mult, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Nat.cast_one, ← (hF t ht).2, ← Finset.filter_mem_eq_inter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [w']; split_ifs <;> simp
  rw [L_app, L_app, h1, h2] at hL
  have h3 : 0 ≤ ∑ v ∈ S, ind A v := Finset.sum_nonneg fun v _ => ind_nonneg A v
  have h3' : 0 ≤ ∑ v ∈ B, ind A v := Finset.sum_nonneg fun v _ => ind_nonneg A v
  have h4 : hits F (ind A) ≤ F.card := by
    rw [hits_apply]
    simpa using Finset.sum_le_card_nsmul F (fun t => ∑ v ∈ t, ind A v) 1 fun t ht => ind_clique hA (hF t ht).1
  have none : ∀ D : Finset V, ∑ v ∈ D, ind A v < 1 → ∀ v ∈ A, v ∉ D := by
    intro D hD v hv hvD
    have : ind A v ≤ ∑ v ∈ D, ind A v := Finset.single_le_sum (fun v _ => ind_nonneg A v) hvD
    rw [show ind A v = 1 by simp [ind, hv]] at this
    linarith
  obtain ⟨t, ht, hmiss⟩ := unc A hA fun v hv => ⟨none S (by linarith) v hv, none B (by linarith) v hv⟩
  obtain ⟨v, hv, hvA⟩ := all_hit (fun t ht => (hF t ht).1) hA (by linarith) t ht
  exact hmiss v hv hvA

/-- The ring meets every odd hole (a *transversal*). -/
def Meets (G : SimpleGraph V) (c : Fin 5 → V) : Prop := ∀ C, IsOddHole G C → ∃ i, c i ∈ C

/-- The blockers of `J`: vertices outside the ring, joined to a member of `J`, in a base disjoint from `J`. -/
noncomputable def blk (G : SimpleGraph V) (c : Fin 5 → V) (J : Finset V) : Finset V :=
  {u | u ∉ Finset.univ.image c ∧ (∃ j ∈ J, G.Adj u j) ∧ ∃ t ∈ bases G, u ∈ t ∧ Disjoint t J}

variable {x : V → E}

/-- **(1) of 052d.** -/
theorem prescribe (hd : HolesDecide (orthGraph x)) (h : IsKS x) (hc : Ring (orthGraph x) c) (tr : Meets (orthGraph x) c) {p : E} (hp : p ≠ 0)
    (J : Finset V) (iJ : Indep (orthGraph x) J) :
    1 ≤ ∑ i, (({t ∈ bases (orthGraph x) | c i ∈ t ∧ Disjoint t J}.card : ℕ) : ℝ) * cosSq x p (c i) + ∑ u ∈ blk (orthGraph x) c J, cosSq x p u := by
  have hx := ks_rays h
  have := cost_block (cosWeights hx hp) (F := {t ∈ bases (orthGraph x) | Disjoint t J})
    (fun t ht => ⟨(mem_bases.1 (Finset.mem_filter.1 ht).1).isClique, cosSq_base hx hp (mem_bases.1 (Finset.mem_filter.1 ht).1)⟩)
    (Finset.univ.image c) (blk (orthGraph x) c J)
    (hd _ fun C hC => by obtain ⟨i, hi⟩ := tr C hC; exact ⟨_, hi, by simp⟩)
    (by
      intro A hA hAS
      obtain ⟨t, ht, hmiss⟩ := unc_finset (unc h) (A := J ∪ A.filter fun u => ∀ j ∈ J, ¬(orthGraph x).Adj u j) (by
        intro u hu v hv huv
        simp only [Finset.mem_union, Finset.mem_filter] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact iJ u hu v hv huv
        · exact hv.2 u hu huv.symm
        · exact hu.2 v hv huv
        · exact hA u hu.1 v hv.1 huv)
      have dt : Disjoint t J := Finset.disjoint_left.2 fun v hv hj => hmiss v hv (Finset.mem_union_left _ hj)
      refine ⟨t, Finset.mem_filter.2 ⟨ht, dt⟩, fun v hv hvA => ?_⟩
      have h1 : ¬∀ j ∈ J, ¬(orthGraph x).Adj v j := fun h => hmiss v hv (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hvA, h⟩))
      push Not at h1
      exact (hAS v hvA).2 (by simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨(hAS v hvA).1, h1, t, ht, hv, dt⟩))
  rw [Finset.sum_image (fun i _ j _ e => hc.inj e)] at this
  refine this.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : mult {t ∈ bases (orthGraph x) | Disjoint t J} (c i) = {t ∈ bases (orthGraph x) | c i ∈ t ∧ Disjoint t J}.card := by
    unfold mult; rw [Finset.filter_filter]; congr 1; ext t; simp only [Finset.mem_filter]; tauto
  rw [this]

end TwoHoles
