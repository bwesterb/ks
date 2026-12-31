import AlternatingPaths.Chain
import AlternatingPaths.Geometry
import AlternatingPaths.Bounds

/-!
# Six alternating paths at four interior bases: the theorems (read this file after `Statement.lean`)

* `selected_independent`, `base_with_zero_hit`, `interior_misses_one`, `missing_injective`: section 1;
* `six_paths`: section 2 (with `chain` in `Chain.lean`);
* `lengths`: sections 3 to 5, for ANY four interior bases with different missing octants, colourable or
  not, connected or not;
* `six_alternating_paths`: the theorem of the text.
-/

open scoped InnerProductSpace symmDiff
open TriangleRules

namespace AlternatingPaths

section
variable {V : Type*} {x : V → E} {a b c : E} {T : Finset (Finset V)} {p : Fin 4 → Fin 4 → V}

/-- `S_i` contains no right angle. -/
theorem selected_independent (h : IsFrame a b c) (i : Fin 4) : Indep (rightAngles x) (selected x a b c i) :=
  fun _ hu _ hv e => class_not_orth h hu hv e.2

/-- A base missed by `S_i`, not the frame itself, consists of interiors. -/
theorem missed_interior (h : IsFrame a b c) (hT : Realizes x T) {t : Finset V} (ht : t ∈ T)
    (hF : ∃ v ∈ t, ¬OnAxis a b c (x v)) {i : Fin 4} (hm : ∀ v ∈ t, v ∉ selected x a b c i) :
    InteriorBase x a b c t := by
  classical
  obtain ⟨h3, h0, ho⟩ := hT t ht
  intro u hu
  have : (t.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, h3]
  obtain ⟨v, w, vw, e⟩ := Finset.card_eq_two.1 this
  have hv : v ∈ t.erase u := by simp [e]
  have hw : w ∈ t.erase u := by simp [e]
  have hv' := Finset.mem_of_mem_erase hv; have hw' := Finset.mem_of_mem_erase hw
  refine base_miss h (h0 u hu) (h0 v hv') (h0 w hw') (ho u hu v hv' (Finset.ne_of_mem_erase hv).symm)
    (ho u hu w hw' (Finset.ne_of_mem_erase hw).symm) (ho v hv' w hw' vw) (hm u hu) (hm v hv') (hm w hw') ?_
  rintro ⟨a1, a2, a3⟩
  obtain ⟨z, hz, hz'⟩ := hF
  by_cases zu : z = u
  · exact hz' (zu ▸ a1)
  · have : z ∈ t.erase u := Finset.mem_erase.2 ⟨zu, hz⟩
    rw [e] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> exact hz' ‹_›

/-- `S_i` meets every required base that contains a zero coordinate. -/
theorem base_with_zero_hit (h : IsFrame a b c) (hT : Realizes x T) {t : Finset V} (ht : t ∈ T)
    (hF : ∃ v ∈ t, ¬OnAxis a b c (x v)) (h0 : ∃ v ∈ t, ¬OffPlanes a b c (x v)) (i : Fin 4) :
    ∃ v ∈ t, v ∈ selected x a b c i := by
  by_contra hno
  push Not at hno
  obtain ⟨v, hv, h0⟩ := h0
  exact h0 (missed_interior h hT ht hF hno v hv)

/-- An interior base misses exactly one octant. -/
theorem interior_misses_one (h : IsFrame a b c) (hT : Realizes x T) {t : Finset V} (ht : t ∈ T)
    (hI : InteriorBase x a b c t) : ∃! i, ∀ v ∈ t, v ∉ selected x a b c i := by
  classical
  obtain ⟨h3, _, ho⟩ := hT t ht
  have ex : ∀ v : t, ∃ i, v.1 ∈ selected x a b c i := fun v => by
    obtain ⟨o1, o2, o3⟩ := hI v v.2; exact exists_class o1 o2 o3
  choose o ho' using ex
  have inj : Function.Injective o := by
    intro u v e
    by_contra ne
    exact class_not_orth h (ho' u) (e ▸ ho' v) (ho u u.2 v v.2 fun e => ne (Subtype.ext e))
  have cd : (Finset.univ.image o).card = 3 := by
    rw [Finset.card_image_of_injective _ inj]; simp [h3]
  have miss : ∀ i, (∀ v ∈ t, v ∉ selected x a b c i) ↔ i ∉ Finset.univ.image o := by
    intro i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    constructor
    · rintro hm v rfl; exact hm v v.2 (ho' v)
    · intro hm v hv hs
      by_contra; exact class_unique (hm ⟨v, hv⟩) (ho' ⟨v, hv⟩) hs (hI v hv)
  have c1 : (Finset.univ.image o)ᶜ.card = 1 := by rw [Finset.card_compl, cd]; rfl
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 c1
  have hi' : ∀ j, j ∉ Finset.univ.image o ↔ j = i := fun j => by
    rw [← Finset.mem_compl, hi, Finset.mem_singleton]
  exact ⟨i, (miss i).2 ((hi' i).2 rfl), fun j hj => (hi' j).1 ((miss j).1 hj)⟩

/-- `p i j` is in column `j` and not in column `i`. -/
theorem IsQuad.not_mem (H : IsQuad x a b c p) {i j : Fin 4} (ij : i ≠ j) : p i j ∉ selected x a b c i :=
  fun h => class_unique ij h (H.mem i j ij) (H.off i j ij)

theorem pairGraph_symm (i j : Fin 4) : pairGraph x a b c i j = pairGraph x a b c j i := by
  ext u v; simp only [pairGraph, switchGraph, symmDiff_comm]

theorem walk_three {G : SimpleGraph V} : ∀ {u v : V} (w : G.Walk u v), w.length = 3 →
    ∃ s t, G.Adj u s ∧ G.Adj s t ∧ G.Adj t v
  | _, _, .cons e1 (.cons e2 (.cons e3 .nil)), _ => ⟨_, _, e1, e2, e3⟩

/-- **Sections 3 to 5.**  Four interior bases with different missing octants, among any rays: the six
distances (`⊤` when there is no path) satisfy all the conclusions of the theorem.  No colouring is
mentioned: uncolourability is needed only for the paths to exist. -/
theorem lengths (h : IsFrame a b c) (H : IsQuad x a b c p) : LengthBounds (len x a b c p) := by
  have ind := fun i => selected_independent (x := x) h i
  refine bounds (H.ratios h) ?_ ?_ ?_ ?_
  · intro i j; unfold len; rw [pairGraph_symm, SimpleGraph.edist_comm]
  · intro i j ij
    by_cases hr : (pairGraph x a b c i j).Reachable (p i j) (p j i)
    · right
      obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
      have hs : p i j ∈ selected x a b c i ∆ selected x a b c j := Or.inr ⟨H.mem i j ij, H.not_mem ij⟩
      have := (walk_odd (ind i) (ind j) w).2 hs
      have ho : ¬Even w.length := fun e => H.not_mem ij ((this.1 e).2 (H.mem j i ij.symm))
      obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.1 ho
      exact ⟨n, by unfold len; rw [← hw, hn]⟩
    · left; exact SimpleGraph.edist_eq_top_of_not_reachable hr
  · intro i j ij e
    exact H.direct h ij (SimpleGraph.edist_eq_one_iff_adj.1 e).1.2
  · intro i j ij e
    have hr : (pairGraph x a b c i j).Reachable (p i j) (p j i) :=
      SimpleGraph.reachable_of_edist_ne_top (by unfold len at e; rw [e]; decide)
    obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
    have hl : w.length = 3 := by unfold len at e; rw [e] at hw; exact_mod_cast hw
    obtain ⟨u, v, e1, e2, e3⟩ := walk_three w hl
    · have s1 := switch_adj (ind i) (ind j) e1
      have s2 := switch_adj (ind i) (ind j) e2
      have n := H.not_mem ij
      have s1 := s1.resolve_left fun h => n h.1
      have s2 := s2.resolve_right fun h => h.2.1 s1.2.2.1
      exact H.short h ij s1.2.2.1 s1.2.2.2 s2.2.2.1 s2.2.2.2 e1.1.2 e2.1.2 e3.1.2

/-- **Section 2 for the bases.**  In an uncolourable family let `D i` be the only required base missed by
`S_i`, with ray `p i j` in octant `j`: the six pairs are joined. -/
theorem six_paths (h : IsFrame a b c) (hT : Realizes x T) (unc : VectorUncolourable x T)
    {D : Fin 4 → Finset V} (hD : Function.Injective D)
    (hm : ∀ t ∈ T, ∀ i, (∀ v ∈ t, v ∉ selected x a b c i) ↔ t = D i) (hDT : ∀ i, D i ∈ T)
    (hp : ∀ i j, i ≠ j → p i j ∈ D i ∧ p i j ∈ selected x a b c j) :
    ∀ i j, i ≠ j → (pairGraph x a b c i j).Reachable (p i j) (p j i) := by
  intro i j ij
  have hm' : ∀ i, ∀ r ∈ {s : Set V | ∃ t ∈ T, s = ↑t}, r ∩ selected x a b c i = ∅ ↔ r = ↑(D i) := by
    rintro i _ ⟨t, ht, rfl⟩
    rw [Finset.coe_inj, ← hm t ht i, Set.eq_empty_iff_forall_notMem]
    simp [Set.mem_inter_iff]
  refine chain (𝒯 := {s : Set V | ∃ t ∈ T, s = ↑t}) (s := ↑(D i)) (t := ↑(D j)) ?_ ?_
    (selected_independent h i) (selected_independent h j) ⟨_, hDT i, rfl⟩ ⟨_, hDT j, rfl⟩
    (by rw [Ne, Finset.coe_inj]; exact fun e => ij (hD e)) (hm' i) (hm' j) (hp i j ij) (hp j i ij.symm)
  · rintro _ ⟨t, ht, rfl⟩ u hu v hv ne
    exact ⟨ne, (hT t ht).2.2 u hu v hv ne⟩
  · intro S hS
    obtain ⟨t, ht, hn⟩ := unc S fun u hu v hv ne o => hS u hu v hv ⟨ne, o⟩
    exact ⟨_, ⟨t, ht, rfl⟩, Set.eq_empty_iff_forall_notMem.2 fun v hv => hn v hv.1 hv.2⟩

end

section
variable {V : Type} {x : V → E} {a b c : E} {T : Finset (Finset V)}

/-- **The theorem of 056aw.**  `x` gives the rays, `T` the required bases, uncolourable; `a, b, c` is a frame that
is not itself a required base; exactly four required bases consist of interiors.  Then these are
`D 0, ..., D 3`, `D i` the only required base missed by `S_i`; `D i` has exactly one ray `p i j` in each other octant
`j`; the six pairs are joined by alternating paths; and the lengths satisfy all six conclusions. -/
theorem six_alternating_paths (hT : Realizes x T) (unc : VectorUncolourable x T) (h : IsFrame a b c)
    (hF : ∀ t ∈ T, ∃ v ∈ t, ¬OnAxis a b c (x v)) (four : (interiorBases x T a b c).ncard = 4) :
    ∃ (D : Fin 4 → Finset V) (p : Fin 4 → Fin 4 → V),
      Function.Injective D ∧ Set.range D = interiorBases x T a b c ∧
      (∀ t ∈ T, ∀ i, (∀ v ∈ t, v ∉ selected x a b c i) ↔ t = D i) ∧
      (∀ i j, i ≠ j → ∀ v ∈ D i, v ∈ selected x a b c j ↔ v = p i j) ∧
      (∀ i j, i ≠ j → p i j ∈ D i) ∧
      (∀ i j, i ≠ j → (pairGraph x a b c i j).Reachable (p i j) (p j i)) ∧
      LengthBounds (len x a b c p) ∧
      18 ≤ ∑ e ∈ pairs, (pairGraph x a b c e.1 e.2).dist (p e.1 e.2) (p e.2 e.1) := by
  obtain ⟨D, inj, hD⟩ := frameLemma x T a b c hT unc h hF
  have range : Set.range D = interiorBases x T a b c := by
    have fin : (interiorBases x T a b c).Finite := T.finite_toSet.subset fun t ht => ht.1
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ fin
    · rintro _ ⟨i, rfl⟩; exact ⟨(hD i).1, (hD i).2.1⟩
    · rw [four, ← Set.image_univ, Set.ncard_image_of_injective _ inj]; simp
  have hm : ∀ t ∈ T, ∀ i, (∀ v ∈ t, v ∉ selected x a b c i) ↔ t = D i := by
    intro t ht i
    constructor
    · intro hn
      have : t ∈ Set.range D := by rw [range]; exact ⟨ht, missed_interior h hT ht (hF t ht) hn⟩
      obtain ⟨j, rfl⟩ := this
      by_contra ne
      obtain ⟨v, hv, hc⟩ := (hD j).2.2.2 i (fun e => ne (e ▸ rfl))
      exact hn v hv hc
    · rintro rfl; exact (hD i).2.2.1
  have ex : ∀ i j, ∃ v, i ≠ j → v ∈ D i ∧ v ∈ selected x a b c j := by
    intro i j
    by_cases ij : i = j
    · obtain ⟨v, _⟩ := (hD 0).2.2.2 1 (by decide)
      exact ⟨v, fun h => absurd ij h⟩
    · obtain ⟨v, hv⟩ := (hD i).2.2.2 j (Ne.symm ij); exact ⟨v, fun _ => hv⟩
  choose p hp using ex
  have H : IsQuad x a b c p := by
    refine ⟨fun i j ij => (hD i).2.1 _ (hp i j ij).1, fun i j ij => (hp i j ij).2, fun i j k ij ik jk => ?_⟩
    refine (hT _ (hD i).1).2.2 _ (hp i j ij).1 _ (hp i k ik).1 fun e => ?_
    exact class_unique jk (hp i j ij).2 (e ▸ (hp i k ik).2) ((hD i).2.1 _ (hp i j ij).1)
  have R := six_paths h hT unc inj hm (fun i => (hD i).1) hp
  have B := lengths h H
  refine ⟨D, p, inj, range, hm, ?_, fun i j ij => (hp i j ij).1, R, B, ?_⟩
  · intro i j ij v hv
    refine ⟨fun hs => ?_, fun e => e ▸ (hp i j ij).2⟩
    by_contra ne
    exact class_not_orth h hs (hp i j ij).2 ((hT _ (hD i).1).2.2 v hv _ (hp i j ij).1 ne)
  · have e : ∀ e ∈ pairs, len x a b c p e.1 e.2 =
        ((pairGraph x a b c e.1 e.2).dist (p e.1 e.2) (p e.2 e.1) : ℕ∞) := by
      intro e he
      have : e.1 ≠ e.2 := by revert e; decide
      exact ((R _ _ this).coe_dist_eq_edist).symm
    have s := B.sum
    rw [Finset.sum_congr rfl e, ← Nat.cast_sum] at s
    exact_mod_cast s

end

end AlternatingPaths
