import IndependentHoles.Main

/-!
# The matching when two holes never suffice (062f section 4)

Only the first constant is used.
-/

open Finset TriangleRules SeventyTwo FrameCover MeasureTheory
open scoped InnerProductSpace
open scoped Classical
open HoleLimits (Holes HolesSuffice)
namespace IndependentHoles

variable {V : Type} [Fintype V] {x : V → E}

/-- Three disjoint right angles such that one end of each, in any way, may be taken as holes. -/
structure Matching (x : V → E) (M : Finset (Sym2 V)) : Prop where
  card : M.card = 3
  edges : ∀ s ∈ M, s ∈ (orthGraph x).edgeSet
  disj : ∀ s ∈ M, ∀ t ∈ M, ∀ v, v ∈ s → v ∈ t → s = t
  holes : ∀ H : Finset V, (∀ s ∈ M, ∃ v ∈ s, v ∈ H) → Holes x H

theorem holes_of_hit {lab : V → Fin 3} {H : Finset V} (h : ∀ s ∈ Cs (orthGraph x) lab, ∃ v ∈ s, v ∈ H) : Holes x H := by
  refine ⟨lab, fun v w hv hw hvw e => ?_⟩
  obtain ⟨u, hu, hu'⟩ := h s(v, w) (mem_Cs.2 ⟨hvw, e⟩)
  rcases Sym2.mem_iff.1 hu with rfl | rfl
  exacts [hv hu', hw hu']

/-- Ends of the members of a set of edges. -/
theorem ends (M : Finset (Sym2 V)) : ∃ H : Finset V, H.card ≤ M.card ∧ ∀ s ∈ M, ∃ v ∈ s, v ∈ H :=
  ⟨M.image fun s => s.out.1, card_image_le, fun s hs => ⟨s.out.1, s.out_fst_mem, mem_image_of_mem _ hs⟩⟩

/-- **062f section 4**: `m` right angles, two holes never suffice; any set `S` with `m + |S| ≤ 79` is avoided by such a matching. -/
theorem matching (H1 : EdgeChance) (hx : Rays x) (h2 : ¬HolesSuffice x 2) (S : Finset (Sym2 V)) (hm : angles x + S.card ≤ 79) :
    ∃ M, Matching x M ∧ Disjoint M S := by
  obtain ⟨μ, hμ⟩ := exists_uniform
  have := hμ.prob
  let T := S.filter fun s => s ∈ (orthGraph x).edgeFinset
  have s1 := sum_ev H1 hμ hx
  have s2 : ∑ s ∈ T, μ.real (Ev x s) ≤ S.card * 0.05018771 := by
    have : ∑ s ∈ T, μ.real (Ev x s) ≤ T.card * 0.05018771 := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun s hs => H1 μ hμ _ _ (hx.ne_zero _) (hx.ne_zero _) (out_adj (mem_filter.1 hs).2).2
    have c : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_filter_le _ _
    refine this.trans (mul_le_mul_of_nonneg_right c (by norm_num))
  have hm' : (angles x : ℝ) + S.card ≤ 79 := by exact_mod_cast hm
  obtain ⟨e, F, he⟩ := pick_frame (ae_fine hμ hx) (orthGraph x).edgeFinset T (A := Ev x) (B := Ev x)
    (fun s => meas_same _ _) (fun s => meas_same _ _) 1 1 4 (by push_cast; norm_num at s1 s2 ⊢; linarith)
  rw [← cs_eq F] at he
  set C := Cs (orthGraph x) (lb x e) with hC
  have c3 : C.card = 3 := by
    by_contra k
    obtain ⟨H, h3, h4⟩ := ends C
    exact h2 ⟨H, by omega, holes_of_hit h4⟩
  have ed : ∀ s ∈ C, s ∈ (orthGraph x).edgeFinset := fun s hs => by rw [hC, cs_eq F] at hs; exact (mem_filter.1 hs).1
  refine ⟨C, ⟨c3, fun s hs => SimpleGraph.mem_edgeFinset.1 (ed s hs), ?_, fun H h => holes_of_hit h⟩, ?_⟩
  · intro s hs t ht v vs vt
    by_contra k
    obtain ⟨H, h3, h4⟩ := ends ((C.erase s).erase t)
    have c : ((C.erase s).erase t).card = 1 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨fun q => k q.symm, ht⟩), card_erase_of_mem hs, c3]
    refine h2 ⟨insert v H, (card_insert_le _ _).trans (by omega), holes_of_hit (lab := lb x e) fun u hu => ?_⟩
    by_cases u1 : u = s
    · subst u1; exact ⟨v, vs, mem_insert_self _ _⟩
    by_cases u2 : u = t
    · subst u2; exact ⟨v, vt, mem_insert_self _ _⟩
    obtain ⟨w, w1, w2⟩ := h4 u (mem_erase.2 ⟨u2, mem_erase.2 ⟨u1, hu⟩⟩)
    exact ⟨w, w1, mem_insert_of_mem w2⟩
  · rw [disjoint_left]
    intro s hs hs'
    have a : s ∈ T.filter fun s => e ∈ Ev x s := by
      have hs2 := hs
      rw [hC, cs_eq F] at hs2
      exact mem_filter.2 ⟨mem_filter.2 ⟨hs', ed s hs⟩, (mem_filter.1 hs2).2⟩
    have := card_pos.2 ⟨s, a⟩
    omega

/-- At least `1 + ⌊(79 - m) / 3⌋` of them, without a common edge. -/
theorem many_matchings (H1 : EdgeChance) (hx : Rays x) (h2 : ¬HolesSuffice x 2) (k : ℕ) (hm : angles x + 3 * k ≤ 79) :
    ∃ L : Fin (k + 1) → Finset (Sym2 V), (∀ i, Matching x (L i)) ∧ ∀ i j, i ≠ j → Disjoint (L i) (L j) := by
  induction k with
  | zero =>
    obtain ⟨M, hM, -⟩ := matching H1 hx h2 ∅ (by simpa using hm)
    exact ⟨fun _ => M, fun _ => hM, fun i j h => absurd (by omega) h⟩
  | succ k ih =>
    obtain ⟨L, a, b⟩ := ih (by omega)
    have c : (univ.biUnion L).card ≤ 3 * (k + 1) := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun i _ => (a i).card]; simp [mul_comm]
    obtain ⟨M, hM, d⟩ := matching H1 hx h2 (univ.biUnion L) (by omega)
    have d' : ∀ i, Disjoint M (L i) := fun i => d.mono_right (subset_biUnion_of_mem L (mem_univ i))
    refine ⟨Fin.cons M L, fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hM
      · exact a i
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro h
      · exact absurd rfl h
      · simpa using d' j
      · simpa using (d' i).symm
      · simpa using b i j fun e => h (by rw [e])

/-- Any rays `W` with at most `79 - m` right angles between them can all keep a label. -/
theorem keep (H1 : EdgeChance) (hx : Rays x) (W : Finset V)
    (hm : angles x + ((orthGraph x).edgeFinset.filter fun s => ∀ v ∈ s, v ∈ W).card ≤ 79) (h2 : ¬HolesSuffice x 2) :
    ∃ H : Finset V, H.card ≤ 3 ∧ Disjoint H W ∧ Holes x H := by
  obtain ⟨M, hM, d⟩ := matching H1 hx h2 _ hm
  have : ∀ s ∈ M, ∃ v ∈ s, v ∉ W := fun s hs => by
    by_contra k
    push Not at k
    exact disjoint_left.1 d hs (mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (hM.edges s hs), k⟩)
  have ne : Nonempty V := by
    obtain ⟨s, hs⟩ := card_pos.1 (by rw [hM.card]; norm_num : 0 < M.card); exact ⟨(this s hs).choose⟩
  choose! φ h3 h4 using this
  refine ⟨M.image φ, card_image_le.trans hM.card.le, ?_, hM.holes _ fun s hs => ⟨φ s, h3 s hs, mem_image_of_mem φ hs⟩⟩
  rw [disjoint_left]
  intro v hv
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
  exact h4 s hs

/-- Without one end of each of the two other conflicts, every labelling that is proper except perhaps at `a b` gives `a` and `b` the same
label. -/
theorem forced_equal (h2 : ¬HolesSuffice x 2) {a b : V} {H : Finset V} (hH : H.card ≤ 2) (c : V → Fin 3)
    (hc : ∀ v w, v ∉ H → w ∉ H → (orthGraph x).Adj v w → s(v, w) ≠ s(a, b) → c v ≠ c w) : c a = c b := by
  by_contra k
  refine h2 ⟨H, hH, c, fun v w hv hw hvw => ?_⟩
  by_cases e : s(v, w) = s(a, b)
  · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [k, fun q => k q.symm]
  · exact hc v w hv hw hvw e

/-- Three holes through 31 rays, from the first constant alone (nothing said about right angles between them). -/
theorem three_31 (H1 : EdgeChance) (hx : Rays x) (hn : Fintype.card V ≤ 31) : HolesSuffice x 3 := by
  by_cases h2 : HolesSuffice x 2
  · obtain ⟨H, a, b⟩ := h2; exact ⟨H, by omega, b⟩
  have hm : angles x ≤ 79 := by
    rcases Nat.lt_or_ge (Fintype.card V) 31 with h | h
    · exact (angles_30 hx (by omega)).trans (by norm_num)
    · exact SeventyFive.table.2.2.2.2.2 V x hx (by omega)
  obtain ⟨M, hM, -⟩ := matching H1 hx h2 ∅ (by simpa using hm)
  obtain ⟨H, a, b⟩ := ends M
  exact ⟨H, a.trans hM.card.le, hM.holes H b⟩

end IndependentHoles
