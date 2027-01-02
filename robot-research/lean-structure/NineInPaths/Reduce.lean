import NineInPaths.Statement

/-! # The reduction (math-model 090g, sections 2 and 3)

`reduce`: a failure with at most five marks, available rays in at most two lists and at most nine repeated rays gives an `Input` with the same repeated rays.  Hypothesis: 090d.  027c is a theorem (`NineRequired.basePrice_nine`). -/

open Classical Finset TriangleRules
open scoped InnerProductSpace
open TwoThreefold (bases mul mem_bases)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair NineLists Theorem090g)
open FourMarksNine

namespace NineInPaths

theorem exists_normal (u v : E) : ∃ n : E, n ≠ 0 ∧ ⟪u, n⟫_ℝ = 0 ∧ ⟪v, n⟫_ℝ = 0 := by
  have h : Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set E)) < Module.finrank ℝ E := by
    refine lt_of_le_of_lt (finrank_span_le_card _) ?_
    rw [Set.toFinset_card]
    refine lt_of_le_of_lt (b := 2) ?_ (by simp)
    rw [← Set.toFinset_card]; simpa using (card_le_two (a := u) (b := v))
  obtain ⟨n, hn, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (Submodule.span ℝ ({u, v} : Set E))ᗮ) fun e => by
    rw [Submodule.orthogonal_eq_bot_iff] at e; rw [e, finrank_top] at h; exact lt_irrefl _ h
  rw [Submodule.mem_orthogonal] at hn
  exact ⟨n, h0, hn u (Submodule.subset_span (by simp)), hn v (Submodule.subset_span (by simp))⟩

variable {V : Type} [Fintype V] {x : V → E} {B : Finset (Finset V)} {M : Set V}

/-- **027c with an external direction**: at most eight bases and a direction `p`: an independent set without a ray orthogonal to `p` meets all of them. -/
theorem eight_direction (hx : BowTies.IsRays x) (hB : B ⊆ bases (orthGraph x)) (h8 : #B ≤ 8) {p : E} (p0 : p ≠ 0) :
    ∃ I : Set V, (∀ v ∈ I, ⟪p, x v⟫_ℝ ≠ 0) ∧ (∀ u ∈ I, ∀ v ∈ I, ¬(orthGraph x).Adj u v) ∧ ∀ t ∈ B, ∃ v ∈ t, v ∈ I := by
  by_cases h : ∃ v₀, ∃ r : ℝ, p = r • x v₀
  · obtain ⟨v₀, r, e⟩ := h
    have k := mt (NineRequired.basePrice_nine x v₀ {t ∈ B | v₀ ∉ t} ⟨hx.ne_zero, hx.not_parallel⟩ fun t ht => ⟨by
      have := hB (mem_filter.1 ht).1; exact SimpleGraph.mem_cliqueFinset_iff.1 this, (mem_filter.1 ht).2⟩) (by have := card_filter_le B fun t => v₀ ∉ t; omega)
    unfold Cutting.Forces at k; push Not at k
    obtain ⟨c, c1, c2, c3⟩ := k
    have r0 : r ≠ 0 := fun k => p0 (by rw [e, k, zero_smul])
    refine ⟨c, fun v hv => ?_, fun u hu v hv a => c1 u hu v hv a.1 a.2, fun t ht => ?_⟩
    · rw [e, real_inner_smul_left]
      refine mul_ne_zero r0 ?_
      by_cases q : v₀ = v
      · rw [q]; exact inner_self_ne_zero.2 (hx.ne_zero v)
      · exact c1 v₀ c2 v hv q
    · by_cases q : v₀ ∈ t
      · exact ⟨v₀, q, c2⟩
      · exact c3 t (mem_coe.2 (mem_filter.2 ⟨ht, q⟩))
  · push Not at h
    let y : Option V → E := fun o => o.elim p x
    have hy : Cutting.IsRays y := by
      refine ⟨fun o => by cases o; exacts [p0, hx.ne_zero _], fun a b n r e => ?_⟩
      cases a with
      | none => cases b with
        | none => exact n rfl
        | some b =>
          have e' : x b = r • p := e
          have r0 : r ≠ 0 := fun k => hx.ne_zero b (by rw [e', k, zero_smul])
          exact h b r⁻¹ (by rw [e', smul_smul, inv_mul_cancel₀ r0, one_smul])
      | some a => cases b with
        | none => exact h a r e
        | some b => exact hx.not_parallel a b (fun k => n (by rw [k])) r e
    have k := mt (NineRequired.basePrice_nine y none (B.map ⟨fun t => t.map Function.Embedding.some, map_injective _⟩) hy fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_map.1 ht
      obtain ⟨d1, d2⟩ := mem_bases.1 (hB hs)
      refine ⟨⟨fun a ha b hb ab => ?_, by simpa using d2⟩, by simp⟩
      obtain ⟨a', ha', rfl⟩ := mem_map.1 (mem_coe.1 ha); obtain ⟨b', hb', rfl⟩ := mem_map.1 (mem_coe.1 hb)
      exact ⟨ab, (d1 a' ha' b' hb' fun e => ab (by rw [e])).2⟩) (by rw [card_map]; omega)
    unfold Cutting.Forces at k; push Not at k
    obtain ⟨c, c1, c2, c3⟩ := k
    refine ⟨{v | some v ∈ c}, fun v hv => c1 none c2 (some v) hv (by simp), fun u hu v hv a => c1 (some u) hu (some v) hv (fun e => a.1 (Option.some.inj e)) a.2, fun t ht => ?_⟩
    obtain ⟨o, ho, oc⟩ := c3 (t.map Function.Embedding.some) (mem_coe.2 (mem_map.2 ⟨t, ht, rfl⟩))
    obtain ⟨v, hv, rfl⟩ := mem_map.1 ho
    exact ⟨v, hv, oc⟩

theorem nm_erase {t : Finset V} (ht : t ∈ B) : nm (B.erase t) M + #{v ∈ t | v ∈ M} = nm B M := by unfold nm; exact sum_erase_add _ _ ht

theorem union_erase (N : Nine (orthGraph x) B) (B' : Finset (Finset V)) (sub : B' ⊆ B) (h : ∀ t ∈ B, t ∉ B' → ∃ v ∈ t, ∀ s ∈ B', v ∉ s) :
    ∀ t ∈ bases (orthGraph x), (∀ v ∈ t, ∃ s ∈ B', v ∈ s) → t ∈ B' := fun t ht k => by
  have tb := N.all t ht fun v hv => (k v hv).imp fun s h => ⟨sub h.1, h.2⟩
  by_contra n
  obtain ⟨v, hv, no⟩ := h t tb n
  obtain ⟨s, hs, vs⟩ := k v hv
  exact no s hs vs

/-- **A list that is empty** leaves at most two marks on eight bases: repair. -/
theorem repair_of_empty (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (m5 : nm B M ≤ 5) {t : Finset V} (ht : t ∈ B) (e : sz M t = 0) : Repair (orthGraph x) B M := by
  have c3 : #{v ∈ t | v ∈ M} = 3 := by
    have a := card_filter_add_card_filter_not (s := t) fun v => v ∈ M
    rw [N.three ht] at a; unfold sz at e; omega
  have m2 := nm_erase (M := M) ht
  -- at most two marked rays are left
  set R : Finset V := {v | v ∈ M ∧ ∃ s ∈ B.erase t, v ∈ s} with hR
  have R2 : #R ≤ 2 := by
    have sub : R ⊆ (B.erase t).biUnion fun s => ({v ∈ s | v ∈ M} : Finset V) := fun v hv => by
      obtain ⟨-, vm, s, hs, vs⟩ := mem_filter.1 hv
      exact mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨vs, vm⟩⟩
    have := (card_le_card sub).trans card_biUnion_le
    unfold nm at m2 m5; omega
  obtain ⟨p, p0, hp⟩ : ∃ p : E, p ≠ 0 ∧ ∀ v ∈ R, ⟪p, x v⟫_ℝ = 0 := by
    have : ∃ a b : E, ∀ v ∈ R, x v = a ∨ x v = b := by
      rcases (show #R = 0 ∨ #R = 1 ∨ #R = 2 by omega) with h | h | h
      · exact ⟨0, 0, fun v hv => by rw [card_eq_zero] at h; rw [h] at hv; exact absurd hv (notMem_empty _)⟩
      · obtain ⟨a, h⟩ := card_eq_one.1 h; exact ⟨x a, 0, fun v hv => by rw [h, mem_singleton] at hv; exact Or.inl (by rw [hv])⟩
      · obtain ⟨a, b, -, h⟩ := card_eq_two.1 h
        exact ⟨x a, x b, fun v hv => by rw [h, mem_insert, mem_singleton] at hv; exact hv.imp (fun k => by rw [k]) fun k => by rw [k]⟩
    obtain ⟨a, b, hab⟩ := this
    obtain ⟨n, n0, h1, h2⟩ := exists_normal a b
    exact ⟨n, n0, fun v hv => by rw [real_inner_comm]; rcases hab v hv with k | k <;> rw [k] <;> assumption⟩
  have c8 : #(B.erase t) = 8 := by rw [card_erase_of_mem ht, N.nine]
  obtain ⟨I, h1, h2, h3⟩ := eight_direction hx ((erase_subset t B).trans N.sub) c8.le p0
  refine ⟨{v | v ∈ I ∧ ∃ s ∈ B.erase t, v ∈ s}, fun v hv vm => h1 v hv.1 (hp v (mem_filter.2 ⟨mem_univ _, vm, hv.2⟩)), fun u hu v hv => h2 u hu.1 v hv.1, ?_⟩
  rw [← c8]; refine card_le_card fun s hs => ?_
  simp only [mem_filter]; refine ⟨mem_of_mem_erase hs, ?_⟩
  obtain ⟨v, vs, vI⟩ := h3 s hs
  exact ⟨v, vs, vI, s, hs, vs⟩

/-- **Section 3, first condition.** -/
theorem many_of_fail (H : EightBases) (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (h : ¬Repair (orthGraph x) B M) (m5 : nm B M ≤ 5) {v : V} (hv : v ∈ av B M) : 2 * times B v + 1 ≤ q x B M v := by
  by_contra lt
  obtain ⟨-, vM, v1⟩ := mem_filter.1 hv
  set B' : Finset (Finset V) := {t ∈ B | v ∉ t} with hB'
  obtain ⟨M', hM'⟩ : ∃ M' : Set V, ∀ w, w ∈ M' ↔ w ∈ M ∨ (orthGraph x).Adj v w := ⟨{w | w ∈ M ∨ (orthGraph x).Adj v w}, fun _ => Iff.rfl⟩
  have cB : times B v + #B' = 9 := by rw [← N.nine]; exact card_filter_add_card_filter_not (s := B) fun t => v ∈ t
  -- the new marks
  have count : nm B' M' + 2 * times B v = nm B M + q x B M v := by
    have a : ∀ t ∈ B, #{w ∈ t | w ∈ M'} = #{w ∈ t | w ∈ M} + #{w ∈ t | w ∉ M ∧ (orthGraph x).Adj v w} := fun t ht => by
      rw [← card_union_of_disjoint (by rw [disjoint_left]; intro w a b; exact (mem_filter.1 b).2.1 (mem_filter.1 a).2), ← filter_or]
      congr 1; refine filter_congr fun w _ => ?_
      rw [hM']; tauto
    have b : q x B M v = ∑ t ∈ B, #{w ∈ t | w ∉ M ∧ (orthGraph x).Adj v w} := by
      have e1 : q x B M v = ∑ w with w ∉ M ∧ (orthGraph x).Adj v w, times B w := by
        unfold q av; rw [← sum_filter, filter_filter]
        refine sum_subset (fun w hw => ?_) fun w hw nw => ?_
        · obtain ⟨-, a, b⟩ := mem_filter.1 hw; exact mem_filter.2 ⟨mem_univ _, a.1, b⟩
        · obtain ⟨-, a, b⟩ := mem_filter.1 hw
          by_contra k; exact nw (mem_filter.2 ⟨mem_univ _, ⟨a, by omega⟩, b⟩)
      rw [e1]; convert sum_times (B := B) fun w => w ∉ M ∧ (orthGraph x).Adj v w
    have c : ∑ t ∈ B with v ∈ t, #{w ∈ t | w ∈ M'} = 2 * times B v := by
      have : ∀ t ∈ ({t ∈ B | v ∈ t} : Finset _), #{w ∈ t | w ∈ M'} = 2 := fun t ht => by
        obtain ⟨tb, vt⟩ := mem_filter.1 ht
        have d := (mem_bases.1 (N.sub tb)).1
        have : ({w ∈ t | w ∈ M'} : Finset V) = t.erase v := by
          ext w; simp only [mem_filter, mem_erase, hM']
          refine ⟨fun h => ⟨fun e => ?_, h.1⟩, fun h => ⟨h.2, Or.inr (d v vt w h.2 (Ne.symm h.1))⟩⟩
          rcases h.2 with k | k
          exacts [vM (e ▸ k), k.ne e.symm]
        rw [this, card_erase_of_mem vt, N.three tb]
      rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]; rfl
    rw [← c, add_comm]
    have : nm B' M' = ∑ t ∈ B with v ∉ t, #{w ∈ t | w ∈ M'} := rfl
    rw [this, sum_filter_add_sum_filter_not B (fun t => v ∈ t), sum_congr rfl a, sum_add_distrib, ← b]; rfl
  obtain ⟨I, h1, h2, h3⟩ := H V x hx B' M' ((filter_subset _ _).trans N.sub) (by omega)
    (union_erase N B' (filter_subset _ _) fun t ht nt => ⟨v, by by_contra k; exact nt (mem_filter.2 ⟨ht, k⟩), fun s hs => (mem_filter.1 hs).2⟩) (by omega)
  have na : ∀ w ∈ I, ¬(orthGraph x).Adj v w := fun w hw a => h1 w hw ((hM' w).2 (Or.inr a))
  refine h ⟨insert v I, ?_, ?_, ?_⟩
  · rintro w (rfl | hw); exacts [vM, fun k => h1 w hw ((hM' w).2 (Or.inl k))]
  · rintro a (rfl | ha) b (rfl | hb) k
    exacts [k.ne rfl, na b hb k, na a ha k.symm, h2 a ha b hb k]
  · have sub : ({t ∈ B | v ∈ t} : Finset _) ∪ ({t ∈ B' | ∃ v ∈ t, v ∈ I} : Finset _) ⊆ ({t ∈ B | ∃ a ∈ t, a ∈ insert v I} : Finset _) := fun t ht => by
      rcases mem_union.1 ht with k | k
      · obtain ⟨a, b⟩ := mem_filter.1 k; exact mem_filter.2 ⟨a, v, b, Or.inl rfl⟩
      · obtain ⟨a, w, b, c⟩ := mem_filter.1 k; exact mem_filter.2 ⟨(mem_filter.1 a).1, w, b, Or.inr c⟩
    have c := card_le_card sub
    rw [card_union_of_disjoint (by rw [disjoint_left]; intro t a b; exact (mem_filter.1 (mem_filter.1 b).1).2 (mem_filter.1 a).2)] at c
    have t1 : #({t ∈ B | v ∈ t} : Finset _) = times B v := rfl
    refine le_trans (b := #{t ∈ B | ∃ a ∈ t, a ∈ insert v I}) (by omega) (le_of_eq (by congr))

/-- **Section 3, second condition.** -/
theorem outside_of_fail (H : EightBases) (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (h : ¬Repair (orthGraph x) B M) (m5 : nm B M ≤ 5) {v : V} (vM : v ∉ M) (v1 : times B v = 1) {t : Finset V} (ht : t ∈ B)
    (vt : v ∈ t) : ∃ w ∈ av B M, (orthGraph x).Adj v w ∧ w ∉ t := by
  by_contra no
  push Not at no
  have only : ∀ s ∈ B, v ∈ s → s = t := fun s hs vs => card_le_one.1 v1.le s (mem_filter.2 ⟨hs, vs⟩) t (mem_filter.2 ⟨ht, vt⟩)
  have c8 : #(B.erase t) = 8 := by rw [card_erase_of_mem ht, N.nine]
  obtain ⟨I, h1, h2, h3⟩ := H V x hx (B.erase t) M ((erase_subset t B).trans N.sub) c8.le
    (union_erase N _ (erase_subset t B) fun s hs ns => ⟨v, by by_contra k; exact ns (mem_erase.2 ⟨fun e => k (e ▸ vt), hs⟩), fun s' hs' vs' => (mem_erase.1 hs').1 (only s' (mem_erase.1 hs').2 vs')⟩)
    (by have := nm_erase (M := M) ht; omega)
  rw [c8] at h3
  have grow : ∀ J : Set V, (∃ a ∈ t, a ∈ J) → (∀ s ∈ B.erase t, (∃ a ∈ s, a ∈ I) → ∃ a ∈ s, a ∈ J) → 8 ≤ #{s ∈ B | ∃ a ∈ s, a ∈ J} := fun J a b => by
    have sub : insert t ({s ∈ B.erase t | ∃ v ∈ s, v ∈ I} : Finset _) ⊆ ({s ∈ B | ∃ a ∈ s, a ∈ J} : Finset _) := insert_subset (mem_filter.2 ⟨ht, a⟩) fun s hs => by
      obtain ⟨p, q⟩ := mem_filter.1 hs; exact mem_filter.2 ⟨mem_of_mem_erase p, b s p q⟩
    have := card_le_card sub
    rw [card_insert_of_notMem (fun k => (mem_erase.1 (mem_filter.1 k).1).1 rfl)] at this; omega
  by_cases it : ∃ a ∈ t, a ∈ I
  · exact h ⟨I, h1, h2, grow I it fun _ _ k => k⟩
  push Not at it
  have na : ∀ w ∈ I, (∃ s ∈ B, w ∈ s) → ¬(orthGraph x).Adj v w := fun w hw ⟨s, hs, ws⟩ a =>
    it w (no w (mem_filter.2 ⟨mem_univ _, h1 w hw, card_pos.2 ⟨s, mem_filter.2 ⟨hs, ws⟩⟩⟩) a) hw
  refine h ⟨insert v {w | w ∈ I ∧ ∃ s ∈ B, w ∈ s}, ?_, ?_, grow _ ⟨v, vt, Or.inl rfl⟩ fun s hs ⟨a, as, aI⟩ => ⟨a, as, Or.inr ⟨aI, s, mem_of_mem_erase hs, as⟩⟩⟩
  · rintro w (rfl | hw); exacts [vM, h1 w hw.1]
  · rintro a (rfl | ha) b (rfl | hb) k
    exacts [k.ne rfl, na b hb.1 hb.2 k, na a ha.1 ha.2 k.symm, h2 a ha.1 b hb.1 k]

theorem total_twice (N : Nine (orthGraph x) B) (tw : ∀ v, v ∉ M → times B v ≤ 2) : #(once B M) + 2 * #(rep B M) + nm B M = 27 ∧ #(av B M) = #(once B M) + #(rep B M) := by
  have a := N.total (M := M)
  have di : Disjoint (once B M) (rep B M) := by rw [disjoint_left]; intro v h1 h2; have := (mem_filter.1 h1).2.2; have := (mem_filter.1 h2).2.2; omega
  have e : av B M = once B M ∪ rep B M := by
    ext v; simp only [av, once, rep, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h; by_cases k : times B v = 1; exacts [Or.inl ⟨h.1, k⟩, Or.inr ⟨h.1, by omega⟩]
    · rintro (h | h) <;> exact ⟨h.1, by omega⟩
  rw [e, sum_union di, sum_congr rfl fun v hv => (mem_filter.1 hv).2.2, sum_congr (s₁ := rep B M) rfl fun v hv => le_antisymm (tw v (mem_filter.1 hv).2.1) (mem_filter.1 hv).2.2, sum_const, sum_const] at a
  exact ⟨by simp only [smul_eq_mul] at a; omega, by rw [e, card_union_of_disjoint di]⟩

theorem rep_mark {v : V} (h : v ∈ once B M) : rep B (insert v M) = rep B M := by
  have := (mem_filter.1 h).2
  ext w; simp only [rep, mem_filter, mem_univ, true_and, Set.mem_insert_iff, not_or]
  exact ⟨fun k => ⟨k.1.2, k.2⟩, fun k => ⟨⟨fun e => by rw [e] at k; omega, k.1⟩, k.2⟩⟩

/-- **The reduction.** -/
theorem reduce (H : EightBases) (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (h : ¬Repair (orthGraph x) B M) (m5 : nm B M ≤ 5) (tw : ∀ v, v ∉ M → times B v ≤ 2) (r9 : #(rep B M) ≤ 9) :
    ∃ M' : Set V, Input x B M' ∧ rep B M' = rep B M ∧ #(av B M') + #(rep B M) = 22 := by
  obtain ⟨k, hk⟩ : ∃ k, k = 5 - nm B M := ⟨_, rfl⟩
  induction k generalizing M with
  | zero =>
    have t := total_twice N tw
    refine ⟨M, ⟨hx, N, h, by omega, fun t ht => ?_, tw, fun v hv => many_of_fail H hx N h m5 hv, fun v vM v1 t ht vt _ => outside_of_fail H hx N h m5 vM v1 ht vt⟩, rfl, by omega⟩
    by_contra q; exact h (repair_of_empty hx N m5 ht (by omega))
  | succ k ih =>
    have t := total_twice N tw
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(once B M) by omega)
    have a := mark_mk hv
    have r := rep_mark hv
    obtain ⟨M', c, d, e⟩ := ih (M := insert v M) (mark_repair h) (by omega) (fun w hw => tw w fun q => hw (Or.inr q)) (by rw [r]; exact r9) (by omega)
    exact ⟨M', c, d.trans r, by rw [r] at e; exact e⟩

end NineInPaths
