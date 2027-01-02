import FourMarksRepair.Statement

/-! # Four arbitrary marks leave a repair through nine bases (math-model 107zg, 107zf section 4): main theorems

READ THIS.  `nineteen`, `fourMarks`, `extend'`. -/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths

namespace FourMarksRepair

variable {V : Type} [Fintype V] {x : V → E} {B : Finset (Finset V)} {M : Set V}

/-- At most two marks on eight of the nine bases: repair (027c with a direction at a right angle to both). -/
theorem repair_of_two (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) {t : Finset V} (ht : t ∈ B) (m2 : nm (B.erase t) M ≤ 2) : Repair (orthGraph x) B M := by
  -- at most two marked rays are left
  set R : Finset V := {v | v ∈ M ∧ ∃ s ∈ B.erase t, v ∈ s} with hR
  have R2 : #R ≤ 2 := by
    have sub : R ⊆ (B.erase t).biUnion fun s => ({v ∈ s | v ∈ M} : Finset V) := fun v hv => by
      obtain ⟨-, vm, s, hs, vs⟩ := mem_filter.1 hv
      exact mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨vs, vm⟩⟩
    have := (card_le_card sub).trans card_biUnion_le
    unfold nm at m2; omega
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

/-- **q(v) >= 2 w(v) + 2 in a failure with at most four marks.** -/
theorem many_four (H : EightBases) (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (h : ¬Repair (orthGraph x) B M) (m4 : nm B M ≤ 4) {v : V} (hv : v ∈ av B M) : 2 * times B v + 2 ≤ q x B M v := by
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

/-- **107zf, section 4.** -/
theorem nineteen (F : Smallest) (C : Eighteen) : Nineteen := by
  intro V _ x hx B M N m4 a19
  by_contra h
  -- eighteen available rays are impossible with at most four marks
  have not18 : ∀ M : Set V, nm B M ≤ 4 → ¬Repair (orthGraph x) B M → #(av B M) ≠ 18 := fun M m4 h a18 => by
    have o := N.once_card (M := M)
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(once B M) by omega)
    have m := mark_mk hv; have a := mark_av hv
    rcases Nat.lt_or_ge (nm B M) 4 with k | k
    · have := (theorem107w F V x hx B (insert v M) N (mark_repair h)).1 (by omega); omega
    · have := (C V x hx B (insert v M) N (by omega) (by omega) (by omega) (mark_repair h)).1; omega
  have a18 := (theorem107w F V x hx B M N h).1 m4
  have ne := not18 M m4 h
  have a : #(av B M) = 19 := by omega
  have o := N.once_card (M := M)
  have four : nm B M = 4 := by
    by_contra k
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #(once B M) by omega)
    have m := mark_mk hv; have a' := mark_av hv
    exact not18 (insert v M) (by omega) (mark_repair h) (by omega)
  -- marking any ray that occurs once gives the exception
  have ex : ∀ w ∈ once B M, (cnt B (insert w M) 0 = 0 ∧ cnt B (insert w M) 1 = 1 ∧ cnt B (insert w M) 2 = 3 ∧ cnt B (insert w M) 3 = 5) ∧ ∀ t ∈ B, sz (insert w M) t = 2 → ∃ v ∈ t, v ∉ insert w M ∧ times B v = 1 := fun w hw => by
    have m := mark_mk hw; have a' := mark_av hw
    exact (C V x hx B (insert w M) N (by omega) (by omega) (by omega) (mark_repair h)).2
  have size : ∀ w ∈ once B M, ∀ t ∈ B, w ∈ t → (sz M t = 2 ∧ cnt B M 2 = 4) ∨ (sz M t = 3 ∧ cnt B M 2 = 2) := fun w hw t ht wt => by
    obtain ⟨⟨c0, c1, c2, c3⟩, -⟩ := ex w hw
    have k0 := mark_cnt hw ht wt 0; have k2 := mark_cnt hw ht wt 2
    have s3 : sz M t ≤ 3 := (card_filter_le _ _).trans (N.three ht).le
    have s1 : 1 ≤ sz M t := card_pos.2 ⟨w, mem_filter.2 ⟨wt, (mem_filter.1 hw).2.1⟩⟩
    rw [c0] at k0; rw [c2] at k2
    generalize sz M t = d at *
    interval_cases d
    · simp at k0
    · simp at k2; left; exact ⟨rfl, by omega⟩
    · simp at k2; right; exact ⟨rfl, by omega⟩
  obtain ⟨w, hw⟩ := card_pos.1 (show 0 < #(once B M) by omega)
  obtain ⟨t, ht, wt, -⟩ := once_list hw
  rcases size w hw t ht wt with ⟨-, c2⟩ | ⟨s3, c2⟩
  · -- all of them lie in the four lists of size two
    have sub : once B M ⊆ ({t ∈ B | sz M t = 2} : Finset _).biUnion fun t => ({v ∈ t | v ∉ M} : Finset V) := fun z hz => by
      obtain ⟨s, hs, zs, -⟩ := once_list hz
      rcases size z hz s hs zs with ⟨k, -⟩ | ⟨-, k⟩
      · exact mem_biUnion.2 ⟨s, mem_filter.2 ⟨hs, k⟩, mem_filter.2 ⟨zs, (mem_filter.1 hz).2.1⟩⟩
      · omega
    have c := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 2 fun t ht => (mem_filter.1 ht).2.le)
    have : #{t ∈ B | sz M t = 2} = 4 := c2
    rw [this] at c; omega
  · -- a list of size two has such a ray
    obtain ⟨s, hs⟩ := card_pos.1 (show 0 < #{t ∈ B | sz M t = 2} by have : #{t ∈ B | sz M t = 2} = 2 := c2; omega)
    obtain ⟨sB, s2⟩ := mem_filter.1 hs
    have st : w ∉ s := fun ws => by
      rcases size w hw s sB ws with ⟨-, k⟩ | ⟨k, -⟩ <;> omega
    have k := mark_sz hw s
    rw [ite_eq_right st] at k
    obtain ⟨z, zs, zM, z1⟩ := (ex w hw).2 s sB (by omega)
    have hz : z ∈ once B M := mem_filter.2 ⟨mem_univ _, fun q => zM (Or.inr q), z1⟩
    rcases size z hz s sB zs with ⟨-, k⟩ | ⟨k, -⟩ <;> omega

/-- **The theorem of 107zg.** -/
theorem fourMarks (H : EightBases) (L : Nineteen) (R : Runs) : FourMarks := by
  intro V _ x hx B M N m4
  by_contra h
  have big : 20 ≤ #(av B M) := by by_contra k; exact h (L V x hx B M N m4 (by omega))
  have few : ∀ t ∈ B, nm B M < #{v ∈ t | v ∈ M} + 3 → False := fun t ht k => h (repair_of_two hx N ht (by have := nm_erase (M := M) ht; omega))
  have four : nm B M = 4 := by
    by_contra k
    by_cases z : ∃ t ∈ B, 0 < #{v ∈ t | v ∈ M}
    · obtain ⟨t, ht, p⟩ := z; exact few t ht (by omega)
    · push Not at z
      have : nm B M = 0 := sum_eq_zero fun t ht => Nat.le_zero.1 (z t ht)
      obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #B by rw [N.nine]; norm_num)
      exact few t ht (by omega)
  have s2 : ∀ t ∈ B, 2 ≤ sz M t := fun t ht => by
    by_contra k
    have a := card_filter_add_card_filter_not (s := t) fun v => v ∈ M
    rw [N.three ht] at a; unfold sz at k
    exact few t ht (by omega)
  have a23 : #(av B M) ≤ 23 := by
    have t := N.total (M := M)
    have : #(av B M) ≤ ∑ v ∈ av B M, times B v := by rw [card_eq_sum_ones]; exact sum_le_sum fun v hv => (mem_filter.1 hv).2.2
    omega
  exact h (R V x hx B M N four s2 big a23 fun v hv => many_four H hx N h m4 hv)

/-- **The consequence for any selection.** -/
theorem extend' (T : FourMarks) : Extends := by
  intro V _ x hx S iS n9 m4
  obtain ⟨M, hM⟩ : ∃ M : Set V, M = {w | ∃ s ∈ S, (orthGraph x).Adj s w} := ⟨_, rfl⟩
  rw [← hM] at m4
  have mM : ∀ w, w ∈ M ↔ ∃ s ∈ S, (orthGraph x).Adj s w := fun w => by rw [hM]; rfl
  have N : Nine (orthGraph x) (unhit x S) := ⟨filter_subset _ _, n9, fun t ht k => mem_filter.2 ⟨ht, fun v hv => by obtain ⟨s, hs, vs⟩ := k v hv; exact (mem_filter.1 hs).2 v vs⟩⟩
  obtain ⟨I, h1, h2, h3⟩ := T V x hx _ M N m4
  obtain ⟨J, hJ⟩ : ∃ J, J = S ∪ I := ⟨_, rfl⟩
  have mJ : ∀ v, v ∈ J ↔ v ∈ S ∨ v ∈ I := fun v => by rw [hJ]; rfl
  refine ⟨J, fun v hv => (mJ v).2 (Or.inl hv), ?_, ?_⟩
  · intro a ha b hb k
    rcases (mJ a).1 ha with ha | ha <;> rcases (mJ b).1 hb with hb | hb
    exacts [iS a ha b hb k, h1 b hb ((mM b).2 ⟨a, ha, k⟩), h1 a ha ((mM a).2 ⟨b, hb, k.symm⟩), h2 a ha b hb k]
  · have sub : unhit x J ⊆ ({t ∈ unhit x S | ¬∃ v ∈ t, v ∈ I} : Finset _) := fun t ht => by
      obtain ⟨tb, k⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_filter.2 ⟨tb, fun v hv q => k v hv ((mJ v).2 (Or.inl q))⟩, fun ⟨v, hv, q⟩ => k v hv ((mJ v).2 (Or.inr q))⟩
    have c := card_le_card sub
    have a := card_filter_add_card_filter_not (s := unhit x S) fun t => ∃ v ∈ t, v ∈ I
    have h3' : 8 ≤ #{t ∈ unhit x S | ∃ v ∈ t, v ∈ I} := by convert h3
    omega

end FourMarksRepair
