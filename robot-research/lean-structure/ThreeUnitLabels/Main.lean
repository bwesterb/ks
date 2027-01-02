import FiveExternalRays.Main

/-!
# A unit choice with three neighbours at ten lists (math-model 107zx, 107zza): READ THIS

`T`: ten bases, all bases on their union; `A`: the marked rays; `avail T A`: the unmarked rays in the bases; `times T v`: the number of the bases through `v`; `hits T S`: the number of
bases met by `S`.
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace ThreeUnitLabels

open TriangleRules (E)
open FifteenOff (Indep)
open RotatingSectors (IsB)
open WeightedCircle (nbrs)
open LayersOfWeight
open OneDoubledRay (avail common)
open ThreeMarks (ne_of_orth Full)
open WeightTwentyThree EightAtTwentyThree FiveExternalRays

/-- The available neighbours of `v` (the labels). -/
noncomputable def labels {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Finset V := {u ∈ avail T A | ⟪x v, x u⟫_ℝ = 0}

/-- Their weight. -/
noncomputable def weight {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : ℕ := ∑ u ∈ labels x T A v, times T u

/-- The bases through `u` inside `P`. -/
noncomputable def inside {V : Type} [Fintype V] (x : V → E) (P : Finset V) (u : V) : ℕ := #{t | IsB x t ∧ t ⊆ P ∧ u ∈ t}

/-- **The classification with the label checks** (107zf for at most eighteen available rays, 107zy and 107zz for nineteen; checks of 107zx section 2 and 107zza section 2).
Nine bases, all bases on their union, five marked slots, at most nineteen available rays, no independent choice meets eight.  Add a ray `v` and two rays at a right angle to `v`
with weights two and one, or three with weights one, such that no ray is in more bases of the new system than its weight.  Then some independent set of available rays meets seven of the
nine bases and is compatible with added rays at a right angle to `v`, compatible among themselves, of total weight two. -/
def Labels : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (T : Finset (Finset V)) (A : Finset V), (∀ t ∈ T, IsB x t) → #T = 9 → Full x T → ∑ v ∈ A, times T v = 5 →
  #(avail T A) ≤ 19 → (¬∃ S, Indep x S ∧ Disjoint S A ∧ 8 ≤ hits T S) →
  ∀ (v : V) (L : Finset V) (c : V → ℕ), v ∉ avail T A → v ∉ L → Disjoint L (avail T A) → (∀ u ∈ avail T A, ⟪x v, x u⟫_ℝ ≠ 0) → (∀ a ∈ L, ⟪x v, x a⟫_ℝ = 0) →
  ((∃ a b, a ≠ b ∧ L = {a, b} ∧ c a = 2 ∧ c b = 1) ∨ (#L = 3 ∧ ∀ a ∈ L, c a = 1)) →
  (∀ u ∈ avail T A, inside x (insert v (L ∪ avail T A)) u ≤ times T u) → (∀ a ∈ L, inside x (insert v (L ∪ avail T A)) a ≤ c a) → inside x (insert v (L ∪ avail T A)) v ≤ 1 →
  ∃ S L', S ⊆ avail T A ∧ L' ⊆ L ∧ Indep x (L' ∪ S) ∧ 7 ≤ ∑ u ∈ S, times T u ∧ 2 ≤ ∑ a ∈ L', c a

variable {V : Type} [Fintype V] {x : V → E}

theorem insert_indep {v : V} {S : Finset V} (iS : Indep x S) (h : ∀ u ∈ S, ⟪x v, x u⟫_ℝ ≠ 0) : Indep x (insert v S) := by
  intro a ha b hb ab
  rcases mem_insert.1 ha with e | ha' <;> rcases mem_insert.1 hb with e' | hb'
  · exact absurd (e.trans e'.symm) ab
  · rw [e]; exact h b hb'
  · rw [e', real_inner_comm]; exact h a ha'
  · exact iS a ha' b hb' ab

/-- **Lowering one unit** at a ray and at each of its neighbours of positive weight costs at most one unit of independent weight less than it seems. -/
theorem lower {w : V → ℕ} {v : V} (wv : 1 ≤ w v) {S : Finset V} (iS : Indep x S) {k : ℕ}
    (h : k ≤ ∑ u ∈ S, if u = v ∨ ⟪x v, x u⟫_ℝ = 0 then w u - 1 else w u) : ∃ S', Indep x S' ∧ k + 1 ≤ ∑ u ∈ S', w u := by
  have le : ∀ u, (if u = v ∨ ⟪x v, x u⟫_ℝ = 0 then w u - 1 else w u) ≤ w u := fun u => by split_ifs <;> omega
  by_cases m : ∃ u ∈ S, (u = v ∨ ⟪x v, x u⟫_ℝ = 0) ∧ 1 ≤ w u
  · obtain ⟨u, uS, hu, pu⟩ := m
    have : ∑ u ∈ S, (if u = v ∨ ⟪x v, x u⟫_ℝ = 0 then w u - 1 else w u) < ∑ u ∈ S, w u := sum_lt_sum (fun u _ => le u) ⟨u, uS, by rw [ite_eq_left hu]; omega⟩
    exact ⟨S, iS, by omega⟩
  · push Not at m
    have vS : v ∉ S.filter fun u => 1 ≤ w u := fun hv => by have := m v (mem_filter.1 hv).1 (Or.inl rfl); omega
    refine ⟨insert v (S.filter fun u => 1 ≤ w u), insert_indep (fun a ha b hb => iS a (mem_filter.1 ha).1 b (mem_filter.1 hb).1) fun u hu o => by
      have := m u (mem_filter.1 hu).1 (Or.inr o); have := (mem_filter.1 hu).2; omega, ?_⟩
    have e : ∑ u ∈ S.filter (fun u => 1 ≤ w u), w u = ∑ u ∈ S, w u := by
      refine sum_subset (filter_subset _ _) fun u hu k => ?_
      by_contra z; exact k (mem_filter.2 ⟨hu, Nat.pos_of_ne_zero z⟩)
    rw [sum_insert vS, e]
    have := sum_le_sum fun u (_ : u ∈ S) => le u
    omega

theorem times_pos {T : Finset (Finset V)} {A : Finset V} {v : V} (h : v ∈ avail T A) : 1 ≤ times T v := by
  obtain ⟨-, t, ht, vt⟩ := (mem_filter.1 h).2
  exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, vt⟩⟩

theorem free_avail (T : Finset (Finset V)) (A : Finset V) : ∑ v, free T A v = ∑ v ∈ avail T A, times T v := by
  rw [← sum_avail, sum_coe_sort (avail T A) (free T A)]
  exact sum_congr rfl fun v h => by unfold free; rw [ite_eq_right (mem_filter.1 h).2.1]

/-- A failure: independent sets of available rays have weight at most `k`. -/
theorem no_more {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) {A : Finset V} {k : ℕ} (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ k + 1 ≤ hits T S) {S : Finset V} (iS : Indep x S) :
    ∑ v ∈ S, free T A v ≤ k := by
  by_contra h
  obtain ⟨S', a, b, -, c⟩ := avoid hT (A := A) (w := free T A) (fun _ => le_rfl) (k := k + 1) ⟨S, iS, by omega⟩
  exact fail ⟨S', a, b, c⟩

theorem sum_free {T : Finset (Finset V)} {A S : Finset V} (h : S ⊆ avail T A) : ∑ v ∈ S, free T A v = ∑ v ∈ S, times T v :=
  sum_congr rfl fun v hv => by unfold free; rw [ite_eq_right (mem_filter.1 (h hv)).2.1]

theorem weight_eq {T : Finset (Finset V)} {A : Finset V} (v : avail T A) : q (fun u : avail T A => x u) (fun u => free T A u) v = weight x T A v := by
  unfold q weight labels nbrs
  rw [← sum_free (filter_subset _ _), sum_filter, sum_filter, ← sum_coe_sort (avail T A)]
  

/-- **The first reduction**: in a failure at ten bases with at most four marks, `q ≥ 2 w + 2`, or the ray is in one base and `q = 3`. -/
theorem first_step (H : Nineteen) (N : NoHeavy) (U : UnitRun) (D : DoubledRun) (R : FiveRays) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 10)
    (full : Full x T) {A : Finset V} (hA : ∑ v ∈ A, times T v ≤ 4) (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ 9 ≤ hits T S) :
    ∑ v ∈ avail T A, times T v = 26 ∧ ∀ v ∈ avail T A, 2 * times T v + 2 ≤ weight x T A v ∨ times T v = 1 ∧ weight x T A v = 3 := by
  have tot := free_total hT A
  have four : ∑ v ∈ A, times T v = 4 := by
    by_contra k
    obtain ⟨S, a, b, -, d⟩ := repair_ten hx hT c A (by omega)
    exact fail ⟨S, a, b, d⟩
  have W : ∑ v, free T A v = 26 := by omega
  refine ⟨by rw [← free_avail, W], fun v hv => ?_⟩
  obtain ⟨a, b, d⟩ := list_system hx full A
  have := twenty_six_sharp H N U D R a b d (by rw [sum_avail, W]) (fun S iS => by
    obtain ⟨i, e⟩ := lift iS (free T A); have := no_more hT fail i; omega) ⟨v, hv⟩
  rw [weight_eq] at this
  have e : free T A v = times T v := by unfold free; rw [ite_eq_right (mem_filter.1 hv).2.1]
  have p := times_pos hv
  change (2 ≤ free T A v → 2 * free T A v + 2 ≤ weight x T A v) ∧ 3 ≤ weight x T A v at this
  rw [e] at this
  by_cases k : 2 ≤ times T v
  · exact Or.inl (this.1 k)
  · by_cases k3 : weight x T A v = 3
    · exact Or.inr ⟨by omega, k3⟩
    · left; have := this.2; omega

/-- **The system at nine bases** after the choice of `v`. -/
structure After (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) (T' : Finset (Finset V)) (A' : Finset V) : Prop where
  base : ∀ t ∈ T', IsB x t
  nine : #T' = 9
  full : Full x T'
  five : ∑ u ∈ A', times T' u = 5
  avail_eq : avail T' A' = (avail T A).erase v \ labels x T A v
  same : ∀ u ∈ avail T' A', times T' u = times T u
  fail : ¬∃ S, Indep x S ∧ Disjoint S A' ∧ 8 ≤ hits T' S

theorem self_label (hx : BowTies.IsRays x) {T : Finset (Finset V)} {A : Finset V} (v : V) : v ∉ labels x T A v := fun h => ne_of_orth hx (mem_filter.1 h).2 rfl

/-- **Section 1 of 107zx**: select `v`, take away its base and mark its neighbours. -/
theorem after (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 10) (full : Full x T) {A : Finset V} (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ 9 ≤ hits T S)
    (W : ∑ v ∈ avail T A, times T v = 26) {v : V} (hv : v ∈ avail T A) (v1 : times T v = 1) (q3 : weight x T A v = 3) : ∃ T' A', After x T A v T' A' := by
  obtain ⟨t0, e0⟩ := card_eq_one.1 v1
  have m0 : t0 ∈ T ∧ v ∈ t0 := mem_filter.1 (show t0 ∈ T.filter _ by rw [e0]; exact mem_singleton_self _)
  have only : ∀ t ∈ T, v ∈ t → t = t0 := fun t ht vt => mem_singleton.1 (by rw [← e0]; exact mem_filter.2 ⟨ht, vt⟩)
  have vA := (mem_filter.1 hv).2.1
  have hT' : ∀ t ∈ T.erase t0, IsB x t := fun t ht => hT t (mem_erase.1 ht).2
  have c9 : #(T.erase t0) = 9 := by rw [card_erase_of_mem m0.1]; omega
  have out : ∀ t ∈ T.erase t0, v ∉ t := fun t ht h => (mem_erase.1 ht).1 (only t (mem_erase.1 ht).2 h)
  have far : ∀ u ∈ (avail T A).erase v \ labels x T A v, u ∉ t0 := fun u hu h => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
    obtain ⟨h3, h4⟩ := mem_erase.1 h1
    exact h2 (mem_filter.2 ⟨h4, (hT t0 m0.1).2 v m0.2 u h h3.symm⟩)
  have same : ∀ u, u ∉ t0 → times (T.erase t0) u = times T u := fun u h => by
    unfold times; congr 1; ext t
    simp only [mem_filter, mem_erase]
    exact ⟨fun k => ⟨k.1.2, k.2⟩, fun k => ⟨⟨fun e => h (e ▸ k.2), k.1⟩, k.2⟩⟩
  have av : avail (T.erase t0) (A ∪ labels x T A v) = (avail T A).erase v \ labels x T A v := by
    ext u
    constructor
    · intro h
      obtain ⟨-, h1, t, ht, ut⟩ := mem_filter.1 h
      rw [mem_union, not_or] at h1
      exact mem_sdiff.2 ⟨mem_erase.2 ⟨fun e => out t ht (e ▸ ut), mem_filter.2 ⟨mem_univ _, h1.1, t, (mem_erase.1 ht).2, ut⟩⟩, h1.2⟩
    · intro h
      have f := far u h
      obtain ⟨h1, h2⟩ := mem_sdiff.1 h
      obtain ⟨-, h3, t, ht, ut⟩ := mem_filter.1 (mem_erase.1 h1).2
      exact mem_filter.2 ⟨mem_univ _, by rw [mem_union, not_or]; exact ⟨h3, h2⟩, t, mem_erase.2 ⟨fun e => f (e ▸ ut), ht⟩, ut⟩
  refine ⟨T.erase t0, A ∪ labels x T A v, hT', c9, ?_, ?_, av, fun u hu => same u (far u (av ▸ hu)), ?_⟩
  · intro t B h
    refine mem_erase.2 ⟨fun e => ?_, full t B fun u hu => by obtain ⟨s, hs, us⟩ := h u hu; exact ⟨s, (mem_erase.1 hs).2, us⟩⟩
    obtain ⟨s, hs, us⟩ := h v (e ▸ m0.2)
    exact out s hs us
  · have tot := free_total hT' (A ∪ labels x T A v)
    have s1 : ∑ u, free (T.erase t0) (A ∪ labels x T A v) u = 22 := by
      rw [free_avail, av, sum_congr rfl fun u hu => same u (far u hu)]
      change ∑ u ∈ (avail T A).erase v \ labels x T A v, times T u = 22
      have a : times T v + ∑ u ∈ (avail T A).erase v, times T u = ∑ u ∈ avail T A, times T u := add_sum_erase _ (times T) hv
      have b : ∑ u ∈ (avail T A).erase v \ labels x T A v, times T u + ∑ u ∈ labels x T A v, times T u = ∑ u ∈ (avail T A).erase v, times T u := sum_sdiff (f := times T) (show labels x T A v ⊆ (avail T A).erase v from fun u hu => mem_erase.2 ⟨fun e => self_label hx v (e ▸ hu), (mem_filter.1 hu).1⟩)
      unfold weight at q3; omega
    omega
  · rintro ⟨S, iS, dS, hS⟩
    have sub : ∀ u ∈ S.filter (fun u => ∃ t ∈ T.erase t0, u ∈ t), u ∈ (avail T A).erase v \ labels x T A v := fun u hu => by
      rw [← av]; exact mem_filter.2 ⟨mem_univ _, disjoint_left.1 dS (mem_filter.1 hu).1, (mem_filter.1 hu).2⟩
    refine fail ⟨insert v (S.filter fun u => ∃ t ∈ T.erase t0, u ∈ t), insert_indep (fun a ha b hb => iS a (mem_filter.1 ha).1 b (mem_filter.1 hb).1) fun u hu o => ?_, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 (sub u hu)
      exact h2 (mem_filter.2 ⟨(mem_erase.1 h1).2, o⟩)
    · refine disjoint_left.2 fun u hu uA => ?_
      rcases mem_insert.1 hu with e | hu
      · exact vA (e ▸ uA)
      · exact disjoint_left.1 dS (mem_filter.1 hu).1 (mem_union_left _ uA)
    · have h : insert t0 {t ∈ T.erase t0 | ∃ u ∈ t, u ∈ S} ⊆ {t ∈ T | ∃ u ∈ t, u ∈ insert v (S.filter fun u => ∃ t ∈ T.erase t0, u ∈ t)} := fun t ht => by
        rcases mem_insert.1 ht with e | ht
        · rw [e]; exact mem_filter.2 ⟨m0.1, v, m0.2, mem_insert_self _ _⟩
        · obtain ⟨h1, u, ut, uS⟩ := mem_filter.1 ht
          exact mem_filter.2 ⟨(mem_erase.1 h1).2, u, ut, mem_insert_of_mem (mem_filter.2 ⟨uS, t, h1, ut⟩)⟩
      have := card_le_card h
      rw [card_insert_of_notMem fun k => (mem_erase.1 (mem_filter.1 k).1).1 rfl] at this
      unfold hits at hS ⊢
      omega

section
variable (H : Nineteen) (N : NoHeavy) (U : UnitRun) (D : DoubledRun)
include H N U D

/-- **107zza section 1**: two labels `a` (in two bases) and `b`: the label `a` is in two bases with two other available rays, none of them `v` or `b`. -/
theorem two_triples (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (full : Full x T) {A : Finset V} (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ 9 ≤ hits T S)
    (W : ∑ v ∈ avail T A, times T v = 26) {v a b : V} (hv : v ∈ avail T A) (v1 : times T v = 1) (ab : a ≠ b) (L : labels x T A v = {a, b}) (a2 : times T a = 2) (b1 : times T b = 1) :
    2 ≤ inside x ((avail T A) \ {v, b}) a := by
  by_contra k
  let P := (avail T A) \ {v, b}
  have aL : a ∈ avail T A ∧ ⟪x v, x a⟫_ℝ = 0 := mem_filter.1 (show a ∈ labels x T A v by rw [L]; simp)
  have bL : b ∈ avail T A ∧ ⟪x v, x b⟫_ℝ = 0 := mem_filter.1 (show b ∈ labels x T A v by rw [L]; simp)
  have av : a ≠ v := (ne_of_orth hx aL.2).symm
  have bv : b ≠ v := (ne_of_orth hx bL.2).symm
  have aP : a ∈ P := mem_sdiff.2 ⟨aL.1, by simp [av, ab]⟩
  let w : P → ℕ := fun u => if u.1 = a then 1 else times T u
  have hy : BowTies.IsRays fun u : P => x u := ⟨fun u => hx.1 u, fun u u' n => hx.2 u u' fun e => n (Subtype.ext e)⟩
  have tp : ∀ u : P, tau (fun u : P => x u) u ≤ inside x P u := fun u => by
    unfold tau inside
    rw [← card_map ⟨fun t : Finset P => t.map (Function.Embedding.subtype fun v => v ∈ P), map_injective _⟩]
    refine card_le_card fun t ht => ?_
    obtain ⟨t, h, rfl⟩ := mem_map.1 ht
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨base_map h.1, fun r hr => by obtain ⟨r, -, rfl⟩ := mem_map.1 hr; exact r.2, mem_map.2 ⟨u, h.2, rfl⟩⟩
  have ip : ∀ u, inside x P u ≤ times T u := fun u => card_le_card fun t ht => by
    obtain ⟨-, B, s, ut⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨full t B fun r hr => (mem_filter.1 (mem_sdiff.1 (s hr)).1).2.2, ut⟩
  have sP : ∑ u : P, w u = 23 := by
    have e : ∑ u : P, w u = ∑ u ∈ P, if u = a then 1 else times T u := sum_coe_sort P fun u => if u = a then 1 else times T u
    have s := sum_sdiff (f := times T) (show ({v, b} : Finset V) ⊆ avail T A by intro u hu; rcases mem_insert.1 hu with h | h; exacts [h ▸ hv, mem_singleton.1 h ▸ bL.1])
    rw [sum_pair bv.symm, v1, b1, W] at s
    have s1 : ∑ u ∈ P, times T u = 24 := by change ∑ u ∈ P, times T u + _ = _ at s; omega
    have s2 : times T a + ∑ u ∈ P.erase a, times T u = ∑ u ∈ P, times T u := add_sum_erase _ (times T) aP
    rw [a2] at s2
    rw [e, ← add_sum_erase _ _ aP, ite_eq_left rfl, sum_congr rfl fun u hu => ite_eq_right (mem_erase.1 hu).1]
    change 1 + ∑ u ∈ P.erase a, times T u = 23
    omega
  obtain ⟨S, iS, hS⟩ := eight H N U D hy (w := w) (fun u => by simp only [w]; split_ifs; exacts [le_rfl, times_pos (mem_sdiff.1 u.2).1]) (fun u => by
    refine (tp u).trans ?_
    simp only [w]; split_ifs with h
    · rw [h]; change inside x P a ≤ 1; change ¬2 ≤ inside x P a at k; omega
    · exact ip u) sP
  obtain ⟨i, e⟩ := lift iS fun u => if u = a then 1 else times T u
  let S' := S.map (Function.Embedding.subtype fun u => u ∈ P)
  have hS' : 8 ≤ ∑ u ∈ S', if u = a then 1 else times T u := by rw [e]; exact hS
  have sub : S' ⊆ P := fun u hu => by obtain ⟨u, -, rfl⟩ := mem_map.1 hu; exact u.2
  have sub' : S' ⊆ avail T A := fun u hu => (mem_sdiff.1 (sub hu)).1
  by_cases h : a ∈ S'
  · have := no_more hT fail i
    rw [sum_free sub'] at this
    change ∑ u ∈ S', times T u ≤ 8 at this
    have s2 : times T a + ∑ u ∈ S'.erase a, times T u = ∑ u ∈ S', times T u := add_sum_erase _ (times T) h
    rw [a2] at s2
    rw [← add_sum_erase _ _ h, ite_eq_left rfl, sum_congr rfl fun u hu => ite_eq_right (mem_erase.1 hu).1] at hS'
    change 8 ≤ 1 + ∑ u ∈ S'.erase a, times T u at hS'
    omega
  · have vS : v ∉ S' := fun k => by have := (mem_sdiff.1 (sub k)).2; simp at this
    have j : Indep x (insert v S') := insert_indep i fun u hu o => by
      have : u ∈ labels x T A v := mem_filter.2 ⟨sub' hu, o⟩
      rw [L] at this
      rcases mem_insert.1 this with k | k
      · exact h (k ▸ hu)
      · have := (mem_sdiff.1 (sub hu)).2; rw [mem_singleton.1 k] at this; simp at this
    have := no_more hT fail j
    rw [sum_free (insert_subset hv sub'), sum_insert vS, v1] at this
    rw [sum_congr rfl fun u hu => ite_eq_right fun e : u = a => h (by rw [← e]; exact hu)] at hS'
    change 8 ≤ ∑ u ∈ S', times T u at hS'
    omega

/-- **107zx and 107zza.**  Ten bases, all bases on their union, at most four marked slots, no independent choice of available rays meets nine.  Then `q ≥ 2 w + 2` at every available ray, with
at most 22 available rays; with 23 the only exception is a ray in one base with two available neighbours, in two bases and in one base, where the former is in two bases of available
rays without the ray and the other neighbour. -/
theorem neighbours (R : FiveRays) (Lb : Labels) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 10) (full : Full x T) {A : Finset V}
    (hA : ∑ v ∈ A, times T v ≤ 4) (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ 9 ≤ hits T S) (n23 : #(avail T A) ≤ 23) {v : V} (hv : v ∈ avail T A) :
    2 * times T v + 2 ≤ weight x T A v ∨ #(avail T A) = 23 ∧ times T v = 1 ∧
      ∃ a b, a ≠ b ∧ labels x T A v = {a, b} ∧ times T a = 2 ∧ times T b = 1 ∧ 2 ≤ inside x ((avail T A) \ {v, b}) a := by
  obtain ⟨W, st⟩ := first_step H N U D R hx hT c full hA fail
  rcases st v hv with h | ⟨v1, q3⟩
  · exact Or.inl h
  right
  have pos : ∀ a ∈ labels x T A v, 1 ≤ times T a := fun a ha => times_pos (mem_filter.1 ha).1
  have vL := self_label hx (T := T) (A := A) v
  have le3 : #(labels x T A v) ≤ 3 := by rw [← q3, card_eq_sum_ones]; exact sum_le_sum pos
  have ne0 : #(labels x T A v) ≠ 0 := fun h => by unfold weight at q3; rw [card_eq_zero.1 h, sum_empty] at q3; omega
  have ne1 : #(labels x T A v) ≠ 1 := fun h => by
    obtain ⟨a, e⟩ := card_eq_one.1 h
    have a3 : times T a = 3 := by unfold weight at q3; rwa [e, sum_singleton] at q3
    have aL : a ∈ avail T A ∧ ⟪x v, x a⟫_ℝ = 0 := mem_filter.1 (show a ∈ labels x T A v by rw [e]; simp)
    have av := ne_of_orth hx aL.2
    have f : ∀ u ∈ avail T A, free T A u = times T u := fun u hu => by unfold free; rw [ite_eq_right (mem_filter.1 hu).2.1]
    have s : ∑ u, (if u = v ∨ ⟪x v, x u⟫_ℝ = 0 then free T A u - 1 else free T A u) + 2 = ∑ u, free T A u := by
      have p : ∀ u, free T A u = (if u = v ∨ ⟪x v, x u⟫_ℝ = 0 then free T A u - 1 else free T A u) + ((if u = v then 1 else 0) + if u = a then 1 else 0) := fun u => by
        by_cases h1 : u = v
        · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right (by rw [h1]; exact av), h1, f v hv, v1]
        · by_cases h2 : u = a
          · rw [ite_eq_left (Or.inr (by rw [h2]; exact aL.2)), ite_eq_right h1, ite_eq_left h2, h2, f a aL.1, a3]
          · rw [ite_eq_right h1, ite_eq_right h2]
            by_cases o : ⟪x v, x u⟫_ℝ = 0
            · rw [ite_eq_left (Or.inr o)]
              by_cases z : u ∈ avail T A
              · have : u ∈ labels x T A v := mem_filter.2 ⟨z, o⟩
                rw [e] at this; exact absurd (mem_singleton.1 this) h2
              · have : free T A u = 0 := by
                  by_contra k
                  refine z (mem_filter.2 ⟨mem_univ _, ?_⟩)
                  unfold free at k; split_ifs at k with j
                  · exact absurd rfl k
                  · obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero k); exact ⟨j, t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
                rw [this]
            · rw [ite_eq_right (not_or.2 ⟨h1, o⟩), add_zero, add_zero]
      conv_rhs => rw [sum_congr rfl fun u _ => p u, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ v, sum_ite_eq' univ a]
      simp
    rw [free_avail, W] at s
    obtain ⟨S, iS, hS⟩ := cap hx (fun u => if u = v ∨ ⟪x v, x u⟫_ℝ = 0 then free T A u - 1 else free T A u) (by omega)
    obtain ⟨S', i', h'⟩ := lower (w := free T A) (by rw [f v hv, v1]) iS hS
    have := no_more hT fail i'
    omega
  obtain ⟨T', A', Af⟩ := after hx hT c full fail W hv v1 q3
  have lab : labels x T A v ⊆ (avail T A).erase v := fun u hu => mem_erase.2 ⟨fun e => vL (e ▸ hu), (mem_filter.1 hu).1⟩
  have cnt : #(avail T' A') + #(labels x T A v) + 1 = #(avail T A) := by
    rw [Af.avail_eq, card_sdiff_of_subset lab, card_erase_of_mem hv]
    have := card_le_card lab; rw [card_erase_of_mem hv] at this; have := card_pos.2 ⟨v, hv⟩; omega
  have all : insert v (labels x T A v ∪ avail T' A') = avail T A := by
    rw [Af.avail_eq, union_sdiff_of_subset lab, insert_erase hv]
  have inb : ∀ u, inside x (avail T A) u ≤ times T u := fun u => card_le_card fun t ht => by
    obtain ⟨-, B, s, ut⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨full t B fun r hr => (mem_filter.1 (s hr)).2.2, ut⟩
  have mem' : ∀ u ∈ avail T' A', u ∈ avail T A ∧ u ≠ v ∧ u ∉ labels x T A v := fun u hu => by
    rw [Af.avail_eq] at hu
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
    exact ⟨(mem_erase.1 h1).2, (mem_erase.1 h1).1, h2⟩
  have two_or : (∃ a b, a ≠ b ∧ labels x T A v = {a, b} ∧ times T a = 2 ∧ times T b = 1) ∨ (#(labels x T A v) = 3 ∧ ∀ a ∈ labels x T A v, times T a = 1) := by
    rcases (by omega : #(labels x T A v) = 2 ∨ #(labels x T A v) = 3) with h | h
    · left
      obtain ⟨a, b, ab, e⟩ := card_eq_two.1 h
      have pa := pos a (by rw [e]; simp)
      have pb := pos b (by rw [e]; simp)
      unfold weight at q3
      rw [e, sum_pair ab] at q3
      rcases (by omega : times T a = 2 ∧ times T b = 1 ∨ times T b = 2 ∧ times T a = 1) with k | k
      · exact ⟨a, b, ab, e, k.1, k.2⟩
      · exact ⟨b, a, ab.symm, by rw [e, pair_comm], k.1, k.2⟩
    · refine Or.inr ⟨h, fun a ha => ?_⟩
      by_contra k
      have : ∑ u ∈ labels x T A v, 1 < ∑ u ∈ labels x T A v, times T u := sum_lt_sum pos ⟨a, ha, by have := pos a ha; omega⟩
      have e : ∑ u ∈ labels x T A v, 1 = 3 := by rw [← h, card_eq_sum_ones]
      unfold weight at q3; omega
  by_cases small : #(avail T' A') ≤ 19
  · exfalso
    obtain ⟨S, L', s1, s2, iS, h7, h2⟩ := Lb V x hx T' A' Af.base Af.nine Af.full Af.five small Af.fail v (labels x T A v) (times T) (fun h => (mem' v h).2.1 rfl) vL
      (disjoint_left.2 fun u h1 h2 => (mem' u h2).2.2 h1) (fun u hu o => (mem' u hu).2.2 (mem_filter.2 ⟨(mem' u hu).1, o⟩)) (fun a ha => (mem_filter.1 ha).2) two_or
      (fun u hu => by rw [all, Af.same u hu]; exact inb u) (fun a _ => by rw [all]; exact inb a) (by rw [all, ← v1]; exact inb v)
    have := no_more hT fail iS
    rw [sum_free (union_subset (fun u hu => (mem_filter.1 (s2 hu)).1) fun u hu => (mem' u (s1 hu)).1), sum_union (disjoint_left.2 fun u h1 h2 => (mem' u (s1 h2)).2.2 (s2 h1)),
      ← sum_congr rfl fun u hu => Af.same u (s1 hu)] at this
    change ∑ u ∈ L', times T u + ∑ u ∈ S, times T' u ≤ 8 at this
    change 2 ≤ ∑ u ∈ L', times T u at h2
    omega
  · rcases two_or with ⟨a, b, ab, e, a2, b1⟩ | ⟨h, -⟩
    · have : #(labels x T A v) = 2 := by rw [e, card_pair ab]
      exact ⟨by omega, v1, a, b, ab, e, a2, b1, two_triples H N U D hx hT full fail W hv v1 ab e a2 b1⟩
    · omega

/-- **107zx, 107zza through 22 available rays.** -/
theorem through_22 (R : FiveRays) (Lb : Labels) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 10) (full : Full x T) {A : Finset V}
    (hA : ∑ v ∈ A, times T v ≤ 4) (fail : ¬∃ S, Indep x S ∧ Disjoint S A ∧ 9 ≤ hits T S) (n22 : #(avail T A) ≤ 22) {v : V} (hv : v ∈ avail T A) :
    2 * times T v + 2 ≤ weight x T A v :=
  (neighbours H N U D R Lb hx hT c full hA fail (by omega) hv).resolve_right fun h => by omega

end

end ThreeUnitLabels
