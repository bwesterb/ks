import NineteenAvailable.Main

/-!
# Twenty or more available rays (math-model 107zzb): READ THIS

`Nine G B`: nine bases, all bases on their union; `M`: the marked rays; `nm`: the number of marks; `av`: the available rays; `rep`: those in two or more lists; `times B v`: the number of
lists of `v`.
-/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths FourMarksRepair ProjectChoice NineteenAvailable

namespace TwentyAvailable

/-- **Section 4** (enumeration, and one field calculation): no failure with five marks and twenty available rays, one of them in three lists and the others in one. -/
def Threefold : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V), BowTies.IsRays x → Nine (orthGraph x) B → nm B M = 5 → ¬Repair (orthGraph x) B M →
  #(av B M) = 20 → ¬∃ v ∈ av B M, times B v = 3 ∧ ∀ u ∈ av B M, u ≠ v → times B u = 1

/-- The available neighbours. -/
noncomputable def near {V : Type} [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V) (v : V) : Finset V := {u ∈ av B M | (orthGraph x).Adj v u}

/-- **Sections 2 and 3**: no such failure (an `Input`, M633) with at least twenty available rays and a ray in one list with exactly two available neighbours, one of them in two lists. -/
def DegreeTwo : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V), Input x B M → 20 ≤ #(av B M) →
  ¬∃ v ∈ av B M, times B v = 1 ∧ ∃ y z, y ≠ z ∧ near x B M v = {y, z} ∧ times B y = 2

variable {V : Type} [Fintype V] {x : V → E} {B : Finset (Finset V)} {M : Set V}

theorem mem_av {v : V} : v ∈ av B M ↔ v ∉ M ∧ 1 ≤ times B v := by simp [av]

theorem mem_rep {v : V} : v ∈ rep B M ↔ v ∉ M ∧ 2 ≤ times B v := by simp [rep]

/-- **The weights**: exactly five marks; every available ray is in one or two lists, at most two are in two. -/
theorem weights (F : FourMarks) (T : Threefold) (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (m5 : nm B M ≤ 5) (fail : ¬Repair (orthGraph x) B M) (n20 : 20 ≤ #(av B M)) :
    nm B M = 5 ∧ (∀ v ∈ av B M, times B v = 1 ∨ times B v = 2) ∧ #(rep B M) ≤ 2 ∧ #(av B M) + #(rep B M) = 22 := by
  have five : nm B M = 5 := by by_contra k; exact fail (F V x hx B M N (by omega))
  have tot := N.total (M := M)
  have p1 : ∀ v ∈ av B M, 1 ≤ times B v := fun v hv => (mem_filter.1 hv).2.2
  have s : ∑ v ∈ av B M, (times B v - 1) + #(av B M) = 22 := by
    have : ∑ v ∈ av B M, times B v = ∑ v ∈ av B M, (times B v - 1) + #(av B M) := by
      rw [card_eq_sum_ones, ← sum_add_distrib]; exact sum_congr rfl fun v hv => by have := p1 v hv; omega
    omega
  have two : ∀ v ∈ av B M, times B v = 1 ∨ times B v = 2 := fun v hv => by
    by_contra k
    have a := add_sum_erase _ (fun v => times B v - 1) hv
    have p := p1 v hv
    have a : (times B v - 1) + ∑ u ∈ (av B M).erase v, (times B u - 1) = ∑ u ∈ av B M, (times B u - 1) := a
    have z : ∑ u ∈ (av B M).erase v, (times B u - 1) = 0 := by omega
    exact T V x B M hx N five fail (by omega) ⟨v, hv, by omega, fun u hu uv => by have := sum_eq_zero_iff.1 z u (mem_erase.2 ⟨uv, hu⟩); have := p1 u hu; omega⟩
  have r : ∑ v ∈ av B M, (times B v - 1) = #(rep B M) := by
    have e : rep B M = (av B M).filter fun v => times B v = 2 := by
      ext v; simp only [rep, mem_filter, mem_univ, true_and, av]
      constructor
      · intro h
        have := two v (mem_filter.2 ⟨mem_univ _, h.1, by omega⟩)
        exact ⟨⟨h.1, by omega⟩, by omega⟩
      · intro h; exact ⟨h.1.1, by omega⟩
    rw [e, card_filter]
    exact sum_congr rfl fun v hv => by rcases two v hv with h | h <;> simp [h]
  exact ⟨five, two, by omega, by omega⟩

/-- **The theorem**: weights one and two, and every available ray has at least three available neighbours. -/
theorem degree_three (H : EightBases) (F : FourMarks) (T : Threefold) (D : DegreeTwo) (hx : BowTies.IsRays x) (N : Nine (orthGraph x) B) (m5 : nm B M ≤ 5)
    (fail : ¬Repair (orthGraph x) B M) (n20 : 20 ≤ #(av B M)) : nm B M = 5 ∧ (∀ v ∈ av B M, times B v = 1 ∨ times B v = 2) ∧ ∀ v ∈ av B M, 3 ≤ #(near x B M v) ∧ (times B v = 2 → 4 ≤ #(near x B M v)) := by
  obtain ⟨five, two, r2, -⟩ := weights F T hx N m5 fail n20
  refine ⟨five, two, fun v hv => ?_⟩
  have qs : q x B M v = ∑ u ∈ near x B M v, times B u := by unfold q near; rw [sum_filter]
  have lo := many_of_fail H hx N fail m5 hv
  -- the neighbours in two lists
  have up : q x B M v ≤ #(near x B M v) + #((near x B M v).filter fun u => times B u = 2) := by
    rw [qs, card_filter, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_le_sum fun u hu => by rcases two u (mem_filter.1 hu).1 with h | h <;> simp [h]
  have sub : (near x B M v).filter (fun u => times B u = 2) ⊆ (rep B M).erase v := fun u hu => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    exact mem_erase.2 ⟨h4.ne.symm, mem_filter.2 ⟨mem_univ _, (mem_filter.1 h3).2.1, by omega⟩⟩
  have c := card_le_card sub
  have four : times B v = 2 → 4 ≤ #(near x B M v) := fun h => by
    rw [card_erase_of_mem (mem_rep.2 ⟨(mem_av.1 hv).1, by omega⟩)] at c
    omega
  refine ⟨?_, four⟩
  by_contra k
  have v1 : times B v = 1 := by rcases two v hv with h | h; exacts [h, by have := four h; omega]
  have l := card_le_card (filter_subset (fun u => times B u = 2) (near x B M v))
  have d2 : #(near x B M v) = 2 := by omega
  obtain ⟨y, z, yz, e⟩ := card_eq_two.1 d2
  have tw : ∀ v, v ∉ M → times B v ≤ 2 := fun v vM => by
    by_contra k; have := two v (mem_filter.2 ⟨mem_univ _, vM, by omega⟩); omega
  have I : Input x B M := ⟨hx, N, fail, five, fun t ht => by by_contra k; exact fail (repair_of_empty hx N m5 ht (by omega)), tw,
    fun v hv => many_of_fail H hx N fail m5 hv, fun v vM v1 t ht vt _ => outside_of_fail H hx N fail m5 vM v1 ht vt⟩
  rw [qs, e, sum_pair yz] at lo
  have my := two y (mem_filter.1 (show y ∈ near x B M v by rw [e]; simp)).1
  have mz := two z (mem_filter.1 (show z ∈ near x B M v by rw [e]; simp)).1
  rcases (by omega : times B y = 2 ∨ times B z = 2) with h | h
  · exact D V x B M I n20 ⟨v, hv, v1, y, z, yz, e, h⟩
  · exact D V x B M I n20 ⟨v, hv, v1, z, y, yz.symm, by rw [e, pair_comm], h⟩

/-- All bases of a ray at a right angle to neither choice are missed. -/
theorem same_times {u v w : V} (wu : w ≠ u) (wv : w ≠ v) (a : ¬(orthGraph x).Adj u w) (b : ¬(orthGraph x).Adj v w) :
    times (missed (orthGraph x) u v) w = mul (orthGraph x) w := by
  rw [LooseFull.mul_eq]
  unfold times missed
  congr 1; ext t
  simp only [mem_filter]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun k => a ?_, fun k => b ?_⟩, h.2⟩⟩
  · exact (mem_bases.1 h.1).1 u k w h.2 wu.symm
  · exact (mem_bases.1 h.1).1 v k w h.2 wv.symm

/-- **The corollary, any order**: two compatible choices in an uncolourable family that meet all but nine bases, with at most five marks there, can be extended to meet all but one, or at
least twenty rays are available, each in one or two of the nine bases, at most two in two. -/
theorem two_choices (P : Placements) (Tw : Twelve) (F : FourMarks) (T : Threefold) (ks : IsKS x) {u v : V} (uv : u ≠ v) (c : ¬(orthGraph x).Adj u v)
    (n9 : #(missed (orthGraph x) u v) = 9) (m5 : nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 5) : Good x u v ∨
    20 ≤ #(av (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}) ∧
    (∀ a ∈ av (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}, mul (orthGraph x) a = 1 ∨ mul (orthGraph x) a = 2) ∧
    #((av (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}).filter fun a => 2 ≤ mul (orthGraph x) a) ≤ 2 := by
  by_contra k
  rw [not_or] at k
  obtain ⟨ng, k⟩ := k
  have n20 : 20 ≤ #(av (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}) := by
    by_contra h; exact ng (nineteen_available P Tw ks uv c n9 m5 (by omega))
  obtain ⟨-, two, r2, -⟩ := weights F T ⟨ks.ne_zero, ks.not_parallel⟩ (missed_nine n9) m5 (fun r => ng (good_of_repair c n9 (fun _ => Iff.rfl) r)) n20
  have same : ∀ a ∈ av (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}, times (missed (orthGraph x) u v) a = mul (orthGraph x) a := fun a ha => by
    obtain ⟨h, p⟩ := mem_av.1 ha
    have h' : ¬((orthGraph x).Adj u a ∨ (orthGraph x).Adj v a) := h
    obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #{t ∈ missed (orthGraph x) u v | a ∈ t} from p)
    obtain ⟨tm, at'⟩ := mem_filter.1 ht
    exact same_times (u := u) (v := v) (fun e : a = u => (missed_mem.1 tm).2.1 (e ▸ at')) (fun e : a = v => (missed_mem.1 tm).2.2 (e ▸ at')) (fun h => h' (Or.inl h)) fun h => h' (Or.inr h)
  refine k ⟨n20, fun a ha => by rw [← same a ha]; exact two a ha, (card_le_card fun a ha => ?_).trans r2⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 ha
  exact mem_rep.2 ⟨(mem_av.1 h1).1, by rw [same a h1]; exact h2⟩

/-- **One available ray in three bases guarantees the extension.** -/
theorem threefold (P : Placements) (Tw : Twelve) (F : FourMarks) (T : Threefold) (ks : IsKS x) {u v : V} (uv : u ≠ v) (c : ¬(orthGraph x).Adj u v)
    (n9 : #(missed (orthGraph x) u v) = 9) (m5 : nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 5) {a : V}
    (ha : a ∈ av (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}) (a3 : 3 ≤ mul (orthGraph x) a) : Good x u v :=
  (two_choices P Tw F T ks uv c n9 m5).resolve_right fun h => by have := h.2.1 a ha; omega

end TwentyAvailable
