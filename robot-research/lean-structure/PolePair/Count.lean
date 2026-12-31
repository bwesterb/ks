import PolePair.Table

/-!
# The numbers of a form (math-model 056u, end of section 1), from `Form` alone, without vectors

`Form.count`: six residual bases, four of them interior triples, one for every missing octant; `n` interior rays and their excess over
one occurrence have the sum 16, so `12 ≤ n ≤ 16`; `N = 14 + n + a` with `a ≤ 2` unpaired normals, at most one in each plane;
`26 ≤ N ≤ 32`.  This is the list `forms()` of `poles.py` up to the choice of the coincidences.
-/

open Classical
open SixResidual (times pos)
open TwoThreefold

namespace PolePair

open Place

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 2 → V} {l : Fin 3 → V → ℝ}

namespace Form
variable (F : Form G place p l)
include F

/-- Four interior triples. -/
theorem four : (inner3 G place).card = 4 := by
  have c := F.poled.split
  have t0 : (third3 G place).card = 0 := by
    rw [Finset.card_eq_zero, third3, Finset.filter_eq_empty_iff]
    rintro t - ⟨v, -, s, hs⟩; exact F.no_third v s hs
  rw [Fin.sum_univ_two, Fin.sum_univ_two, F.three, F.three, F.one_side, F.one_side, t0, F.twelve] at c
  omega

/-- Five bases are untouched by each pole. -/
theorem five_free (i : Fin 2) : (free G (p i)).card = 5 := by
  have c := F.poled.free_split i
  rw [Fin.sum_univ_two, F.three, F.three, F.one_side, F.twelve] at c
  omega

/-- At most one unpaired normal in each plane, none in the third. -/
theorem unpaired_le : numUnpaired G place ≤ 2 := by
  have key : ∀ i : Fin 3, ∀ v w, Unpaired G place i v → Unpaired G place i w → v = w := by
    intro i v w hv hw
    induction i using Fin.lastCases with
    | last => obtain ⟨⟨s, hs⟩, -⟩ := hv; exact absurd hs (F.no_third v s)
    | cast i =>
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (F.between v).1
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (F.between w).1
      obtain ⟨tb, vt⟩ := Finset.mem_filter.1 ht
      obtain ⟨ub, wu⟩ := Finset.mem_filter.1 hu
      have h1 := F.poled.lonely hv tb vt
      have h2 := F.poled.lonely hw ub wu
      obtain rfl := Finset.card_le_one.1 (F.one_side i).le t h1 u h2
      obtain ⟨⟨s, hs⟩, -⟩ := hv
      obtain ⟨⟨s', hs'⟩, -⟩ := hw
      exact F.poled.one_normal h1 vt wu hs hs'
  unfold numUnpaired
  have e : (Finset.univ.filter fun v => ∃ i, Unpaired G place i v) =
      Finset.univ.biUnion fun i : Fin 3 => Finset.univ.filter fun v => Unpaired G place i v := by ext v; simp
  rw [e]
  refine Finset.card_biUnion_le.trans ?_
  have le : ∀ i : Fin 3, (Finset.univ.filter fun v => Unpaired G place i v).card ≤ 1 := fun i =>
    Finset.card_le_one.2 fun v hv w hw => key i v w (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2
  have z : (Finset.univ.filter fun v => Unpaired G place 2 v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro v - ⟨⟨s, hs⟩, -⟩; exact F.no_third v s hs
  rw [Fin.sum_univ_three, z]
  have := le 0; have := le 1
  omega

/-- **The numbers of section 1.** -/
theorem count : (inner3 G place).card = 4 ∧ numInner place + excess G place = 16 ∧ 12 ≤ numInner place ∧ numInner place ≤ 16 ∧
    Fintype.card V = 14 + numInner place + numUnpaired G place ∧ numUnpaired G place ≤ 2 ∧
    26 ≤ Fintype.card V ∧ Fintype.card V ≤ 32 := by
  have P := F.poled
  obtain ⟨G', H, Q⟩ := P.placed F.no_third
  have i12 : 12 ≤ numInner place := F.interiors
  have u2 := F.unpaired_le
  -- the number of rays, by `TwoThreefold.Placed.card_rays` with the missing axis added
  have c1 := Q.card_rays
  have nI : numInner (fun o : Option V => o.elim (axis 2) place) = numInner place := by
    unfold numInner; rw [Finset.card_filter, Finset.card_filter, Fintype.sum_option]; simp only [Option.elim, reduceCtorEq, exists_const, if_false, zero_add]; exact Finset.sum_congr rfl fun v _ => by congr
  have nU : numUnpaired G' (fun o : Option V => o.elim (axis 2) place) = numUnpaired G place := by
    unfold numUnpaired
    rw [Finset.card_filter, Finset.card_filter, Fintype.sum_option, if_neg, zero_add]
    · refine Finset.sum_congr rfl fun v _ => ?_
      have : (∃ i, Unpaired G' (fun o : Option V => o.elim (axis 2) place) i (some v)) ↔ ∃ i, Unpaired G place i v := by
        refine exists_congr fun i => and_congr Iff.rfl ⟨fun h w s a => h (some w) s ((H.old _ _).2 a), fun h w s a => ?_⟩
        rcases w with _ | w
        · exact fun h => by cases h
        · exact h w s ((H.old _ _).1 a)
      simp only [this]
    · rintro ⟨i, ⟨s, h⟩, -⟩; cases h
  have m0 : mul G' (some (p 0)) = 4 := by rw [H.mul_pole, F.three]
  have m1 : mul G' (some (p 1)) = 4 := by rw [H.mul_pole, F.three]
  rw [nI, nU, Fin.sum_univ_three, Fintype.card_option] at c1
  change _ = _ + 2 * (mul G' (some (p 0)) + mul G' (some (p 1)) + mul G' none) at c1
  rw [m0, m1, H.mul_none] at c1
  -- the occurrences: three in a triple, two in a side
  have occ : numInner place + excess G place = 16 := by
    have e1 : ∑ v with ∃ q, place v = Place.inner q, mul G v = excess G place + numInner place := by
      unfold excess numInner
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => (Nat.sub_add_cancel (F.between v).1).symm
    have e2 : ∑ v with ∃ q, place v = Place.inner q, mul G v = ∑ t ∈ bases G, (t.filter fun v => ∃ q, place v = Place.inner q).card := by
      unfold mul times
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ t)]
      · exact Finset.sum_congr rfl fun v hv => by simp [hv]
      · intro v _ hv; simp [hv]
    -- the same sum by kinds
    have e3 : ∑ t ∈ bases G, (t.filter fun v => ∃ q, place v = Place.inner q).card =
        3 * (inner3 G place).card + 2 * ∑ i, (side G place p i).card := by
      have sp : bases G = (inner3 G place ∪ (side G place p 0 ∪ side G place p 1)) ∪ ((bases G).filter fun t => ∃ i, p i ∈ t) := by
        ext t
        simp only [Finset.mem_union, inner3, side, Finset.mem_filter]
        constructor
        · intro ht
          by_cases h : ∃ i, p i ∈ t
          · exact Or.inr ⟨ht, h⟩
          left
          push Not at h
          by_cases hin : ∀ v ∈ t, ∃ q, place v = Place.inner q
          · exact Or.inl ⟨ht, hin⟩
          push Not at hin
          obtain ⟨u, hu, hn⟩ := hin
          rcases hp : place u with j | ⟨j, s⟩ | q
          · exfalso
            induction j using Fin.lastCases with
            | last => exact P.no_axis u hp
            | cast j => exact h j ((P.axis_iff _ _).1 hp ▸ hu)
          · induction j using Fin.lastCases with
            | last => exact absurd hp (F.no_third u s)
            | cast j =>
              have : j = 0 ∨ j = 1 := by omega
              rcases this with rfl | rfl
              exacts [Or.inr (Or.inl ⟨ht, h, u, hu, s, hp⟩), Or.inr (Or.inr ⟨ht, h, u, hu, s, hp⟩)]
          · exact absurd hp (hn q)
        · rintro ((h | h | h) | h) <;> exact h.1
      have d1 : Disjoint (side G place p 0) (side G place p 1) := Finset.disjoint_left.2 fun t h1 h2 => by
        obtain ⟨tb, -, v, hv, s, hs⟩ := Finset.mem_filter.1 h1
        obtain ⟨-, -, w, hw, s', hs'⟩ := Finset.mem_filter.1 h2
        exact absurd (P.same_plane tb hv hw hs hs') (by decide)
      have d2 : Disjoint (inner3 G place) (side G place p 0 ∪ side G place p 1) := Finset.disjoint_left.2 fun t h1 h2 => by
        have hin := (Finset.mem_filter.1 h1).2
        rcases Finset.mem_union.1 h2 with h2 | h2 <;>
        · obtain ⟨-, -, v, hv, s, hs⟩ := Finset.mem_filter.1 h2
          obtain ⟨q, hq⟩ := hin v hv
          rw [hs] at hq; cases hq
      have d3 : Disjoint (inner3 G place ∪ (side G place p 0 ∪ side G place p 1)) ((bases G).filter fun t => ∃ i, p i ∈ t) :=
        Finset.disjoint_left.2 fun t h1 h2 => by
          obtain ⟨-, i, hi⟩ := Finset.mem_filter.1 h2
          rcases Finset.mem_union.1 h1 with h1 | h1
          · obtain ⟨q, hq⟩ := (Finset.mem_filter.1 h1).2 _ hi
            rw [P.axis_place] at hq; cases hq
          · rcases Finset.mem_union.1 h1 with h1 | h1 <;> exact (Finset.mem_filter.1 h1).2.1 i hi
      have a1 : ∑ t ∈ inner3 G place, (t.filter fun v => ∃ q, place v = Place.inner q).card = 3 * (inner3 G place).card := by
        rw [Finset.sum_const_nat (m := 3), mul_comm]
        intro t ht
        obtain ⟨tb, hin⟩ := Finset.mem_filter.1 ht
        rw [Finset.filter_true_of_mem hin, (mem_bases.1 tb).2]
      have a2 : ∀ i, ∑ t ∈ side G place p i, (t.filter fun v => ∃ q, place v = Place.inner q).card = 2 * (side G place p i).card := by
        intro i
        rw [Finset.sum_const_nat (m := 2), mul_comm]
        intro t ht
        obtain ⟨tb, hax, h, hh, s, hs⟩ := Finset.mem_filter.1 ht
        have : (t.filter fun v => ∃ q, place v = Place.inner q) = t.erase h := by
          ext v
          rw [Finset.mem_filter, Finset.mem_erase, and_comm]
          refine and_congr_left fun hv => ⟨?_, fun hvh => ?_⟩
          · rintro ⟨q, hq⟩ rfl; rw [hs] at hq; cases hq
          · rcases hp : place v with j | ⟨j, s'⟩ | q
            · exfalso
              induction j using Fin.lastCases with
              | last => exact P.no_axis v hp
              | cast j => exact hax j ((P.axis_iff _ _).1 hp ▸ hv)
            · obtain rfl := P.same_plane tb hv hh hp hs
              exact absurd (P.one_normal ht hv hh hp hs) hvh
            · exact ⟨q, rfl⟩
        rw [this, Finset.card_erase_of_mem hh, (mem_bases.1 tb).2]
      have a3 : ∑ t ∈ (bases G).filter (fun t => ∃ i, p i ∈ t), (t.filter fun v => ∃ q, place v = Place.inner q).card = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        obtain ⟨tb, i, hi⟩ := Finset.mem_filter.1 ht
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro v hv ⟨q, hq⟩
        obtain ⟨s, hs⟩ := P.mate tb hi hv (by rintro rfl; rw [P.axis_place] at hq; cases hq)
        rw [hs] at hq; cases hq
      rw [sp, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1, a1, a2, a2, a3, Fin.sum_univ_two]
      ring
    rw [F.four, Fin.sum_univ_two, F.one_side, F.one_side] at e3
    omega
  refine ⟨F.four, occ, i12, ?_, ?_, u2, ?_, ?_⟩ <;> omega

end Form
end PolePair
