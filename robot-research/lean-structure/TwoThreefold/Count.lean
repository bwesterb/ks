import TwoThreefold.Table

/-!
# The count of the rays of a form (math-model 056n, end of section 1)
-/

open Classical
open SixResidual (times pos)

namespace TwoThreefold

open Place

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {p : Fin 3 → V} {l : Fin 3 → V → ℝ}

/-- `m`: the number of interior rays. -/
noncomputable def numInner (place : V → Place) : ℕ := (Finset.univ.filter fun v => ∃ q, place v = inner q).card

/-- `a`: the number of unpaired normals. -/
noncomputable def numUnpaired (G : SimpleGraph V) (place : V → Place) : ℕ := (Finset.univ.filter fun v => ∃ i, Unpaired G place i v).card

/-- The plane rays with a perpendicular partner in the plane `i`. -/
noncomputable def pairedRays (G : SimpleGraph V) (place : V → Place) (i : Fin 3) : Finset V :=
  Finset.univ.filter fun v => (∃ s, place v = plane i s) ∧ ∃ w s, G.Adj v w ∧ place w = plane i s

/-- The bases without an axis: the residual bases. -/
noncomputable def rest (G : SimpleGraph V) (p : Fin 3 → V) : Finset (Finset V) := {t ∈ bases G | ∀ j, p j ∉ t}

/-- The interior triples; their number is `g`. -/
noncomputable def triples (G : SimpleGraph V) (place : V → Place) : Finset (Finset V) := {t ∈ bases G | ∀ v ∈ t, ∃ q, place v = inner q}

/-- `p` in the text: the excess of the occurrences of the interior rays over their number. -/
noncomputable def excess (G : SimpleGraph V) (place : V → Place) : ℕ :=
  ∑ v with ∃ q, place v = inner q, (mul G v - 1)

namespace Placed
variable (P : Placed G place p l)
include P

/-- Twice the number of further bases through the axis. -/
lemma paired_card (i : Fin 3) : (pairedRays G place i).card = 2 * (mul G (p i) - 1) := by
  have hB := P.frame_base
  have mB : ∀ j, p j ∈ Finset.univ.image p := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let A := ((bases G).filter fun t => p i ∈ t).erase (Finset.univ.image p)
  have cA : A.card = mul G (p i) - 1 := Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hB, mB i⟩)
  have key : pairedRays G place i = A.biUnion fun t => t.erase (p i) := by
    ext v
    simp only [pairedRays, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨s, hs⟩, w, s', a, hw⟩
      refine ⟨_, Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_filter.2 ⟨triangle (P.of_plane hs) (P.of_plane hw) a, by simp⟩⟩,
        Finset.mem_erase.2 ⟨(P.of_plane hs).ne.symm, by simp⟩⟩
      have : v ∈ Finset.univ.image p := by rw [← h]; simp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 this
      rw [P.axis_place] at hs; cases hs
    · rintro ⟨t, ht, hv⟩
      obtain ⟨tB, ht⟩ := Finset.mem_erase.1 ht
      obtain ⟨tb, hi⟩ := Finset.mem_filter.1 ht
      obtain ⟨vi, hv⟩ := Finset.mem_erase.1 hv
      obtain ⟨w, hw, wi, wv⟩ := third tb (p i) v
      obtain ⟨s', hs'⟩ := P.wing tb tB hi hw wi
      exact ⟨P.wing tb tB hi hv vi, w, s', (mem_bases.1 tb).1 v hv w hw wv.symm, hs'⟩
  rw [key, Finset.card_biUnion, Finset.sum_const_nat (m := 2), cA, mul_comm]
  · intro t ht
    obtain ⟨tb, hi⟩ := Finset.mem_filter.1 (Finset.mem_erase.1 ht).2
    rw [Finset.card_erase_of_mem hi, (mem_bases.1 tb).2]
  · intro t ht t' ht' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨tb, hi⟩ := Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_coe.1 ht)).2
    obtain ⟨tb', hi'⟩ := Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_coe.1 ht')).2
    exact hne (base_eq P.sq tb tb' (Finset.mem_erase.1 h1).1 (Finset.mem_erase.1 h1).2 hi (Finset.mem_erase.1 h2).2 hi')

/-- **Every ray is an axis, interior, an unpaired normal or paired**; for any multiplicities. -/
theorem card_rays : Fintype.card V + 3 = numUnpaired G place + numInner place + 2 * ∑ i, mul G (p i) := by
  have pos1 : ∀ i, 1 ≤ mul G (p i) := fun i =>
    Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨P.frame_base, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩
  have c : Fintype.card V = (Finset.univ.image p).card + numInner place + numUnpaired G place + ∑ i, (pairedRays G place i).card := by
    have ax : Finset.univ.image p = Finset.univ.filter fun v => ∃ i, place v = axis i := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact exists_congr fun i => by rw [P.axis_iff]; exact eq_comm
    rw [ax, ← Finset.card_univ, Finset.card_eq_sum_ones]
    unfold numInner numUnpaired pairedRays
    simp only [Finset.card_filter]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases hp : place v with j | ⟨j, s⟩ | q
    · have : ∀ i, ¬Unpaired G place i v := fun i h => by obtain ⟨⟨s, h⟩, -⟩ := h; rw [hp] at h; cases h
      simp [this]
    · have e1 : ∀ i, (∃ s', plane j s = plane i s') ↔ i = j := fun i => ⟨fun ⟨_, h⟩ => by cases h; rfl, by rintro rfl; exact ⟨s, rfl⟩⟩
      have e2 : (∃ i, Unpaired G place i v) ↔ ¬∃ w s, G.Adj v w ∧ place w = plane j s := by
        constructor
        · rintro ⟨i, ⟨s', h⟩, h'⟩ ⟨w, s'', a, hw⟩
          rw [hp] at h; cases h; exact h' w s'' a hw
        · intro h; exact ⟨j, ⟨s, hp⟩, fun w s' a hw => h ⟨w, s', a, hw⟩⟩
      simp only [e1, e2]
      by_cases h : ∃ w s, G.Adj v w ∧ place w = plane j s
      · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]; simp [h, -Bool.exists_bool, -exists_and_left]
      · rw [Finset.sum_eq_zero fun i _ => ?_]
        · simp [h, -Bool.exists_bool, -exists_and_left]
        · by_cases hi : i = j
          · subst hi; exact if_neg fun h' => h h'.2
          · simp [hi]
    · have : ∀ i, ¬Unpaired G place i v := fun i h => by obtain ⟨⟨s, h⟩, -⟩ := h; rw [hp] at h; cases h
      simp [this]
  have p0 := P.paired_card 0; have p1 := P.paired_card 1; have p2 := P.paired_card 2
  have q0 := pos1 0; have q1 := pos1 1; have q2 := pos1 2
  rw [Finset.card_image_of_injective _ P.inj, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at c
  rw [Fin.sum_univ_three]
  omega

/-- The residual bases: `T + 2 - ∑ r(pᵢ)`. -/
theorem rest_card : (rest G p).card + ∑ i, mul G (p i) = (bases G).card + 2 := by
  have hB := P.frame_base
  have mB : ∀ j, p j ∈ Finset.univ.image p := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have e : ∑ t ∈ bases G, (if t = Finset.univ.image p then 2 else 0) = 2 := by rw [Finset.sum_ite_eq' (bases G)]; simp [hB]
  unfold rest mul times
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  conv_rhs => rw [← e, Finset.card_eq_sum_ones]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases htB : t = Finset.univ.image p
  · subst htB; simp
  rw [if_neg htB]
  by_cases h : ∃ j, p j ∈ t
  · obtain ⟨j, hj⟩ := h
    rw [if_neg (fun h => h j hj), Finset.sum_eq_single j (fun i _ hij => if_neg fun hi =>
      htB (base_eq P.sq ht hB (P.inj.ne hij) hi hj (mB i) (mB j))) (by simp), if_pos hj]
  · push Not at h
    rw [if_pos h, Finset.sum_eq_zero fun i _ => if_neg (h i)]

/-- **Every residual base is an interior triple or a side of exactly one label.** -/
theorem rest_split : (rest G p).card = (triples G place).card + ∑ i, (sides G place p i).card := by
  unfold rest triples sides
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases hax : ∀ j, p j ∉ t
  · rw [if_pos hax]
    by_cases hin : ∀ v ∈ t, ∃ q, place v = inner q
    · have z : ∀ i, ¬((∀ j, p j ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i s) := by
        rintro i ⟨-, v, hv, s, hs⟩
        obtain ⟨q, hq⟩ := hin v hv; rw [hs] at hq; cases hq
      rw [if_pos hin, Finset.sum_eq_zero fun i _ => if_neg (z i)]
      rfl
    · rw [if_neg hin]
      push Not at hin
      obtain ⟨h, hh, hn⟩ := hin
      rcases hp : place h with j | ⟨j, s⟩ | q
      · exact absurd ((P.axis_iff j h).1 hp ▸ hh) (hax j)
      · rw [Finset.sum_eq_single j (fun i _ hij => if_neg ?_) (by simp), if_pos ⟨hax, h, hh, s, hp⟩]
        rintro ⟨-, v, hv, s', hs'⟩
        obtain rfl := P.one_plane ht hax hv hh hs' hp
        rw [hp] at hs'; cases hs'; exact hij rfl
      · exact absurd hp (hn q)
  · have z : ¬∀ v ∈ t, ∃ q, place v = Place.inner q := by
      intro hin
      push Not at hax
      obtain ⟨j, hj⟩ := hax
      obtain ⟨q, hq⟩ := hin _ hj
      rw [P.axis_place] at hq; cases hq
    rw [if_neg hax, if_neg z, Finset.sum_eq_zero fun i _ => if_neg fun h => hax h.1]
    rfl

/-- The occurrences of interior rays: three in a triple, two in a side. -/
theorem occurrences : ∑ v with ∃ q, place v = inner q, mul G v = 3 * (triples G place).card + 2 * ∑ i, (sides G place p i).card := by
  have h1 : ∑ v with ∃ q, place v = inner q, mul G v = ∑ t ∈ bases G, (t.filter fun v => ∃ q, place v = inner q).card := by
    unfold mul times
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ t)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun v => v ∉ t) fun v hv => ?_, add_zero]
    · have : Finset.univ.filter (fun v => v ∈ t) = t := by ext; simp
      rw [this]
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
    · simp [(Finset.mem_filter.1 hv).2]
  rw [h1]
  unfold triples sides
  rw [Finset.card_filter]
  simp only [show ∀ i, ((bases G).filter fun t => (∀ j, p j ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i s).card = _ from
    fun i => Finset.card_filter _ _]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have t3 := (mem_bases.1 ht).2
  by_cases hin : ∀ v ∈ t, ∃ q, place v = inner q
  · have z : ∀ i, ¬((∀ j, p j ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i s) := by
      rintro i ⟨-, v, hv, s, hs⟩
      obtain ⟨q, hq⟩ := hin v hv; rw [hs] at hq; cases hq
    rw [if_pos hin, Finset.filter_true_of_mem hin, t3, Finset.sum_eq_zero fun i _ => if_neg (z i)]
    rfl
  rw [if_neg hin]
  by_cases hax : ∀ j, p j ∉ t
  · push Not at hin
    obtain ⟨h, hh, hn⟩ := hin
    rcases hp : place h with j | ⟨j, s⟩ | q
    · exact absurd ((P.axis_iff j h).1 hp ▸ hh) (hax j)
    · rw [Finset.sum_eq_single j (fun i _ hij => if_neg ?_) (by simp), if_pos ⟨hax, h, hh, s, hp⟩]
      · have : (t.filter fun v => ∃ q, place v = Place.inner q) = t.erase h := by
          ext v
          rw [Finset.mem_filter, Finset.mem_erase, and_comm]
          refine and_congr_left fun hv => ⟨?_, fun hvh => ?_⟩
          · rintro ⟨q, hq⟩ rfl; rw [hp] at hq; cases hq
          · rcases hp' : place v with i | ⟨i, s'⟩ | q
            · exact absurd ((P.axis_iff i v).1 hp' ▸ hv) (hax i)
            · exact absurd (P.one_plane ht hax hv hh hp' hp) hvh
            · exact ⟨q, rfl⟩
        rw [this, Finset.card_erase_of_mem hh, t3]; rfl
      · rintro ⟨-, v, hv, s', hs'⟩
        obtain rfl := P.one_plane ht hax hv hh hs' hp
        rw [hp] at hs'; cases hs'; exact hij rfl
    · exact absurd hp (hn q)
  · rw [Finset.sum_eq_zero fun i _ => if_neg fun h => hax h.1]
    push Not at hax
    obtain ⟨j, hj⟩ := hax
    rw [Finset.filter_eq_empty_iff.2 fun v hv ⟨q, hq⟩ => P.no_axis ht hv hq j hj]; simp

end Placed

/-- **The numbers of section 1**, for a form: `N = 11 + a + m`; seven residual bases, `g = 7 - ∑ sᵢ` of them interior triples,
`1 ≤ g ≤ 4`; `m = 14 + g - p`, `14 ≤ m ≤ 18`; `p = 32 - N - δ` with `δ = ∑ sᵢ - a ≥ 0`; `a ≥ 1` and `26 ≤ N ≤ 30`. -/
theorem Form.count (F : Form G place p l) :
    Fintype.card V = 11 + numUnpaired G place + numInner place ∧
    (triples G place).card + ∑ i, (sides G place p i).card = 7 ∧ 1 ≤ (triples G place).card ∧ (triples G place).card ≤ 4 ∧
    numInner place + excess G place = 14 + (triples G place).card ∧ 14 ≤ numInner place ∧ numInner place ≤ 18 ∧
    excess G place + Fintype.card V + ∑ i, (sides G place p i).card = 32 + numUnpaired G place ∧
    numUnpaired G place ≤ ∑ i, (sides G place p i).card ∧ 1 ≤ numUnpaired G place ∧ 26 ≤ Fintype.card V := by
  have P := F.placed
  have c1 := P.card_rays
  have c2 := P.rest_card
  have c3 := P.rest_split
  have c4 := P.occurrences
  rw [Fin.sum_univ_three, F.three.1, F.three.2, F.private_axis] at c1 c2
  rw [F.twelve] at c2
  have c5 : ∑ v with ∃ q, place v = inner q, mul G v = excess G place + numInner place := by
    unfold excess numInner
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (Nat.sub_add_cancel (F.between v).1).symm
  have m14 : 14 ≤ numInner place := F.interiors
  have s0 := F.sides_one_two 0; have s1 := F.sides_one_two 1; have s2 := F.sides_one_two 2
  -- an unpaired normal lies in a side
  have a1 : numUnpaired G place ≤ ∑ i, (sides G place p i).card := by
    have hs : ∀ v, (∃ i, Unpaired G place i v) → ∃ t ∈ Finset.univ.biUnion (sides G place p), v ∈ t := by
      rintro v ⟨i, ⟨s, hs⟩, hv⟩
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (F.between v).1
      obtain ⟨tb, vt⟩ := Finset.mem_filter.1 ht
      refine ⟨t, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨tb, fun j hj => ?_, v, vt, s, hs⟩⟩, vt⟩
      have tB : t ≠ Finset.univ.image p := by
        rintro rfl
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 vt
        rw [P.axis_place] at hs; cases hs
      have vj : v ≠ p j := by rintro rfl; rw [P.axis_place] at hs; cases hs
      obtain ⟨s', hs'⟩ := P.wing tb tB hj vt vj
      rw [hs] at hs'; cases hs'
      obtain ⟨w, hw, w1, w2⟩ := third tb (p i) v
      obtain ⟨s', hs'⟩ := P.wing tb tB hj hw w1
      exact hv w s' ((mem_bases.1 tb).1 v vt w hw w2.symm) hs'
    choose! f hf hf' using hs
    refine (Finset.card_le_card_of_injOn f (fun v hv => hf v (Finset.mem_filter.1 hv).2) fun v hv w hw hvw => ?_).trans Finset.card_biUnion_le
    have hv := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
    have hw := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
    obtain ⟨i, -, ht⟩ := Finset.mem_biUnion.1 (hf v hv)
    obtain ⟨tb, hax, -⟩ := Finset.mem_filter.1 ht
    have h2 := hf' w hw
    rw [← hvw] at h2
    have h1 := hf' v hv
    obtain ⟨j, ⟨s, hs⟩, -⟩ := hv
    obtain ⟨j', ⟨s', hs'⟩, -⟩ := hw
    exact P.one_plane tb hax h1 h2 hs hs'
  -- the plane 2 has no pair
  have a2 : 1 ≤ numUnpaired G place := by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 s2.1
    obtain ⟨tb, hax, v, hv, s, hs⟩ := Finset.mem_filter.1 ht
    refine Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, 2, ⟨s, hs⟩, fun w s' a hw => ?_⟩⟩
    have : v ∈ pairedRays G place 2 := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨s, hs⟩, w, s', a, hw⟩
    have h0 := P.paired_card 2
    rw [F.private_axis] at h0
    exact absurd this (by rw [Finset.card_eq_zero.1 h0]; simp)
  rw [Fin.sum_univ_three] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end TwoThreefold
