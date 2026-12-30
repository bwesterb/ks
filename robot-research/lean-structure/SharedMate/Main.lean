import SharedMate.Charge
import SharedMate.Estimate
import JoinedStars.Common

/-!
# A threefold ray shares a base with a twofold ray (math-model 024)

`conf_of`: eleven bases on 29 rays, `v` in three bases and no mate of `v` in two: a configuration `Conf`.
`apart`: the case in which `x`, `y` share no base, without the angular estimate.  `joined`, `sharedMate_of`: with the estimate as
a hypothesis, to show where it is used.  `sharedMate`: the theorem; the estimate is proved in `Estimate.lean`.
-/

namespace SharedMate

open Classical TriangleRules NoFourfold

/-- **`x`, `y` apart**: impossible.  No angular estimate for the leaves is used. -/
theorem apart {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {z : ℕ → V} (H : Conf x T z)
    (h : ¬∃ t ∈ T, z 1 ∈ t ∧ z 2 ∈ t) : ¬GraphUncolourable (orthGraph x) T := fun hG =>
  H.absurd_of hG fun hw => absurd (of_decide_eq_true (Bool.and_eq_true_iff.1 hw).1) h

/-- **`x`, `y` in one base**: impossible, given the angular estimate; it is used only if `v` has exactly two extra
neighbours. -/
theorem joined (W : WingEstimate) {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {z : ℕ → V} (H : Conf x T z) :
    ¬GraphUncolourable (orthGraph x) T := fun hG =>
  H.absurd_of hG fun hw => W x T z H (of_decide_eq_true (Bool.and_eq_true_iff.1 hw).1) (by
    have := (Bool.and_eq_true_iff.1 hw).2
    rw [show deg x T (z 0) = (dat x T z).nc 0 from H.nbr_centre (by norm_num)]
    simpa using this)

/-- The two other shared rays. -/
theorem conf_of {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} (h : IsEleven x T)
    (hG : GraphUncolourable (orthGraph x) T) {v : V} (hv : (through T v).card = 3)
    (no : ∀ t ∈ T, v ∈ t → ∀ u ∈ t, u ≠ v → (through T u).card ≠ 2) : ∃ z, z 0 = v ∧ Conf x T z := by
  have base := fun t ht => (h.full t).1 ht
  obtain ⟨le3, three⟩ := JoinedStars.at_most_one_threefold x T h.rays base h.eleven h.cover.ge hG
  have two : ∀ u, u ≠ v → (through T u).card ≤ 2 := fun u hu => by
    by_contra k; exact hu (three u v (by omega) hv.ge)
  have cov : ∀ w, 1 ≤ (through T w).card → w ∈ T.biUnion id := fun w hw => by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hw
    exact mem_union_iff.2 ⟨t, mem_through.1 ht⟩
  set S := ((T.biUnion id).erase v).filter fun u => (through T u).card = 2 with hS
  have c2 : S.card = 2 := by
    have sum := sum_through base
    rw [h.eleven] at sum
    have s1 := Finset.add_sum_erase _ (fun w => (through T w).card) (cov v (by omega))
    have c1 := Finset.card_erase_of_mem (cov v (by omega))
    rw [h.cover] at c1
    have s2 : ∑ w ∈ (T.biUnion id).erase v, (through T w).card = ((T.biUnion id).erase v).card + S.card := by
      rw [hS, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have a := through_pos (Finset.mem_of_mem_erase hu)
      have b := two u (Finset.ne_of_mem_erase hu)
      split_ifs <;> omega
    beta_reduce at s1
    omega
  obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 c2
  have ha : a ∈ S := by rw [e]; simp
  have hb : b ∈ S := by rw [e]; simp
  obtain ⟨ha, ra⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb, rb⟩ := Finset.mem_filter.1 hb
  have av := Finset.ne_of_mem_erase ha
  have bv := Finset.ne_of_mem_erase hb
  refine ⟨fun i => if i = 0 then v else if i = 1 then a else b, rfl, h.rays, h.full, h.eleven, av.symm, bv.symm, hab, hv, ra, rb,
    fun u h0 h1 h2 => ?_, fun t ht h0 h1 => no t ht h0 a h1 av ra, fun t ht h0 h1 => no t ht h0 b h1 bv rb⟩
  by_contra k
  have r2 : (through T u).card = 2 := le_antisymm (two u h0) (by omega)
  have : u ∈ S := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨h0, cov u (by omega)⟩, r2⟩
  rw [e, Finset.mem_insert, Finset.mem_singleton] at this
  exact this.elim h1 h2

/-- **Theorem (math-model 024), given the angular estimate.** -/
theorem sharedMate_of (W : WingEstimate) : SharedMateTheorem := by
  intro V _ x T h hG v hv
  by_contra k
  push Not at k
  obtain ⟨z, -, H⟩ := conf_of h hG hv fun t ht vt u ut uv => k t ht vt u ut uv
  exact joined W H hG

/-- **Theorem (math-model 024).**  29 rays with exactly eleven bases (all bases and all right angles counted) and no
colouring, `v` in three bases: some base mate of `v` lies in exactly two bases.  No open hypothesis. -/
theorem sharedMate : SharedMateTheorem := sharedMate_of wingEstimate

/-- **Without the estimate**: if no mate of `v` lies in two bases, the two rays that do have a common base. -/
theorem mate_or_joined {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (h : IsEleven x T)
    (hG : GraphUncolourable (orthGraph x) T) (v : V) (hv : (through T v).card = 3) :
    (∃ t ∈ T, v ∈ t ∧ ∃ u ∈ t, u ≠ v ∧ (through T u).card = 2) ∨
    ∃ t ∈ T, v ∉ t ∧ ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ (through T a).card = 2 ∧ (through T b).card = 2 := by
  by_contra k
  push Not at k
  obtain ⟨z, z0, H⟩ := conf_of h hG hv fun t ht vt u ut uv => k.1 t ht vt u ut uv
  refine apart H ?_ hG
  rintro ⟨t, ht, h1, h2⟩
  exact k.2 t ht (fun h0 => H.apart1 t ht (z0 ▸ h0) h1) _ h1 _ h2 H.ne12 H.r1 H.r2

end SharedMate
