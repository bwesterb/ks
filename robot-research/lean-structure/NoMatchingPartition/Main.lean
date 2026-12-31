import NoMatchingPartition.Contacts

/-! # The matching partition does not occur through 30 rays (problem 36) -/

open scoped InnerProductSpace
open TriangleRules BowTies FourAngles

namespace NoMatchingPartition

variable {V ι : Type} [Fintype V] {x : V → E} {S : Set V} {f g : Fin 3 → V} {p q s t : V}

/-- Four different forced ones count for four. -/
theorem four_le (h : ForcedOneIn x S p ∧ ForcedOneIn x S q ∧ ForcedOneIn x S s ∧ ForcedOneIn x S t) (d : FourDifferent p q s t) :
    4 ≤ {v | ForcedOneIn x S v}.ncard := by
  classical
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d
  have e : (({p, q, s, t} : Finset V) : Set V).ncard = 4 := by
    rw [Set.ncard_coe_finset, Finset.card_eq_of_equiv_fin]
    exact Finset.equivFinOfCardEq (by rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d6] <;> simp [*])
  rw [← e]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro v hv
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem size (h : ExceptionalPartition x S f g p q s t) : S.ncard + 6 = Fintype.card V := by
  rw [← h.card, Nat.card_coe_set_eq]

/-- **The step from 057zzw alone**: an `ExceptionalPartition` (four different forced ones) of a ray-critical system needs at least 31 rays. -/
theorem exceptional_needs_31 (H : AtMostThree057zzw) (C : RayCritical x) (h : ExceptionalPartition x S f g p q s t) : 31 ≤ Fintype.card V := by
  by_contra hn
  have := H.on C.rays (S := S) (by have := size h; omega) (C.part (h.f_out 0))
  have := four_le h.forced h.different
  omega

/-- What 072c gives for a matching partition, from its table of sizes: an `ExceptionalPartition`, with one contact for each of `u, v, w, z`. -/
theorem partition_of_matching (T : Sizes072c) (C : RayCritical x) (hV : Fintype.card V ≤ 31) {π : V → ι} (M : MatchingPartition x π) :
    ∃ k f g p q s t, ContactPartition x {v | π v = k} f g p q s t ∧ ExceptionalPartition x {v | π v = k} f g p q s t ∧
      ({v | π v = k}.ncard = 24 ∨ {v | π v = k}.ncard = 25) := by
  obtain ⟨i, j, k, ij, ik, jk, cov, h1, h2, h3⟩ := T x π C hV M
  obtain ⟨f, g, p, q, s, t, P, d⟩ := contacts_of_sizes C M ij ik jk cov h1 h2
  exact ⟨k, f, g, p, q, s, t, P, P.exceptional C.rays C.uncolourable d, h3⟩

/-- **Problem 36.**  A ray-critical system of at most 30 rays has no partition into at least two nonempty groups with every ray having at most one
neighbour outside its group and at most two right angles between any two groups. -/
theorem no_partition_through_30 (T : Sizes072c) (H : AtMostThree057zzw) (C : RayCritical x) (hV : Fintype.card V ≤ 30) (π : V → ι) :
    ¬MatchingPartition x π := fun M => by
  obtain ⟨k, f, g, p, q, s, t, -, h, -⟩ := partition_of_matching T C (by omega) M
  have := exceptional_needs_31 H C h
  omega

/-- The same for a smallest system. -/
theorem smallest_no_partition (T : Sizes072c) (H : AtMostThree057zzw) (hx : IsSmallestKS x) (hV : Fintype.card V ≤ 30) (π : V → ι) :
    ¬MatchingPartition x π := no_partition_through_30 T H hx.rayCritical hV π

/-- **The version at 31.**  With at most 31 rays such a partition forces: exactly 31 rays, a big group of exactly 25; the rays of the big group
with a neighbour outside are exactly four different rays, all forced; every colouring of the big group has at least six 1s; and it contains at
least eleven bases.  (Whether there are further forced ones is not decided.) -/
theorem partition_at_31 (T : Sizes072c) (H : AtMostThree057zzw) (H' : AtLeastSix057zzx) (C : RayCritical x) (hV : Fintype.card V ≤ 31) {π : V → ι}
    (M : MatchingPartition x π) : Fintype.card V = 31 ∧ ∃ k f g p q s t, ContactPartition x {v | π v = k} f g p q s t ∧
      ExceptionalPartition x {v | π v = k} f g p q s t ∧ {v | π v = k}.ncard = 25 ∧
      (∀ v, π v = k → ((∃ w, π w ≠ k ∧ Orth x v w) ↔ v = p ∨ v = q ∨ v = s ∨ v = t)) ∧
      4 ≤ {v | ForcedOneIn x {v | π v = k} v}.ncard ∧ (∃ c, IsColouring x {v | π v = k} c) ∧
      (∀ c, IsColouring x {v | π v = k} c → 6 ≤ c.ncard) ∧ 11 ≤ (baseSets x {v | π v = k}).ncard := by
  obtain ⟨k, f, g, p, q, s, t, P, h, -⟩ := partition_of_matching T C hV M
  have h31 := exceptional_needs_31 H C h
  have h25 := size h
  have hc := C.part (h.f_out 0)
  have h4 := four_le h.forced h.different
  obtain ⟨h6, h11⟩ := H'.on C.rays (S := {v | π v = k}) (by omega) hc h4
  refine ⟨by omega, k, f, g, p, q, s, t, P, h, by omega, fun v hv => ⟨?_, ?_⟩, h4, hc, h6, h11⟩
  · rintro ⟨w, hw, o⟩
    rcases P.cover w with h' | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact absurd h' hw
    · fin_cases i
      exacts [absurd o (P.x_free v hv), Or.inl ((P.u.2 v hv).1 o), Or.inr (Or.inl ((P.v.2 v hv).1 o))]
    · fin_cases i
      exacts [absurd o (P.y_free v hv), Or.inr (Or.inr (Or.inl ((P.w.2 v hv).1 o))), Or.inr (Or.inr (Or.inr ((P.z.2 v hv).1 o)))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨f 1, P.f_out 1, (P.u.2 _ hv).2 rfl⟩, ⟨f 2, P.f_out 2, (P.v.2 _ hv).2 rfl⟩, ⟨g 1, P.g_out 1, (P.w.2 _ hv).2 rfl⟩,
      ⟨g 2, P.g_out 2, (P.z.2 _ hv).2 rfl⟩]

/-! ### Repeated contacts -/

theorem contact_size (h : ContactPartition x S f g p q s t) : S.ncard + 6 = Fintype.card V := by
  classical
  have e : (Set.univ : Set V) = S ∪ (Set.range f ∪ Set.range g) := by
    refine (Set.eq_univ_of_forall fun v => ?_).symm
    rcases h.cover v with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [Or.inl h, Or.inr (Or.inl ⟨i, rfl⟩), Or.inr (Or.inr ⟨i, rfl⟩)]
  have r : ∀ {h : Fin 3 → V}, Function.Injective h → (Set.range h).ncard = 3 := fun hi => by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hi, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have d1 : Disjoint (Set.range f) (Set.range g) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, e⟩; exact h.apart i j e.symm
  have d2 : Disjoint S (Set.range f ∪ Set.range g) := by
    rw [Set.disjoint_right]; rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [h.f_out i, h.g_out i]
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, e, Set.ncard_union_eq d2, Set.ncard_union_eq d1, r h.f_inj, r h.g_inj]

/-- **Repeated contacts.**  Let `p, q, s, t` possibly repeat.  They are still forced, and `p ≠ q`, `s ≠ t` hold by geometry.  By 057zzw a system
of at most 30 rays must have a repetition between the two bases; so 057zzw excludes nothing more. -/
theorem repeated_contacts (H : AtMostThree057zzw) (C : RayCritical x) (h : ContactPartition x S f g p q s t) (hV : Fintype.card V ≤ 30) :
    (ForcedOneIn x S p ∧ ForcedOneIn x S q ∧ ForcedOneIn x S s ∧ ForcedOneIn x S t) ∧ p ≠ q ∧ s ≠ t ∧ (p = s ∨ p = t ∨ q = s ∨ q = t) := by
  have F := h.forced_contacts C.rays C.uncolourable
  have n1 := h.pq C.rays
  have n2 := h.st C.rays
  refine ⟨F, n1, n2, ?_⟩
  by_contra hn
  push Not at hn
  have := exceptional_needs_31 H C (h.exceptional C.rays C.uncolourable ⟨n1, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, n2⟩)
  omega

/-- **Repeated contacts are impossible through 29 rays**, by 057zzg: one forced one already needs 24 rays in the big group. -/
theorem repeated_needs_30 (H : ZeroPossible057zzg) (C : RayCritical x) (h : ContactPartition x S f g p q s t) : 30 ≤ Fintype.card V := by
  have := H.on C.rays (h.forced_contacts C.rays C.uncolourable).1
  have := contact_size h
  omega

/-- **What would close the last case**: if a colourable system of at most 24 rays had at most one forced one, repeated contacts would be impossible
at 30 rays too.  (Not a theorem of the math model.) -/
theorem repeated_closed_by_one (H : ∀ {V : Type} [Fintype V] (x : V → E), IsRays x → Fintype.card V ≤ 24 → (∃ c, IsColouring x Set.univ c) →
    {v | ForcedOneIn x Set.univ v}.ncard ≤ 1) (C : RayCritical x) (h : ContactPartition x S f g p q s t) : 31 ≤ Fintype.card V := by
  classical
  by_contra hn
  have hs := contact_size h
  obtain ⟨c, hc⟩ := C.part (h.f_out 0)
  have h1 := H _ (sub_rays (S := S) C.rays) (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega) ⟨_, colouring_down hc⟩
  rw [← forced_count] at h1
  have F := h.forced_contacts C.rays C.uncolourable
  exact h.pq C.rays ((Set.ncard_le_one (Set.toFinite _)).1 h1 _ F.1 _ F.2.1)

end NoMatchingPartition
