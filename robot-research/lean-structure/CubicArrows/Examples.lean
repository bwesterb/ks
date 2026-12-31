import CubicArrows.Facts

/-! # Controls (kernel computation)

`x41`: 41 whole-number rays with 22 bases, ray-critical, found by a random search (`num/arrows.py`).  It has four mutual pairs.

* `x41_critical`, `x41_tree`: a mutual tree `A - B - C` of three bases in a ray-critical system: section 3 is about something.
* `x41_chain`: a target with a chain of four marked bases, three of them by steps.
* `equality_needed`: in this tree a ray of `U` is a source and lies in an outside base, so section 4 needs `d = T - 9`.
* `own_source`: if the target itself is used as a source, `y` is no longer forced.
* `union_needs_nonmutual`: for the two ends of a mutual pair the marking from both is not the union.
* `private_slot_needed`, `order_needed`: small graphs; without "private slot" or without an order the restoration fails.
* `critical_needed`: 40 rays without a colouring, not critical: three bases linked in a triangle, and a target in no residual base.

No system with twelve bases is known, so the statements for `T = 12` have no example. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical

namespace CubicArrows.Examples

section
variable {V : Type}

/-- `F` without `P`; the set of two, of three bases.  (Only to fix the choice of the instances of `Decidable`.) -/
noncomputable def rest (F P : Finset (Finset V)) : Finset (Finset V) := F \ P
noncomputable def duo (A B : Finset V) : Finset (Finset V) := {A, B}
noncomputable def trio (A B C : Finset V) : Finset (Finset V) := {A, B, C}

variable {A B C Z : Finset V} {F P : Finset (Finset V)} {x : V → E}

theorem mem_rest : Z ∈ rest F P ↔ Z ∈ F ∧ Z ∉ P := Finset.mem_sdiff
theorem mem_duo : Z ∈ duo A B ↔ Z = A ∨ Z = B := by simp [duo]
theorem mem_trio : Z ∈ trio A B C ↔ Z = A ∨ Z = B ∨ Z = C := by simp [trio]

theorem trio_card (h1 : A ≠ B) (h2 : A ≠ C) (h3 : B ≠ C) : (trio A B C).card = 3 := Finset.card_eq_three.2 ⟨A, B, C, h1, h2, h3, rfl⟩

theorem trio_rays (h1 : Disjoint A B) (h2 : Disjoint A C) (h3 : Disjoint B C) : ((trio A B C).biUnion id).card = A.card + B.card + C.card := by
  have e : (trio A B C).biUnion id = A ∪ B ∪ C := by ext; simp only [trio, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id, Finset.mem_union, exists_eq_or_imp, exists_eq_left, or_assoc]
  rw [e, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨h2, h3⟩), Finset.card_union_of_disjoint h1]

theorem four_le {Z' : Finset V} {P : Finset (Finset V)} (h1 : A ∈ P) (h2 : B ∈ P) (h3 : C ∈ P) (h4 : Z' ∈ P) (ab : A ≠ B) (ac : A ≠ C) (az : A ≠ Z')
    (bc : B ≠ C) (bz : B ≠ Z') (cz : C ≠ Z') : 4 ≤ P.card := by
  have e : ({A, B, C, Z'} : Finset (Finset V)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ab, ac, az]), Finset.card_eq_three.2 ⟨B, C, Z', bc, bz, cz, rfl⟩]
  rw [← e]; exact Finset.card_le_card (by simp [Finset.insert_subset_iff, h1, h2, h3, h4])

/-- Three bases `A - B - C` with two links are a mutual tree. -/
theorem tree_of (h1 : (mutualGraph x F).Adj A B) (h2 : (mutualGraph x F).Adj B C) : MutualTree x F (trio A B C) := by
  obtain ⟨p, q, s1, s2⟩ := id h1
  obtain ⟨p', q', -, s3⟩ := id h2
  refine ⟨fun Z hZ => ?_, ?_, ?_⟩
  · rcases mem_trio.1 hZ with rfl | rfl | rfl
    exacts [s1.base, s2.base, s3.base]
  · exact (Finset.one_lt_card.2 ⟨A, mem_trio.2 (Or.inl rfl), B, mem_trio.2 (Or.inr (Or.inl rfl)), h1.ne⟩ : 1 < _)
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨B, mem_trio.2 (Or.inr (Or.inl rfl))⟩, ?_⟩
    rintro ⟨Z, hZ⟩
    rcases mem_trio.1 hZ with rfl | rfl | rfl
    · exact SimpleGraph.Adj.reachable (show (mutualGraph x F).Adj _ _ from h1.symm)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show (mutualGraph x F).Adj _ _ from h2)

end

/-! ### 41 rays -/

/-- The 41 rays. -/
noncomputable def x41 : Fin 41 → E := ray 41 s41_vecs

theorem good41 : Good 41 s41_vecs s41_nb s41_tris :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, sound_of (by decide +kernel), by decide +kernel⟩

/-- **A ray-critical system with 22 bases.** -/
theorem x41_critical : OneCut.RayCritical x41 ∧ (bases x41).card = 22 := by
  refine ⟨good41.critical (C := s41_cert) (cols := s41_cols) (by decide +kernel) (by decide +kernel), ?_⟩
  unfold x41; rw [good41.bases_eq]; exact fact_card

theorem listed41 : Listed x41 (bases x41) := listed_of x41_critical.1.ks

/-- Eight of its arrows; the first two and the next two are mutual pairs. -/
theorem arrows41 : Source x41 (bases x41) A₁ 8 40 ∧ Source x41 (bases x41) {40, 0, 9} 40 8 ∧
    Source x41 (bases x41) B₁ 9 39 ∧ Source x41 (bases x41) C₁ 39 9 ∧
    Source x41 (bases x41) {10, 4, 39} 10 35 ∧ Source x41 (bases x41) D₁ 21 32 :=
  ⟨good41.arrow (by decide +kernel), good41.arrow (by decide +kernel), good41.arrow (by decide +kernel), good41.arrow (by decide +kernel),
    good41.arrow (by decide +kernel), good41.arrow (by decide +kernel)⟩

theorem eB : ({40, 0, 9} : Finset (Fin 41)) = B₁ := by decide
theorem eC : ({10, 4, 39} : Finset (Fin 41)) = C₁ := by decide

theorem links41 : (mutualGraph x41 (bases x41)).Adj A₁ B₁ ∧ (mutualGraph x41 (bases x41)).Adj B₁ C₁ := by
  obtain ⟨s1, s2, s3, s4, -, -⟩ := arrows41
  exact ⟨⟨8, 40, s1, eB ▸ s2⟩, ⟨9, 39, s3, s4⟩⟩

/-- **A mutual tree of three bases**; five of its nine rays are not endpoints, and all five are 0 in every colouring of the other 19 bases. -/
theorem x41_tree : MutualTree x41 (bases x41) (trio A₁ B₁ C₁) ∧ (free x41 (bases x41) (trio A₁ B₁ C₁)).ncard = 5 ∧
    (∃ c, Colours (orthGraph x41) (rest (bases x41) (trio A₁ B₁ C₁)) c) ∧
    ∀ u ∈ free x41 (bases x41) (trio A₁ B₁ C₁), ∀ c, Colours (orthGraph x41) (rest (bases x41) (trio A₁ B₁ C₁)) c → u ∉ c := by
  have hD := tree_of links41.1 links41.2
  have hs := sourceCritical_of x41_critical.1
  refine ⟨hD, ?_, rest_colours hs (mem_trio.2 (Or.inl rfl)) arrows41.1, fun u hu c hc => free_never listed41 hD hu hc⟩
  have h1 := card_free listed41 hs hD
  rw [trio_card (by decide) (by decide) (by decide), trio_rays (by decide) (by decide) (by decide)] at h1
  have h2 : A₁.card = 3 ∧ B₁.card = 3 ∧ C₁.card = 3 := by decide
  omega

theorem mem_base41 {s : Finset (Fin 41)} (h : s ∈ sets s41_tris) : s ∈ bases x41 := by unfold x41; rw [good41.bases_eq]; exact h

theorem sets41 {s : Finset (Fin 41)} (h : s ∈ bases x41) : s ∈ sets s41_tris := by unfold x41 at h; rwa [good41.bases_eq] at h

/-- **Section 4 needs `d = T - 9`** (here `d = 3`, `T = 22`): the ray 10 of `U` is itself a source, and the ray 20 of `U` also lies in a base outside
the tree. -/
theorem equality_needed : (10 ∈ free x41 (bases x41) (trio A₁ B₁ C₁) ∧ Source x41 (bases x41) C₁ 10 35) ∧
    20 ∈ free x41 (bases x41) (trio A₁ B₁ C₁) ∧ ∃ t ∈ bases x41, t ∉ trio A₁ B₁ C₁ ∧ 20 ∈ t := by
  obtain ⟨-, -, -, -, s5, -⟩ := arrows41
  obtain ⟨t, ht, h1, h2, h3, h20⟩ := fact_20
  refine ⟨⟨⟨⟨C₁, mem_trio.2 (Or.inr (Or.inr rfl)), by decide⟩, ?_⟩, eC ▸ s5⟩, ⟨⟨A₁, mem_trio.2 (Or.inl rfl), by decide⟩, ?_⟩, t, mem_base41 ht,
    fun k => ?_, h20⟩
  · rintro ⟨A, -, B, hB, v, s, s'⟩
    obtain rfl := s.target_unique s5
    have : (35 : Fin 41) ∉ A₁ ∧ (35 : Fin 41) ∉ B₁ ∧ (35 : Fin 41) ∉ C₁ := by decide
    rcases mem_trio.1 hB with rfl | rfl | rfl
    exacts [this.1 s'.mem, this.2.1 s'.mem, this.2.2 s'.mem]
  · rintro ⟨A, -, B, hB, v, s, s'⟩
    exact h1 ((s.only t (mem_base41 ht) h20).trans (s.only A₁ (mem_base41 fact_A) (by decide)).symm)
  · rcases mem_trio.1 k with k | k | k
    exacts [h1 k, h2 k, h3 k]

/-- **Four bases above the target 32**: `21 → 32`, then `10 → 35`, `9 → 39`, `8 → 40` into slots of the base marked before.  The other 18 bases force
the ray 32 to 1. -/
theorem x41_chain : D₁ ∈ pred x41 (bases x41) {32} ∧ C₁ ∈ pred x41 (bases x41) {32} ∧
    B₁ ∈ pred x41 (bases x41) {32} ∧ A₁ ∈ pred x41 (bases x41) {32} ∧ 4 ≤ (pred x41 (bases x41) {32}).card ∧
    ForcesOne (orthGraph x41) (rest (bases x41) (pred x41 (bases x41) {32})) 32 := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := arrows41
  have p35 : PrivateSlot (bases x41) D₁ 35 := ⟨by decide, fun t ht => fact_35 t (sets41 ht)⟩
  have m1 : Marked x41 (bases x41) {32} D₁ := .direct s6 rfl (by simp)
  have m2 : Marked x41 (bases x41) {32} C₁ := .step m1 (eC ▸ s5) p35 (by simp)
  have m3 : Marked x41 (bases x41) {32} B₁ := .step m2 s3 s4.slot (by simp)
  have m4 : Marked x41 (bases x41) {32} A₁ := .step m3 s1 (eB ▸ s2.slot) (by simp)
  have h1 := mem_pred.2 m1
  have h2 := mem_pred.2 m2
  have h3 := mem_pred.2 m3
  have h4 := mem_pred.2 m4
  refine ⟨h1, h2, h3, h4, ?_, (pred_forcesOne listed41 (sourceCritical_of x41_critical.1) ⟨_, h1⟩).1⟩
  exact four_le h1 h2 h3 h4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The target must not be used as a source.**  `40 → 8` marks `B₁`; the arrow `8 → 40` goes to a private slot of `B₁`; but after deleting both bases
8 can be 0. -/
theorem own_source : B₁ ∈ pred x41 (bases x41) {8} ∧ (Source x41 (bases x41) A₁ 8 40 ∧ PrivateSlot (bases x41) B₁ 40) ∧
    ∃ c, Colours (orthGraph x41) (rest (bases x41) (duo B₁ A₁)) c ∧ 8 ∉ c := by
  obtain ⟨s1, s2, -⟩ := arrows41
  rw [eB] at s2
  obtain ⟨c, hc⟩ := rest_colours (P := duo B₁ A₁) (sourceCritical_of x41_critical.1) (mem_duo.2 (Or.inl rfl)) s2
  refine ⟨mem_pred.2 (.direct s2 rfl (by simp)), ⟨s1, s2.slot⟩, _, colours_trim hc, ?_⟩
  rintro ⟨-, t, ht, h8⟩
  obtain ⟨h1, h2⟩ := mem_rest.1 ht
  exact h2 (mem_duo.2 (Or.inr (s1.only t h1 h8)))

/-- **The union statement needs nonmutual targets**: `A₁` is a predecessor of 40, but not marked if one starts from 8 and 40 together. -/
theorem union_needs_nonmutual : A₁ ∈ pred x41 (bases x41) {40} ∧ A₁ ∉ pred x41 (bases x41) {8, 40} := by
  obtain ⟨s1, -⟩ := arrows41
  refine ⟨mem_pred.2 (.direct s1 rfl (by simp)), fun h => ?_⟩
  obtain ⟨a, w, s, ha⟩ := (mem_pred.1 h).source
  obtain ⟨t, h1, h2, h3⟩ := fact_two a s.mem fun e => ha (by simp [e])
  exact h3 (s.only t (mem_base41 h1) h2)

/-! ### Small graphs -/

/-- The path `0 - 1 - 2 - 3`. -/
def path4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a.1 + 1 = b.1

/-- **"Private slot" is needed.**  Bases `{0}`, `{1, 2}`, `{1}`: no colouring.  2 is joined only to its mate 1 and to the target 3; 0 only to 1, a ray of
the marked base `{1, 2}` that also lies in the unmarked base `{1}`.  Deleting `{1, 2}` and `{0}` leaves a colouring in which 3 is 0. -/
theorem private_slot_needed : NoColours path4 {{0}, {1, 2}, {1}} ∧ (∀ w, path4.Adj 2 w → w = 1 ∨ w = 3) ∧ (∀ w, path4.Adj 0 w → w = 1) ∧
    ∃ c, Colours path4 ({{0}, {1, 2}, {1}} \ {{1, 2}, {0}}) c ∧ 3 ∉ c := by
  refine ⟨fun c hc => ?_, ?_, ?_, {1}, ⟨?_, ?_⟩, by simp⟩
  · obtain ⟨a, ha, h1⟩ := hc.meets {0} (by simp)
    obtain ⟨b, hb, h2⟩ := hc.meets {1} (by simp)
    obtain rfl := Finset.mem_singleton.1 ha
    obtain rfl := Finset.mem_singleton.1 hb
    exact hc.indep 0 h1 1 h2 (by simp [path4])
  · intro w; fin_cases w <;> simp [path4]
  · intro w; fin_cases w <;> simp [path4]
  · rintro a rfl b rfl; exact path4.loopless.irrefl _
  · intro t ht
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    rcases ht.1 with rfl | rfl | rfl
    exacts [absurd rfl ht.2.2, absurd rfl ht.2.1, ⟨1, by simp, rfl⟩]

/-- **An order is needed.**  Two bases `{0}`, `{1}` with `0 - 1`: every neighbour lies only in the bases to be deleted, but there is no colouring of both,
though the empty list has one. -/
theorem order_needed : NoColours (⊤ : SimpleGraph (Fin 2)) {{0}, {1}} ∧
    (∀ a w, (⊤ : SimpleGraph (Fin 2)).Adj a w → ∀ t ∈ ({{0}, {1}} : Finset (Finset (Fin 2))), w ∈ t → t ∈ ({{0}, {1}} : Finset (Finset (Fin 2)))) ∧
    ∃ c, Colours (⊤ : SimpleGraph (Fin 2)) ({{0}, {1}} \ {{0}, {1}}) c := by
  refine ⟨fun c hc => ?_, fun _ _ _ _ h _ => h, ∅, by simp, by simp⟩
  obtain ⟨a, ha, h1⟩ := hc.meets {0} (by simp)
  obtain ⟨b, hb, h2⟩ := hc.meets {1} (by simp)
  obtain rfl := Finset.mem_singleton.1 ha
  obtain rfl := Finset.mem_singleton.1 hb
  exact hc.indep 0 h1 1 h2 (by simp)

/-! ### 40 rays: "critical" is needed -/

/-- The 31 rays of Conway and Kochen (0 to 30) and three more bases. -/
noncomputable def x40 : Fin 40 → E := ray 40 s40_vecs

theorem good40 : Good 40 s40_vecs s40_nb s40_tris :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, sound_of (by decide +kernel), by decide +kernel⟩

theorem x40_isKS : IsKS x40 := good40.isKS (C := s40_cert) (by decide +kernel)

/-- **Without "critical" the links may form a triangle, and a forced target may lie in no residual base.** -/
theorem critical_needed : IsKS x40 ∧ ¬(mutualGraph x40 (bases x40)).IsAcyclic ∧
    (pred x40 (bases x40) {32}).Nonempty ∧ ∀ t ∈ rest (bases x40) (pred x40 (bases x40) {32}), 32 ∉ t := by
  have a1 : Source x40 (bases x40) {31, 32, 33} 31 37 := good40.arrow (by decide +kernel)
  have a2 : Source x40 (bases x40) {37, 38, 39} 37 31 := good40.arrow (by decide +kernel)
  have a3 : Source x40 (bases x40) {32, 31, 33} 32 36 := good40.arrow (by decide +kernel)
  have a4 : Source x40 (bases x40) {36, 34, 35} 36 32 := good40.arrow (by decide +kernel)
  have a5 : Source x40 (bases x40) {34, 35, 36} 34 39 := good40.arrow (by decide +kernel)
  have a6 : Source x40 (bases x40) {39, 37, 38} 39 34 := good40.arrow (by decide +kernel)
  have e1 : ({32, 31, 33} : Finset (Fin 40)) = {31, 32, 33} := by decide
  have e2 : ({36, 34, 35} : Finset (Fin 40)) = {34, 35, 36} := by decide
  have e3 : ({39, 37, 38} : Finset (Fin 40)) = {37, 38, 39} := by decide
  rw [e1] at a3; rw [e2] at a4; rw [e3] at a6
  have m1 : Marked x40 (bases x40) {32} {34, 35, 36} := .direct a4 rfl (by simp)
  have m2 : Marked x40 (bases x40) {32} {37, 38, 39} := .step m1 a6 a5.slot (by simp)
  have m3 : Marked x40 (bases x40) {32} {31, 32, 33} := .step m2 a1 a2.slot (by simp)
  refine ⟨x40_isKS, fun h => ?_, ⟨_, mem_pred.2 m1⟩, fun t ht k => ?_⟩
  · have l1 : (mutualGraph x40 (bases x40)).Adj {31, 32, 33} {34, 35, 36} := ⟨_, _, a3, a4⟩
    have l2 : (mutualGraph x40 (bases x40)).Adj {34, 35, 36} {37, 38, 39} := ⟨_, _, a5, a6⟩
    have l3 : (mutualGraph x40 (bases x40)).Adj {37, 38, 39} {31, 32, 33} := ⟨_, _, a2, a1⟩
    refine h (.cons l1 (.cons l2 (.cons l3 .nil))) ?_
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    have n1 := l1.ne
    have n2 := l2.ne
    have n3 := l3.ne
    refine ⟨?_, by simp, ?_⟩ <;> simp [n1, n2, n3, n1.symm, n2.symm, n3.symm]
  · obtain ⟨h1, h2⟩ := mem_rest.1 ht
    exact h2 (by rw [a3.only t h1 k]; exact mem_pred.2 m3)

end CubicArrows.Examples
