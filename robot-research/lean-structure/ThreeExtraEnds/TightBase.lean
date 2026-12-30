import ThreeExtraEnds.Tight

/-!
# The tight case: four ways to finish, and the counts

`N` = the parts with an edge to `S`, `P₂ = far` = the others.  `one`, `whole`, `ray`: a set of 1s that is enough; `fix`: at most seven
bases outside a part of `P₂`; `count`: the rays; `slots`: boundary rays of the parts in `N` that lie in no base of `S`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {S : Finset (Finset V)} {P : Finset (Finset (Finset V))} {C : Finset (Finset V)} {Dh Dg : Finset (Finset V)}

/-- The parts without an edge to `S`. -/
noncomputable def far (S : Finset (Finset V)) (P : Finset (Finset (Finset V))) : Finset (Finset (Finset V)) := P \ nbh (baseGraph V) P S

/-- The number of rays of a set of bases. -/
noncomputable def rho (D : Finset (Finset V)) : ℕ := (D.biUnion id).card

namespace Tight
variable (Q : Tight G T h g p q S P C Dh Dg)
include Q

omit Q in
theorem mem_far {K : Finset (Finset V)} : K ∈ far S P ↔ K ∈ P ∧ K ∉ nbh (baseGraph V) P S := Finset.mem_sdiff

theorem not_inside_far {K : Finset (Finset V)} (hK : K ∈ far S P) : ¬Inside h K ∧ ¬Inside g K := by
  obtain ⟨h1, h2⟩ := mem_far.1 hK
  exact ⟨(Q.not_inside h1).1 fun e => h2 (e ▸ Q.mh), (Q.not_inside h1).2 fun e => h2 (e ▸ Q.mg)⟩

/-- **A ray of a single base `Dg`**, not `g`, and boundary rays of the parts in `far`; `p` not used. -/
theorem one {B : Finset V} (hB : Dg = {B}) {a : V} (ha : a ∈ B) (hag : a ≠ g) {c : Set V} (hc : Ind G c) (hac : a ∈ c) (hp : p ∉ c)
    (hK : ∀ K ∈ far S P, ∃ v, IsBoundary K v ∧ v ∈ c) : False := by
  have hn : ¬Inside g Dg := fun hi => Two.inside_ne hi (by rw [hB]; simp)
  refine Q.expose Q.mg hc (fun e => absurd e hp) (fun _ => rfl) ⟨∅, by simp, matchable_empty _, fun A hA _ => ?_⟩ fun K k1 k2 => hK K (mem_far.2 ⟨k1, k2⟩)
  have e : A = B := by rw [hB] at hA; simpa using hA
  subst e
  exact ⟨a, ha, hac, by simp, fun D hD haD => hag (Q.only_g hn A hA D hD a ha haD)⟩

/-- **At most seven bases in `Dg` and `far`.** -/
theorem whole (hn : ¬Inside g Dg) (h7 : Dg.card + ∑ K ∈ far S P, K.card ≤ 7) : False := by
  obtain ⟨c, hc, hp, hg, hm⟩ := Q.two.avoid p g (Dg ∪ (far S P).biUnion id) (fun A hA => by
    rcases Finset.mem_union.1 hA with hA | hA
    · exact (part_mem Q.strict (Q.memP Q.mg) hA).1
    · obtain ⟨K, hK, hA⟩ := Finset.mem_biUnion.1 hA
      exact (part_mem Q.strict (mem_far.1 hK).1 hA).1)
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_biUnion_le _).trans h7))
  refine Q.expose Q.mg hc (fun e => absurd e hp) (fun _ => rfl) ⟨∅, by simp, matchable_empty _, fun A hA _ => ?_⟩ fun K k1 k2 =>
    Q.twoR.bd_of Q.rest k1 hc fun A hA => hm A (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨K, mem_far.2 ⟨k1, k2⟩, hA⟩))
  obtain ⟨a, ha, hac⟩ := hm A (Finset.mem_union_left _ hA)
  exact ⟨a, ha, hac, by simp, fun D hD haD => hg (Q.only_g hn A hA D hD a ha haD ▸ hac)⟩

/-- **A boundary ray of any part of `N` that lies in no base of `S`**; `p` and `q` not used. -/
theorem ray {D : Finset (Finset V)} (hD : D ∈ nbh (baseGraph V) P S) {y : V} (hy : IsBoundary D y) (hyS : ∀ B ∈ S, y ∉ B) {c : Set V} (hc : Ind G c)
    (hyc : y ∈ c) (hp : p ∉ c) (hq : q ∉ c) (hK : ∀ K ∈ far S P, ∃ v, IsBoundary K v ∧ v ∈ c) : False := by
  obtain ⟨A, hA, hyA⟩ := hy.1
  refine Q.expose hD hc (fun e => absurd e hp) (fun e => absurd e hq) ⟨D.erase A, Finset.erase_subset _ _, matchable_use
    (Q.strict.critical D (Q.memP hD) A hA) fun v hv => absurd ⟨fun e => absurd e hp, fun e => absurd e hq⟩ hv, fun B hB hBn => ?_⟩
    fun K k1 k2 => hK K (mem_far.2 ⟨k1, k2⟩)
  have e : B = A := by by_contra n; exact hBn (Finset.mem_erase.2 ⟨n, hB⟩)
  subst e
  refine ⟨y, hyA, hyc, fun X hX hyX => ?_, hyS⟩
  obtain ⟨n, hX⟩ := Finset.mem_erase.1 hX
  exact n (hy.2 X hX B hA hyX hyA)

/-- **At most seven bases outside a part of `far`.** -/
theorem fix {K : Finset (Finset V)} (hK : K ∈ far S P) (h7 : T.card ≤ 7 + K.card) : False := by
  obtain ⟨hKP, hKN⟩ := mem_far.1 hK
  obtain ⟨n1, n2⟩ := Q.not_inside_far hK
  have hKT : K ⊆ T := fun A hA => (part_mem Q.strict hKP hA).1
  obtain ⟨b, hb⟩ := Q.twoR.exists_bd Q.rest hKP
  obtain ⟨A, hA, hbA⟩ := hb.1
  have out : ∀ B ∈ T, ∀ v, (∃ A ∈ K, v ∈ A) → v ∈ B → B ∈ K := fun B hB v ⟨A, hA, h1⟩ h2 => by
    by_cases hBS : B ∈ S
    · exact (Q.free hKP hKN hA hBS h1 h2).elim
    · exact Q.apart hKP hA hB hBS h1 h2
  obtain ⟨c, hc, hbc, hm⟩ := Q.two.fixed (T \ K) Finset.sdiff_subset b (fun B hB hbB => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hB
    exact h2 (out B h1 b ⟨A, hA, hbA⟩ hbB)) (by have := Finset.card_sdiff_add_card_eq_card hKT; omega)
  refine Q.min.bad (Q.two.mend (M := K.erase A) ((Finset.erase_subset _ _).trans hKT) hc (matchable_use (Q.strict.critical K hKP A hA) fun v hv hi => ?_)
    fun B hB hBn => ?_)
  · obtain ⟨X, hX, Y, hY, r⟩ := hi
    have hi : Inside v K := ⟨X, Finset.mem_of_mem_erase hX, Y, Finset.mem_of_mem_erase hY, r⟩
    rcases not_ok hv with rfl | rfl
    · exact n1 hi
    · exact n2 hi
  · by_cases hBK : B ∈ K
    · have e : B = A := by by_contra n; exact hBn (Finset.mem_erase.2 ⟨n, hBK⟩)
      subst e
      refine ⟨b, hbA, hbc, fun X hX hbX => ?_⟩
      obtain ⟨n, hX⟩ := Finset.mem_erase.1 hX
      exact n (hb.2 X hX B hA hbX hbA)
    · obtain ⟨v, v1, v2⟩ := hm B (Finset.mem_sdiff.2 ⟨hB, hBK⟩)
      exact ⟨v, v1, v2, fun X hX hvX => hBK (out B hB v ⟨X, Finset.mem_of_mem_erase hX, hvX⟩ v1)⟩

/-! ### Counts -/

theorem rho_one {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : rho D = 3 ∧ (bd D).card = 3 := by
  obtain ⟨B, hB, -, h3, h4⟩ := Q.twoR.single Q.rest hD h1
  have e : D.biUnion id = B := by rw [hB]; simp
  have e' : bd D = B := by
    ext v; rw [mem_bd]; refine ⟨fun h => ?_, h4 v⟩
    rw [← e]; exact mem_biU.2 h.1
  exact ⟨by rw [rho, e, h3], by rw [e', h3]⟩

theorem table {D : Finset (Finset V)} (hD : D ∈ P) : (D.card = 1 ∧ rho D = 3 ∧ (bd D).card = 3) ∨
    (D.card = 5 ∧ (bd D).card = 5 ∧ rho D = 10) ∨ (D.card = 7 ∧ 5 ≤ (bd D).card ∧ 13 ≤ rho D) ∨
      (D.card = 9 ∧ 3 ≤ (bd D).card ∧ 15 ≤ rho D) ∨ (11 ≤ D.card ∧ 1 ≤ (bd D).card ∧ 17 ≤ rho D) := by
  by_cases h1 : D.card = 1
  · exact Or.inl ⟨h1, Q.rho_one hD h1⟩
  · exact Or.inr (Q.twoR.table Q.rest hD h1)

/-- The other parts of `N`. -/
theorem split (f : Finset (Finset V) → ℕ) :
    ∑ D ∈ P, f D = f Dh + f Dg + ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, f D + ∑ K ∈ far S P, f K := by
  have h1 : nbh (baseGraph V) P S ⊆ P := fun D hD => Q.memP hD
  have h2 := Finset.sum_sdiff (f := f) h1
  have h3 := Finset.add_sum_erase _ f Q.mh
  have h4 := Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨Q.ne.symm, Q.mg⟩)
  unfold far; omega

theorem card_mid : (((nbh (baseGraph V) P S).erase Dh).erase Dg).card + 1 = S.card := by
  have h1 := Finset.card_erase_add_one Q.mh
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨Q.ne.symm, Q.mg⟩)
  have := Q.card
  omega

theorem mid_mem {D : Finset (Finset V)} (hD : D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg) : D ∈ nbh (baseGraph V) P S ∧ D ≠ Dh ∧ D ≠ Dg := by
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hD
  obtain ⟨h2, h3⟩ := Finset.mem_erase.1 h2
  exact ⟨h3, h2, h1⟩

/-- **The rays.**  `m` = the rays of the other parts of `N`. -/
theorem count : rho Dh + rho Dg + ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, rho D + ∑ K ∈ far S P, rho K + rho C ≤ 30 ∧
    3 * S.card ≤ ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, rho D + 3 ∧ 1 ≤ S.card := by
  have h1 := Q.twoR.sum_rays Q.rest
  have h2 := Q.split rho
  have h3 := Finset.card_nsmul_le_sum (((nbh (baseGraph V) P S).erase Dh).erase Dg) rho 3 fun D hD => by
    have := Q.table (Q.memP (Q.mid_mem hD).1); omega
  have h4 := Q.card_mid
  rw [smul_eq_mul] at h3
  unfold rho at *
  exact ⟨by omega, by omega, by omega⟩

/-- **The bases.** -/
theorem bases : T.card = S.card + (Dh.card + Dg.card + ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, D.card + ∑ K ∈ far S P, K.card) + C.card := by
  rw [← Q.split fun D => D.card]
  have hs := Q.strict
  have e : T = (S ∪ P.biUnion id) ∪ C := by
    ext A; refine ⟨fun hA => ?_, fun hA => ?_⟩
    · by_cases hAS : A ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hAS)
      · rcases hs.cover A hA hAS with ⟨D, hD, h⟩ | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D, hD, h⟩))
        · exact Finset.mem_union_right _ h
    · rcases Finset.mem_union.1 hA with hA | hA
      · rcases Finset.mem_union.1 hA with hA | hA
        · exact hs.parts.sub hA
        · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 hA; exact (part_mem hs hD h).1
      · exact (Finset.mem_sdiff.1 (hs.subC hA)).1
  have d1 : Disjoint S (P.biUnion id) := Finset.disjoint_left.2 fun A h1 h2 => by
    obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 h2; exact (part_mem hs hD h).2 h1
  have d2 : Disjoint (S ∪ P.biUnion id) C := Finset.disjoint_left.2 fun A h1 h2 => by
    rcases Finset.mem_union.1 h1 with h1 | h1
    · exact (Finset.mem_sdiff.1 (hs.subC h2)).2 h1
    · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 h1; exact hs.disjC D hD A h h2
  have e2 := congrArg Finset.card e
  have e3 : (P.biUnion id).card = ∑ D ∈ P, D.card := Finset.card_biUnion fun D hD D' hD' n =>
    Finset.disjoint_left.2 fun A a b => n (hs.parts.disj D hD D' hD' A a b)
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, e3] at e2
  exact e2

/-- The bases in the part `C`, from its rays. -/
theorem cost : Even C.card ∧ (C.card = 0 ∨ (C.card = 2 ∧ 5 ≤ rho C) ∨ (C.card = 4 ∧ 9 ≤ rho C) ∨ (C.card = 6 ∧ 12 ≤ rho C) ∨ (8 ≤ C.card ∧ 14 ≤ rho C)) := by
  have hC : C ⊆ T := fun A hA => (Finset.mem_sdiff.1 (Q.strict.subC hA)).1
  obtain ⟨c2, c4, c6, c8⟩ := TwoExtraEnds.cost Q.two.setting (D := C) hC
  have cev := even_of_matchable Q.strict.matched
  refine ⟨cev, ?_⟩
  obtain ⟨k, hk⟩ := cev
  unfold rho
  omega

theorem mid_le : ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, rho D < 10 + 3 * (S.card - 2) →
    ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, D.card + 1 = S.card := fun hlt => by
  have h4 := Q.card_mid
  have all : ∀ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, D.card = 1 := fun D hD => by
    by_contra h1
    have t := Q.table (Q.memP (Q.mid_mem hD).1)
    have h2 := Finset.add_sum_erase _ rho hD
    have h3 := Finset.card_nsmul_le_sum ((((nbh (baseGraph V) P S).erase Dh).erase Dg).erase D) rho 3 fun D hD => by
      have := Q.table (Q.memP (Q.mid_mem (Finset.mem_of_mem_erase hD)).1); omega
    have h5 := Finset.card_erase_add_one hD
    rw [smul_eq_mul] at h3
    change _ ≤ ∑ x ∈ _, rho x at h3
    omega
  rw [Finset.sum_congr rfl (g := fun _ => 1) all, Finset.sum_const, smul_eq_mul, mul_one, h4]

/-! ### Boundary rays in no base of `S` -/

/-- The boundary rays of `D` that lie in no base of `S`. -/
noncomputable def _root_.ThreeExtraEnds.slot (S : Finset (Finset V)) (D : Finset (Finset V)) : Finset V := bd D \ S.biUnion id

omit Q in
theorem _root_.ThreeExtraEnds.mem_slot {D : Finset (Finset V)} {v : V} : v ∈ slot S D ↔ IsBoundary D v ∧ ∀ B ∈ S, v ∉ B := by
  simp only [slot, Finset.mem_sdiff, mem_bd, mem_biU]; push Not; rfl

theorem pdisj {D D' : Finset (Finset V)} (hD : D ∈ P) (hD' : D' ∈ P) (n : D ≠ D') : Disjoint (bd D) (bd D') :=
  Finset.disjoint_left.2 fun v h1 h2 => Q.twoR.bd_out Q.rest hD hD' n (mem_bd.1 h1) (mem_biU.2 (mem_bd.1 h2).1)

theorem slot_not (hn : ¬Inside g Dg) : (bd Dg).card ≤ (slot S Dg).card + 1 := by
  have : bd Dg ⊆ insert g (slot S Dg) := fun v hv => by
    by_cases e : v = g
    · exact Finset.mem_insert.2 (Or.inl e)
    · refine Finset.mem_insert_of_mem (mem_slot.2 ⟨mem_bd.1 hv, fun B hB hvB => e ?_⟩)
      obtain ⟨A, hA, hvA⟩ := (mem_bd.1 hv).1
      exact Q.only_g hn A hA B hB v hvA hvB
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

/-- **Enough such rays.** -/
theorem slots : (bd Dh).card + (bd Dg).card + ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, (bd D).card ≤
    (slot S Dh).card + (slot S Dg).card + ∑ D ∈ ((nbh (baseGraph V) P S).erase Dh).erase Dg, (slot S D).card + 3 * S.card := by
  set N := nbh (baseGraph V) P S with hN
  have h1 : ∀ D ∈ N, (bd D).card = (slot S D).card + (bd D ∩ S.biUnion id).card := fun D hD => by
    unfold slot; exact (Finset.card_sdiff_add_card_inter _ _).symm
  have h2 : ∑ D ∈ N, (bd D ∩ S.biUnion id).card ≤ 3 * S.card := by
    rw [← Finset.card_biUnion fun D hD D' hD' n => (Q.pdisj (Q.memP hD) (Q.memP hD') n).mono Finset.inter_subset_left Finset.inter_subset_left]
    refine (Finset.card_le_card (t := S.biUnion id) fun v hv => ?_).trans ?_
    · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 hv; exact (Finset.mem_inter.1 h).2
    · refine Finset.card_biUnion_le.trans ?_
      have := Finset.sum_le_card_nsmul S (fun B => (id B).card) 3 fun B hB => (Q.two.three B (Q.strict.parts.sub hB)).le
      rw [smul_eq_mul] at this; omega
  have h3 := Finset.sum_congr (rfl : N = N) h1
  rw [Finset.sum_add_distrib] at h3
  have k1 := Finset.add_sum_erase _ (fun D => (bd D).card) Q.mh
  have k2 := Finset.add_sum_erase _ (fun D => (bd D).card) (Finset.mem_erase.2 ⟨Q.ne.symm, Q.mg⟩)
  have k3 := Finset.add_sum_erase _ (fun D => (slot S D).card) Q.mh
  have k4 := Finset.add_sum_erase _ (fun D => (slot S D).card) (Finset.mem_erase.2 ⟨Q.ne.symm, Q.mg⟩)
  rw [← hN] at k1 k2 k3 k4
  omega

/-- `Dh` has an edge to `S`: not all its boundary rays are slots. -/
theorem slot_lt {D : Finset (Finset V)} (hD : D ∈ nbh (baseGraph V) P S) : (slot S D).card < (bd D).card := by
  obtain ⟨hDP, s, hs, a, ha, n, v, v1, v2⟩ := mem_nbh.1 hD
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.2 ⟨v, mem_bd.2 ⟨⟨a, ha, v2⟩, fun A hA B hB h1 h2 => ?_⟩, fun h => (mem_slot.1 h).2 s hs v1⟩)
  have hsT := Q.strict.parts.sub hs
  have hA' := part_mem Q.strict hDP hA
  have hB' := part_mem Q.strict hDP hB
  rcases Q.two.two A hA'.1 B hB'.1 s hsT v h1 h2 v1 with e | e | e
  · exact e
  · exact absurd hs (e ▸ hA'.2)
  · exact absurd hs (e ▸ hB'.2)

end Tight

end ThreeExtraEnds
