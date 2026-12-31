import ThreeForced.Thirty
import ThreeForced.Contacts

/-!
# 055f: through thirty-one rays
-/

open Classical TriangleRules

namespace ThreeForced

open EndPrices
open EndpointCaps (Sh mem_Sh)
open SharedWinner (basesAt)

variable {W : Type} [Fintype W] {y : W → E}

local notation "𝔾" => orthGraph y

/-- **(1) of 055f**: two centres; the term for the pairs of bases without a contact is kept. -/
theorem two_centres {Z : Set W} (S : Bounded y 10) (hG : ForcedSet 𝔾 (bases 𝔾) Z) (hw : (Sh 𝔾).card = 2)
    (hJ : 10 ^ 7 * PatternRule.dir.real (AllWin (bases 𝔾) y Z) ≤ 540000 + 80000 * ({v ∈ Sh 𝔾 | v ∈ Z}.card : ℝ)) :
    338410 + 73990 * (Turns.untouched y (bases 𝔾) : ℝ) ≤ ∑ v ∈ Sh 𝔾, sz y Z v := by
  have hn := (counts S.flat).2
  rw [S.card] at hn
  have hs : numShared 𝔾 = 2 := hw
  rw [hs] at hn
  have h2 := count_main S hG privateTable rfl hw (by norm_num)
  rw [show numPrivate 𝔾 = 26 by omega] at h2
  have e2 : ∑ v ∈ Sh 𝔾, sz y Z v = ∑ v ∈ Sh 𝔾, sv y v + 80000 * ({v ∈ Sh 𝔾 | v ∈ Z}.card : ℝ) := by
    unfold sz
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (80000 : ℝ)]
  rw [show ((10 : ℕ).choose 2 : ℝ) = 45 by norm_num [Nat.choose]] at h2
  rw [e2]
  push_cast at h2
  linarith

/-- **Section 2 of 055f.** -/
theorem two_impossible {Z : Set W} (S : Bounded y 10) (hG : ForcedSet 𝔾 (bases 𝔾) Z) (hZ : ∀ v ∈ Z, zz 𝔾 v = 0) (hw : (Sh 𝔾).card = 2)
    (hJ : 10 ^ 7 * PatternRule.dir.real (AllWin (bases 𝔾) y Z) ≤ 540000 + 80000 * ({v ∈ Sh 𝔾 | v ∈ Z}.card : ℝ)) : False := by
  have h1 := two_centres S hG hw hJ
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hw
  have ha : a ∈ Sh 𝔾 := by rw [he]; simp
  have hb : b ∈ Sh 𝔾 := by rw [he]; simp
  rw [he, Finset.sum_pair hab] at h1
  have ha' := mem_Sh.1 ha
  have hb' := mem_Sh.1 hb
  have mem : ∀ v ∈ Sh 𝔾, v = a ∨ v = b := fun v hv => by rw [he] at hv; simpa using hv
  obtain ⟨R, r1, r2⟩ := exists_hit (y := y)
  have base : ∀ {v : W}, v ∈ Sh 𝔾 → ∃ t ∈ bases 𝔾, v ∈ t := fun {v} hv => by
    have h : 0 < (basesAt (bases 𝔾) v).card := lt_of_lt_of_le (by norm_num) (mem_Sh.1 hv : 2 ≤ (basesAt (bases 𝔾) v).card)
    obtain ⟨t, ht⟩ := Finset.card_pos.1 h
    exact ⟨t, mem_basesAt.1 ht⟩
  have rays := S.rays
  by_cases hm : b ∈ cmates 𝔾 a
  · -- a common base
    have z1 : ∀ {u v : W}, u ∈ Sh 𝔾 → v ∈ cmates 𝔾 u → zz 𝔾 u = 1 := by
      intro u v hu hv
      have h : cmates 𝔾 u ⊆ (Sh 𝔾).erase u := fun p hp => Finset.mem_erase.2 ⟨(cmates_adj hp).1.ne', mem_Sh.2 (cmates_adj hp).2⟩
      have h2 := Finset.card_le_card h
      rw [Finset.card_erase_of_mem hu, hw, card_cmates] at h2
      have h3 : 0 < zz 𝔾 u := Finset.card_pos.2 ⟨v, hv⟩
      omega
    have za := z1 ha hm
    have zb := z1 hb (cmates_symm ha' hm)
    have sa : sz y Z a ≤ 217560 := by
      unfold sz; rw [ite_eq_right (fun h => by have := hZ a h; omega), add_zero]; exact sv_one S ha' za
    have sb : sz y Z b ≤ 217560 := by
      unfold sz; rw [ite_eq_right (fun h => by have := hZ b h; omega), add_zero]; exact sv_one S hb' zb
    have hU : Turns.untouched y (bases 𝔾) ≤ 1 := by
      by_contra hcon
      have : ((2 : ℕ) : ℝ) ≤ (Turns.untouched y (bases 𝔾) : ℝ) := by exact_mod_cast (by omega : 2 ≤ Turns.untouched y (bases 𝔾))
      push_cast at this; linarith
    obtain ⟨-, C, hC, aC, bC⟩ := TurnsHarmonic.mate_base (Finset.mem_filter.1 hm).1
    refine cover_false rays hw.le S.flat S.card (R := insert C R) ((Finset.card_insert_le _ _).trans (by omega))
      (fun P hP => (r2 P hP).imp fun t h => ⟨Finset.mem_insert_of_mem h.1, h.2⟩) fun v hv => ⟨C, Finset.mem_insert_self _ _, hC, ?_⟩
    rcases mem v hv with rfl | rfl <;> assumption
  · -- no common base
    have z0 : ∀ {u v : W}, (∀ p ∈ Sh 𝔾, p = u ∨ p = v) → v ∉ cmates 𝔾 u → zz 𝔾 u = 0 := by
      intro u v hp hv
      refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun p (hq : p ∈ cmates 𝔾 u) => ?_)
      rcases hp p (mem_Sh.2 (cmates_adj hq).2) with rfl | rfl
      · exact (cmates_adj hq).1.ne rfl
      · exact hv hq
    have za := z0 mem hm
    have zb := z0 (fun p hp => (mem p hp).symm) fun h => hm (cmates_symm hb' h)
    have le : ∀ v, sz y Z v ≤ sv y v + 80000 := fun v => by unfold sz; split_ifs <;> linarith
    have la := le a
    have lb := le b
    obtain ⟨sa, sa3⟩ := sv_zero S ha' za
    obtain ⟨sb, sb3⟩ := sv_zero S hb' zb
    obtain ⟨A, hA, aA⟩ := base ha
    obtain ⟨B, hB, bB⟩ := base hb
    have hU : Turns.untouched y (bases 𝔾) ≤ 2 := by
      by_contra hcon
      have : ((3 : ℕ) : ℝ) ≤ (Turns.untouched y (bases 𝔾) : ℝ) := by exact_mod_cast (by omega : 3 ≤ Turns.untouched y (bases 𝔾))
      push_cast at this; linarith
    rcases Nat.lt_or_ge (Turns.untouched y (bases 𝔾)) 2 with h2 | h2
    · refine cover_false rays hw.le S.flat S.card (R := insert A (insert B R)) ?_
        (fun P hP => (r2 P hP).imp fun t h => ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h.1), h.2⟩) fun v hv => ?_
      · have := Finset.card_insert_le A (insert B R)
        have := Finset.card_insert_le B R
        omega
      · rcases mem v hv with rfl | rfl
        · exact ⟨A, by simp, hA, aA⟩
        · exact ⟨B, by simp, hB, bB⟩
    · have m : ∀ {u v : W} {C : Finset W}, (∀ p ∈ Sh 𝔾, p = u ∨ p = v) → C ∈ bases 𝔾 → u ∈ C → 3 ≤ mm 𝔾 v := by
        intro u v C hp hC uC
        refine cover_one rays hw.le S.flat S.card (R := insert C R) ((Finset.card_insert_le _ _).trans (by omega))
          (fun P hP => (r2 P hP).imp fun t h => ⟨Finset.mem_insert_of_mem h.1, h.2⟩) fun p hpS hpv => ⟨C, Finset.mem_insert_self _ _, hC, ?_⟩
        rwa [(hp p hpS).resolve_right hpv]
      have := sb3 (m mem hA aA)
      have := sa3 (m (fun p hp => (mem p hp).symm) hB bB)
      have h3 : ((2 : ℕ) : ℝ) ≤ (Turns.untouched y (bases 𝔾) : ℝ) := by exact_mod_cast h2
      push_cast at h3; linarith

/-- `ForcedPair` for more rays is stronger. -/
theorem forcedPair_mono {M N : ℕ} (h : M ≤ N) (hF : PentagonCut.ForcedPair N) : PentagonCut.ForcedPair M :=
  fun V _ x a b hx hc => hF V x a b hx (hc.trans h)

/-- **Ten bases on at most 28 rays do not have three such forced ones.** -/
theorem Deleted.not_28 {e : Fin 3 → E} {z : Fin 3 → W} (D : Deleted y e z) (h23 : TypeCosts.ForcedOneNeeds 23) (hF : PentagonCut.ForcedPair 28)
    (hn : Fintype.card W ≤ 28) : False := by
  rcases Nat.lt_or_ge (Fintype.card W) 28 with h | h
  · exact D.not_27 h23 (forcedPair_mono (by norm_num) hF) (by omega)
  have h2 := D.centres
  have h3 := D.joint_le fun i j hij => D.overlap hF hn hij
  exact two_impossible D.bounded D.forced (fun v hv => forced_zz D.bounded le_rfl D.forced hv) (by omega) (by convert h3)

/-- **055f.** -/
theorem noCubicBase_31 (h23 : TypeCosts.ForcedOneNeeds 23) (hF : PentagonCut.ForcedPair 28) : NoCubicBase 31 := by
  intro V _ x h hn h11 t ht hp
  by_contra hcon
  push Not at hcon
  obtain ⟨W, _, y, e, z, D, hc⟩ := deleted_of_cubic h h11 ht hp fun v hv => by have := hcon v hv; omega
  exact D.not_28 h23 hF (by omega)

end ThreeForced
