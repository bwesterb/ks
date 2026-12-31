import SignedWinners.Sphere
import ThreeForced.Main
import LowOverlap.Main

/-!
# 057l, section 3: the count at ten bases on at least 29 rays

`contacts_ge`: at least 8 pairs of the ten bases have neither a common ray nor a right angle if no ray is in two bases, at least 6 if one ray is.
`count`: what inequality (3) of 055d (`ThreeForced.count_main`) leaves at none or one centre.  `not_29`: the contradiction.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace SignedWinners

open ThreeForced
open EndPrices
open EndpointCaps (Sh mem_Sh)
open SharedWinner (basesAt)
open Turns (untouched)
open StarBases (un norm_un)
open TwoMoreLines (ContactBound)
open LowOverlap (word word_ge)

variable {W : Type} [Fintype W] {y : W → E}

local notation "𝔾" => orthGraph y
local notation "𝔹" => bases (orthGraph y)

/-- The ordered pairs counted by `word` are at most twice the unordered ones. -/
theorem word_le : (word y).card ≤ 2 * untouched y 𝔹 := by
  set P := ((𝔹).powersetCard 2).filter fun P => ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪y b, y c⟫_ℝ ≠ 0 with hP
  have maps : ∀ p ∈ word y, ({p.1, p.2} : Finset (Finset W)) ∈ P := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨h4, h5, h6⟩ := Finset.mem_offDiag.1 h1
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair h6⟩, ?_⟩
    · intro A hA; rcases Finset.mem_insert.1 hA with rfl | hA
      · exact h4
      · rw [Finset.mem_singleton.1 hA]; exact h5
    · intro B hB C hC hBC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB hC
      rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
      · exact absurd rfl hBC
      · exact ⟨h2, h3⟩
      · exact ⟨h2.symm, fun b hb c hc => by rw [real_inner_comm]; exact h3 c hc b hb⟩
      · exact absurd rfl hBC
  have e : untouched y 𝔹 = P.card := by unfold untouched; congr
  rw [e, Finset.card_eq_sum_card_fiberwise maps, mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun S hS => ?_
  obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1).2
  have : ((word y).filter fun p => ({p.1, p.2} : Finset (Finset W)) = {A, B}) ⊆ {(A, B), (B, A)} := by
    rintro ⟨p, q⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    have hne := (Finset.mem_offDiag.1 (Finset.mem_filter.1 h1).1).2.2
    have hp : p ∈ ({A, B} : Finset (Finset W)) := by rw [← h2]; simp
    have hq : q ∈ ({A, B} : Finset (Finset W)) := by rw [← h2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq ⊢
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [absurd rfl hne, Or.inl rfl, Or.inr rfl, absurd rfl hne]
  exact (Finset.card_le_card this).trans Finset.card_le_two

/-- **The missing contacts** (057i): at least 8 without a centre, at least 6 with one. -/
theorem contacts_ge (S : Bounded y 10) (H9 : ContactBound 9 30) (H10 : ContactBound 10 37) :
    ((Sh 𝔾).card = 0 → 8 ≤ untouched y 𝔹) ∧ ((Sh 𝔾).card = 1 → 6 ≤ untouched y 𝔹) := by
  have wl := word_le (y := y)
  have dj : ∀ {s t : Finset W}, s ∈ 𝔹 → t ∈ 𝔹 → s ≠ t → (∀ v, v ∈ s → v ∈ t → ¬IsShared 𝔾 v) → Disjoint s t := fun hs ht hst h =>
    Finset.disjoint_left.2 fun v h1 h2 => h v h1 h2 (TurnsHarmonic.shared_of_two hs ht hst h1 h2)
  -- no external triangle: it would be a base with two centres
  have ext : (Sh 𝔾).card ≤ 1 → ∀ {s t : Finset W}, s ∈ 𝔹 → t ∈ 𝔹 → Disjoint s t → ∀ {a b c : W}, a ∈ s → b ∈ t →
      ¬((𝔾).Adj a b ∧ (𝔾).Adj a c ∧ (𝔾).Adj b c) := by
    intro hw s t hs ht d a b c ha hb h
    have m : ({a, b, c} : Finset W) ∈ 𝔹 := mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 h)
    have d := Finset.disjoint_left.1 d
    have h1 : IsShared 𝔾 a := TurnsHarmonic.shared_of_two hs m (fun e => d (a := b) (by rw [e]; simp) hb) ha (by simp)
    have h2 : IsShared 𝔾 b := TurnsHarmonic.shared_of_two ht m (fun e => d ha (by rw [e]; simp)) hb (by simp)
    exact h.1.ne (Finset.card_le_one.1 hw a (mem_Sh.2 h1) b (mem_Sh.2 h2))
  constructor
  · intro hw
    have none : ∀ v, ¬IsShared 𝔾 v := fun v hv => by
      have := Finset.card_eq_zero.1 hw; have hm := mem_Sh.2 hv; rw [this] at hm; exact absurd hm (Finset.notMem_empty _)
    have d : ∀ s ∈ 𝔹, ∀ t ∈ 𝔹, s ≠ t → Disjoint s t := fun s hs t ht hst => dj hs ht hst fun v _ _ => none v
    have := word_ge S.rays (R := 𝔹) subset_rfl d (fun s hs t ht r _ hst _ _ a ha b hb c _ k => ext (by omega) hs ht (d s hs t ht hst) ha hb k)
      (N := 37) (by rw [S.card]; exact H10)
    rw [S.card] at this; omega
  · intro hw
    obtain ⟨w, hw'⟩ := Finset.card_eq_one.1 hw
    have mw : w ∈ Sh 𝔾 := by rw [hw']; simp
    have un : ∀ v, IsShared 𝔾 v → v = w := fun v hv => by have := mem_Sh.2 hv; rw [hw'] at this; simpa using this
    have two : (basesAt 𝔹 w).card = 2 := by
      have h1 := S.flat w; have h2 := mem_Sh.1 mw
      unfold numBases at h1; unfold IsShared SharedWinner.Shared at h2; omega
    obtain ⟨t₀, h0⟩ : ∃ t, t ∈ basesAt 𝔹 w := Finset.card_pos.1 (by omega)
    have h0' := mem_basesAt.1 h0
    have cR : ((𝔹).erase t₀).card = 9 := by rw [Finset.card_erase_of_mem h0'.1, S.card]
    have d : ∀ s ∈ (𝔹).erase t₀, ∀ t ∈ (𝔹).erase t₀, s ≠ t → Disjoint s t := fun s hs t ht hst => by
      obtain ⟨s0, s1⟩ := Finset.mem_erase.1 hs
      obtain ⟨t0, t1⟩ := Finset.mem_erase.1 ht
      refine dj s1 t1 hst fun v v1 v2 hv => ?_
      obtain rfl := un v hv
      have : ({s, t, t₀} : Finset (Finset W)) ⊆ basesAt 𝔹 v := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        exacts [mem_basesAt.2 ⟨s1, v1⟩, mem_basesAt.2 ⟨t1, v2⟩, h0]
      have := Finset.card_le_card this
      rw [Finset.card_eq_three.2 ⟨s, t, t₀, hst, s0, t0, rfl⟩, two] at this; omega
    have := word_ge S.rays (R := (𝔹).erase t₀) (Finset.erase_subset _ _) d (fun s hs t ht r _ hst _ _ a ha b hb c _ k =>
      ext hw.le (Finset.mem_of_mem_erase hs) (Finset.mem_of_mem_erase ht) (d s hs t ht hst) ha hb k) (N := 30) (by rw [cR]; exact H9)
    rw [cR] at this; omega

/-- **The count of 055d at none or one centre**: a lower bound for the probability `J` that all forced ones win a base. -/
theorem count {Z : Set W} (S : Bounded y 10) (hG : ForcedSet 𝔾 𝔹 Z) :
    ((Sh 𝔾).card = 0 → 73990 * (untouched y 𝔹 : ℝ) - 98150 ≤ 10 ^ 7 * PatternRule.dir.real (AllWin 𝔹 y Z)) ∧
    ((Sh 𝔾).card = 1 → 73990 * (untouched y 𝔹 : ℝ) + 204690 ≤ 10 ^ 7 * PatternRule.dir.real (AllWin 𝔹 y Z)) := by
  have hn := (counts S.flat).2
  rw [S.card] at hn
  have hs : numShared 𝔾 = (Sh 𝔾).card := rfl
  constructor
  · intro hw
    have h := count_main S hG privateTable rfl hw (by norm_num)
    rw [show numPrivate 𝔾 = 30 by omega, Finset.card_eq_zero.1 hw, Finset.sum_empty, show ((10 : ℕ).choose 2 : ℝ) = 45 by norm_num [Nat.choose]] at h
    push_cast at h; linarith
  · intro hw
    have h := count_main S hG privateTable rfl hw (by norm_num)
    obtain ⟨w, hw'⟩ := Finset.card_eq_one.1 hw
    have mw : IsShared 𝔾 w := mem_Sh.1 (by rw [hw']; simp)
    have z0 : zz 𝔾 w = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hs => ?_)
      have h1 := mem_Sh.2 hs
      rw [hw', Finset.mem_singleton] at h1
      subst h1
      exact (TurnsHarmonic.mate_base hu).1 rfl
    have sv := (sv_zero S mw z0).1
    rw [show numPrivate 𝔾 = 28 by omega, hw', Finset.sum_singleton, show ((10 : ℕ).choose 2 : ℝ) = 45 by norm_num [Nat.choose]] at h
    push_cast at h; linarith

/-! ### The joint event -/

/-- The bases of a ray of a family, as frames. -/
theorem wins_as (S : Bounded y 10) (v : W) : ∃ B : {t // t ∈ basesAt 𝔹 v} → E × E, Bases (un (y v)) B ∧
    {p | ∃ t ∈ 𝔹, SharedWinner.Wins y p t v} ⊆ Wins (un (y v)) B := by
  have hy := S.rays
  have fr : ∀ k : {t // t ∈ basesAt 𝔹 v}, ∃ B : E × E, Polygon.Frame (un (y v)) B.1 B.2 ∧
      ∀ p, SharedWinner.Wins y p k.1 v → ⟪p, B.1⟫_ℝ ^ 2 < ⟪p, un (y v)⟫_ℝ ^ 2 ∧ ⟪p, B.2⟫_ℝ ^ 2 < ⟪p, un (y v)⟫_ℝ ^ 2 := by
    rintro ⟨t, h⟩
    obtain ⟨ht, hv⟩ := mem_basesAt.1 h
    obtain ⟨a, b, h1, h2, h3, e⟩ := tri_mem (mem_bases.1 ht) hv
    refine ⟨(un (y a), un (y b)), ⟨norm_un (hy.ne_zero _), norm_un (hy.ne_zero _), norm_un (hy.ne_zero _), un_inner h1.2, un_inner h2.2, un_inner h3.2⟩, ?_⟩
    rintro p ⟨-, hw⟩
    have h4 := hw a (show a ∈ t by rw [e]; simp) h1.1.symm
    have h5 := hw b (show b ∈ t by rw [e]; simp) h2.1.symm
    rw [SharedWinner.share_un p (hy.ne_zero _), SharedWinner.share_un p (hy.ne_zero _)] at h4 h5
    exact ⟨h4, h5⟩
  choose B hB hB' using fr
  exact ⟨B, hB, fun p ⟨t, ht, hw⟩ => ⟨⟨t, mem_basesAt.2 ⟨ht, hw.1⟩⟩, hB' _ p hw⟩⟩

/-- **(3) of 057l for the ten bases**, any number of centres. -/
theorem joint_le {e : Fin 3 → E} {z : Fin 3 → W} (D : Deleted y e z) (ho : ∀ i j, i ≠ j → 1 / 3 < |⟪un (y (z i)), un (y (z j))⟫_ℝ|) :
    10 ^ 7 * PatternRule.dir.real (AllWin 𝔹 y (Set.range z)) ≤ 466572 + 39710 * ((Sh 𝔾).card : ℝ) := by
  have S := D.bounded
  choose B hB hs using fun i => wins_as S (z i)
  have cd : ∀ i, Fintype.card {t // t ∈ basesAt 𝔹 (z i)} = numBases 𝔾 (z i) := fun i => by rw [Fintype.card_coe]; rfl
  have T := threeWinners e (fun i => un (y (z i))) (fun i => {t // t ∈ basesAt 𝔹 (z i)}) B D.frame (fun i => norm_un (S.rays.ne_zero _))
    (fun i => by unfold un; rw [real_inner_smul_left, D.orth i, mul_zero]) ho hB (fun i => by rw [cd]; exact S.flat (z i))
  have m := measureReal_mono (μ := PatternRule.dir) (show AllWin 𝔹 y (Set.range z) ⊆ {p | ∀ i, p ∈ Wins (un (y (z i))) (B i)} from
    fun p hp i => hs i (hp _ ⟨i, rfl⟩)) (measure_ne_top _ _)
  have c : (Finset.univ.filter fun i => Fintype.card {t // t ∈ basesAt 𝔹 (z i)} = 2).card ≤ (Sh 𝔾).card :=
    Finset.card_le_card_of_injOn z (fun i hi => by
      have h2 := (Finset.mem_filter.1 hi).2
      rw [cd] at h2
      exact mem_Sh.2 (show 2 ≤ (basesAt 𝔹 (z i)).card from h2.ge)) D.inj.injOn
  have c' : ((Finset.univ.filter fun i => Fintype.card {t // t ∈ basesAt 𝔹 (z i)} = 2).card : ℝ) ≤ (Sh 𝔾).card := by exact_mod_cast c
  have T' : 10 ^ 7 * PatternRule.dir.real {p | ∀ i, p ∈ Wins (un (y (z i))) (B i)} ≤ 466572 + 39710 * ((Sh 𝔾).card : ℝ) :=
    T.trans (by gcongr)
  linarith

/-- **Section 3**: at least 29 rays are impossible, once the overlaps are more than 1/3. -/
theorem not_29 {e : Fin 3 → E} {z : Fin 3 → W} (D : Deleted y e z) (ho : ∀ i j, i ≠ j → 1 / 3 < |⟪un (y (z i)), un (y (z j))⟫_ℝ|)
    (H9 : ContactBound 9 30) (H10 : ContactBound 10 37) (hn : 29 ≤ Fintype.card W) : False := by
  have h1 := D.centres
  have J := joint_le D ho
  have U := contacts_ge D.bounded H9 H10
  have C := count D.bounded D.forced
  rcases (by omega : (Sh 𝔾).card = 0 ∨ (Sh 𝔾).card = 1) with h | h
  · have u : (8 : ℝ) ≤ untouched y 𝔹 := by exact_mod_cast U.1 h
    have c := C.1 h
    rw [h] at J; push_cast at J; linarith
  · have u : (6 : ℝ) ≤ untouched y 𝔹 := by exact_mod_cast U.2 h
    have c := C.2 h
    rw [h] at J; push_cast at J; linarith

end SignedWinners
