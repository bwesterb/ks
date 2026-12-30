import OddCycles.Mean
import OddCycles.Local

/-! # Inequality (2) of 045b -/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace OddCycles

open TwoAverages
open Turns (nx nx_norm nx_zero)
open PatternRule (dir)

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

section
variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx hT

/-- The local bound at one occurrence. -/
lemma occ_bound {A : Finset V} (hA : A ∈ T) {v : V} (hv : v ∈ A) :
    17 * dir.real (Wev x T A v) + 4 * ((partners x T A v).card * h0 - dir.real (Bev x T A v)) ≤ al17 (partners x T A v).card := by
  obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hx hT hA hv
  have hb : b ∈ A := by rw [eA]; simp
  have hc : c ∈ A := by rw [eA]; simp
  let Y := (marks x T A v).image (nx x)
  have cY : Y.card = (marks x T A v).card := Finset.card_image_of_injective _ fun u w h => nx_inj hx (Or.inl h)
  have L := OddCycles.localBound (a := nx x v) (b := nx x b) (c := nx x c) (Y := Y) (m := (partners x T A v).card) fr
    (by rw [cY]; exact marks_le_partners hx hT hA hv)
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      have g := mark_geo hx hT hA hv hy
      exact ⟨nx_norm hx.ne_zero y, g.1, g.2 b hb bv, g.2 c hc cv⟩)
    (fun z hz w hw ne e => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hw
      exact ne (by rw [nx_inj hx (Or.inr e)]))
  have e1 : Wev x T A v = Beaten (nx x v) (nx x b) (nx x c) Y := by
    ext p
    simp only [Wev, Beaten, Set.mem_ofPred_eq, Y, Finset.exists_mem_image]
    rw [← and_assoc]
    refine and_congr_left fun _ => ⟨fun h => ⟨h b hb bv, h c hc cv⟩, fun h w hw ne => ?_⟩
    rw [eA] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact absurd rfl ne
    · exact h.1
    · exact h.2
  have e2 : Bev x T A v = Both (nx x v) (nx x b) (nx x c) Y := by
    ext p
    simp only [Bev, Both, Set.mem_ofPred_eq, Y, Finset.exists_mem_image]
    refine and_congr_right fun _ => and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro ⟨w, hw, ne, h⟩
      rw [eA] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact absurd rfl ne
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨b, hb, bv, h⟩
      · exact ⟨c, hc, cv, h⟩
  rw [e1, e2]; exact L

end

/-- There are at least as many odd cycles as sets of rays on them. -/
lemma rings_le_cycles : (oddRings T).card ≤ (oddCycles T).card := by
  refine (Finset.card_le_card (t := (oddCycles T).image fun C => C.image Prod.snd) fun R hR => ?_).trans Finset.card_image_le
  obtain ⟨-, k, B, v, hB, e⟩ := Finset.mem_filter.1 hR
  have : NeZero k := ⟨by have := hB.one_lt; omega⟩
  let C : Finset (Finset V × V) := Finset.univ.image (fun i => (B i, v i)) ∪ Finset.univ.image fun i => (B i, v (i + 1))
  have mC : ∀ e, e ∈ C ↔ ∃ i, e = (B i, v i) ∨ e = (B i, v (i + 1)) := fun e => by
    simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, exists_or, eq_comm]
  refine Finset.mem_image.2 ⟨C, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun e he => ?_, k, B, v, hB, mC⟩, ?_⟩
  · rw [Finset.mem_product, Finset.mem_biUnion]
    obtain ⟨i, rfl | rfl⟩ := (mC e).1 he
    · exact ⟨hB.mem i, B i, hB.mem i, hB.left i⟩
    · exact ⟨hB.mem i, B i, hB.mem i, hB.right i⟩
  · ext u
    rw [e, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨i, rfl | rfl⟩ := (mC e).1 he
      · exact ⟨i, rfl⟩
      · exact ⟨i + 1, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(B i, v i), (mC _).2 ⟨i, Or.inl rfl⟩, rfl⟩

end

theorem cycleInequalitySharper : CycleInequalitySharper := by
  intro V x T hx hT unc
  have a := first hx hT unc
  have b := second hx hT unc
  simp only [Finset.sum_sub_distrib] at b
  have c : ∑ A ∈ T, ∑ v ∈ A, (17 * dir.real (Wev x T A v) + 4 * ((partners x T A v).card * h0 - dir.real (Bev x T A v))) ≤
      ∑ A ∈ T, ∑ v ∈ A, al17 (partners x T A v).card :=
    Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun v hv => occ_bound hx hT hA hv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at c
  have d : ∑ A ∈ T, ∑ v ∈ A, al17 (partners x T A v).card =
      ∑ A ∈ T, ∑ v ∈ A, (25 * 14545 / 10 ^ 6 * ((partners x T A v).card : ℝ) - 25 * 254 / 10 ^ 6 * ((partners x T A v).card - 2 : ℕ)) := by
    refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun v hv => ?_
    unfold al17
    rcases le_total 2 (partners x T A v).card with h | h
    · rw [min_eq_left h, Nat.cast_sub h]; push_cast; ring
    · rw [min_eq_right h, Nat.sub_eq_zero_of_le h]; push_cast; ring
  have s := sum_partners hx hT
  have s : ∑ A ∈ T, ∑ v ∈ A, ((partners x T A v).card : ℝ) = 2 * numContacts x T := by exact_mod_cast s
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, s] at d
  rw [d] at c
  have r : (heavy x T : ℝ) = ∑ A ∈ T, ∑ v ∈ A, (((partners x T A v).card - 2 : ℕ) : ℝ) := by unfold heavy; push_cast; rfl
  rw [← r] at c
  have o0 : (0:ℝ) ≤ (oddRings T).card := Nat.cast_nonneg _
  have o := mul_le_mul_of_nonneg_right (show 1 - √DD ≤ 2 * 0.014509 by linarith [share_num.1]) o0
  have : (1000000:ℝ) + 254 * heavy x T ≤ 29090 * numContacts x T + 4643 * (oddRings T).card := by
    norm_num at o c ⊢
    linarith
  exact_mod_cast this

theorem cycleInequality : CycleInequality := fun x T hx hT unc => by
  have := cycleInequalitySharper x T hx hT unc
  have := rings_le_cycles (T := T)
  omega

theorem fewCycles : FewCycles := fun x T hx hT unc => by
  have := cycleInequality x T hx hT unc
  constructor <;> intro h <;> omega

/-- The form used below. -/
theorem of_rings {V : Type} {x : V → E} {T : Finset (Finset V)} (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (unc : GraphUncolourable (orthGraph x) T) (h : (oddRings T).card ≤ 2) : 35 ≤ numContacts x T := by
  have := cycleInequalitySharper x T hx hT unc; omega

theorem diameter' : Diameter := by
  intro k x h p hp q hq np nq
  have := diameter h.odd h.unit h.orth hp hq
  rw [np, nq] at this
  have e : (2 * √2 / 3 : ℝ) ^ 2 = 8 / 9 := DD_sq
  rw [← sq_abs ⟪p, q⟫_ℝ] at this
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by linarith)

theorem shareBoundSharper : ShareBoundSharper := fun _ _ h => share_le h.odd h.unit h.orth

theorem shareBound : ShareBound := fun k x h => (shareBoundSharper k x h).trans (share_num.1.trans share_num.2).le

end OddCycles
