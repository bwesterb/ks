import OrdinaryInteriors.Statement
import TwentyFiveExtra.Main

/-!
# The seven lines as data, checked by the kernel
-/

open Classical

namespace HigherCounts

open NoFourfold (Covered Shared through)
open FlatBudget (sharedIn)
open ReflectedRepairs (cm OfType)
open BlockedCandidates (far)

abbrev Bases := List (Finset (Fin 29))

/-- The bases of the line `i` of `flat12`. -/
def line (i : ℕ) : Bases := OrdinaryInteriors.line i

/-- The seven lines of 066h. -/
def seven : List ℕ := [33, 41, 44, 45, 51, 52, 53]

/-- The bases of `L` through `v`. -/
def thr (L : Bases) (v : Fin 29) : Bases := L.filter fun t => decide (v ∈ t)

/-- The centres of the line, in increasing order. -/
def cen (L : Bases) : List (Fin 29) := (List.finRange 29).filter fun v => Nat.beq (thr L v).length 2

/-- The number of other centres in `t`. -/
def dig (L : Bases) (t : Finset (Fin 29)) (v : Fin 29) : ℕ := ((cen L).filter fun u => decide (u ∈ t) && !decide (u = v)).length

/-- The code `10 a + b`, `a ≥ b`, from the numbers in the two bases. -/
def code (L : Bases) (v : Fin 29) : ℕ := match thr L v with
  | [s, t] => 10 * max (dig L s v) (dig L t v) + min (dig L s v) (dig L t v)
  | _ => 0

/-- The number of other centres in the other base. -/
def farL (L : Bases) (t : Finset (Fin 29)) (v : Fin 29) : ℕ := (((thr L v).filter fun s => !decide (s = t)).map fun s => dig L s v).sum

/-- The numbers `farL` of the centres of `t`. -/
def nums (L : Bases) (t : Finset (Fin 29)) : List ℕ := ((cen L).filter fun u => decide (u ∈ t)).map (farL L t)
/-- For each base: the number of its centres, the least and the greatest `farL`. -/
def key (L : Bases) (t : Finset (Fin 29)) : ℕ × ℕ × ℕ :=
  ((nums L t).length, BlockedCandidates.lmin (nums L t), BlockedCandidates.lmax (nums L t))

/-- The number of other centres that share a base with `v`. -/
def zl (L : Bases) (v : Fin 29) : ℕ :=
  ((List.finRange 29).filter fun u => !decide (u = v) && decide (u ∈ cen L) && L.any fun t => decide (v ∈ t) && decide (u ∈ t)).length

/-- `v` lies in a base of three centres. -/
def triL (L : Bases) (v : Fin 29) : Bool := (thr L v).any fun t => (List.finRange 29).all fun u => !decide (u ∈ t) || decide (u ∈ cen L)

/-- What is used about a line. -/
structure Good (L : Bases) : Prop where
  nodup : L.Nodup
  length : L.length = 12
  one_two : ∀ v ∈ List.finRange 29, (thr L v).length = 1 ∨ (thr L v).length = 2
  seven : (cen L).length = 7
  codes : ∀ v ∈ cen L, code L v ∈ [0, 10, 11, 20]
  mates : ∀ v ∈ cen L, zl L v = code L v / 10 + code L v % 10
  triple : ∀ v ∈ cen L, triL L v = decide (code L v / 10 = 2)

theorem good : ∀ i ∈ seven, Good (line i) := by
  have h : ∀ i ∈ seven, (line i).Nodup ∧ (line i).length = 12 ∧ (∀ v ∈ List.finRange 29, (thr (line i) v).length = 1 ∨ (thr (line i) v).length = 2) ∧
      (cen (line i)).length = 7 ∧ (∀ v ∈ cen (line i), code (line i) v ∈ [0, 10, 11, 20]) ∧
      (∀ v ∈ cen (line i), zl (line i) v = code (line i) v / 10 + code (line i) v % 10) ∧
      ∀ v ∈ cen (line i), triL (line i) v = decide (code (line i) v / 10 = 2) := by decide +kernel
  exact fun i hi => ⟨(h i hi).1, (h i hi).2.1, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2.1, (h i hi).2.2.2.2.2.1, (h i hi).2.2.2.2.2.2⟩

section
variable {L : Bases}

theorem mem_thr {v : Fin 29} {t : Finset (Fin 29)} : t ∈ thr L v ↔ t ∈ L ∧ v ∈ t := by simp [thr]
theorem mem_cen {v : Fin 29} : v ∈ cen L ↔ (thr L v).length = 2 := by simp [cen]
theorem cen_nodup : (cen L).Nodup := (List.nodup_finRange 29).filter _

theorem through_eq (v : Fin 29) : through L.toFinset v = (thr L v).toFinset := by
  ext t; simp [through, mem_thr]

theorem mem_through {v : Fin 29} {t : Finset (Fin 29)} : t ∈ through L.toFinset v ↔ t ∈ L ∧ v ∈ t := by simp [through]

variable (D : Good L)
include D

theorem thr_nodup (v : Fin 29) : (thr L v).Nodup := D.nodup.filter _

theorem card_through (v : Fin 29) : (through L.toFinset v).card = (thr L v).length := by
  rw [through_eq]; exact List.toFinset_card_of_nodup (thr_nodup D v)

theorem shared_iff {v : Fin 29} : Shared L.toFinset v ↔ v ∈ cen L := by
  rw [mem_cen]
  have h := D.one_two v (List.mem_finRange v)
  have h2 := card_through D v
  constructor
  · rintro ⟨s, hs, t, ht, st, vs, vt⟩
    have : 1 < (through L.toFinset v).card := Finset.one_lt_card.2 ⟨s, mem_through.2 ⟨by simpa using hs, vs⟩, t, mem_through.2 ⟨by simpa using ht, vt⟩, st⟩
    omega
  · intro h3
    obtain ⟨s, t, st, e⟩ := Finset.card_eq_two.1 (h2.trans h3)
    have hs := mem_through.1 (show s ∈ through L.toFinset v by rw [e]; simp)
    have ht := mem_through.1 (show t ∈ through L.toFinset v by rw [e]; simp)
    exact ⟨s, by simpa using hs.1, t, by simpa using ht.1, st, hs.2, ht.2⟩

theorem flat : FlatBudget.Flat L.toFinset := fun v => by
  have h := D.one_two v (List.mem_finRange v)
  rw [card_through D]; omega

theorem sharedIn_eq (t : Finset (Fin 29)) : sharedIn L.toFinset t = ((cen L).filter fun u => decide (u ∈ t)).toFinset := by
  ext v; simp only [sharedIn, Finset.mem_filter, shared_iff D, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; tauto

theorem cm_eq (t : Finset (Fin 29)) (v : Fin 29) : cm L.toFinset t v = dig L t v := by
  unfold cm dig
  rw [← List.toFinset_card_of_nodup (cen_nodup.filter _), sharedIn_eq D]
  congr 1; ext u
  simp only [Finset.mem_erase, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  tauto

theorem far_eq (t : Finset (Fin 29)) (v : Fin 29) : far L.toFinset t v = farL L t v := by
  unfold far farL
  rw [← List.sum_toFinset _ ((thr_nodup D v).filter _)]
  refine Finset.sum_congr ?_ fun s _ => cm_eq D s v
  ext s; simp only [through_eq, Finset.mem_erase, List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]; tauto

theorem card_sharedIn (t : Finset (Fin 29)) : (sharedIn L.toFinset t).card = (key L t).1 := by
  rw [sharedIn_eq D, List.toFinset_card_of_nodup (cen_nodup.filter _)]; simp [key, nums]

theorem saving_eq (b : Bool) (G : SimpleGraph (Fin 29)) (t : Finset (Fin 29)) : BlockedCandidates.saving b G L.toFinset t =
    BlockedCandidates.tab b (key L t).1 (key L t).2.1 (key L t).2.2 (BlockedCandidates.ones G L.toFinset t) := by
  have hm : ∀ k, k ∈ nums L t ↔ ∃ v ∈ sharedIn L.toFinset t, k = far L.toFinset t v := fun k => by
    rw [sharedIn_eq D]; simp only [nums, List.mem_map, List.mem_toFinset, far_eq D]
    exact ⟨fun ⟨v, h, e⟩ => ⟨v, h, e.symm⟩, fun ⟨v, h, e⟩ => ⟨v, h, e.symm⟩⟩
  unfold BlockedCandidates.saving
  rw [card_sharedIn D]
  congr 1
  · show _ = BlockedCandidates.lmin (nums L t)
    rw [← BlockedCandidates.Lab.lmin_eq]; congr 1; ext k; exact (hm k).symm
  · show _ = BlockedCandidates.lmax (nums L t)
    have h : ∀ (l : List ℕ) k, BlockedCandidates.lmax l ≤ k ↔ ∀ a ∈ l, a ≤ k := fun l k => by
      induction l with
      | nil => simp [BlockedCandidates.lmax]
      | cons a l ih => simp only [BlockedCandidates.lmax, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp] at *; rw [ih]
    refine eq_of_forall_ge_iff fun k => ?_
    rw [h, Finset.sup_le_iff]
    constructor
    · intro g a ha; obtain ⟨v, hv, rfl⟩ := (hm a).1 ha; exact g v hv
    · intro g v hv; exact g _ ((hm _).2 ⟨v, hv, rfl⟩)

/-- The type of a centre. -/
theorem type (v : Fin 29) (h : v ∈ cen L) : OfType L.toFinset v (code L v / 10) (code L v % 10) ∧ code L v % 10 ≤ code L v / 10 := by
  have h2 := mem_cen.1 h
  obtain ⟨s, t, e⟩ := List.length_eq_two.1 h2
  have hn := thr_nodup D v
  rw [e] at hn
  have st : s ≠ t := by simpa using hn
  have th : through L.toFinset v = {s, t} := by rw [through_eq, e]; simp
  have hc : code L v = 10 * max (dig L s v) (dig L t v) + min (dig L s v) (dig L t v) := by unfold code; rw [e]
  have hl := D.codes v h
  have h3 : max (dig L s v) (dig L t v) = code L v / 10 ∧ min (dig L s v) (dig L t v) = code L v % 10 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    omega
  refine ⟨?_, by omega⟩
  rcases le_total (dig L s v) (dig L t v) with g | g
  · rw [max_eq_right g, min_eq_left g] at h3
    exact ⟨t, s, st.symm, by rw [th]; ext u; simp [or_comm], by rw [cm_eq D]; exact h3.1, by rw [cm_eq D]; exact h3.2⟩
  · rw [max_eq_left g, min_eq_right g] at h3
    exact ⟨s, t, st, by rw [th]; ext u; simp, by rw [cm_eq D]; exact h3.1, by rw [cm_eq D]; exact h3.2⟩

theorem sum_shared {A : Type} [AddCommMonoid A] (f : Fin 29 → A) : ∑ v with Shared L.toFinset v, f v = ((cen L).map f).sum := by
  rw [← List.sum_toFinset _ cen_nodup]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v; simp [shared_iff D]

end

end HigherCounts
