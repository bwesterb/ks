import SharpContacts.Main
import ForcedConway.Colour
import ForcedConway.Kochen

/-!
# 31 pairs of bases in contact force Conway and Kochen: main theorems (056bp42)

READ THIS.
* `main_formula`: the formula for `J`, without hypotheses.
* `main_lists`: the lists of nine and ten bases of Conway and Kochen, without hypotheses.
* `main_forced`: the theorem, and `main_table`: the table, from `Inputs`.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace ForcedConway

open Exchange.Examples

/-- **What is assumed**: the bounds 25 and 31 of 056bp40 on eight and nine bases, the bound `E ≤ 30` of 056bp39, the searches of 056bp41 and 056bp42, and 049q. -/
structure Inputs : Prop where
  eight : SharpContacts.AtMost 31 8 25
  nine : SharpContacts.AtMost 31 9 31
  thirty : ExtremeEights.NineThirty 31
  repeated : Repeated
  extensions : Extensions
  nineteen : NineteenFixed

theorem main_formula : Formula := formula

/-- **Section 2, the lists of Conway and Kochen.** -/
theorem main_lists {V : Type} {x : V → E} (r : RealRays x) {σ : V ≃ Fin 31} (h : IsCKBy x σ) : KochenLists x σ := lists_of_isCK r h

/-- The place of each of the nineteen positions in the graph `ckIndex`. -/
def place : Fin 19 → ℕ := ![22, 18, 23, 21, 8, 11, 7, 20, 24, 19, 13, 12, 9, 16, 14, 17, 15, 10, 3]

/-- **The graph `ckIndex` contains the nineteen positions of 049q.** -/
theorem placed : size ⟨ckIndex, by decide⟩ = 25 ∧ (∀ i, place i < 25) ∧ Function.Injective place ∧
    ∀ i j, dot (z (labels i)) (z (labels j)) = 0 → ((graph ⟨ckIndex, by decide⟩).getD (place i) 0).testBit (place j) = true := by decide +kernel

section
variable {V : Type} [Fintype V] {x : V → E}

/-- **Nine bases with 31 pairs.** -/
theorem nine_forced (I : Inputs) (ks : IsKS x) (c : Fintype.card V ≤ 31) {e : Fin 9 → Fin 3 → V} (b : Bases x e) (J : (touching x e).card = 31) : IsCK x := by
  obtain ⟨m, q, g, -⟩ := I.repeated V x e b J ((I.thirty V x ks c e b).trans_lt (by norm_num)) fun k => I.eight V x ks c _ (b.sub (Fin.succAbove_right_injective (p := k)))
  by_cases hm : m.val = ckIndex
  · obtain rfl : m = ⟨ckIndex, by decide⟩ := Fin.ext hm
    obtain ⟨s, lt, inj, ang⟩ := placed
    refine I.nineteen V x ks c (fun i => q ⟨place i, by rw [s]; exact lt i⟩) (fun i j k => inj (congrArg Fin.val (g.inj k))) fun i j k => ?_
    exact (g.angle _ _).2 (ang i j k)
  · exact (no_graph I.extensions ks c hm g).elim

/-- **Ten bases with 38 pairs**: some nine of them have 31. -/
theorem ten_forced (I : Inputs) (ks : IsKS x) (c : Fintype.card V ≤ 31) {e : Fin 10 → Fin 3 → V} (b : Bases x e) (J : (touching x e).card = 38) : IsCK x := by
  by_contra no
  have a := SharpContacts.average (x := x) (e := e) (c := 30) fun k => by
    have b' := b.sub (Fin.succAbove_right_injective (p := k))
    have := I.nine V x ks c _ b'
    by_contra lt
    exact no (nine_forced I ks c b' (by omega))
  omega
end

/-- **056bp42, the theorem.** -/
theorem main_forced (I : Inputs) : Forced := fun V _ x ks c h => by
  rcases h with ⟨e, b, J⟩ | ⟨e, b, J⟩
  exacts [nine_forced I ks c b J, ten_forced I ks c b J]

/-- One base more, for the systems other than Conway and Kochen's. -/
theorem step_other {T J J' : ℕ} (B : AtMostOther (T + 1) J) (h : (T + 2) * J < T * (J' + 1)) : AtMostOther (T + 2) J' := fun V _ x ks c no e hb => by
  have a := SharpContacts.average (x := x) (e := e) fun k => B V x ks c no _ (hb.sub (Fin.succAbove_right_injective (p := k)))
  by_contra lt
  have : T * (J' + 1) ≤ T * (touching x e).card := Nat.mul_le_mul_left _ (by omega)
  have e1 : T + 1 - 1 = T := rfl
  rw [e1] at a
  exact absurd (this.trans a) (by rw [show T + 1 + 1 = T + 2 from rfl]; omega)

/-- In Conway and Kochen's system two lists of ten with 38 pairs are the same bases: **at most one deletion from eleven leaves 38.** -/
theorem eleven_ck {V : Type} {x : V → E} (r : RealRays x) (h : IsCK x) {e : Fin 11 → Fin 3 → V} (b : Bases x e) : (touching x e).card ≤ 45 := by
  obtain ⟨σ, hσ⟩ := h
  have K := (main_lists r hσ).2.1
  have le : ∀ k : Fin 11, (touching x fun i => e (k.succAbove i)).card ≤ 38 := fun k => (K _ (b.sub (Fin.succAbove_right_injective (p := k)))).1
  have one : (univ.filter fun k : Fin 11 => (touching x fun i => e (k.succAbove i)).card = 38).card ≤ 1 := by
    rw [card_le_one]
    intro k hk l hl
    by_contra kl
    have s := ((K _ (b.sub (Fin.succAbove_right_injective (p := k)))).2 (mem_filter.1 hk).2).1.trans ((K _ (b.sub (Fin.succAbove_right_injective (p := l)))).2 (mem_filter.1 hl).2).1.symm
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm kl)
    have m : StrongLinks.setOf e l ∈ baseSet fun i => e (k.succAbove i) := mem_image.2 ⟨i, mem_univ _, by rw [← hi]; rfl⟩
    rw [s] at m
    obtain ⟨j, -, hj⟩ := mem_image.1 m
    exact Fin.succAbove_ne l j (b.different hj)
  have sum : ∑ k : Fin 11, (touching x fun i => e (k.succAbove i)).card = 9 * (touching x e).card := SharpContacts.sum_without (x := x) (e := e)
  have : ∑ k : Fin 11, (touching x fun i => e (k.succAbove i)).card ≤ ∑ k : Fin 11, (37 + if (touching x fun i => e (k.succAbove i)).card = 38 then 1 else 0) := sum_le_sum fun k _ => by
    have := le k; split_ifs <;> omega
  rw [sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-- A system on at most 30 rays is not Conway and Kochen's. -/
theorem not_ck {V : Type} [Fintype V] {x : V → E} (c : Fintype.card V ≤ 30) : ¬IsCK x := fun ⟨σ, _⟩ => by
  have := Fintype.card_congr σ; rw [Fintype.card_fin] at this; omega

theorem at_thirty {T J : ℕ} (h : AtMostOther T J) : SharpContacts.AtMost 30 T J := fun V _ x ks c => h V x ks (by omega) (not_ck c)

/-- **The table of section 1.** -/
theorem main_table (I : Inputs) : Table := by
  have o9 : AtMostOther 9 30 := fun V _ x ks c no e b => by
    have := I.nine V x ks c e b
    by_contra lt; exact no (nine_forced I ks c b (by omega))
  have o10 : AtMostOther 10 37 := step_other (T := 8) o9 (by norm_num)
  have o11 : AtMostOther 11 45 := step_other (T := 9) o10 (by norm_num)
  have o12 : AtMostOther 12 54 := step_other (T := 10) o11 (by norm_num)
  have a11 : SharpContacts.AtMost 31 11 45 := fun V _ x ks c e b => by
    by_cases k : IsCK x
    exacts [eleven_ck ⟨ks.ne_zero, ks.not_parallel⟩ k b, o11 V x ks c k e b]
  exact ⟨⟨I.nine, SharpContacts.ten I.nine, a11, SharpContacts.step (T := 10) a11 (by norm_num)⟩, ⟨o9, o10, o11, o12⟩, at_thirty o9, at_thirty o10, at_thirty o11, at_thirty o12⟩

end ForcedConway
