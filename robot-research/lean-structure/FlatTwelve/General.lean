import FlatTwelve.Main

/-!
# More general forms (math-model 056af and 056ag)

`form_of` and `no_star` (`Frame.lean`, `Main.lean`) already hold for 29 and 30 rays, any number `H ≥ 1` of ordinary mates and any `b`.  Here: the argument of 056ag for both orders.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open TwoHighStars (sharedMates)

namespace FlatTwelve

variable {V : Type} [Fintype V] {x : V → E}

/-- **29 or 30 rays**: if the searches with one or two ordinary mates and `b = 2, 3` leave nothing (at 29 rays only two mates are needed), no ray is in three bases, and
exactly `36 - N` rays are in two. -/
theorem flat_general (A : Earlier) (h : Twelve x) (h29 : 29 ≤ Fintype.card V)
    (Q : ∀ H b, H = 2 ∨ H = 1 ∧ Fintype.card V = 30 → b = 2 ∨ b = 3 → NoForm (Fintype.card V) H b 15) :
    (∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2) ∧
      (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card + Fintype.card V = 36 := by
  have two : ∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2 := fun o => by
    have a1 := h.one_le o
    have a3 := h.le_three o
    by_contra n
    have h3 : mul (orthGraph x) o = 3 := by omega
    have S := star_of A.one_high A.no32 h h29 h3 fun t ht ot y yt z zt my mz => by_contra fun n => A.no322 x h h29 t ht o ot y yt z zt n h3 my mz
    have N := NineTransfer.Nine.of S.ks (r := 3) S.twelve.twelve S.three fun v h => S.others v h.1
    have a := active_star S
    have q := (NineTransfer.at_most_three N A.nine A.external (contexts_le A.six S)).1
    have H3 := wings_le S
    have b := load_le A.six S
    have c := load_star S
    have d := S.high
    have e := h.order
    generalize sharedMates (orthGraph x) o = H at *
    by_cases k : H = 3
    · subst k; exact ThreeWings.no_star A.interiors A.eight A.wings (by norm_num) S
    · exact no_star A.interiors A.eight A.six (Q H _ (by omega) (by omega)) (by omega) rfl rfl S
  refine ⟨two, ?_⟩
  have a := ThreeWings.sum_mul (orthGraph x)
  have b : ∑ v, mul (orthGraph x) v = Fintype.card V + (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card := by
    rw [Finset.card_filter, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rcases two v with h | h <;> simp [h]
  rw [h.twelve] at a
  omega

end FlatTwelve
