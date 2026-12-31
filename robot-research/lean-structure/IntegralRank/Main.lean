import IntegralRank.Profile
import IntegralRank.Binary

/-!
# The integral rank through 31 rays (057zzax)

READ THIS.  With the results of the searches as hypotheses (`Searches`): `oddRank`: over every odd prime the rank is the real rank; `oneFactor`: all invariant factors are 1, except one 2 for the dodecahedron.
With `FullBinary` (057zzaq) and `oddRank`: `integerValues`: an uncolourable list has an integer right inverse.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used)
open ModularRank

namespace IntegralRank

/-- **Odd primes.** -/
theorem oddRank (h : Searches) : OddRank := fun V _ x T n31 hx hT p hp p2 => by
  have eq := equalAbs h.eighteen h.fourfold h.twenties
  by_cases p3 : p = 3
  · subst p3; exact ternaryRank eq h.ternary V x T hx hT n31
  have p5 : 5 ≤ p := by
    have := hp.out.two_le
    by_contra k
    obtain rfl : p = 4 := by omega
    exact absurd hp.out (by norm_num)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, sub, i, e⟩ := exists_basis (ZMod p) T
    rw [← e]; exact card_le_rank sub i.real
  · obtain ⟨S, sub, i, e⟩ := exists_basis ℝ T
    rw [← e]; refine card_le_rank sub ?_
    by_contra dep
    obtain ⟨R, sub', ne, c, c0, hc⟩ := reduce dep
    have hR : Bases x R := fun t ht => hT t (sub (sub' ht))
    have n := (card_le_card (used_mono (sub'.trans sub))).trans n31
    exact h.odd V x R p c hp.out p5 hx hR n ne (i.mono sub') c0 hc (profile eq hp.out p5 hx hR n ne (i.mono sub') c0 hc)

/-- **The invariant factors.** -/
theorem oneFactor (h : Searches) : OneFactor := fun V _ _ x T n hx hT m S => by
  refine ⟨fun d => (dodecahedralFactor V T d m S).2, fun d i => units S (fun p hp => ?_) i⟩
  by_cases p2 : p = 2
  · subst p2; exact (binaryRank h.eighteen h.fourfold h.twenties V x T n hx hT).2 d
  · exact oddRank h V x T ((card_le_univ _).trans n) hx hT p p2

/-- **Integer values.** -/
theorem integerValues (h : Searches) (full : FullBinary) : IntegerValues := fun V _ _ x T n hx hT un => by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have i2 := full V x T n hx hT un
  obtain ⟨m, ⟨S⟩⟩ := exists_smith T
  obtain ⟨B, hB⟩ := right_of_units S (units S fun p hp => by
    by_cases p2 : p = 2
    · subst p2; rw [rank_full _ i2, rank_full _ i2.real]
    · exact oddRank h V x T ((card_le_univ _).trans n) hx hT p p2) i2.real
  refine ⟨⟨B, hB⟩, fun g => ⟨fun v => ∑ t ∈ T, B v t * g t, fun s hs => ?_⟩⟩
  rw [sum_comm, sum_congr rfl fun t ht => by rw [← sum_mul, hB s hs t ht], sum_eq_single s (fun t _ ts => by rw [ite_eq_right ts.symm, zero_mul]) fun k => absurd hs k, ite_eq_left rfl, one_mul]

end IntegralRank
