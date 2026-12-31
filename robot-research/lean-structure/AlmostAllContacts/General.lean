import AlmostAllContacts.Main

/-!
# More bases

`density`: a bound for `k` bases gives the same proportion of all pairs for more bases.  `Full.lean` uses it with the bound for
eight bases: at most 25/28 of the pairs of disjoint bases without an external triangle are in contact.
-/

open TwoMoreLines (DisjointBases contacts ContactBound)

namespace AlmostAllContacts

/-- **The proportion of contacts does not grow.** -/
theorem density {k N : ℕ} (hk : 2 ≤ k) (h : ContactBound k N) {n : ℕ} (hn : k ≤ n) (e : Fin n → Fin 3 → TriangleRules.E) (he : DisjointBases e) :
    k * (k - 1) * contacts e ≤ n * (n - 1) * N := by
  induction n, hn using Nat.le_induction with
  | base => exact Nat.mul_le_mul_left _ (h e he)
  | succ n hn ih =>
    set K := k * (k - 1) with hK
    have hK0 : 0 < K := Nat.mul_pos (by omega) (by omega)
    have h1 := drop_sum (N := n * (n - 1) * N / K) he fun v => by
      rw [Nat.le_div_iff_mul_le hK0, mul_comm]
      exact ih _ (sub_family he v.succAbove Fin.succAbove_right_injective)
    have h2 := Nat.div_mul_le_self (n * (n - 1) * N) K
    have h3 : (n - 1) * (K * contacts e) ≤ (n - 1) * ((n + 1) * n * N) := by
      calc (n - 1) * (K * contacts e) = (n - 1) * contacts e * K := by ring
        _ ≤ (n + 1) * (n * (n - 1) * N / K) * K := Nat.mul_le_mul_right _ h1
        _ = (n + 1) * (n * (n - 1) * N / K * K) := by ring
        _ ≤ (n + 1) * (n * (n - 1) * N) := Nat.mul_le_mul_left _ h2
        _ = (n - 1) * ((n + 1) * n * N) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)

end AlmostAllContacts
