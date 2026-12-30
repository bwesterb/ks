import SinksCandidates.Table

/-!
# More rows of the table (not in the text)

The proof of 046b with other numbers of rays `n` and bases `T`, for `8 ≤ 3T - n ≤ 13`.
-/

namespace SinksCandidates

open Classical TriangleRules
open FlatBudget
open ReflectedRepairs (priv ex)

set_option maxHeartbeats 8000000 in
lemma arith' {a b c e₃ i L o B w p B₀ : ℕ} (h : 10 ^ 7 + 116381 * p ≤ 416070 * B + 299300 * (b + 3 * c) + 65092 * L + 26177 * o)
    (h2 : 2 * w = a + 2 * b + 3 * c) (l1 : L ≤ a + b) (l2 : 2 * L + 6 * c ≤ 2 * w + 2 * e₃ + a) (l3 : w ≤ i + a) (c3 : c ≤ 9 → e₃ ≤ cap c)
    (c23 : b + c ≤ 9 → i ≤ cap (b + c)) (o1 : w ≤ 10 → o ≤ 2) (o2 : o ≤ 8)
    (row : (w = 13 ∧ p = 13 ∧ B₀ = 12) ∨ (w = 12 ∧ p = 15 ∧ B₀ = 14) ∨ (w = 11 ∧ p = 17 ∧ B₀ = 16) ∨ (w = 8 ∧ p = 20 ∧ B₀ = 22) ∨
      (w = 8 ∧ p = 23 ∧ B₀ = 22) ∨ (w = 11 ∧ p = 20 ∧ B₀ = 17) ∨ (w = 10 ∧ p = 22 ∧ B₀ = 19) ∨ (w = 13 ∧ p = 19 ∧ B₀ = 13)) : B₀ ≤ B := by
  by_contra hc
  have c9 : c ≤ 8 := by omega
  have b9 : b ≤ 13 := by omega
  rcases row with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    interval_cases c <;> interval_cases b <;> simp only [cap, Nat.reduceAdd, Nat.reduceLeDiff, forall_const, false_implies, zero_add, add_zero] at c3 c23 o1 <;> omega

set_option maxHeartbeats 2000000 in
/-- **Further rows**: `n` rays covered by `T` bases, otherwise the hypotheses of `TheTable`. -/
theorem more_rows {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)) (hx : IsEmbedding G x)
    (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) (unc : GraphUncolourable G T) (hm : ∀ v ∈ priv T, 1 ≤ ex G T v) :
    let n := (T.biUnion id).card
    (n = 26 → T.card = 13 → 12 ≤ numExtra G T) ∧ (n = 27 → T.card = 13 → 14 ≤ numExtra G T) ∧
    (n = 28 → T.card = 13 → 16 ≤ numExtra G T) ∧ (n = 28 → T.card = 12 → 22 ≤ numExtra G T) ∧
    (n = 31 → T.card = 13 → 22 ≤ numExtra G T) ∧ (n = 31 → T.card = 14 → 17 ≤ numExtra G T) ∧
    (n = 32 → T.card = 14 → 19 ≤ numExtra G T) ∧ (n = 32 → T.card = 15 → 13 ≤ numExtra G T) := by
  intro n
  obtain ⟨n1, n2⟩ := cover_count hT hF
  have fin : numShared T ≤ 13 → ∀ B₀, _ → B₀ ≤ numExtra G T := fun h13 B₀ row => by
    obtain ⟨a, b, c, e₃, i, L, o, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := facts hx hT hF unc hm h13
    exact arith' (B₀ := B₀) (w := numShared T) (p := (priv T).card) h1 h2 h3 h4 h5 h6 h7 h8 h9 row
  have nd : n = (T.biUnion id).card := rfl
  refine ⟨fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_⟩ <;>
    exact fin (by omega) _ (by omega)

end SinksCandidates
