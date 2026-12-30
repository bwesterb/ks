import AtMost37.Main
import EndPrices.Examples

/-!
# Controls

Two graphs on the 29 places (found by a local search, `num/find.cpp` and `EndPrices/Examples.lean`):

* `can_be_met`: `Layout` holds, with 35 extra pairs.  So the hypotheses can be met, and counting alone cannot
  bring the bound below 35.
* `pair_needed`: everything of `Layout` except `k + k ≤ 7`, with 39 extra pairs.  So the bound needs that
  condition, which comes from "no colouring" (four of the eleven bases are left untouched).
-/

namespace AtMost37.Examples

open Classical TriangleRules EndPrices EndPrices.Examples
open ThreeLoose (numExtra)

/-- The number of a place. -/
def num : P → Fin 29
  | .c i => ⟨9 + 5 * i.val, by omega⟩
  | .w i h a => ⟨10 + 5 * i.val + 2 * h.val + a.val, by omega⟩
  | .l j a => ⟨3 * j.val + a.val, by omega⟩

def place (n : Fin 29) : P :=
  if n.val < 9 then .l (Fin.ofNat 3 (n.val / 3)) (Fin.ofNat 3 n.val)
  else if (n.val - 9) % 5 = 0 then .c (Fin.ofNat 4 ((n.val - 9) / 5))
  else .w (Fin.ofNat 4 ((n.val - 9) / 5)) (Fin.ofNat 2 (((n.val - 9) % 5 - 1) / 2)) (Fin.ofNat 2 ((n.val - 9) % 5 - 1))

def places : P ≃ Fin 29 where
  toFun := num
  invFun := place
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- In bow-tie `i`, as a Boolean. -/
def inB (i : Fin 4) : P → Bool
  | .c k => k == i
  | .w k _ _ => k == i
  | .l _ _ => false

theorem inB_iff (i : Fin 4) (v : P) : inTie i v ↔ inB i v = true := by
  cases v <;> simp [inTie, inB]

def rows35' : List ℕ := [67141646, 134225925, 525443, 268439601, 35653672, 262424, 135268736, 33685828, 41184,
  16923648, 2564, 4195920, 8462856, 2102018, 269975552, 4276481, 33607680, 279168, 75644960, 32505860, 2637888,
  1581072, 8947712, 4984832, 503841280, 83951760, 50593793, 285212738, 151011336]

theorem good35' : Good rows35' := good_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

/-- The conditions of `Layout` on the bases and bow-ties, checked by the kernel. -/
def Fits (rows : List ℕ) : Prop :=
  (∀ a b, Same a b → adjB rows (num a) (num b) = true) ∧
  (∀ a b, adjB rows (num a) (num b) = true → ¬Same a b →
    ∀ d, ¬(adjB rows (num a) (num d) = true ∧ adjB rows (num b) (num d) = true)) ∧
  ∀ i k, i ≠ k → (Finset.univ.filter fun p : P × P =>
    (inB i p.1 && inB k p.2 && adjB rows (num p.1) (num p.2)) = true).card ≤ 3

theorem fits_ties {rows : List ℕ} (h : Good rows) (hf : Fits rows) (i k : Fin 4) (hik : i ≠ k) :
    ({p | inTie i p.1 ∧ inTie k p.2 ∧ (graph rows h).Adj (places p.1) (places p.2)} : Finset (P × P)).card ≤ 3 := by
  refine le_trans (Finset.card_le_card fun p hp => ?_) (hf.2.2 i k hik)
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [inB_iff] at h1 h2
  rw [h1, h2]
  exact h3

theorem fits_only {rows : List ℕ} (h : Good rows) (hf : Fits rows) (a b d : P)
    (h1 : (graph rows h).Adj (places a) (places b)) (h2 : (graph rows h).Adj (places a) (places d))
    (h3 : (graph rows h).Adj (places b) (places d)) : Same a b := by
  by_contra hn
  exact hf.2.1 a b h1 hn d ⟨h2, h3⟩

theorem fits35 : Fits rows35' := by unfold Fits; decide +kernel
theorem fits39 : Fits rows39 := by unfold Fits; decide +kernel

/-- **The hypotheses can be met**, with 35 extra pairs. -/
theorem can_be_met : ∃ (G : SimpleGraph (Fin 29)) (e : P ≃ Fin 29), Layout G e ∧ numExtra G = 35 := by
  refine ⟨graph rows35' good35', places, ⟨noSquare _, fits35.1, fits_only _ fits35, fits_ties _ fits35, ?_⟩, ?_⟩
  · intro v u hvu
    rw [partner_eq] at hvu
    rw [EndPrices.Examples.kk_eq, EndPrices.Examples.kk_eq]
    revert v u
    decide +kernel
  · have h1 := numExtra_eq good35'
    have h2 : ∑ v, mB rows35' v = 70 := by decide +kernel
    omega

/-- **Without `k + k ≤ 7` the bound 37 is false**: 39 extra pairs. -/
theorem pair_needed : ∃ (G : SimpleGraph (Fin 29)) (e : P ≃ Fin 29), NoSquare G ∧
    (∀ a b, Same a b → G.Adj (e a) (e b)) ∧
    (∀ a b d, G.Adj (e a) (e b) → G.Adj (e a) (e d) → G.Adj (e b) (e d) → Same a b) ∧
    (∀ i k, i ≠ k → ({p | inTie i p.1 ∧ inTie k p.2 ∧ G.Adj (e p.1) (e p.2)} : Finset (P × P)).card ≤ 3) ∧
    numExtra G = 39 := by
  refine ⟨graph rows39 good39, places, noSquare _, fits39.1, fits_only _ fits39, fits_ties _ fits39, ?_⟩
  have h1 := numExtra_eq good39
  have h2 : ∑ v, mB rows39 v = 78 := by decide +kernel
  omega

end AtMost37.Examples
