import HighReflections.Table

/-!
# Main theorems (math-model 048e)

`improved_critical`: **the stronger form of 048e**, `E ≥ L + F + B`; `improved`: the same under the weaker hypothesis `Active`; `first_table`: **the first
table**.  `offer_inequality`, `offer_joint_inequality`: the inequalities with the reflection savings; `ordinary_cycles`, `two_ordinary_rings`: section 1;
`mate_paths_theorem`, `no_eight_theorem`: counts.
-/

namespace HighReflections

open Classical TriangleRules HighMultiplicity FlatBudget
open NoFourfold (Covered Shared through)

theorem ordinary_cycles : OrdinaryCycles := branching_ord
theorem offer_inequality : OfferInequality := fun _ _ _ hx hT hG hA => by
  have := offer_raw (pos_of hx) hT (linear_of_embedding hx hT) hG hA true
  simpa [sv] using this
theorem offer_joint_inequality : OfferJoint := fun _ _ _ hx hT hG hA => offer_joint hx hT hG hA
theorem two_ordinary_rings : TwoRings := fun _ _ _ hx hT h => two_rings hx hT (fun v hv => by simpa using hv) h
theorem mate_paths_theorem : MatePaths := fun _ _ _ hx hT _ hv => mate_paths hx hT hv
theorem no_eight_theorem : NoEight := fun _ _ _ hx hT _ ha one ⟨h1, h2, h3⟩ => no_eight hx hT h1 h2 h3 ha one

theorem improved : Improved := by
  intro V _ x G T hx hT hG hA hn h1 h2 hE
  have key : ∀ n N, (T.biUnion id).card = n → T.card = N → (n = 29 ∨ n = 30) → 11 ≤ N → N ≤ 14 →
      excess T + floorF n N + gain n N (excess T) (topMult T) ≤ numExtra G T := by
    intro n N e1 e2 hn h1 h2
    rcases hn with rfl | rfl <;> interval_cases N
    exacts [improved_29_11 hx hT hG hA e1 e2 hE, improved_29_12 hx hT hG hA e1 e2 hE, improved_29_13 hx hT hG hA e1 e2 hE,
      improved_29_14 hx hT hG hA e1 e2 hE, improved_30_11 hx hT hG hA e1 e2 hE, improved_30_12 hx hT hG hA e1 e2 hE,
      improved_30_13 hx hT hG hA e1 e2 hE, improved_30_14 hx hT hG hA e1 e2 hE]
  exact key _ _ rfl rfl hn h1 h2

theorem improved_critical : ImprovedCritical := fun x G T hx hT hG hc hn h1 h2 hE =>
  improved x G T hx hT hG (active hT hG hc) hn h1 h2 hE

section
variable {V : Type} [Fintype V] {T : Finset (Finset V)}

/-- `h ≤ L`, and `2h ≤ 3N - n`. -/
lemma high_le {G : SimpleGraph V} (hT : ∀ t ∈ T, G.IsNClique 3 t) : numHigh T ≤ excess T ∧ 2 * numHigh T + (T.biUnion id).card ≤ 3 * T.card := by
  have sub : (Finset.univ.filter fun v => 3 ≤ mult T v) ⊆ Finset.univ.filter (Shared T) := fun v hv => by
    have := (Finset.mem_filter.1 hv).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, shared_iff.2 (by change 2 ≤ mult T v; omega)⟩
  have a : numHigh T ≤ excess T := by
    unfold numHigh excess
    rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun v hv => by have := (Finset.mem_filter.1 hv).2; omega).trans (Finset.sum_le_sum_of_subset sub)
  have b := Finset.card_le_card sub
  change numHigh T ≤ numSh T at b
  have w := sum_mult hT
  rw [sum_excess] at w
  exact ⟨a, by omega⟩

end

/-- The bound grows with `L`. -/
lemma gain_mono (n N R : ℕ) {h L : ℕ} (hL : h ≤ L) : gain n N h 3 ≤ gain n N L R := by unfold gain; split_ifs <;> omega

/-- The rows of the table are `h + F + B(h, 3)`, up to `2h ≤ 3N - n`. -/
lemma table_values : ∀ q ∈ tableH, (q.1 = 29 ∨ q.1 = 30) ∧ 11 ≤ q.2.1 ∧ q.2.1 ≤ 14 ∧ q.2.2.length = (3 * q.2.1 - q.1) / 2 ∧
    ∀ i < q.2.2.length, q.2.2.getD i 0 = i + 1 + floorF q.1 q.2.1 + gain q.1 q.2.1 (i + 1) 3 := by decide +kernel

theorem first_table : FirstTable := by
  intro V _ x G T hx hT hG hc h1 q hq hn hN
  obtain ⟨a, b, c, d, e⟩ := table_values q hq
  obtain ⟨l1, l2⟩ := high_le hT
  have m := improved_critical x G T hx hT hG hc (hn ▸ a) (hN ▸ b) (hN ▸ c) (h1.trans l1)
  rw [hn, hN] at m
  rw [hn, hN] at l2
  refine ⟨numHigh T - 1, by omega, by omega, ?_⟩
  rw [e _ (by omega), Nat.sub_add_cancel h1]
  have := gain_mono q.1 q.2.1 (topMult T) l1
  omega

end HighReflections
