import VirtualContact.Budget

/-!
# The budget with the missing contacts (057e, section 4)

`VirtualContact.budget` with two more terms: the ordered pairs of bases without a common ray and without a contact, and what an extra right angle
between two shared rays uses besides.  The proof is the old one.
-/

open scoped InnerProductSpace

namespace ForcedTwentyEight

open Classical TriangleRules Exchange Cutting
open FlatBudget VirtualContact
open NoFourfold (Covered Shared through)
open ReflectedRepairs (ex)
open HighMultiplicity (mult zz mates mem_mates card_mates)

variable {V : Type} {T : Finset (Finset V)} {x : V → E}

/-- The two bases have no common ray and no right angle between them. -/
def NoContact (x : V → E) (s t : Finset V) : Prop := Disjoint s t ∧ ∀ a ∈ s, ∀ b ∈ t, ⟪x a, x b⟫_ℝ ≠ 0

/-- **The missing contacts**: ordered pairs of bases without a common ray and without a right angle between them. -/
noncomputable def missing (x : V → E) (T : Finset (Finset V)) : Finset (Finset V × Finset V) :=
  T.offDiag.filter fun p => NoContact x p.1 p.2

variable [Fintype V]

/-- **The budget**: `∑ (r (r - 1) + (2 r - 1) m) + ∑ (2 r - 3) z ≤ N (N - 1)`, the last sum over the rays in two or more bases. -/
theorem budget_missing (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (hL : Linear T) :
    ∑ v, ((mult T v : ℤ) * (mult T v - 1) + (2 * mult T v - 1) * ex (orthGraph x) T v) + ∑ v with Shared T v, (2 * (mult T v : ℤ) - 3) * zz T v +
      (∑ v, ∑ u ∈ ext (orthGraph x) T v, ((mult T v : ℤ) - 1) * (mult T u - 1) + (missing x T).card) ≤
      T.card * (T.card - 1) := by
  set G := orthGraph x
  have tot : ∑ v, ∑ u, (own x T v u).card + (missing x T).card ≤ T.card * T.card - T.card := by
    rw [← Finset.offDiag_card, ← Finset.sum_product', ← Finset.card_biUnion]
    · rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset (Finset.biUnion_subset.2 fun q _ => Finset.filter_subset _ _) (Finset.filter_subset _ _))
      · refine Finset.disjoint_left.2 fun p h1 h2 => ?_
        obtain ⟨q, -, h1⟩ := Finset.mem_biUnion.1 h1
        obtain ⟨-, a1, a2, a3⟩ := Finset.mem_filter.1 h1
        obtain ⟨-, b1, b2⟩ := Finset.mem_filter.1 h2
        rcases a3 with a3 | a3
        · exact Finset.disjoint_left.1 b1 a1 (a3 ▸ a2)
        · exact b2 _ a1 _ a2 a3.1.2
    · intro q _ q' _ hne
      refine Finset.disjoint_left.2 fun p h1 h2 => hne ?_
      obtain ⟨a, b⟩ := own_disjoint hx hT h1 h2; exact Prod.ext a b
  have self : ∀ v, (mult T v : ℤ) * (mult T v - 1) ≤ (own x T v v).card := fun v => by
    have : (through T v).offDiag ⊆ own x T v v := fun p hp => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨(mem_through.1 h1).1, (mem_through.1 h2).1, h3⟩, (mem_through.1 h1).2, (mem_through.1 h2).2, Or.inl rfl⟩
    have := Finset.card_le_card this
    rw [Finset.offDiag_card] at this
    have e : ((through T v).card * (through T v).card - (through T v).card : ℕ) = ((through T v).card : ℤ) * ((through T v).card - 1) := by
      rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    unfold mult; rw [← e]; exact_mod_cast this
  have extr : ∀ v, ∀ u ∈ ext G T v, (mult T v : ℤ) + mult T u - 1 + ((mult T v : ℤ) - 1) * (mult T u - 1) ≤ (own x T v u).card := fun v u hu => by
    obtain ⟨⟨h1, h2⟩, cv, cu⟩ := mem_ext.1 hu
    have : through T v ×ˢ through T u ⊆ own x T v u := fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_product.1 hp
      obtain ⟨a1, a2⟩ := mem_through.1 a
      obtain ⟨b1, b2⟩ := mem_through.1 b
      have k1 : v ∉ p.2 := fun h => h2 _ b1 h b2
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨a1, b1, fun e => k1 (e ▸ a2)⟩, a2, b2, Or.inr ⟨h1, k1, h2 _ a1 a2⟩⟩
    have := Finset.card_le_card this
    rw [Finset.card_product] at this
    have r1 : (1:ℤ) ≤ mult T v := by exact_mod_cast covered_iff.1 cv
    have r2 : (1:ℤ) ≤ mult T u := by exact_mod_cast covered_iff.1 cu
    have k : (mult T v : ℤ) * mult T u ≤ (own x T v u).card := by exact_mod_cast this
    nlinarith
  have mate : ∀ v, Shared T v → ∀ u ∈ mates T v, (mult T v : ℤ) + mult T u - 3 ≤ (own x T v u).card := fun v sv u hu => by
    obtain ⟨w, hw, wv, wu, huv, su⟩ := mem_mates.1 hu
    have : (through T v).erase w ×ˢ (through T u).erase w ⊆ own x T v u := fun p hp => by
      obtain ⟨a, b⟩ := Finset.mem_product.1 hp
      obtain ⟨a0, a⟩ := Finset.mem_erase.1 a
      obtain ⟨b0, b⟩ := Finset.mem_erase.1 b
      obtain ⟨a1, a2⟩ := mem_through.1 a
      obtain ⟨b1, b2⟩ := mem_through.1 b
      have k1 : v ∉ p.2 := fun h => b0 (hL.eq b1 hw huv b2 h wu wv)
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨a1, b1, fun e => k1 (e ▸ a2)⟩, a2, b2,
        Or.inr ⟨(hT w hw).isClique wv wu huv.symm, k1, fun h => a0 (hL.eq a1 hw huv h a2 wu wv)⟩⟩
    have := Finset.card_le_card this
    rw [Finset.card_product, Finset.card_erase_of_mem (mem_through.2 ⟨hw, wv⟩), Finset.card_erase_of_mem (mem_through.2 ⟨hw, wu⟩)] at this
    have r1 := NoFourfold.shared_iff.1 sv
    have r2 := NoFourfold.shared_iff.1 su
    unfold mult
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le r1
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le r2
    rw [hi, hj] at this ⊢
    have k : ((2 + i - 1 : ℕ) : ℤ) * (2 + j - 1 : ℕ) ≤ (own x T v u).card := by exact_mod_cast this
    rw [show 2 + i - 1 = i + 1 by omega, show 2 + j - 1 = j + 1 by omega] at k
    push_cast at k ⊢
    nlinarith [mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg j)]
  -- one ray
  have one : ∀ v, (mult T v : ℤ) * (mult T v - 1) + ∑ u ∈ ext G T v, ((mult T v : ℤ) + mult T u - 1) + ∑ u ∈ ext G T v, ((mult T v : ℤ) - 1) * (mult T u - 1) +
      (if Shared T v then ∑ u ∈ mates T v, ((mult T v : ℤ) + mult T u - 3) else 0) ≤ ∑ u, ((own x T v u).card : ℤ) := fun v => by
    have d1 : Disjoint ({v} : Finset V) (ext G T v) := Finset.disjoint_singleton_left.2 fun h => (mem_ext.1 h).1.1.ne rfl
    have d2 : Disjoint ({v} ∪ ext G T v) (mates T v) := Finset.disjoint_left.2 fun u h h' => by
      obtain ⟨w, hw, wv, wu, huv, -⟩ := mem_mates.1 h'
      rcases Finset.mem_union.1 h with h | h
      · exact huv (Finset.mem_singleton.1 h)
      · exact (mem_ext.1 h).1.2 w hw wv wu
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (({v} ∪ ext G T v) ∪ mates T v)) (f := fun u => ((own x T v u).card : ℤ))
      fun _ _ _ => Int.natCast_nonneg _
    rw [Finset.sum_union d2, Finset.sum_union d1, Finset.sum_singleton] at this
    have k1 := Finset.sum_le_sum (extr v)
    rw [Finset.sum_add_distrib] at k1
    have k2 : (if Shared T v then ∑ u ∈ mates T v, ((mult T v : ℤ) + mult T u - 3) else 0) ≤ ∑ u ∈ mates T v, ((own x T v u).card : ℤ) := by
      split_ifs with h
      · exact Finset.sum_le_sum (mate v h)
      · exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    linarith [self v]
  have all := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => one v
  -- symmetry
  have s1 : ∑ v, ∑ u ∈ ext G T v, (mult T u : ℤ) = ∑ v, (mult T v : ℤ) * ex G T v := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun u => ext G T u) (fun v u => by
      simp only [Finset.mem_univ, true_and, and_true, mem_ext]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1.symm, fun t ht a b => h2 t ht b a⟩, h4, h3⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1.symm, fun t ht a b => h2 t ht b a⟩, h4, h3⟩⟩)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  have s2 : ∑ v with Shared T v, ∑ u ∈ mates T v, (mult T u : ℤ) = ∑ v with Shared T v, (mult T v : ℤ) * zz T v := by
    rw [Finset.sum_comm' (t' := Finset.univ.filter (Shared T)) (s' := fun u => mates T u) (fun v u => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mates]
      exact ⟨fun ⟨h1, t, a, b, c, d, e⟩ => ⟨⟨t, a, c, b, d.symm, h1⟩, e⟩, fun ⟨⟨t, a, b, c, d, e⟩, h1⟩ => ⟨e, t, a, c, b, d.symm, h1⟩⟩)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_mates hL, mul_comm]
  have e1 : ∀ v, ∑ u ∈ ext G T v, ((mult T v : ℤ) + mult T u - 1) = (mult T v - 1) * ex G T v + ∑ u ∈ ext G T v, (mult T u : ℤ) := fun v => by
    have : ex G T v = (ext G T v).card := rfl
    rw [this, Finset.sum_congr rfl fun u _ => show (mult T v : ℤ) + mult T u - 1 = (mult T v - 1) + mult T u by ring, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have e2 : ∀ v, ∑ u ∈ mates T v, ((mult T v : ℤ) + mult T u - 3) = (mult T v - 3) * zz T v + ∑ u ∈ mates T v, (mult T u : ℤ) := fun v => by
    rw [← card_mates hL, Finset.sum_congr rfl fun u _ => show (mult T v : ℤ) + mult T u - 3 = (mult T v - 3) + mult T u by ring, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have tot' : ∑ v, ∑ u, ((own x T v u).card : ℤ) + (missing x T).card ≤ T.card * (T.card - 1) := by
    have e : ((T.card * T.card - T.card : ℕ) : ℤ) = T.card * (T.card - 1) := by rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    rw [← e]; exact_mod_cast tot
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at all
  simp only [e1, e2] at all
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2] at all
  have f1 : ∑ v, ((mult T v : ℤ) * (mult T v - 1) + (2 * mult T v - 1) * ex G T v) =
      ∑ v, (mult T v : ℤ) * (mult T v - 1) + (∑ v, ((mult T v : ℤ) - 1) * ex G T v + ∑ v, (mult T v : ℤ) * ex G T v) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  have f2 : ∑ v with Shared T v, (2 * (mult T v : ℤ) - 3) * zz T v =
      ∑ v with Shared T v, ((mult T v : ℤ) - 3) * zz T v + ∑ v with Shared T v, (mult T v : ℤ) * zz T v := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [f1, f2]; linarith

end ForcedTwentyEight
