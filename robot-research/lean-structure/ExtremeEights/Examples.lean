import ExtremeEights.Main
import StrongLinks.Examples

/-!
# Controls

1. The condition "no colouring" is needed: 27 real rays with nine bases and at least 31 contacts exist (`exists_31`), and 24 of them are eight bases with 26 contacts (`StrongLinks.Examples.exists_26`).
   So 30 and 25 are false for rays in general.
2. For `m = T` the weight of a counted edge is 1 (`wt_self`): formula (1) is then the bound for the list itself, with equality possible.
-/

open scoped InnerProductSpace
open TriangleRules Finset SevenAndThree StrongLinks StrongLinks.Examples

namespace ExtremeEights.Examples

/-- Nine bases on the 27 rays of `StrongLinks.Examples`. -/
def num9 (i : Fin 9) (a : Fin 3) : Fin 27 := ⟨3 * i.val + a.val, by omega⟩

theorem num9_inj (i j : Fin 9) (a b : Fin 3) (h : num9 i a = num9 j b) : i = j ∧ a = b := by
  have := congrArg Fin.val h; dsimp only [num9] at this
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem base9 : ∀ m i a b, a ≠ b → dt m (co m (num9 i a)) (co m (num9 i b)) = 0 := by decide +kernel

/-- **Nine bases with at least 31 contacts exist**, for both patterns. -/
theorem exists_31 (m : Fin 2) : Bases (vec m) num9 ∧ 31 ≤ (contacts (vec m) num9).card := by
  classical
  have b : Bases (vec m) num9 := ⟨rays m, fun i a b h => (num9_inj _ _ _ _ h).2, fun i a b ab => (zero_iff m _ _).2 (base9 m i a b ab), fun i j h => by
    have : num9 i 0 ∈ StrongLinks.setOf num9 j := by rw [← h]; exact mem_setOf.2 ⟨0, rfl⟩
    obtain ⟨b, hb⟩ := mem_setOf.1 this
    exact (num9_inj _ _ _ _ hb).1.symm⟩
  refine ⟨b, ?_⟩
  have c : ∀ m, (univ.filter fun p : (Fin 9 × Fin 3) × (Fin 9 × Fin 3) => p.1.1 < p.2.1 ∧ dt m (co m (num9 p.1.1 p.1.2)) (co m (num9 p.2.1 p.2.2)) = 0).card = 31 := by decide +kernel
  rw [← c m]
  refine card_le_card_of_injOn (fun p => s(num9 p.1.1 p.1.2, num9 p.2.1 p.2.2)) (fun p hp => ?_) fun p hp q hq h => ?_
  · obtain ⟨-, lt, z⟩ := mem_filter.1 (mem_coe.1 hp)
    exact mem_coe.2 (witness_of lt.ne (fun ⟨a, b, k⟩ => lt.ne (num9_inj _ _ _ _ k).1) ((zero_iff m _ _).2 z))
  · have l1 := (mem_filter.1 (mem_coe.1 hp)).2.1; have l2 := (mem_filter.1 (mem_coe.1 hq)).2.1
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a := num9_inj _ _ _ _ h1; have b := num9_inj _ _ _ _ h2
      exact Prod.ext (Prod.ext a.1 a.2) (Prod.ext b.1 b.2)
    · have a := (num9_inj _ _ _ _ h1).1; have b := (num9_inj _ _ _ _ h2).1
      rw [a, b] at l1; exact absurd l1 l2.not_gt

theorem wt_self {T a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (h : a + d ≤ T) : wt T T a d = 1 := by
  unfold wt
  rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; norm_num


end ExtremeEights.Examples
