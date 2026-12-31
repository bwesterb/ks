import UnreachedComponent.Main

/-!
# Any number of rays

What the proof gives when only "`S` with some axis generates" is known (`Obstacle`, from `OneFailure.obstacle` at any order).
* `small_any_order`: no search, any number of rays and bases, no signs: `O = F`, or `F` with a pentagon, or at least eight rays.
* `nine_any_order`: with 037b, eight or nine rays only if `R` has at least 23.
* `twelve_any_order`: `R` at most 22 rays, and at most 19 if `O` has eleven or more; `T ≤ 14`; signs: `O` has 3, 7 or at least 13 rays.
* `small_generates`: a critical system in which the closure leaves out one to six rays leaves out exactly `F`.
-/

open scoped InnerProductSpace
open TriangleRules OneCut OneFailure
open SevenPairs (reached)

namespace UnreachedComponent

variable {V : Type} [Fintype V] {x : V → E} {S : Set V} {F : Fin 3 → V}

/-- `F` with a pentagon, and two rays of `S` forced to one by the rays reached. -/
def Pentagon (x : V → E) (S : Set V) (F : Fin 3 → V) : Prop :=
  Exactly (orthGraph x) (outside x S) (Set.range F) 7 pentagon ∧
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ForcesOne (orthGraph x) (reached x S) u ∧ ForcesOne (orthGraph x) (reached x S) v

section
variable (hx : RayCritical x) (h : IsOneFailure (orthGraph x) S F) (o : Obstacle x S F)
include hx h o

theorem pentagon_case (h7 : (outside x S).ncard = 7) (T0 : Tests (orthGraph x) (outside x S) (Set.range F) (mu x S))
    (hf : Found C20.cfg (orthGraph x) (outside x S) (Set.range F) (mu x S)) : Pentagon x S F := by
  obtain ⟨ex, _, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hab, na, nb⟩ := seven T0 h7 hf
  refine ⟨ex, _, (blk_spec o (o.axes i)).1, _, (blk_spec o (o.axes j)).1, fun e => ?_, forces_of_available hx.ks h o ⟨i, rfl⟩ na, forces_of_available hx.ks h o ⟨j, rfl⟩ nb⟩
  exact blocker_one (square_of_ks hx.ks) h (blk_spec o (o.axes i)).1 (fun k => hab (congrArg F k)) (blk_spec o (o.axes i)).2 (e ▸ (blk_spec o (o.axes j)).2)

/-- **No search, any number of rays and bases, no condition on signs.** -/
theorem small_any_order : OnlyF x S F ∨ ((outside x S).ncard = 7 ∧ Pentagon x S F) ∨ 8 ≤ (outside x S).ncard := by
  by_cases h8 : 8 ≤ (outside x S).ncard
  · exact Or.inr (Or.inr h8)
  have T0 := tests_general (fun k => absurd k h8) (fun k => absurd k (by omega)) hx h o fun k => absurd k (by omega)
  rcases exhaust T0 (by omega) with k | ⟨k, k'⟩ | k | k | k
  · exact Or.inl (onlyF hx h o k)
  · exact Or.inr (Or.inl ⟨k, pentagon_case hx h o k T0 k'⟩)
  all_goals omega

/-- One to six rays left out: exactly the missed base. -/
theorem small_generates (h6 : (outside x S).ncard ≤ 6) : reached x S = (Set.range F)ᶜ := by
  rcases small_any_order hx h o with e | e | e
  · rw [← e.1, outside, compl_compl]
  · omega
  · omega

/-- **Eight or nine rays** need 23 on the other side (037b), at any number of rays and bases. -/
theorem nine_any_order (H : ForcedOne.OneNeeds 23) :
    OnlyF x S F ∨ ((outside x S).ncard = 7 ∧ Pentagon x S F ∧ 23 ≤ (reached x S).ncard) ∨ (8 ≤ (outside x S).ncard ∧ 23 ≤ (reached x S).ncard) ∨ 10 ≤ (outside x S).ncard := by
  by_cases h10 : 10 ≤ (outside x S).ncard
  · exact Or.inr (Or.inr (Or.inr h10))
  rcases small_any_order hx h o with e | ⟨e, p⟩ | e
  · exact Or.inl e
  · obtain ⟨u, hu, -, -, -, hf, -⟩ := p.2
    exact Or.inr (Or.inl ⟨e, p, forced_card hx.ks H (SevenPairs.subset_reached hu) hf⟩)
  · by_cases h23 : 23 ≤ (reached x S).ncard
    · exact Or.inr (Or.inr (Or.inl ⟨e, h23⟩))
    have T0 := tests_general (fun _ => ⟨H, by omega⟩) (fun k => absurd k (by omega)) hx h o fun k => absurd k h10
    rcases exhaust T0 (by omega) with k | ⟨k, -⟩ | k | k | k <;> omega

/-- **Up to twelve**, by the number of rays reached in place of the number of all rays. -/
theorem twelve_any_order (H : ForcedOne.OneNeeds 23) (H1 : NineTransfer.ExternalNine) (H2 : ForcedCosts.ZeroBases 21 11) (hT : (Cutting.bases x).card ≤ 14)
    (hpos : IslandField.Positive x S) (h22 : 8 ≤ (outside x S).ncard → (reached x S).ncard ≤ 22) (h19 : 11 ≤ (outside x S).ncard → (reached x S).ncard ≤ 19) :
    OnlyF x S F ∨ ((outside x S).ncard = 7 ∧ Pentagon x S F) ∨ 13 ≤ (outside x S).ncard := by
  by_cases h13 : 13 ≤ (outside x S).ncard
  · exact Or.inr (Or.inr h13)
  have T0 := tests_general (fun k => ⟨H, h22 k⟩) h19 hx h o fun _ => ⟨hT, H1, H2⟩
  rcases exhaust T0 (by omega) with k | ⟨k, k'⟩ | ⟨-, k⟩ | ⟨-, k⟩ | ⟨-, k | k⟩
  · exact Or.inl (onlyF hx h o k)
  · exact Or.inr (Or.inl ⟨k, pentagon_case hx h o k T0 k'⟩)
  · exact absurd k (no41 hx.ks h o hpos)
  · exact absurd k (no40 hx.ks h o hpos)
  · exact absurd k (no51 hx.ks h o)
  · exact absurd k (no63 hx.ks h o hpos)

end

end UnreachedComponent
