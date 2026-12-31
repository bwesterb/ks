import TwelveUnknown.Statement
import OneOffPlanes.Examples

/-! # At most twelve unknown rays: the theorems -/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes OneCut

namespace TwelveUnknown

/-- A smallest system has at most 31 rays (the system of 31 rays of Conway and Kochen). -/
theorem card_le {V : Type} [Fintype V] {x : V → E} (hx : IsSmallestKS x) : Fintype.card V ≤ 31 := by
  obtain ⟨W, i, y, hy, hc⟩ := OneOffPlanes.Examples.smallest_exists
  by_contra h
  exact hx.least _ (by omega) ⟨W, i, y, rfl, hy.ks⟩

theorem completion_theorem : CompletionTheorem := fun _ _ _ _ _ _ hx T tab hG hy hk => completion hx T tab (card_le hx) hG hy hk

theorem nearby_theorem : NearbyTheorem := by
  intro V _ x K b hx T tab hG hk ε ε0
  have as : RealEmbeddings.Assignment x x := ⟨hx.ks.ne_zero, fun v w _ h => h⟩
  rcases completion hx T tab (card_le hx) hG as hk with W | ⟨L, f, g, p, q, s, t, X⟩
  · exact ⟨x, fun _ _ => rfl, fun v => by rw [sub_self, norm_zero]; exact ε0, fun _ _ => Iff.rfl, W⟩
  · obtain ⟨z, z1, -, z3, z4, z5, z6⟩ := X.dense ε ε0
    refine ⟨z, fun v hv => z3 v fun h => X.unknown v h (kray_mono X.le hv), z4, fun v w => ⟨z5 v w, fun h => z1.orth v w ?_ h⟩, z6⟩
    rintro rfl; exact hx.ks.ne_zero v (inner_self_eq_zero.1 h)

theorem motion_theorem : MotionTheorem := by
  intro V _ x J y v hx T tab hJ hy hv
  by_cases h : (component x (stationary y J) v).ncard ≤ 12
  · exact Or.inr (moving hx T tab (card_le hx) hJ hy hv (Or.inl h))
  by_cases h' : TableThirteen ∧ (component x (stationary y J) v).ncard = 13
  · exact Or.inr (moving hx T tab (card_le hx) hJ hy hv (Or.inr ⟨h'.2, h'.1⟩))
  · refine Or.inl ⟨by omega, fun t => ?_⟩
    have : (component x (stationary y J) v).ncard ≠ 13 := fun e => h' ⟨t, e⟩
    omega

theorem one_pair_theorem : OnePairTheorem := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx T h h' =>
  ⟨loose_unique (rayCritical_of_smallest hx) T (card_le hx) h h', h.thirty T hx.ks.isRays⟩

theorem cost_le {k : ℕ} (h : Small k) : 2 * cost k ≤ 64 := by unfold cost; split_ifs <;> omega

theorem angle_theorem : AngleTheorem := by
  intro V _ x S p q hx T tab hk hp hq pq L
  have c := cost_le hk
  rcases angles hx T tab (card_le hx) hk (coordinates_of_pair hx.ks hp hq pq) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2.trans c⟩
  · refine Or.inr ⟨h1, h2, h3, fun ε ε0 => ?_⟩
    obtain ⟨z, -, z2, z3, z4, z5, z6⟩ := h4 ε ε0
    exact ⟨z, z2, z3, z4, z5, z6.trans c⟩

end TwelveUnknown
