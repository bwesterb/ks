import DirectedContacts.Statement
import DirectedContacts.General

/-! # The directed contact degree: basic facts, and one discard -/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting
open ActivePairs (rays)
open NineRequired (separate)

namespace DirectedContacts

variable {V : Type} {x : V → E} {v u y : V} {F F' : Finset (Finset V)} {B : Finset V}

theorem Directed.mem_rays (h : Directed x v F B u y) : y ∈ rays F := by
  obtain ⟨-, -, C, hC, -, hy⟩ := h
  exact Finset.mem_biUnion.2 ⟨C, hC, hy⟩

theorem dirDeg_eq_zero : dirDeg x v F B u = 0 ↔ ∀ y, ¬Directed x v F B u y := by
  unfold dirDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h y k => h k.mem_rays k, fun h y _ => h y⟩

theorem one_le_dirDeg : 1 ≤ dirDeg x v F B u ↔ ∃ y, Directed x v F B u y := by
  rw [Nat.one_le_iff_ne_zero, Ne, dirDeg_eq_zero]; push Not; rfl

theorem Directed.mono (hF : F' ⊆ F) (h : Directed x v F' B u y) : Directed x v F B u y := by
  obtain ⟨h1, h2, C, hC, h3⟩ := h
  exact ⟨h1, h2, C, hF hC, h3⟩

/-- **Discards never raise a directed degree.** -/
theorem dirDeg_mono (hF : F' ⊆ F) : dirDeg x v F' B u ≤ dirDeg x v F B u :=
  Finset.card_le_card fun y hy => by
    have h := (Finset.mem_filter.1 hy).2.mono hF
    exact Finset.mem_filter.2 ⟨h.mem_rays, h⟩

/-- **The meaning of a directed contact.**  A neighbour `y` of `u ∈ B` counts exactly if it is active, outside `B`, and in some base of the
list without `u`.  That base is then disjoint from `B`: the common perpendicular of two rays of `B` is in `B`. -/
theorem directed_iff (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hB : IsBase x B) (hu : u ∈ B) :
    Directed x v F B u y ↔ ⟪x v, x y⟫_ℝ ≠ 0 ∧ ⟪x u, x y⟫_ℝ = 0 ∧ y ∉ B ∧ ∃ C ∈ F, y ∈ C ∧ u ∉ C := by
  constructor
  · rintro ⟨h1, h2, C, hC, h3, h4⟩
    exact ⟨h1, h2, fun h => Finset.disjoint_left.1 h3 h h4, C, hC, h4, Finset.disjoint_left.1 h3 hu⟩
  · rintro ⟨h1, h2, h3, C, hC, h4, h5⟩
    refine ⟨h1, h2, C, hC, Finset.disjoint_left.2 fun z zB zC => ?_, h4⟩
    have yz : y ≠ z := fun e => h3 (e ▸ zB)
    have : u = z := separate hx hB h3 hu zB (by rw [real_inner_comm]; exact h2) ((hF C hC).isClique h4 zC yz).2
    exact h5 (this ▸ zC)

/-- `v` can be 1: some set of rays without a right angle contains `v` and meets every base of the list. -/
def Extends (x : V → E) (v : V) (F : Finset (Finset V)) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ v ∈ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c

theorem forces_iff_not : Forces x (F : Set (Finset V)) v ↔ ¬Extends x v F := by
  unfold Forces Extends
  push Not
  rfl

theorem Extends.mono (h : F' ⊆ F) (e : Extends x v F) : Extends x v F' := by
  obtain ⟨c, h1, h2, h3⟩ := e
  exact ⟨c, h1, h2, fun t ht => h3 t (h ht)⟩

/-- **One discard, both directions.**  `v` can be 1 with all bases of `F` iff it can be 1 without the base `B`, if `B` has an active ray of
directed degree zero.  Any number of bases. -/
theorem extends_erase (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hB : Loose x v F B) : Extends x v F ↔ Extends x v (F.erase B) := by
  refine ⟨Extends.mono (Finset.erase_subset _ _), fun ⟨c, h1, h2, h3⟩ => ?_⟩
  obtain ⟨BF, u, hu, au, h0⟩ := hB
  rw [dirDeg_eq_zero] at h0
  obtain ⟨c', k1, k2, k3, -⟩ := restore (O := fun a b => ⟪x a, x b⟫_ℝ = 0) (F := (F : Set (Finset V)))
    (fun a b h => by rw [real_inner_comm]; exact h) hu au (fun C hC _ y hy yB uy vy => by
      by_contra uC
      exact h0 y ((directed_iff hx hF (hF B BF) hu).2 ⟨vy, uy, yB, C, hC, hy, uC⟩)) h1 h2
    (fun C hC e => h3 C (Finset.mem_erase.2 ⟨e, hC⟩))
  exact ⟨c', k1, k2, k3⟩

end DirectedContacts
