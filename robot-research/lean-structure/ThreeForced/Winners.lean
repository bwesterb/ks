import TurnsHarmonic.Select

/-!
# The selection of 040b in a family with a colouring

If every colouring contains the set `Z`, then at almost every direction either all rays of `Z` win a base, or some ray wins a
base and loses to a blocker.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeForced

open TakeOver (share Position)
open SharedWinner WeightedWinners TurnsHarmonic

variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E} {p : E} {Z : Set V}

/-- **`Z` is forced**: every set without two joined vertices that meets every member of `T` contains `Z`. -/
def ForcedSet (G : SimpleGraph V) (T : Finset (Finset V)) (Z : Set V) : Prop :=
  ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) → (∀ t ∈ T, ∃ v ∈ t, v ∈ c) → Z ⊆ c

/-- **All rays of `Z` win a base** at the direction `p`. -/
def AllWin (T : Finset (Finset V)) (x : V → E) (Z : Set V) : Set E := {p | ∀ z ∈ Z, ∃ t ∈ T, Wins x p t z}

/-- Every colouring has the property `Q` (a family of sets).  `ForcedSet G T Z` is the case `Q = {c | Z ⊆ c}`. -/
def Must (G : SimpleGraph V) (T : Finset (Finset V)) (Q : Set (Set V)) : Prop :=
  ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) → (∀ t ∈ T, ∃ v ∈ t, v ∈ c) → c ∈ Q

/-- The set of all winners has the property `Q`. -/
def WinIn (T : Finset (Finset V)) (x : V → E) (Q : Set (Set V)) : Set E := {p | {z | ∃ t ∈ T, Wins x p t z} ∈ Q}

theorem must_iff : Must G T {c | Z ⊆ c} ↔ ForcedSet G T Z := Iff.rfl

theorem winIn_eq : WinIn T x {c | Z ⊆ c} = AllWin T x Z := rfl

theorem isUpper_sub : IsUpperSet {c : Set V | Z ⊆ c} := fun _ _ h h' => h'.trans h

variable {Q : Set (Set V)}

theorem selection_point_z (hQ : IsUpperSet Q) (ω : V → V → ℝ) (hG : Must G T Q)
    (hc : ∀ t ∈ T, t.Nonempty ∧ G.IsClique t)
    (tie : ∀ v u, G.Adj v u → share p (x v) ≠ share p (x u))
    (tie' : ∀ v u, G.Adj v u → ω v u ^ 2 * share p (x v) ≠ ω u v ^ 2 * share p (x u)) :
    p ∈ WinIn T x Q ∨ ∃ v, p ∈ BeatB G T x ω v := by
  by_cases hU : GraphUncolourable G T
  · exact Or.inr (selection_point_b ω hU hc tie tie')
  -- if no vertex loses, the chosen set is a colouring
  by_contra hcon
  push Not at hcon
  obtain ⟨hZ, hno⟩ := hcon
  have win : ∀ t ∈ T, ∃ v, Wins x p t v := by
    intro t ht
    obtain ⟨v, hv, hm⟩ := t.exists_max_image (fun v => share p (x v)) (hc t ht).1
    exact ⟨v, hv, fun w hw hwv => (hm w hw).lt_of_ne (tie w v ((hc t ht).2 hw hv hwv))⟩
  have ind : ∀ v ∈ chosen T x p, ∀ w ∈ chosen T x p, ¬G.Adj v w := by
    intro v hv w hw hvw
    obtain ⟨s, hs, hsv, kv⟩ := hv
    obtain ⟨t, ht, htw, kw⟩ := hw
    have no : (¬∃ r ∈ T, v ∈ r ∧ w ∈ r) ∨ (Shared T v ∧ Shared T w) := by
      by_contra hn
      push Not at hn
      obtain ⟨⟨r, hr, hv, hw⟩, hss⟩ := hn
      by_cases sv : Shared T v <;> by_cases sw : Shared T w
      · exact hss sv sw
      · obtain rfl := eq_of_not_shared sw ht hr htw.1 hw
        exact (kw.resolve_left sw) v hv sv s hs hsv
      · obtain rfl := eq_of_not_shared sv hs hr hsv.1 hv
        exact (kv.resolve_left sv) w hw sw t ht htw
      · obtain rfl := eq_of_not_shared sw ht hr htw.1 hw
        obtain rfl := eq_of_not_shared sv hs hr hsv.1 hv
        exact hvw.ne (hsv.unique htw)
    have b : Blocks G T v w := ⟨hvw, no⟩
    rcases lt_or_gt_of_ne (tie' v w hvw) with h | h
    · exact hno v ⟨⟨s, hs, hsv⟩, w, b, h⟩
    · exact hno w ⟨⟨t, ht, htw⟩, v, b.symm, h⟩
  refine hZ (hQ (fun z (hz : z ∈ chosen T x p) => ?_) (hG (chosen T x p) ind fun t ht => ?_))
  · obtain ⟨s, hs, hsz, -⟩ := hz
    exact ⟨s, hs, hsz⟩
  · by_contra hm
    push Not at hm
    obtain ⟨v, hv⟩ := win t ht
    have := hm v hv.1
    simp only [chosen, Set.mem_ofPred_eq, not_exists, not_and, not_or] at this
    obtain ⟨-, h3⟩ := this t ht hv
    push Not at h3
    obtain ⟨w, hw, hws, s, hs, hsw⟩ := h3
    exact hm w hw ⟨s, hs, hsw, Or.inl hws⟩

/-- **The conflict mass**: the shares of the events and the probability that the winners have the property `Q` add up to at least 1. -/
theorem shares_ge_one_z [Fintype V] {ω : V → V → ℝ} (hQ : IsUpperSet Q) (hω : ∀ v u, 0 < ω v u) (hx : Position G x)
    (hG : Must G T Q) (hc : ∀ t ∈ T, G.IsNClique 3 t) :
    1 ≤ PatternRule.dir.real (WinIn T x Q) + ∑ v, PatternRule.dir.real (BeatB G T x ω v) := by
  have h : ∀ (r s : V → V → ℝ), (∀ v u, 0 < r v u) → (∀ v u, 0 < s v u) →
      ∀ᵐ p ∂(volume : Measure E), ∀ v u, G.Adj v u → r v u ^ 2 * share p (x v) ≠ s v u ^ 2 * share p (x u) := by
    intro r s hr hs
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : G.Adj v u
    · have := ties_null_w (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu) (hr v u) (hs v u)
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  have s : ∀ᵐ p ∂(volume : Measure E), p ∈ WinIn T x Q ∨ ∃ v, p ∈ BeatB G T x ω v := by
    filter_upwards [h (fun _ _ => 1) (fun _ _ => 1) (by simp) (by simp), h ω (fun v u => ω u v) hω fun v u => hω u v]
      with p hp hp'
    exact selection_point_z hQ ω hG (fun t ht => ⟨Finset.card_pos.1 (by rw [(hc t ht).card_eq]; norm_num),
      (hc t ht).isClique⟩) (by simpa using hp) hp'
  have h : ∀ᵐ p ∂PatternRule.dir, p ∈ WinIn T x Q ∪ ⋃ v ∈ (Finset.univ : Finset V), BeatB G T x ω v := by
    filter_upwards [TakeOver.dir_ac.ae_le s] with p hp
    rcases hp with hp | ⟨v, hv⟩
    · exact Or.inl hp
    · exact Or.inr (by simpa using ⟨v, hv⟩)
  have e : PatternRule.dir.real (WinIn T x Q ∪ ⋃ v ∈ (Finset.univ : Finset V), BeatB G T x ω v) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  exact e.symm.le.trans ((measureReal_union_le _ _).trans (add_le_add_right (measureReal_biUnion_finset_le _ _) _))

end ThreeForced
