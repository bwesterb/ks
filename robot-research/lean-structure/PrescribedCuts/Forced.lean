import PrescribedCuts.Slots

/-! Section 3: what is left when some untouched requirements are deleted and a ray is forced to one. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} [Fintype V] {x : V → E} {T D : Finset (Finset V)} {p a b : E} {P₀ P₁ : Set V} {u w h v y : V}

/-! ### One request -/

theorem mark_single_zero (g : Set V) (i : ZMod 4) : mark x p a b {u} ∅ g i = if Off x p u ∧ block x p u = g ∧ Bit x p a b u i then 1 else 0 := by
  unfold mark
  refine if_congr ⟨?_, fun ⟨h1, h2, h3⟩ => ⟨u, h1, h2, Or.inl ⟨rfl, h3⟩⟩⟩ rfl rfl
  rintro ⟨w, h1, h2, ⟨h3, h4⟩ | ⟨h3, -⟩⟩
  · obtain rfl : w = u := h3; exact ⟨h1, h2, h4⟩
  · exact absurd h3 (Set.notMem_empty w)

theorem mark_single_one (g : Set V) (i : ZMod 4) : mark x p a b ∅ {u} g i = if Off x p u ∧ block x p u = g ∧ ¬Bit x p a b u i then 1 else 0 := by
  unfold mark
  refine if_congr ⟨?_, fun ⟨h1, h2, h3⟩ => ⟨u, h1, h2, Or.inr ⟨rfl, h3⟩⟩⟩ rfl rfl
  rintro ⟨w, h1, h2, ⟨h3, -⟩ | ⟨h3, h4⟩⟩
  · exact absurd h3 (Set.notMem_empty w)
  · obtain rfl : w = u := h3; exact ⟨h1, h2, h4⟩

/-- **The price of a single request**: an active zero one, an active one three, a horizontal ray two for either bit. -/
theorem marks_single (hx : IsRays x) (hp : p ≠ 0) (hu : Off x p u) :
    marks x p a b {u} ∅ = requestPrice x p 1 u ∧ marks x p a b ∅ {u} = requestPrice x p 3 u := by
  constructor
  · rw [← sum_mark, ← price_zero (a := a) (b := b) hu hx hp]
    simp only [mark_single_zero]
    rw [Finset.sum_eq_single (block x p u) (fun g _ hg => Finset.sum_eq_zero fun i _ => by simp [hg.symm]) (by simp), Finset.card_eq_sum_ones, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp [hu]) fun _ _ => rfl
  · rw [← sum_mark, ← price_one (a := a) (b := b) hu hx hp]
    simp only [mark_single_one]
    rw [Finset.sum_eq_single (block x p u) (fun g _ hg => Finset.sum_eq_zero fun i _ => by simp [hg.symm]) (by simp), Finset.card_eq_sum_ones, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp [hu]) fun _ _ => rfl

theorem forces_iff : Forces x T p y ↔ Blocked x T p {y} ∅ := by
  constructor
  · intro h c h1 h2 h3
    by_contra! n
    exact h3.1 y rfl (h c h1 h2 n)
  · intro h c h1 h2 h3
    by_contra n
    obtain ⟨t, ht, k⟩ := h c h1 h2 ⟨fun u hu => by obtain rfl : u = y := hu; exact n, fun _ hu => absurd hu (Set.notMem_empty _)⟩
    obtain ⟨u, hu, hc⟩ := h3 t ht
    exact k u hu hc

/-! ### Horizontal rays and free rays -/

/-- The two slots `colour h ± 1` hold the active neighbours of `h`, whether `h` has a mate or not. -/
theorem occurs_hor (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b) (hh : Horizontal x p h) :
    occurs x T p a b (block x p h) (colour x p a b h + 1) + occurs x T p a b (block x p h) (colour x p a b h + 3) = meeting x T p h := by
  rw [← sum_neighbours hx hT hp hh]
  unfold occurs
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h0 : mult x T p u = 0
  · simp [h0]
  have hu := mult_active hx hT h0
  have z : ∀ q : ZMod 4, q + 1 ≠ q + 3 := by decide
  by_cases o : Orth x h u
  · have e : block x p u = block x p h := ((block_eq hx hp).2 (together_hor hh (Or.inr hu) o)).symm
    rcases colour_hor hx hp X hh (Or.inr hu) o with k | k
    · simp [o, e, k, (by decide : (1 : ZMod 4) ≠ 3)]
    · simp [o, e, k, (by decide : (3 : ZMod 4) ≠ 1)]
  · have n : block x p u = block x p h → ¬(colour x p a b u = colour x p a b h + 1) ∧ ¬(colour x p a b u = colour x p a b h + 3) := by
      intro e
      rcases (block_eq hx hp).1 e with rfl | ⟨k, k', ⟨hk, f⟩, f', m⟩
      · exact absurd hh hu.1
      obtain rfl := foot_eq hx hp f' ⟨hh, Or.inl rfl⟩
      rcases f with rfl | ⟨-, o1⟩
      · exact absurd hk hu.1
      rcases m.2.2 with rfl | o'
      · exact absurd o1 o
      have e1 := colour_hor hx hp X hh (Or.inl hk) (osymm o')
      have e2 := colour_hor hx hp X hk (Or.inr hu) o1
      revert e1 e2
      generalize colour x p a b u = q1
      generalize colour x p a b k' = q2
      generalize colour x p a b k = q3
      revert q1 q2 q3; decide
    by_cases e : block x p u = block x p h
    · simp [o, e, n e]
    · simp [o, e]

/-- If no mate of `h` has an active neighbour, the other two slots are empty. -/
theorem occurs_unpaired (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b) (hh : Horizontal x p h)
    (hn : ∀ h', Horizontal x p h' → Orth x h h' → ∀ u, Active x p u → ¬Orth x h' u) {i : ZMod 4} (hi : i = colour x p a b h ∨ i = colour x p a b h + 2) :
    occurs x T p a b (block x p h) i = 0 := by
  refine Finset.sum_eq_zero fun u hu => ?_
  by_contra h0
  have hu' := mult_active hx hT h0
  obtain ⟨-, e, k⟩ := Finset.mem_filter.1 hu
  rcases (block_eq hx hp).1 e with rfl | ⟨k1, k', ⟨hk, f⟩, f', m⟩
  · exact absurd hh hu'.1
  obtain rfl := foot_eq hx hp f' ⟨hh, Or.inl rfl⟩
  rcases f with rfl | ⟨-, o1⟩
  · exact absurd hk hu'.1
  rcases m.2.2 with rfl | o'
  · have := colour_hor hx hp X hh (Or.inr hu') o1
    rw [k] at this
    exact (by decide : ∀ i c : ZMod 4, (i = c ∨ i = c + 2) → ¬(i = c + 1 ∨ i = c + 3)) _ _ hi this
  · exact hn _ hk (osymm o') u hu' o1

theorem rise_turned (w : ZMod 4 → ℤ) (q : ZMod 4) : rise w =
    max (w (q + 1) - w q) 0 + max (w (q + 2) - w (q + 1)) 0 + max (w (q + 3) - w (q + 2)) 0 + max (w q - w (q + 3)) 0 := by
  unfold rise
  rw [← Equiv.sum_comp (Equiv.addLeft q)]
  have e : ∀ f : ZMod 4 → ℤ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  rw [e]
  have e1 : q + 1 + 1 = q + 2 := by ring
  have e2 : q + 2 + 1 = q + 3 := by ring
  have e3 : q + 3 + 1 = q := by rw [add_assoc]; exact add_eq_left.2 (by decide)
  simp only [Equiv.coe_addLeft, add_zero, e1, e2, e3]

section horizontal
variable (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocked x T p P₀ P₁) (h1 : ∀ u ∈ P₁, Off x p u) (X : Axes p a b)
include hx hT hp hB h1 X

/-- **An unpaired horizontal ray without prescriptions in its group**: at most `K` untouched bases contain a neighbour of it. -/
theorem unpaired_le (hh : Horizontal x p h) (hn : ∀ h', Horizontal x p h' → Orth x h h' → ∀ u, Active x p u → ¬Orth x h' u)
    (m0 : ∀ i, mark x p a b P₀ P₁ (block x p h) i = 0) : (meeting x T p h : ℤ) ≤ budgetK x T p a b P₀ P₁ := by
  refine le_trans ?_ (group_bound hx hT hp hB h1 X (block x p h))
  rw [rise_turned _ (colour x p a b h), ← occurs_hor hx hT hp X hh]
  unfold net
  simp only [m0, occurs_unpaired hx hT hp X hh hn (Or.inl rfl), occurs_unpaired hx hT hp X hh hn (Or.inr rfl)]
  push_cast
  omega

/-- **A perpendicular pair of horizontals without prescriptions in its group**: the two counts differ by at most `K`. -/
theorem paired_le (hh : Horizontal x p h) {h' : V} (hh' : Horizontal x p h') (o : Orth x h h') (m0 : ∀ i, mark x p a b P₀ P₁ (block x p h) i = 0) :
    |(meeting x T p h : ℤ) - meeting x T p h'| ≤ budgetK x T p a b P₀ P₁ := by
  refine le_trans ?_ (group_bound hx hT hp hB h1 X (block x p h))
  have e : block x p h' = block x p h := ((block_eq hx hp).2 (together_hor hh (Or.inl hh') o)).symm
  have k := occurs_hor hx hT hp X hh'
  have z : ∀ q : ZMod 4, q + 1 + 1 = q + 2 ∧ q + 1 + 3 = q ∧ q + 3 + 1 = q ∧ q + 3 + 3 = q + 2 := by decide
  obtain ⟨z1, z2, z3, z4⟩ := z (colour x p a b h)
  have k : occurs x T p a b (block x p h) (colour x p a b h) + occurs x T p a b (block x p h) (colour x p a b h + 2) = meeting x T p h' := by
    rw [← k, e]
    rcases colour_hor hx hp X hh (Or.inl hh') o with g | g <;> rw [g]
    · rw [z1, z2, add_comm]
    · rw [z3, z4]
  rw [rise_turned _ (colour x p a b h), ← occurs_hor hx hT hp X hh, ← k]
  unfold net
  simp only [m0]
  push_cast
  rw [abs_le]
  constructor <;> omega

/-- **A free ray without prescriptions** (active, no horizontal neighbour): it lies in at most `K` untouched bases. -/
theorem free_le (hv : Active x p v) (hn : ∀ h, Horizontal x p h → ¬Orth x h v) (m0 : ∀ i, mark x p a b P₀ P₁ (block x p v) i = 0) :
    (mult x T p v : ℤ) ≤ budgetK x T p a b P₀ P₁ := by
  refine le_trans ?_ (group_bound hx hT hp hB h1 X (block x p v))
  have H : ∀ u, block x p u = block x p v ↔ u = v := fun u => by
    constructor
    · intro e
      rcases (block_eq hx hp).1 e with rfl | ⟨k, k', -, ⟨hk, f⟩, -⟩
      · rfl
      · rcases f with rfl | ⟨-, o⟩
        · exact absurd hk hv.1
        · exact absurd o (hn _ hk)
    · rintro rfl; rfl
  have o1 : occurs x T p a b (block x p v) (colour x p a b v) = mult x T p v := by
    unfold occurs
    exact (Finset.sum_congr (by ext u; simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                                exact ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, rfl⟩⟩) fun _ _ => rfl).trans (Finset.sum_singleton (mult x T p) v)
  have o2 : occurs x T p a b (block x p v) (colour x p a b v + 1) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨-, e, k⟩ := Finset.mem_filter.1 hu
    rw [(H u).1 e] at k
    exact absurd k.symm (by simpa using (by decide : (1 : ZMod 4) ≠ 0))
  rw [rise_turned _ (colour x p a b v)]
  unfold net
  simp only [m0, o1, o2]
  push_cast; omega

end horizontal

/-! ### Runs -/

set_option linter.unusedSimpArgs false
local macro "run" : tactic => `(tactic| (simp (decide := true) only [ite_true, ite_false]; omega))


/-- **A group with `c(G) = 1`** has the weights "constant plus one on a proper nonempty cyclic run". -/
theorem run_of_rise {w : ZMod 4 → ℤ} (h : rise w = 1) : ∃ I O, Run w I O := by
  have all : ∀ {P : ZMod 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := by
    intro P p0 p1 p2 p3 i; fin_cases i <;> assumption
  have k := rise_turned w 0
  rw [h] at k
  simp only [zero_add] at k
  let c := min (min (w 0) (w 1)) (min (w 2) (w 3))
  -- up at `I`, down after `O`
  have mk : ∀ I O : ZMod 4, O ≠ I - 1 → (∀ i, w i = c + if (i - I).val ≤ (O - I).val then 1 else 0) → ∃ I O, Run w I O := fun I O n e => ⟨I, O, n, c, e⟩
  by_cases a0 : w 0 = c <;> by_cases a1 : w 1 = c <;> by_cases a2 : w 2 = c <;> by_cases a3 : w 3 = c
  · exfalso; omega
  · exact mk 3 3 (by decide) (all (by run) (by run) (by run) (by run))
  · exact mk 2 2 (by decide) (all (by run) (by run) (by run) (by run))
  · exact mk 2 3 (by decide) (all (by run) (by run) (by run) (by run))
  · exact mk 1 1 (by decide) (all (by run) (by run) (by run) (by run))
  · exfalso; omega
  · exact mk 1 2 (by decide) (all (by run) (by run) (by run) (by run))
  · exact mk 1 3 (by decide) (all (by run) (by run) (by run) (by run))
  · exact mk 0 0 (by decide) (all (by run) (by run) (by run) (by run))
  · exact mk 3 0 (by decide) (all (by run) (by run) (by run) (by run))
  · exfalso; omega
  · exact mk 2 0 (by decide) (all (by run) (by run) (by run) (by run))
  · exact mk 0 1 (by decide) (all (by run) (by run) (by run) (by run))
  · exact mk 3 1 (by decide) (all (by run) (by run) (by run) (by run))
  · exact mk 0 2 (by decide) (all (by run) (by run) (by run) (by run))
  · exfalso; omega

end PrescribedCuts
