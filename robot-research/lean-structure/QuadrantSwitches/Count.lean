import QuadrantSwitches.Groups

/-! Consequences of inequality (2): unpaired and paired horizontals, multiplicity, the equality case. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace QuadrantSwitches

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

set_option linter.unusedSectionVars false

theorem sum_turned (q : ZMod 4) (f : ZMod 4 → ℕ) : ∑ j, f j = f q + f (q + 1) + f (q + 2) + f (q + 3) := by
  rw [← Equiv.sum_comp (Equiv.addLeft q), sum4]; simp

theorem steps_turned (q : ZMod 4) (g : ZMod 4 → ℕ) : ∑ j, (g (j + 1) - g j) =
    (g (q + 1) - g q) + (g (q + 2) - g (q + 1)) + (g (q + 3) - g (q + 2)) + (g q - g (q + 3)) := by
  rw [sum_turned q]
  have e1 : q + 1 + 1 = q + 2 := by ring
  have e2 : q + 2 + 1 = q + 3 := by ring
  have e3 : q + 3 + 1 = q := by rw [add_assoc]; exact add_eq_left.2 (by decide)
  rw [e1, e2, e3]

theorem mult_active (hx : IsRays x) (hT : Bases x T) {u : V} (h : mult x T p u ≠ 0) : Active x p u := by
  obtain ⟨t, ht⟩ := Finset.card_ne_zero.1 h
  exact active_of_untouched hx hT (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2

/-- A ray at right angles to two different members of a base is the third member. -/
theorem third_mem (hx : IsRays x) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {u w h : V} (hu : u ∈ t) (hw : w ∈ t)
    (n : u ≠ w) (o : Orth x h u) (o' : Orth x h w) : h ∈ t := by
  obtain ⟨y, z, h1, h2, h3, rfl⟩ := tri_mem ht hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  rcases hw with rfl | rfl | rfl
  · exact absurd rfl n
  · exact Or.inr (Or.inr (common_unique hx n (osymm o) (osymm o') h2.2 h3.2))
  · exact Or.inr (Or.inl (common_unique hx n (osymm o) (osymm o') h1.2 (osymm h3.2)))

theorem base_ext (hx : IsRays x) {t t' : Finset V} (ht : (orthGraph x).IsNClique 3 t) (ht' : (orthGraph x).IsNClique 3 t')
    {u w : V} (n : u ≠ w) (hu : u ∈ t) (hw : w ∈ t) (hu' : u ∈ t') (hw' : w ∈ t') : t = t' := by
  refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [ht.2, ht'.2])
  by_cases e : z = u
  · rwa [e]
  by_cases e' : z = w
  · rwa [e']
  exact third_mem hx ht' hu' hw' n (base_orth ht hz hu e) (base_orth ht hz hw e')

/-- **An untouched base has at most one member of a given group.** -/
theorem one_per_base (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) {t : Finset V} (ht : t ∈ untouched x T p) {u w : V}
    (hu : u ∈ t) (hw : w ∈ t) (s : SameGroup x p u w) : u = w := by
  by_contra n
  have ht' := hT t (mem_untouched.1 ht).1
  have o := base_orth ht' hu hw n
  obtain ⟨au, aw, e | ⟨h, h', m, o1, o2⟩⟩ := s
  · exact n e
  rcases m.2.2 with rfl | k
  · exact (active_of_untouched hx hT ht (third_mem hx ht' hu hw n o1 o2)).1 m.1
  · obtain ⟨a, b, X⟩ := exists_axes hp
    have g := angle_group hx hp X ⟨au, aw, Or.inr ⟨h, h', m, o1, o2⟩⟩
    have q1 := (geo_right hx hp X m.1 (Or.inr au) o1).1
    have q2 := (geo_right hx hp X m.2.1 (Or.inr aw) o2).1
    have q3 := (geo_right hx hp X m.1 (Or.inl m.2.1) k).1
    have q : ∀ h h' u w : ZMod 4, (u = h + 1 ∨ u = h + 3) → (w = h' + 1 ∨ w = h' + 3) → (h' = h + 1 ∨ h' = h + 3) →
        w = u + 1 ∨ u = w + 1 := by decide
    rcases q _ _ _ _ q1 q2 q3 with e | e
    · exact absurd g ((geo_obtuse hp X au aw o).2 e).ne
    · exact absurd g ((geo_obtuse hp X aw au (osymm o)).2 e).ne'

/-! ### The group of a horizontal ray -/

/-- The neighbours of `h` and of its mate. -/
def around (x : V → E) (p : E) (h : V) : Set V := {u | Active x p u ∧ ∃ h', Mates x p h h' ∧ Orth x h' u}

theorem around_groups (hx : IsRays x) (hp : p ≠ 0) (h : V) : Groups x p (around x p h) := by
  refine ⟨fun u h => h.1, ?_⟩
  rintro u w ⟨h1, h2, rfl | ⟨k, k', m, o, o'⟩⟩ ⟨-, h', n, q⟩
  · exact ⟨h1, h', n, q⟩
  · obtain rfl := foot_unique hx hp h1 n.2.1 m.1 q o
    exact ⟨h2, k', n.trans hx hp m, o'⟩

theorem around_same {h u w : V} (hu : u ∈ around x p h) (hw : w ∈ around x p h) (hx : IsRays x) (hp : p ≠ 0) :
    SameGroup x p u w := by
  obtain ⟨h1, h', m, o⟩ := hu
  obtain ⟨h2, h'', n, o'⟩ := hw
  exact ⟨h1, h2, Or.inr ⟨h', h'', m.symm.trans hx hp n, o, o'⟩⟩

theorem group_eq_around (hx : IsRays x) (hp : p ≠ 0) {h u : V} (hh : Horizontal x p h) (hu : Active x p u)
    (o : Orth x h u) (w : V) : SameGroup x p u w ↔ w ∈ around x p h :=
  ⟨fun s => (around_groups hx hp h).closed u w s ⟨hu, h, Mates.refl hh, o⟩,
    fun hw => around_same ⟨hu, h, Mates.refl hh, o⟩ hw hx hp⟩

theorem group_groups (hx : IsRays x) (hp : p ≠ 0) {u : V} : Groups x p {w | SameGroup x p u w} :=
  ⟨fun _ h => h.2.1, fun _ _ h g => SameGroup.trans hx hp g h⟩

/-- **Inequality (2)** in the words of the text. -/
theorem weights (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) (u : V) :
    4 + ∑ j, (weight x T p a b u (j + 1) - weight x T p a b u j) ≤ (untouched x T p).card :=
  weights_of_groups hx hT hp hB X (group_groups hx hp (u := u)) (ρ := angle p a b (x u))
    fun _ h => (angle_group hx hp X h).symm

theorem four_le (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) : 4 ≤ (untouched x T p).card := by
  obtain ⟨a, b, X⟩ := exists_axes hp
  have := weights_of_groups hx hT hp hB X (A := ∅) ⟨by simp, by simp⟩ (ρ := 0) (by simp)
  omega

/-- Neighbours of `h`: the sum of `d` counts the bases. -/
theorem sum_neighbours (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) {h : V} (hh : Horizontal x p h) :
    ∑ u with Orth x h u, mult x T p u = meeting x T p h := by
  rw [sum_mult_of_le_one]
  · unfold meeting; congr 1; ext t; simp
  · intro t ht u hu w hw c d
    exact one_per_base hx hT hp ht hu hw ⟨active_of_untouched hx hT ht hu, active_of_untouched hx hT ht hw,
      Or.inr ⟨h, h, Mates.refl hh, (Finset.mem_filter.1 c).2, (Finset.mem_filter.1 d).2⟩⟩

/-- The two colours of the neighbours of `h`. -/
theorem two_colours (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (X : Axes p a b) {h h' : V} (m : Mates x p h h') :
    (∑ u with u ∈ around x p h ∧ quadrant p a b (x u) = quadrant p a b (x h') + 1, mult x T p u) +
      ∑ u with u ∈ around x p h ∧ quadrant p a b (x u) = quadrant p a b (x h') + 3, mult x T p u = meeting x T p h' := by
  rw [← sum_neighbours hx hT hp m.2.1]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases ha : Active x p u
  swap
  · have : mult x T p u = 0 := by by_contra c; exact ha (mult_active hx hT c)
    simp [this]
  have z : ∀ q : ZMod 4, q + 1 ≠ q + 3 := by decide
  by_cases o : Orth x h' u
  · have hu : u ∈ around x p h := ⟨ha, h', m, o⟩
    rcases (geo_right hx hp X m.2.1 (Or.inr ha) o).1 with e | e
    · simp [hu, o, e, (by decide : (1 : ZMod 4) ≠ 3)]
    · simp [hu, o, e, (by decide : (3 : ZMod 4) ≠ 1)]
  · have : u ∈ around x p h → ¬(quadrant p a b (x u) = quadrant p a b (x h') + 1) ∧
        ¬(quadrant p a b (x u) = quadrant p a b (x h') + 3) := by
      rintro ⟨-, h'', n, o'⟩
      rcases (m.symm.trans hx hp n).2.2 with e | k
      · exact absurd (e ▸ o') o
      · have e1 := (geo_right hx hp X m.2.1 (Or.inl n.2.1) k).1
        have e2 := (geo_right hx hp X n.2.1 (Or.inr ha) o').1
        revert e1 e2
        generalize quadrant p a b (x u) = q1
        generalize quadrant p a b (x h') = q2
        generalize quadrant p a b (x h'') = q3
        revert q1 q2 q3; decide
    by_cases hu : u ∈ around x p h
    · simp [hu, o, this hu]
    · simp [hu, o]

/-- The four weights of the group of `h`, from the quadrant of `h` on. -/
theorem around_steps (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) {h : V}
    (hh : Horizontal x p h) : ∃ W : ZMod 4 → ℕ, (W = fun j => ∑ u with u ∈ around x p h ∧ quadrant p a b (x u) = j, mult x T p u) ∧
    ∀ q, 4 + ((W (q + 1) - W q) + (W (q + 2) - W (q + 1)) + (W (q + 3) - W (q + 2)) + (W q - W (q + 3)))
      ≤ (untouched x T p).card := by
  refine ⟨_, rfl, fun q => ?_⟩
  have := weights_of_groups hx hT hp hB X (around_groups hx hp h) (ρ := angle p a b (x h)) (by
    rintro u ⟨h1, h', m, o⟩
    rw [← (geo_right hx hp X m.2.1 (Or.inr h1) o).2]
    rcases m.2.2 with rfl | k
    · rfl
    · exact (geo_right hx hp X hh (Or.inl m.2.1) k).2.symm)
  rwa [steps_turned q (fun j => ∑ u with u ∈ around x p h ∧ quadrant p a b (x u) = j, mult x T p u)] at this

/-- **A horizontal ray without a horizontal neighbour.** -/
theorem unpaired (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) {h : V}
    (hh : Horizontal x p h) (hn : ∀ h', Horizontal x p h' → ¬Orth x h h') :
    meeting x T p h + 4 ≤ (untouched x T p).card := by
  obtain ⟨a, b, X⟩ := exists_axes hp
  obtain ⟨W, hW, key⟩ := around_steps hx hT hp hB X hh
  have e := two_colours hx hT hp X (Mates.refl hh)
  have z : ∀ j, (j = quadrant p a b (x h) ∨ j = quadrant p a b (x h) + 2) → W j = 0 := by
    intro j hj
    rw [hW]
    refine Finset.sum_eq_zero fun u hu => ?_
    obtain ⟨-, ⟨ha, h', m, o⟩, k⟩ := Finset.mem_filter.1 hu
    rcases m.2.2 with rfl | o'
    · exfalso
      have := (geo_right hx hp X hh (Or.inr ha) o).1
      rw [k] at this
      have z : ∀ j q : ZMod 4, (j = q ∨ j = q + 2) → ¬(j = q + 1 ∨ j = q + 3) := by decide
      exact z _ _ hj this
    · exact absurd o' (hn h' m.2.1)
  have k := key (quadrant p a b (x h))
  have z1 := z _ (Or.inl rfl); have z2 := z _ (Or.inr rfl)
  have e : W (quadrant p a b (x h) + 1) + W (quadrant p a b (x h) + 3) = meeting x T p h := by rw [hW]; exact e
  omega

/-- **A perpendicular pair of horizontals**: the two counts differ by at most `t - 4`. -/
theorem paired (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) {h h' : V}
    (hh : Horizontal x p h) (hh' : Horizontal x p h') (o : Orth x h h') :
    meeting x T p h + 4 ≤ (untouched x T p).card + meeting x T p h' := by
  obtain ⟨a, b, X⟩ := exists_axes hp
  obtain ⟨W, hW, key⟩ := around_steps hx hT hp hB X hh
  have e := two_colours hx hT hp X (Mates.refl hh)
  have e' := two_colours hx hT hp X (⟨hh, hh', Or.inr o⟩ : Mates x p h h')
  have k := key (quadrant p a b (x h))
  have e : W (quadrant p a b (x h) + 1) + W (quadrant p a b (x h) + 3) = meeting x T p h := by rw [hW]; exact e
  have e' : W (quadrant p a b (x h)) + W (quadrant p a b (x h) + 2) = meeting x T p h' := by
    rw [← e', hW]
    have z1 : ∀ q : ZMod 4, q + 1 + 1 = q + 2 ∧ q + 1 + 3 = q ∧ q + 3 + 1 = q ∧ q + 3 + 3 = q + 2 := by decide
    obtain ⟨z1, z2, z3, z4⟩ := z1 (quadrant p a b (x h))
    rcases (geo_right hx hp X hh (Or.inl hh') o).1 with g | g <;> rw [g]
    · rw [z1, z2, add_comm]
    · rw [z3, z4]
  omega

/-- **Formula (3)**: `2 d(u) - a ≤ t - 4` for a neighbour `u` of `h`, where `a` counts the untouched bases that contain a
neighbour of `h`.  (`h` may be paired or not.) -/
theorem largest (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) {h u : V}
    (hh : Horizontal x p h) (o : Orth x h u) :
    2 * mult x T p u + 4 ≤ (untouched x T p).card + meeting x T p h := by
  by_cases h0 : mult x T p u = 0
  · have := four_le hx hT hp hB; omega
  have hu := mult_active hx hT h0
  obtain ⟨a, b, X⟩ := exists_axes hp
  obtain ⟨W, hW, key⟩ := around_steps hx hT hp hB X hh
  have e := two_colours hx hT hp X (Mates.refl hh)
  have k := key (quadrant p a b (x h))
  have e : W (quadrant p a b (x h) + 1) + W (quadrant p a b (x h) + 3) = meeting x T p h := by rw [hW]; exact e
  have d : mult x T p u ≤ W (quadrant p a b (x u)) := by
    rw [hW]
    exact Finset.single_le_sum (f := mult x T p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ u, ⟨hu, h, Mates.refl hh, o⟩, rfl⟩)
  rcases (geo_right hx hp X hh (Or.inr hu) o).1 with g | g <;> rw [g] at d <;> omega

/-! ### Multiplicity -/

theorem sum_weight (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (u : V) :
    ∑ j, weight x T p a b u j = {t ∈ untouched x T p | ∃ w ∈ t, SameGroup x p u w}.card := by
  have : ∑ j, weight x T p a b u j = ∑ w with SameGroup x p u w, mult x T p w := by
    unfold weight
    rw [← Finset.sum_fiberwise (Finset.univ.filter fun w => SameGroup x p u w) (fun w => quadrant p a b (x w))]
    simp only [Finset.filter_filter]
  rw [this, sum_mult_of_le_one]
  · congr 1; ext t; simp
  · intro t ht v hv w hw c d
    exact one_per_base hx hT hp ht hv hw
      (SameGroup.trans hx hp (Finset.mem_filter.1 c).2.symm (Finset.mem_filter.1 d).2)

theorem sum_weight_le (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (u : V) :
    ∑ j, weight x T p a b u j ≤ (untouched x T p).card := by
  rw [sum_weight hx hT hp]; exact Finset.card_filter_le _ _

theorem le_weight {u w : V} (h : SameGroup x p u w) : mult x T p w ≤ weight x T p a b u (quadrant p a b (x w)) :=
  Finset.single_le_sum (f := mult x T p) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ w, h, rfl⟩)

/-- Two different members of a group in one quadrant. -/
theorem two_le_weight {u v w : V} (h : SameGroup x p u v) (h' : SameGroup x p u w) (n : v ≠ w)
    (e : quadrant p a b (x v) = quadrant p a b (x w)) :
    mult x T p v + mult x T p w ≤ weight x T p a b u (quadrant p a b (x v)) := by
  rw [← Finset.sum_pair n (f := mult x T p)]
  refine Finset.sum_le_sum_of_subset fun z hz => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h, rfl⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h', e.symm⟩

/-- **No ray occurs in more than `t - 3` untouched bases.** -/
theorem mult_le (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (u : V) :
    mult x T p u + 3 ≤ (untouched x T p).card := by
  by_cases h0 : mult x T p u = 0
  · have := four_le hx hT hp hB; omega
  have hu := mult_active hx hT h0
  obtain ⟨a, b, X⟩ := exists_axes hp
  have h1 := weights hx hT hp hB X u
  have h2 := sum_weight_le (a := a) (b := b) hx hT hp u
  have h3 := le_weight (T := T) (a := a) (b := b) (SameGroup.refl hu)
  rw [steps_turned (quadrant p a b (x u))] at h1
  rw [sum_turned (quadrant p a b (x u))] at h2
  omega

/-- The weights `(t-3, 1, 1, 1)` of the group of a ray in `t - 3` untouched bases. -/
theorem weights_top (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (X : Axes p a b) {u : V}
    (hu : mult x T p u + 3 = (untouched x T p).card) :
    weight x T p a b u (quadrant p a b (x u)) = mult x T p u ∧ weight x T p a b u (quadrant p a b (x u) + 1) = 1 ∧
    weight x T p a b u (quadrant p a b (x u) + 2) = 1 ∧ weight x T p a b u (quadrant p a b (x u) + 3) = 1 := by
  have h4 := four_le hx hT hp hB
  have ha := mult_active hx hT (by omega : mult x T p u ≠ 0)
  have h1 := weights hx hT hp hB X u
  have h2 := sum_weight_le (a := a) (b := b) hx hT hp u
  have h3 := le_weight (T := T) (a := a) (b := b) (SameGroup.refl ha)
  rw [steps_turned (quadrant p a b (x u))] at h1
  rw [sum_turned (quadrant p a b (x u))] at h2
  omega

/-- **Equality in the multiplicity bound.**  If `u` occurs in `t - 3` untouched bases, there are perpendicular
horizontals `h`, `h'` and rays `y ⊥ h`, `z ⊥ h'`, `z' ⊥ h'`, each in exactly one untouched base, so that with `u ⊥ h` every
untouched base contains exactly one of `u, y, z, z'` (exactly one: `one_per_base`). -/
theorem top_structure (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) {u : V}
    (hu : mult x T p u + 3 = (untouched x T p).card) :
    ∃ h h' y z z', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h h' ∧ Orth x h u ∧ Orth x h y ∧ Orth x h' z ∧
      Orth x h' z' ∧ u ≠ y ∧ z ≠ z' ∧ mult x T p y = 1 ∧ mult x T p z = 1 ∧ mult x T p z' = 1 ∧
      (∀ w, SameGroup x p u w → mult x T p w ≠ 0 → w = u ∨ w = y ∨ w = z ∨ w = z') ∧
      ∀ t ∈ untouched x T p, ∃ w ∈ t, SameGroup x p u w := by
  have h4 := four_le hx hT hp hB
  have ha := mult_active hx hT (by omega : mult x T p u ≠ 0)
  obtain ⟨a, b, X⟩ := exists_axes hp
  obtain ⟨w0, w1, w2, w3⟩ := weights_top hx hT hp hB X hu
  have all : ∀ t ∈ untouched x T p, ∃ w ∈ t, SameGroup x p u w := by
    refine Finset.filter_eq_self.1 (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_)
    rw [← sum_weight (a := a) (b := b) hx hT hp, sum_turned (quadrant p a b (x u))]
    omega
  have pick : ∀ j, weight x T p a b u j = 1 → ∃ y, SameGroup x p u y ∧ quadrant p a b (x y) = j ∧ mult x T p y = 1 ∧
      ∀ w, SameGroup x p u w → quadrant p a b (x w) = j → mult x T p w ≠ 0 → w = y := by
    intro j hj
    obtain ⟨y, hy, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← weight, hj]; norm_num :
      ∑ w with SameGroup x p u w ∧ quadrant p a b (x w) = j, mult x T p w ≠ 0)
    obtain ⟨-, s, e⟩ := Finset.mem_filter.1 hy
    have le := le_weight (T := T) (a := a) (b := b) s
    rw [e, hj] at le
    refine ⟨y, s, e, by omega, fun w hw e' h1 => ?_⟩
    by_contra n
    have := two_le_weight (T := T) hw s n (e'.trans e.symm)
    rw [e', hj] at this
    omega
  obtain ⟨z, sz, ez, dz, uz⟩ := pick _ w1
  obtain ⟨y, sy, ey, dy, uy⟩ := pick _ w2
  obtain ⟨z', sz', ez', dz', uz'⟩ := pick _ w3
  obtain ⟨-, az, rfl | ⟨h, h', m, o1, o2⟩⟩ := sz
  · exact absurd ez (by simpa using (by decide : (1 : ZMod 4) ≠ 0))
  -- the parity decides on which side a member of the group lies
  have par : ∀ w, SameGroup x p u w → Orth x h w ∧ (quadrant p a b (x w) = quadrant p a b (x u) ∨
      quadrant p a b (x w) = quadrant p a b (x u) + 2) ∨ ∃ k, Horizontal x p k ∧ Orth x h k ∧ Orth x k w ∧
      (quadrant p a b (x w) = quadrant p a b (x u) + 1 ∨ quadrant p a b (x w) = quadrant p a b (x u) + 3) := by
    intro w s
    obtain ⟨aw, k, n, o⟩ := (group_eq_around hx hp m.1 ha o1 w).1 s
    have q1 := (geo_right hx hp X m.1 (Or.inr ha) o1).1
    have q2 := (geo_right hx hp X n.2.1 (Or.inr aw) o).1
    rcases n.2.2 with rfl | k'
    · refine Or.inl ⟨o, ?_⟩
      revert q1 q2
      generalize quadrant p a b (x u) = q1
      generalize quadrant p a b (x w) = q2
      generalize quadrant p a b (x h) = q3
      revert q1 q2 q3; decide
    · refine Or.inr ⟨k, n.2.1, k', o, ?_⟩
      have q3 := (geo_right hx hp X m.1 (Or.inl n.2.1) k').1
      revert q1 q2 q3
      generalize quadrant p a b (x u) = q1
      generalize quadrant p a b (x w) = q2
      generalize quadrant p a b (x h) = q3
      generalize quadrant p a b (x k) = q4
      revert q1 q2 q3 q4; decide
  have d1 : ∀ q : ZMod 4, ¬(q + 1 = q ∨ q + 1 = q + 2) ∧ ¬(q + 3 = q ∨ q + 3 = q + 2) ∧ ¬(q + 2 = q + 1 ∨ q + 2 = q + 3) ∧
    q + 2 ≠ q ∧ q + 1 ≠ q + 3 := by decide
  obtain ⟨d1, d2, d3, d4, d5⟩ := d1 (quadrant p a b (x u))
  have oy : Orth x h y := by
    rcases par y sy with ⟨o, -⟩ | ⟨-, -, -, -, e⟩
    · exact o
    · rw [ey] at e; exact absurd e d3
  obtain ⟨k, hk, k1, k2⟩ : ∃ k, Horizontal x p k ∧ Orth x h k ∧ Orth x k z := by
    rcases par z ⟨ha, az, Or.inr ⟨h, h', m, o1, o2⟩⟩ with ⟨-, e⟩ | ⟨k, h1, h2, h3, -⟩
    · rw [ez] at e; exact absurd e d1
    · exact ⟨k, h1, h2, h3⟩
  obtain ⟨k', hk', k1', k2'⟩ : ∃ k, Horizontal x p k ∧ Orth x h k ∧ Orth x k z' := by
    rcases par z' sz' with ⟨-, e⟩ | ⟨k, h1, h2, h3, -⟩
    · rw [ez'] at e; exact absurd e d2
    · exact ⟨k, h1, h2, h3⟩
  obtain rfl := mate_unique hx hp m.1 hk hk' k1 k1'
  refine ⟨h, k, y, z, z', m.1, hk, k1, o1, oy, k2, k2', ?_, ?_, dy, dz, dz', ?_, all⟩
  · rintro rfl; exact d4 ey.symm
  · rintro rfl; exact d5 (ez.symm.trans ez')
  · intro w s h0
    have c : ∀ q r : ZMod 4, r = q ∨ r = q + 1 ∨ r = q + 2 ∨ r = q + 3 := by decide
    rcases c (quadrant p a b (x u)) (quadrant p a b (x w)) with e | e | e | e
    · left
      by_contra n
      have := two_le_weight (T := T) s (SameGroup.refl ha) n e
      rw [e, w0] at this
      omega
    · exact Or.inr (Or.inr (Or.inl (uz w s e h0)))
    · exact Or.inr (Or.inl (uy w s e h0))
    · exact Or.inr (Or.inr (Or.inr (uz' w s e h0)))

/-- If the group of `h` meets every untouched base through `u`, and `u` is not in it, then `u` is in at most two. -/
theorem at_most_two (hx : IsRays x) (hT : Bases x T) {h h' u : V}
    (hh : Horizontal x p h) (hh' : Horizontal x p h') (n : ¬Orth x h u) (n' : ¬Orth x h' u)
    (H : ∀ t ∈ untouched x T p, u ∈ t → ∃ w ∈ t, Orth x h w ∨ Orth x h' w) : mult x T p u ≤ 2 := by
  by_contra! c
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by unfold mult at c; omega : 0 < {t ∈ untouched x T p | u ∈ t}.card)
  have hu := active_of_untouched hx hT (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
  have uh : ∀ {k}, Horizontal x p k → u ≠ k := by rintro k hk rfl; exact hu.1 hk
  -- the bases through `u` with a member at a right angle to `k`
  have one : ∀ k, Horizontal x p k → ¬Orth x k u → {t ∈ untouched x T p | u ∈ t ∧ ∃ w ∈ t, Orth x k w}.card ≤ 1 := by
    intro k hk nk
    refine Finset.card_le_one.2 fun s hs s' hs' => ?_
    obtain ⟨h1, h2, w, hw, o⟩ := Finset.mem_filter.1 hs
    obtain ⟨h1', h2', w', hw', o'⟩ := Finset.mem_filter.1 hs'
    have bs := hT s (mem_untouched.1 h1).1
    have bs' := hT s' (mem_untouched.1 h1').1
    have e : u ≠ w := by rintro rfl; exact nk o
    have e' : u ≠ w' := by rintro rfl; exact nk o'
    obtain rfl := common_unique hx (uh hk) (base_orth bs h2 hw e) o (base_orth bs' h2' hw' e') o'
    exact base_ext hx bs bs' e h2 hw h2' hw'
  have le : {t ∈ untouched x T p | u ∈ t}.card ≤ {t ∈ untouched x T p | u ∈ t ∧ ∃ w ∈ t, Orth x h w}.card +
      {t ∈ untouched x T p | u ∈ t ∧ ∃ w ∈ t, Orth x h' w}.card := by
    refine le_trans (Finset.card_le_card fun s hs => ?_) (Finset.card_union_le _ _)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨w, hw, o | o⟩ := H s h1 h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2, w, hw, o⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2, w, hw, o⟩)
  have := one h hh n
  have := one h' hh' n'
  unfold mult at c
  omega

/-- **For `t ≥ 6` at most one ray occurs in `t - 3` untouched bases.** -/
theorem top_unique (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (h6 : 6 ≤ (untouched x T p).card) {u w : V} (hu : mult x T p u + 3 = (untouched x T p).card)
    (hw : mult x T p w + 3 = (untouched x T p).card) : u = w := by
  by_contra n
  obtain ⟨h, h', y, z, z', hh, hh', m, o1, o2, o3, o4, -, -, dy, dz, dz', only, all⟩ := top_structure hx hT hp hB hu
  have au := mult_active hx hT (by omega : mult x T p u ≠ 0)
  have aw := mult_active hx hT (by omega : mult x T p w ≠ 0)
  have ns : ¬SameGroup x p u w := by
    intro s
    rcases only w s (by omega) with e | e | e | e
    · exact n e.symm
    all_goals subst e; omega
  have := at_most_two hx hT (T := T) (u := w) hh hh'
    (fun o => ns ⟨au, aw, Or.inr ⟨h, h, Mates.refl hh, o1, o⟩⟩)
    (fun o => ns ⟨au, aw, Or.inr ⟨h, h', ⟨hh, hh', Or.inr m⟩, o1, o⟩⟩) (by
      intro t ht _
      obtain ⟨v, hv, s⟩ := all t ht
      have h0 : mult x T p v ≠ 0 := Finset.card_ne_zero.2 ⟨t, Finset.mem_filter.2 ⟨ht, hv⟩⟩
      rcases only v s h0 with rfl | rfl | rfl | rfl
      · exact ⟨_, hv, Or.inl o1⟩
      · exact ⟨_, hv, Or.inl o2⟩
      · exact ⟨_, hv, Or.inr o3⟩
      · exact ⟨_, hv, Or.inr o4⟩)
  omega

end QuadrantSwitches
