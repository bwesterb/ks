import PrescribedCuts.Statement

/-! The groups of all rays off the line of `p`, and the assignment that belongs to a choice of slots. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber
set_option linter.unusedSectionVars false

namespace PrescribedCuts

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {p a b : E} {P₀ P₁ : Set V} {u w z h : V}

theorem off_iff (hx : IsRays x) (hp : p ≠ 0) : Off x p u ↔ Horizontal x p u ∨ Active x p u := by
  constructor
  · intro h
    by_cases c : Horizontal x p u
    · exact Or.inl c
    · exact Or.inr ⟨c, h⟩
  · rintro (h | h)
    · exact h.off hx hp
    · exact h.2

theorem foot_eq (hx : IsRays x) (hp : p ≠ 0) {h h' : V} (f : Foot x p u h) (f' : Foot x p u h') : h = h' := by
  obtain ⟨hh, rfl | ⟨a, o⟩⟩ := f <;> obtain ⟨hh', rfl | ⟨a', o'⟩⟩ := f'
  · rfl
  · exact absurd hh a'.1
  · exact absurd hh' a.1
  · exact foot_unique hx hp a hh hh' o o'

theorem Foot.off (hx : IsRays x) (hp : p ≠ 0) {h : V} (f : Foot x p u h) : Off x p u := by
  obtain ⟨hh, rfl | ⟨a, -⟩⟩ := f
  · exact hh.off hx hp
  · exact a.2

theorem Together.refl (u : V) : Together x p u u := Or.inl rfl

theorem Together.symm (t : Together x p u w) : Together x p w u := by
  rcases t with rfl | ⟨h, h', f, f', m⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h', h, f', f, m.symm⟩

theorem Together.trans (hx : IsRays x) (hp : p ≠ 0) (t : Together x p u w) (t' : Together x p w z) : Together x p u z := by
  rcases t with rfl | ⟨h, h', f, f', m⟩
  · exact t'
  rcases t' with rfl | ⟨k, k', g, g', n⟩
  · exact Or.inr ⟨h, h', f, f', m⟩
  · obtain rfl := foot_eq hx hp f' g
    exact Or.inr ⟨h, k', f, g', m.trans hx hp n⟩

/-- **For active rays the groups are those of 051l.** -/
theorem together_active (hu : Active x p u) (hw : Active x p w) : Together x p u w ↔ SameGroup x p u w := by
  constructor
  · rintro (rfl | ⟨h, h', ⟨hh, e | ⟨-, o⟩⟩, ⟨hh', e' | ⟨-, o'⟩⟩, m⟩)
    · exact SameGroup.refl hu
    · subst e; exact absurd hh hu.1
    · subst e; exact absurd hh hu.1
    · subst e'; exact absurd hh' hw.1
    · exact ⟨hu, hw, Or.inr ⟨h, h', m, o, o'⟩⟩
  · rintro ⟨-, -, rfl | ⟨h, h', m, o, o'⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h, h', ⟨m.1, Or.inr ⟨hu, o⟩⟩, ⟨m.2.1, Or.inr ⟨hw, o'⟩⟩, m⟩

/-- A horizontal ray and a neighbour, active or horizontal, are in one group. -/
theorem together_hor (hh : Horizontal x p h) (hu : Horizontal x p u ∨ Active x p u) (o : Orth x h u) : Together x p h u := by
  rcases hu with hu | hu
  · exact Or.inr ⟨h, u, ⟨hh, Or.inl rfl⟩, ⟨hu, Or.inl rfl⟩, hh, hu, Or.inr o⟩
  · exact Or.inr ⟨h, h, ⟨hh, Or.inl rfl⟩, ⟨hh, Or.inr ⟨hu, o⟩⟩, Mates.refl hh⟩

theorem block_eq (hx : IsRays x) (hp : p ≠ 0) : block x p u = block x p w ↔ Together x p u w := by
  constructor
  · intro e
    by_cases c : ∃ z, Together x p u z ∧ Active x p z
    · obtain ⟨z, h1, h2⟩ := c
      have : z ∈ block x p w := e ▸ (⟨h1, Or.inl h2⟩ : z ∈ block x p u)
      exact h1.trans hx hp this.1.symm
    · push Not at c
      have : u ∈ block x p w := e ▸ (⟨Together.refl u, Or.inr c⟩ : u ∈ block x p u)
      exact this.1.symm
  · intro t
    have all : ∀ v, Together x p u v ↔ Together x p w v := fun v => ⟨fun k => t.symm.trans hx hp k, fun k => t.trans hx hp k⟩
    ext v
    unfold block
    simp only [Set.mem_ofPred_eq, all]

/-- **For an active ray the group is the group of 051l and 051n.** -/
theorem block_active (hu : Active x p u) : block x p u = group x p u := by
  ext w
  constructor
  · rintro ⟨t, h⟩
    have hw : Active x p w := h.resolve_right fun n => n u (Together.refl u) hu
    exact Or.inr ((together_active hu hw).1 t)
  · rintro (rfl | s)
    · exact ⟨Together.refl _, Or.inl hu⟩
    · exact ⟨(together_active hu s.2.1).2 s, Or.inl s.2.1⟩

/-- A ray on the line of `p` is alone. -/
theorem together_axis (hx : IsRays x) (hp : p ≠ 0) (h : ¬Off x p u) (t : Together x p u w) : u = w :=
  t.resolve_right fun ⟨_, _, f, _⟩ => h (f.off hx hp)

theorem Together.off (hx : IsRays x) (hp : p ≠ 0) (t : Together x p u w) (h : Off x p u) : Off x p w := by
  rcases t with rfl | ⟨_, _, _, f, _⟩
  · exact h
  · exact f.off hx hp

theorem mem_blocks [Fintype V] (h : Off x p u) : block x p u ∈ blocks x p := by
  unfold blocks; exact Finset.mem_image_of_mem _ (by simpa using h)

theorem of_mem_blocks [Fintype V] {g : Set V} (h : g ∈ blocks x p) : ∃ u, Off x p u ∧ block x p u = g := by
  obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h; exact ⟨u, by simpa using hu, e⟩

theorem activeGroups_sub [Fintype V] : activeGroups x p ⊆ blocks x p := by
  intro g hg
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hg
  have hu : Active x p u := by simpa using hu
  rw [← block_active hu]; exact mem_blocks hu.2

/-! ### Slots -/

theorem foot_angle (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (f : Foot x p u h) : angle p a b (x h) = angle p a b (x u) := by
  obtain ⟨hh, rfl | ⟨a, o⟩⟩ := f
  · rfl
  · exact (geo_right hx hp X hh (Or.inr a) o).2

/-- **The four slots of a group are the same for all its rays**: one angle modulo 90 degrees. -/
theorem together_angle (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (t : Together x p u w) : angle p a b (x u) = angle p a b (x w) := by
  rcases t with rfl | ⟨h, h', f, f', m⟩
  · rfl
  rw [← foot_angle hx hp X f, ← foot_angle hx hp X f']
  rcases m.2.2 with rfl | o
  · rfl
  · exact (geo_right hx hp X m.1 (Or.inl m.2.1) o).2

theorem blockPhase_eq (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (hu : Off x p u) : blockPhase x p a b (block x p u) = phase p a b (x u) := by
  have h : ∃ w, Off x p w ∧ block x p u = block x p w := ⟨u, hu, rfl⟩
  unfold blockPhase
  rw [dite_eq_left h]
  unfold phase
  rw [together_angle hx hp X ((block_eq hx hp).1 h.choose_spec.2)]

theorem colour_hor (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (hh : Horizontal x p h) (hu : Horizontal x p u ∨ Active x p u) (o : Orth x h u) :
    colour x p a b u = colour x p a b h + 1 ∨ colour x p a b u = colour x p a b h + 3 := (geo_right hx hp X hh hu o).1

theorem colour_ne (hp : p ≠ 0) (X : Axes p a b) (o : ActiveOrth x p u w) : colour x p a b u ≠ colour x p a b w := (geo_obtuse hp X o.1 o.2.1 o.2.2).1

/-- Exactly one of the four choices gives an active ray 1, exactly two give a horizontal ray 1. -/
theorem bit_active (hu : Active x p u) {i : ZMod 4} : Bit x p a b u i ↔ colour x p a b u = i :=
  ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 hu.1, fun h => Or.inl ⟨hu, h⟩⟩

theorem bit_hor (hu : Horizontal x p u) {i : ZMod 4} : Bit x p a b u i ↔ (colour x p a b u = i ∨ colour x p a b u = i + 2) :=
  ⟨fun h => h.elim (fun h => absurd hu h.1.1) fun h => h.2, fun h => Or.inr ⟨hu, h⟩⟩

theorem not_bit_hor (hu : Horizontal x p u) {i : ZMod 4} : ¬Bit x p a b u i ↔ (i = colour x p a b u + 1 ∨ i = colour x p a b u + 3) := by
  rw [bit_hor hu]
  generalize colour x p a b u = c
  revert c i; decide

/-! ### The assignment of a choice of slots -/

variable {s : Set V → ZMod 4}

/-- **Section 1, the assignment.**  If the active rays in the chosen slots are pairwise not perpendicular, then in the whole assignment no two 1s are perpendicular, none is on the line of `p`,
and every basis with a horizontal ray has a 1.  (In particular two perpendicular horizontals have opposite bits, and in a basis with one horizontal exactly one ray gets 1.) -/
theorem pick_ok (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) (hs : Independent x p a b s) :
    (∀ u ∈ pick x p a b s, ∀ w ∈ pick x p a b s, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ pick x p a b s, Off x p u) ∧
      ∀ t, (orthGraph x).IsNClique 3 t → (∃ u ∈ t, Horizontal x p u) → ∃ u ∈ t, u ∈ pick x p a b s := by
  have z1 : ∀ c d j : ZMod 4, (d = c + 1 ∨ d = c + 3) → (c = j ∨ c = j + 2) → ¬(d = j ∨ d = j + 2) := by decide
  have z2 : ∀ c d j : ZMod 4, (d = c + 1 ∨ d = c + 3) → ¬(c = j ∨ c = j + 2) → (d = j ∨ d = j + 2) := by decide
  have z3 : ∀ c d j : ZMod 4, (c = j ∨ c = j + 2) → (d = j ∨ d = j + 2) → c ≠ d → c = j ∨ d = j := by decide
  have S : ∀ {h u}, Horizontal x p h → (Horizontal x p u ∨ Active x p u) → Orth x h u → s (block x p u) = s (block x p h) := fun hh hu o =>
    congrArg s ((block_eq hx hp).2 (together_hor hh hu o)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro u hu w hw _ o
    have o : Orth x u w := o
    rcases hu with ⟨au, ku⟩ | ⟨hu, ku⟩ <;> rcases hw with ⟨aw, kw⟩ | ⟨hw, kw⟩
    · exact hs u w ⟨au, aw, o⟩ ⟨ku, kw⟩
    · rw [S hw (Or.inr au) (osymm o)] at ku
      exact z1 _ _ _ (colour_hor hx hp X hw (Or.inr au) (osymm o)) kw (Or.inl ku)
    · rw [S hu (Or.inr aw) o] at kw
      exact z1 _ _ _ (colour_hor hx hp X hu (Or.inr aw) o) ku (Or.inl kw)
    · rw [S hu (Or.inl hw) o] at kw
      exact z1 _ _ _ (colour_hor hx hp X hu (Or.inl hw) o) ku kw
  · rintro u (⟨au, -⟩ | ⟨hu, -⟩)
    · exact au.2
    · exact hu.off hx hp
  · rintro t ht ⟨h, hht, hh⟩
    by_cases c0 : colour x p a b h = s (block x p h) ∨ colour x p a b h = s (block x p h) + 2
    · exact ⟨h, hht, Or.inr ⟨hh, c0⟩⟩
    obtain ⟨u, w, hu, hw, uw, rfl⟩ := tri_mem ht hht
    have hu : Orth x h u := hu.2
    have hw : Orth x h w := hw.2
    have uw : Orth x u w := uw.2
    by_cases Hu : Horizontal x p u
    · exact ⟨u, by simp, Or.inr ⟨Hu, by rw [S hh (Or.inl Hu) hu]; exact z2 _ _ _ (colour_hor hx hp X hh (Or.inl Hu) hu) c0⟩⟩
    by_cases Hw : Horizontal x p w
    · exact ⟨w, by simp, Or.inr ⟨Hw, by rw [S hh (Or.inl Hw) hw]; exact z2 _ _ _ (colour_hor hx hp X hh (Or.inl Hw) hw) c0⟩⟩
    have Au : Active x p u := ⟨Hu, fun r e => Hw (on_axis hx e uw)⟩
    have Aw : Active x p w := ⟨Hw, fun r e => Hu (on_axis hx e (osymm uw))⟩
    rcases z3 _ _ _ (z2 _ _ _ (colour_hor hx hp X hh (Or.inr Au) hu) c0) (z2 _ _ _ (colour_hor hx hp X hh (Or.inr Aw) hw) c0)
      (colour_ne hp X ⟨Au, Aw, uw⟩) with e | e
    · exact ⟨u, by simp, Or.inl ⟨Au, by rw [S hh (Or.inr Au) hu]; exact e⟩⟩
    · exact ⟨w, by simp, Or.inl ⟨Aw, by rw [S hh (Or.inr Aw) hw]; exact e⟩⟩

/-- An unmarked choice obeys the prescriptions, if no ray on the line of `p` is asked to be 1. -/
theorem pick_obeys (h1 : ∀ u ∈ P₁, Off x p u) (hx : IsRays x) (hp : p ≠ 0) (n : ∀ g, ¬Marked x p a b P₀ P₁ g (s g)) : Obeys P₀ P₁ (pick x p a b s) := by
  constructor
  · intro u hu hc
    have o : Off x p u := (off_iff hx hp).2 (hc.elim (fun h => Or.inr h.1) fun h => Or.inl h.1)
    exact n _ ⟨u, o, rfl, Or.inl ⟨hu, hc⟩⟩
  · intro u hu
    by_contra hc
    exact n _ ⟨u, h1 u hu, rfl, Or.inr ⟨hu, hc⟩⟩

theorem mem_pick_active (hu : Active x p u) : u ∈ pick x p a b s ↔ colour x p a b u = s (block x p u) := bit_active hu

/-- A ray without a horizontal neighbour is alone in its group. -/
theorem block_alone {v : V} (hx : IsRays x) (hp : p ≠ 0) (hv : Active x p v) (hn : ∀ h, Horizontal x p h → ¬Orth x h v) : block x p u = block x p v ↔ u = v := by
  constructor
  · intro e
    rcases (block_eq hx hp).1 e with rfl | ⟨k, k', -, ⟨hk, f⟩, -⟩
    · rfl
    · rcases f with rfl | ⟨-, o⟩
      · exact absurd hk hv.1
      · exact absurd o (hn _ hk)
  · rintro rfl; rfl

end PrescribedCuts
