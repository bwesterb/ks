import TwoColumns.Main

/-!
# Controls

* `rigid_exists`, `prism_exists`: the two configurations of section 2 exist, so `Rigid` and `Prism` can be met.
* `colour_needed`: `AnyTwo` is false without "no colouring": the 25 rays of 057zzay, whose sixteen bases have exactly two rays in an odd number of them.
* `six_missing`: the six strings of the table of section 5 are really missing, so the search of section 6 is needed for them.
-/

open TriangleRules Finset ParityBlocks

namespace TwoColumns

set_option maxRecDepth 100000

theorem rigid_exists : ∃ x : Fin 18 → E, Rigid x univ id := by
  obtain ⟨x, hx⟩ := eighteen.1
  exact ⟨x, Function.injective_id, hx, by ext; simp⟩

theorem prism_exists : ∃ x : Fin 17 → E, Prism x univ id := by
  obtain ⟨x, hx⟩ := eighteen.1
  exact ⟨fun v => x v.castSucc, Function.injective_id, hx.old, subset_univ _, fun t _ _ v _ => by simp⟩

/-- **"No colouring" is needed in `AnyTwo`.** -/
theorem colour_needed : ¬∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 31 → SevenAndThree.RealRays x → Bases x T →
    ∀ v w : V, LinearIndependent (ZMod 2) fun t : T => EqualPairs.rowOff v w t.1 := fun h => by
  obtain ⟨x, hx, -, -, -, -, -, -, -, b, bd, -⟩ := twentyFive
  have li := h (Fin 25) x (fam sixteen) (by decide) hx (fun t ht => (b t).2 ht) 0 1
  rw [Fintype.linearIndependent_iff] at li
  have z : ∀ u, ∑ t ∈ fam sixteen, EqualPairs.rowOff (0 : Fin 25) 1 t u = 0 := fun u => by
    have e : ¬Odd (EvenBases.mult (fam sixteen) u.1) := fun k => by
      have := mem_boundary.2 k; rw [bd, mem_insert, mem_singleton] at this; exact this.elim u.2.1 u.2.2
    rw [Nat.not_odd_iff_even, ← ZMod.natCast_eq_zero_iff_even, EvenBases.mult, card_filter] at e
    push_cast at e; exact e
  have := li (fun _ => 1) (by
    ext u
    simp only [one_smul, Finset.sum_apply, Pi.zero_apply]
    rw [← z u]; exact sum_coe_sort (fam sixteen) fun t => EqualPairs.rowOff (0 : Fin 25) 1 t u) ⟨{0, 2, 3}, by decide +kernel⟩
  exact one_ne_zero this

/-- **The six strings are missing**: no colouring of the eighteen rays has exactly the ray `m` and the terminal `j` among the terminals and `m`. -/
theorem six_missing : ∀ x, Placed eleven x → ∀ e ∈ six, ∀ S ∈ colourings x, ¬(e.1 ∈ S ∧ S ∩ ends3 = {e.2}) := fun x hx e he S hS => by
  have k := colourings_eq table11 (adj18 hx) ok11
  rw [k, mem_coe] at hS
  rw [found, List.mem_toFinset, List.mem_map] at hS
  obtain ⟨s, hs, rfl⟩ := hS
  have key : ∀ s ∈ branch (near eleven) eleven [], ∀ e ∈ six, e.1 ∈ s → e.2 ∈ s → ∃ j ∈ [(1 : Fin 18), 2, 17], j ≠ e.2 ∧ j ∈ s := by decide +kernel
  rintro ⟨a, b⟩
  have c : e.2 ∈ s.toFinset ∩ ends3 := by rw [b]; simp
  obtain ⟨j, j1, j2, j3⟩ := key s hs e he (List.mem_toFinset.1 a) (List.mem_toFinset.1 (mem_inter.1 c).1)
  have : j ∈ s.toFinset ∩ ends3 := mem_inter.2 ⟨List.mem_toFinset.2 j3, by simpa [ends3] using j1⟩
  rw [b, mem_singleton] at this; exact j2 this

end TwoColumns
