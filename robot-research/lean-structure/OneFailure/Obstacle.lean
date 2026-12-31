import OneFailure.Check
import OneFailure.More
import CriticalFields.MotionMain

/-!
# The obstacle really occurs beyond thirty rays: a selection in the ray-critical system of 36 rays that does not generate alone

The 36 rays in whole numbers of `Fields.moving36` (`CriticalFields.start36`; every ray is needed).  `S36` has ten rays and meets every base except the last one, {27, 31, 34}.
It reaches all rays but these three: the obstacle of `Obstacle`, in its smallest form.  With any one of the three it generates everything.  So the order bound (or some other
condition) cannot be left out in `alone_or_obstacle` in favour of "`S` alone generates"; below thirty-one rays no example is known, since no such system is known.
-/

open TriangleRules PathsGenerate.Checker CriticalFields SevenPairs

namespace OneFailure.Obstacle36

open Check

set_option maxRecDepth 100000

def nb (i : ℕ) : ℕ := Fields.nbrs.getD i 0

theorem base_ok : (Fields.tris.all fun t => Fields.joined t.1 t.2.1 && (Fields.joined t.1 t.2.2 && Fields.joined t.2.1 t.2.2)) = true := by decide +kernel

theorem all_ok : ∀ a b, Fields.joined a b = true → ∀ c, Fields.joined a c = true → Fields.joined b c = true → ∃ t ∈ Fields.tris, ({a, b, c} : Finset (Fin 36)) = tset t := by
  decide +kernel

theorem model : Model (orthGraph start36) nb Fields.tris where
  adj i j := start36_joined i j
  small := by decide +kernel
  base t ht := by
    have h := List.all_eq_true.1 base_ok t ht
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨(start36_joined _ _).2 h.1, (start36_joined _ _).2 h.2.1, (start36_joined _ _).2 h.2.2⟩
  all a b h1 c h2 h3 := all_ok a b ((start36_joined _ _).1 h1) c ((start36_joined _ _).1 h2) ((start36_joined _ _).1 h3)

/-- The rays 3, 4, 5, 10, 17, 22, 23, 26, 29, 32. -/
def s36 : ℕ := 4911662136
def S36 : Set (Fin 36) := bits 36 s36
def F36 : Fin 3 → Fin 36 := ![27, 31, 34]

theorem s36_list : ∀ v : Fin 36, v ∈ S36 ↔ v ∈ ([3, 4, 5, 10, 17, 22, 23, 26, 29, 32] : List (Fin 36)) := by
  have : ∀ v : Fin 36, s36.testBit v = true ↔ v ∈ ([3, 4, 5, 10, 17, 22, 23, 26, 29, 32] : List (Fin 36)) := by decide +kernel
  exact this

theorem oneFailure : IsOneFailure (orthGraph start36) S36 F36 := by
  have h0 : ((27, 31, 34) : Tri 36) ∈ Fields.tris := by decide +kernel
  exact valid_sound model h0 (by decide +kernel)

def adj : List (ℕ × ℕ) := (List.range 36).map fun v => (2 ^ v, nb v)

theorem adj_ok : Lists (orthGraph start36) adj := by
  refine lists_of (fun i => ?_) (by simp [adj])
  have e : adj.getD i.1 (0, 0) = (2 ^ i.1, nb i) := by simp [adj, List.getD_eq_getElem?_getD]
  rw [e]
  exact ⟨rfl, fun j hj => (model.adj i j).2 hj, model.small i⟩

/-- What the selection reaches: everything but the missed base. -/
theorem reached_eq : reached start36 S36 = (Set.range F36)ᶜ := by
  apply Set.Subset.antisymm
  · have k : ∀ v a b : Fin 36, (v = 27 ∨ v = 31 ∨ v = 34) → Fields.joined v a = true → Fields.joined v b = true → a ≠ b → (a = 27 ∨ a = 31 ∨ a = 34) ∨ (b = 27 ∨ b = 31 ∨ b = 34) := by
      have : ∀ v : Fin 36, (v = 27 ∨ v = 31 ∨ v = 34) → ∀ a, Fields.joined v a = true → ∀ b, Fields.joined v b = true → a ≠ b → (a = 27 ∨ a = 31 ∨ a = 34) ∨ (b = 27 ∨ b = 31 ∨ b = 34) := by
        decide +kernel
      exact fun v a b h1 h2 h3 h4 => this v h1 a h2 b h3 h4
    have r : ∀ v, v ∈ Set.range F36 ↔ (v = 27 ∨ v = 31 ∨ v = 34) := fun v => by simp [F36]; tauto
    refine reached_least (fun v hv hF => ?_) fun v a ha b hb hab h1 h2 hv => ?_
    · obtain ⟨i, rfl⟩ := hF; exact oneFailure.out i hv
    · rcases k v a b ((r v).1 hv) ((start36_joined _ _).1 h1) ((start36_joined _ _).1 h2) hab with h | h
      exacts [ha ((r a).2 h), hb ((r b).2 h)]
  · have hC : PathsGenerate.Closed (orthGraph start36) (reached start36 S36) := fun v a b ha hb hab h1 h2 => .perp v a b ha hb hab h1 h2
    have := close_sub adj_ok hC 40 s36 fun v hv => .start v hv
    refine fun v hv => this ?_
    have k : ∀ v : Fin 36, v = 27 ∨ v = 31 ∨ v = 34 ∨ (close adj 40 s36).testBit v = true := by decide +kernel
    rcases k v with e | e | e | e
    exacts [absurd ⟨0, e.symm⟩ hv, absurd ⟨1, e.symm⟩ hv, absurd ⟨2, e.symm⟩ hv, e]

theorem critical : OneCut.RayCritical start36 := ⟨start36_isCriticalKS.ks, start36_isCriticalKS.critical.needed⟩

/-- With one axis the closure is everything. -/
theorem with_axis (i : Fin 3) : reached start36 (insert (F36 i) S36) = Set.univ := by
  have sub : S36 ⊆ reached start36 (insert (F36 i) S36) := fun v hv => .start v (Or.inr hv)
  refine Set.eq_univ_of_forall fun v => ?_
  by_cases hv : v ∈ Set.range F36
  · obtain ⟨j, rfl⟩ := hv
    exact axes_reached critical.ks oneFailure sub (.start _ (Or.inl rfl)) j
  · exact reached_mono sub (reached_eq ▸ hv)

/-- **The obstacle occurs**: a ray-critical system (36 rays), a selection with one failure that does not generate alone, though it does with any one ray of the missed
base; what is left out is exactly the missed base. -/
theorem obstacle_occurs : OneCut.RayCritical start36 ∧ IsOneFailure (orthGraph start36) S36 F36 ∧ (∀ i, reached start36 (insert (F36 i) S36) = Set.univ) ∧
    reached start36 S36 ≠ Set.univ ∧ (reached start36 S36)ᶜ = Set.range F36 ∧ Obstacle start36 S36 F36 := by
  have ne : reached start36 S36 ≠ Set.univ := fun e => by
    have : F36 0 ∈ reached start36 S36 := e ▸ Set.mem_univ _
    rw [reached_eq] at this
    exact this ⟨0, rfl⟩
  exact ⟨critical, oneFailure, with_axis, ne, by rw [reached_eq, compl_compl],
    (obstacle critical.ks oneFailure (inBase_of_critical critical) (with_axis 0)).resolve_left ne⟩

end OneFailure.Obstacle36
