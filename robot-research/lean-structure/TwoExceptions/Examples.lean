import TwoExceptions.General
import TwoExceptions.Graph28
import TwoExceptions.Peres
import OneFailure.Obstacle
import UnreachedComponent.Examples

/-!
# Controls

* `island36`: in the ray-critical system of 36 rays (19 bases) a **real island** (all rays at less than 45 degrees from the pole (3, -1, 1)) leaves out exactly the missed base: the first
  exception occurs, with every hypothesis except the two size bounds.  `config36`: it is a configuration; only `Selectable` fails there.
* `conway_kochen`, `Peres.alone`: 31 and 33 rays: every selection (66 and 200), so every island, recovers everything.
* `three_labels`: with three lost labels a repair can be impossible (the pentagon): "at least three" in `Sides.third_label` cannot be improved from the graph on `O` alone.
* `Graph28.signs_needed`: without the signs the search statement is false.
-/

open scoped InnerProductSpace
open TriangleRules OneFailure SevenPairs PathsGenerate.Checker CriticalFields

namespace TwoExceptions.Examples

open UnreachedComponent OneFailure.Check

set_option maxRecDepth 100000

/-! ### 36 rays -/

/-- The rays 3, 4, 5, 10, 17, 22, 23, 26, 32, 34. -/
def sI : ℕ := 21554660408
def SI : Set (Fin 36) := bits 36 sI
def FI : Fin 3 → Fin 36 := ![29, 30, 35]

theorem one36 : IsOneFailure (orthGraph start36) SI FI :=
  valid_sound Obstacle36.model (t₀ := (29, 30, 35)) (by decide +kernel) (by decide +kernel)

theorem inner36 (v w : Fin 36) : ⟪start36 v, start36 w⟫_ℝ = ((∑ i, Fields.moving36 v i * Fields.moving36 w i : ℤ) : ℝ) := Fields.inner_intRay _ _

/-- **`SI` is an island**: the rays at less than 45 degrees from the pole (3, -1, 1). -/
theorem is_island (v : Fin 36) : v ∈ SI ↔ ⟪Fields.intRay ![3, -1, 1], Fields.intRay ![3, -1, 1]⟫_ℝ * ⟪start36 v, start36 v⟫_ℝ < 2 * ⟪Fields.intRay ![3, -1, 1], start36 v⟫_ℝ ^ 2 := by
  have k : ∀ v : Fin 36, sI.testBit v = true ↔ (∑ i, (![3, -1, 1] : Fin 3 → ℤ) i * (![3, -1, 1] : Fin 3 → ℤ) i) * (∑ i, Fields.moving36 v i * Fields.moving36 v i) <
      2 * (∑ i, (![3, -1, 1] : Fin 3 → ℤ) i * Fields.moving36 v i) ^ 2 := by decide +kernel
  rw [inner36, Fields.inner_intRay, show start36 v = Fields.intRay (Fields.moving36 v) from rfl, Fields.inner_intRay]
  exact (k v).trans (by exact_mod_cast Iff.rfl)

theorem positive36 : IslandField.Positive start36 SI := by
  have k : ∀ v w : Fin 36, sI.testBit v = true → sI.testBit w = true → 0 < ∑ i, Fields.moving36 v i * Fields.moving36 w i := by decide +kernel
  refine ⟨fun _ => 1, fun v hv w hw => ?_⟩
  rw [one_smul, one_smul, inner36]
  exact_mod_cast k v w hv hw

/-- With the axis 29 the closure is everything. -/
theorem gen36 : reached start36 (insert (FI 0) SI) = Set.univ := by
  have e : insert (FI 0) SI = bits 36 (sI ||| 2 ^ 29) := by
    have k : ∀ v : Fin 36, (sI ||| 2 ^ 29).testBit v = true ↔ v = 29 ∨ sI.testBit v = true := by decide +kernel
    ext v; exact (k v).symm
  rw [e]
  exact reached_of_close Obstacle36.adj_ok (by decide +kernel)

/-- Alone it does not reach 29. -/
theorem not36 : reached start36 SI ≠ Set.univ := by
  have k : ∀ v : Fin 36, (v = 29 ∨ v = 30 ∨ v = 35) → ∀ a, Fields.joined v a = true → ∀ b, Fields.joined v b = true → a ≠ b → (a = 29 ∨ a = 30 ∨ a = 35) ∨ (b = 29 ∨ b = 30 ∨ b = 35) := by
    decide +kernel
  have r : ∀ v, v ∈ Set.range FI ↔ (v = 29 ∨ v = 30 ∨ v = 35) := fun v => by simp [FI]; tauto
  have sub : reached start36 SI ⊆ (Set.range FI)ᶜ := by
    refine reached_least (fun v hv hF => ?_) fun v a ha b hb hab h1 h2 hv => ?_
    · obtain ⟨i, rfl⟩ := hF; exact one36.out i hv
    · rcases k v ((r v).1 hv) a ((start36_joined _ _).1 h1) b ((start36_joined _ _).1 h2) hab with h | h
      exacts [ha ((r a).2 h), hb ((r b).2 h)]
  intro e
  exact sub (e ▸ Set.mem_univ (FI 0)) ⟨0, rfl⟩

theorem obstacle36 : Obstacle start36 SI FI := (obstacle Obstacle36.critical.ks one36 (inBase_of_critical Obstacle36.critical) gen36).resolve_left not36

/-- The number of rays left out is three. -/
theorem three36 : (outside start36 SI).ncard = 3 := by
  have h1 : bits 36 (close Obstacle36.adj 40 sI) ⊆ reached start36 SI :=
    close_sub Obstacle36.adj_ok (fun v a b ha hb hab h1 h2 => .perp v a b ha hb hab h1 h2) 40 sI fun v hv => .start v hv
  have k : ∀ v : Fin 36, v = 29 ∨ v = 30 ∨ v = 35 ∨ (close Obstacle36.adj 40 sI).testBit v = true := by decide +kernel
  have sub : outside start36 SI ⊆ Set.range FI := fun v hv => by
    rcases k v with e | e | e | e
    exacts [⟨0, e.symm⟩, ⟨1, e.symm⟩, ⟨2, e.symm⟩, absurd (h1 e) hv]
  rw [Set.Subset.antisymm sub (axes_out obstacle36)]
  exact axes_card one36

/-- **The first exception occurs, for a real island**: a ray-critical system of 36 rays, `SI` an island selection with positive products; it leaves out exactly the missed base. -/
theorem island36 : OneCut.RayCritical start36 ∧ IsOneFailure (orthGraph start36) SI FI ∧ IslandField.Positive start36 SI ∧ reached start36 SI ≠ Set.univ ∧ JustF start36 SI FI :=
  ⟨Obstacle36.critical, one36, positive36, not36, justF Obstacle36.critical one36 obstacle36 (onlyF Obstacle36.critical one36 obstacle36 three36)⟩

/-- **The premises `Config` can be met**, by this system, with three vertices in `O`; so the search statement is false without a lower bound for `O` ... -/
theorem config36 : Config (orthGraph start36) SI (outside start36 SI) FI (mu start36 SI) (blk start36 SI) := config Obstacle36.critical one36 obstacle36 positive36

/-- ... or without `Selectable`: here `R ∪ F` is everything and has no colouring at all. -/
theorem not_selectable36 : ¬Selectable (orthGraph start36) SI (outside start36 SI) FI (blk start36 SI) := by
  intro h
  have h3 : (3 : Fin 36) ∈ SI := show sI.testBit 3 = true by decide +kernel
  obtain ⟨c, hc, -, i, hi⟩ := h 3 h3
  obtain ⟨u, -, hu⟩ := (onlyF Obstacle36.critical one36 obstacle36 three36).2
  have o := obstacle36
  have e : u i = blk start36 SI (FI i) := nbr o (o.axes i) (subset_reached (hu i).1) (by
    have : u i ∈ {w | (orthGraph start36).Adj (FI i) w} := by rw [(hu i).2.1]; exact Or.inl rfl
    exact this)
  have e2 : (outside start36 SI)ᶜ = reached start36 SI := compl_compl _
  exact hi (e ▸ (hu i).2.2 c (e2 ▸ hc))

/-! ### 31 and 33 rays -/

/-- **Conway and Kochen**: every selection with one failure recovers all 31 rays. -/
theorem conway_kochen {S : Set (Fin 31)} {F : Fin 3 → Fin 31} (h : IsOneFailure (orthGraph Exchange.Examples.ck) S F) : reached Exchange.Examples.ck S = Set.univ :=
  ConwayKochen.alone h

/-! ### Three labels -/

/-- **Two labels can always be repaired, three cannot**: in the graph of the second exception the axis 0 (label s) and one member of each of the two pairs (two further labels) always
contain a right angle. -/
theorem three_labels : Outer (UnreachedComponent.Examples.gr 7 pentagon) Set.univ (UnreachedComponent.Examples.ax 7) UnreachedComponent.Examples.mu7 ∧
    Shut (UnreachedComponent.Examples.gr 7 pentagon) Set.univ UnreachedComponent.Examples.mu7 0 :=
  ⟨UnreachedComponent.Examples.pentagon_passes.1.outer, UnreachedComponent.Examples.shut_gr (by decide +kernel)⟩

end TwoExceptions.Examples
