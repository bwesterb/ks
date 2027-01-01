import HoleLimits.Main

/-!
# Controls
-/

open Finset TriangleRules SeventyTwo
open scoped InnerProductSpace
namespace HoleLimits

/-- The values in `LossTable` are compatible with each other: some concave nondecreasing function
takes them.  (That one exists above `Q` is what the program certifies.) -/
theorem table_consistent : ∃ U : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) U ∧ MonotoneOn U (Set.Ici 0) ∧
    U (Real.pi / 3) ≤ 0.025087824399 ∧ U (Real.pi / 4) ≤ 0.024022337210 ∧
    0.024022337208 ≤ U (Real.pi / 4) ∧ U (Real.pi / 5) ≤ 0.021047906693 ∧
    U (Real.pi / 6) ≤ 0.018281919199 ∧ 0.018312110193 ≤ U (481 / 480 * (Real.pi / 6)) := by
  have hp := Real.pi_pos
  have aff : ∀ a b : ℝ, ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => a * s + b := fun a b =>
    ⟨convex_Ici 0, fun x _ y _ p q _ _ h => by
      simp only [smul_eq_mul]
      exact le_of_eq (by linear_combination b * h)⟩
  have mon : ∀ a b : ℝ, 0 ≤ a → MonotoneOn (fun s : ℝ => a * s + b) (Set.Ici 0) :=
    fun a b ha x _ y _ h => by simp only; nlinarith
  let A : ℝ → ℝ := fun s => 0.08712 / Real.pi * s + (0.018281919199 - 0.01452)
  let C : ℝ → ℝ := fun s => 0.072 / Real.pi * s + (0.021047906693 - 0.0144)
  let K : ℝ → ℝ := fun s => 0 * s + 0.024022337209
  refine ⟨fun s => min (min (A s) (C s)) (K s), ((aff _ _).inf (aff _ _)).inf (aff _ _), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    exact min_le_min (min_le_min (mon _ _ (by positivity) hx hy h) (mon _ _ (by positivity) hx hy h))
      (mon _ _ le_rfl hx hy h)
  · refine (min_le_right _ _).trans ?_; simp only [K]; norm_num
  · refine (min_le_right _ _).trans ?_; simp only [K]; norm_num
  · refine le_min (le_min ?_ ?_) ?_ <;> simp only [A, C, K] <;> field_simp <;> norm_num
  · refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
    simp only [C]; field_simp; norm_num
  · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    simp only [A]; field_simp; norm_num
  · refine le_min (le_min ?_ ?_) ?_ <;> simp only [A, C, K] <;> field_simp <;> norm_num

/-- The three axes: rays, all covered. -/
theorem axes : Rays FrameCover.ax ∧ ∀ v, Covered FrameCover.ax v := by
  have on := FrameCover.ax_on
  have o : ∀ i j : Fin 3, i ≠ j → (orthGraph FrameCover.ax).Adj i j := fun i j h => ⟨h, on.2 h⟩
  refine ⟨⟨fun i => on.ne_zero i, fun i j h k e => ?_⟩, fun v => ?_⟩
  · have h1 : ⟪FrameCover.ax i, FrameCover.ax j⟫_ℝ = 0 := on.2 h
    have h2 := on.ne_zero j
    have h3 : k ≠ 0 := by rintro rfl; exact h2 (by simpa using e)
    rw [e, real_inner_smul_right] at h1
    exact on.ne_zero i (inner_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h3))
  · fin_cases v
    · exact ⟨1, 2, o _ _ (by decide), o _ _ (by decide), o _ _ (by decide)⟩
    · exact ⟨0, 2, o _ _ (by decide), o _ _ (by decide), o _ _ (by decide)⟩
    · exact ⟨0, 1, o _ _ (by decide), o _ _ (by decide), o _ _ (by decide)⟩

/-- `weight_three` needs a system without colouring: the three axes need no hole. -/
theorem no_hole_needed : Holes FrameCover.ax ∅ ∧ ∑ v ∈ (∅ : Finset (Fin 3)), mult FrameCover.ax v = 0 :=
  ⟨⟨id, fun _ _ _ _ h => h.1⟩, rfl⟩

/-- In `restore` the condition "just one conflict" cannot be dropped: a ray with two conflicts,
one erased and one kept, would be restored into a conflict. -/
theorem one_conflict_needed : ∃ (conf : Fin 4 → Fin 4 → Prop) (s : Fin 4 → ℝ),
    (∀ x y, conf x y → conf y x) ∧ (∀ x y, conf x y → s x ≠ s y) ∧
    ∃ x y z, conf x y ∧ conf x z ∧ (∃ w, conf y w ∧ s w < s y) ∧ (∃ w, conf x w ∧ s w < s x) ∧
      ¬∃ w, conf z w ∧ s w < s z := by
  refine ⟨fun x y => x.val + 1 = y.val ∨ y.val + 1 = x.val, fun i => i.val, ?_, ?_, 1, 2, 0, ?_⟩
  · intro x y h; exact h.symm
  · intro x y h e
    have e' : (x.val : ℝ) = y.val := e
    have : x.val = y.val := by exact_mod_cast e'
    omega
  · refine ⟨by simp, by simp, ⟨1, by simp, by norm_num⟩, ⟨0, by simp, by norm_num⟩, ?_⟩
    rintro ⟨w, -, h⟩
    have h' : (w.val : ℝ) < ((0 : Fin 4).val : ℝ) := h
    have : w.val < (0 : Fin 4).val := by exact_mod_cast h'
    have : w.val < 0 := this
    omega

end HoleLimits
