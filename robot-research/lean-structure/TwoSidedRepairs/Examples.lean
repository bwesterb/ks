import TwoSidedRepairs.Slots
import TwoSidedRepairs.Mono
import ActivePairs.Examples

/-!
# Controls

* `nine_needed`: twelve bases of whole-number rays forbid a ray at one, and at least four of their pair contexts are exceptional.  So "at most two"
  is false without "nine".  The same list meets every hypothesis of the general inequality `one_nat` (with three repairs).
* `forbid_needed`: nine bases that do not forbid the ray: at least six exceptional pair contexts.
* `Omega_refused`: the kernel check refuses an `Ω` or `Γ` that is smaller by one, and `Γ = 0` for table 5.
No list of nine bases that forbids a ray is known to us (027c only gives "at least nine"), so nothing here shows that the hypotheses of
`two_exceptional` can be met.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open QuadrantSwitches.Examples (Z3 sys ob good raysOK sets)
open ActivePairs.Examples (LW TW TN tri mem_sets mem_tri mem3 dis3 dis_tri bases_ok forbids ob_iff)
open Exchange.Examples (dot)
open ActivePairs (cut)

namespace TwoSidedRepairs.Examples

section generic
variable {n : ℕ} (L : List Z3) (T : List (Fin n × Fin n × Fin n))

lemma inner_sys (a b : Fin n) : ⟪(sys L a : E), sys L b⟫_ℝ = (dot (QuadrantSwitches.Examples.pt L a) (QuadrantSwitches.Examples.pt L b) : ℝ) := Exchange.Examples.inner_vec _ _

/-- The ray `u` of `t` has no blocker on the side `up`; `h` is the inactive ray. -/
def lacksOK (v : Fin n) (q : (Fin n × Fin n × Fin n) × Fin n × Fin n × Bool) : Bool :=
  T.contains q.1 && mem3 q.2.1 q.1 && !ob L v q.2.1 && mem3 q.2.2.1 q.1 && ob L v q.2.2.1 && T.all fun s => !dis3 q.1 s ||
    [s.1, s.2.1, s.2.2].all fun y => !ob L q.2.1 y || decide (¬if q.2.2.2 then 0 < dot (QuadrantSwitches.Examples.pt L q.2.2.1) (QuadrantSwitches.Examples.pt L y) * dot (QuadrantSwitches.Examples.pt L v) (QuadrantSwitches.Examples.pt L y) else
      dot (QuadrantSwitches.Examples.pt L q.2.2.1) (QuadrantSwitches.Examples.pt L y) * dot (QuadrantSwitches.Examples.pt L v) (QuadrantSwitches.Examples.pt L y) < 0)

lemma exceptional_of {v : Fin n} {q : (Fin n × Fin n × Fin n) × Fin n × Fin n × Bool} (h : lacksOK L T v q = true) :
    tri q.1 ∈ exceptional (sys L : Fin n → E) v (sets T) (Blocker (sys L) v (fun a b => ⟪(sys L a : E), sys L b⟫_ℝ = 0) (sets T)) := by
  classical
  simp only [lacksOK, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ob_iff, List.contains_iff_mem, ← mem_tri] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have ht : tri q.1 ∈ sets T := (mem_sets T).2 ⟨_, h1, rfl⟩
  refine mem_exceptional.2 ⟨ht, ⟨q.2.2.1, h4, h5⟩, q.2.1, h2, h3, q.2.2.2, q.2.2.1, h4, h5, ?_⟩
  rintro y ⟨-, r, B, hB, dj, hy⟩ sd
  obtain ⟨s, hs, rfl⟩ := (mem_sets T).1 hB
  have k := List.all_eq_true.1 h6 s hs
  rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ← dis_tri, List.all_eq_true] at k
  have k := k.resolve_left (not_not.2 dj) y (by simpa [tri] using hy)
  rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ob_iff, decide_eq_true_eq] at k
  refine k.resolve_left (not_not.2 r) ?_
  unfold Side at sd
  rw [inner_sys, inner_sys] at sd
  split_ifs at sd ⊢ <;> exact_mod_cast sd

lemma many {v : Fin n} (Q : List ((Fin n × Fin n × Fin n) × Fin n × Fin n × Bool)) (h : Q.all (lacksOK L T v) = true) :
    (Q.map fun q => tri q.1).toFinset ⊆ exceptional (sys L : Fin n → E) v (sets T)
      (Blocker (sys L) v (fun a b => ⟪(sys L a : E), sys L b⟫_ℝ = 0) (sets T)) := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
  exact exceptional_of L T (List.all_eq_true.1 h q hq)
end generic

theorem retained_all {V : Type} (x : V → E) : Retained x fun a b => ⟪x a, x b⟫_ℝ = 0 :=
  ⟨fun a b h => by rw [real_inner_comm]; exact h, fun _ _ h => h⟩

def QW : List ((Fin 27 × Fin 27 × Fin 27) × Fin 27 × Fin 27 × Bool) :=
  [((1, 10, 20), 20, 10, false), ((4, 8, 22), 22, 8, false), ((8, 16, 19), 19, 8, true), ((10, 14, 17), 17, 10, true)]
def QN : List ((Fin 27 × Fin 27 × Fin 27) × Fin 27 × Fin 27 × Bool) :=
  ((6, 21, 26), 21, 26, true) :: ((12, 18, 26), 18, 26, true) :: QW

/-- **"Nine" is needed.** -/
theorem nine_needed : ∃ (x : Fin 27 → E) (F : Finset (Finset (Fin 27))) (R : Fin 27 → Fin 27 → Prop), Cutting.IsRays x ∧
    (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧ Retained x R ∧ Forbids R F 0 ∧ F.card = 12 ∧ 4 ≤ (exceptional x 0 F (Blocker x 0 R F)).card := by
  have r : raysOK LW 27 = true := by decide +kernel
  refine ⟨sys LW, sets TW, fun a b => ⟪(sys LW a : E), sys LW b⟫_ℝ = 0, cut (QuadrantSwitches.Examples.isRays LW r),
    bases_ok LW TW (by decide +kernel) (by decide +kernel), retained_all _, fun c h1 h2 => ?_, by decide +kernel, ?_⟩
  · exact forbids LW TW (z := 26) (by decide +kernel) (by decide) (by decide +kernel) c h2 h1
  · exact le_trans (by decide +kernel) (Finset.card_le_card (many LW TW QW (by decide +kernel)))

/-- **"Forbids" is needed**: nine bases, six exceptional pair contexts. -/
theorem forbid_needed : ∃ (x : Fin 27 → E) (F : Finset (Finset (Fin 27))) (R : Fin 27 → Fin 27 → Prop), Cutting.IsRays x ∧
    (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧ Retained x R ∧ F.card = 9 ∧ 6 ≤ (exceptional x 0 F (Blocker x 0 R F)).card := by
  have r : raysOK LW 27 = true := by decide +kernel
  refine ⟨sys LW, sets TN, fun a b => ⟪(sys LW a : E), sys LW b⟫_ℝ = 0, cut (QuadrantSwitches.Examples.isRays LW r),
    bases_ok LW TN (by decide +kernel) (by decide +kernel), retained_all _, by decide +kernel, ?_⟩
  exact le_trans (by decide +kernel) (Finset.card_le_card (many LW TN QN (by decide +kernel)))

/-- **The hypotheses of the general inequality can be met**, with three repairs. -/
theorem inequality_met : ∃ (x : Fin 27 → E) (F M : Finset (Finset (Fin 27))) (R : Fin 27 → Fin 27 → Prop), Cutting.IsRays x ∧
    (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧ Retained x R ∧ Forbids R F 0 ∧ M ⊆ exceptional x 0 F (Blocker x 0 R F) ∧ M.card = 3 := by
  obtain ⟨x, F, R, h1, h2, h3, h4, -, h5⟩ := nine_needed
  obtain ⟨M, hM, hc⟩ := Finset.exists_subset_card_eq (show 3 ≤ (exceptional x 0 F (Blocker x 0 R F)).card by omega)
  exact ⟨x, F, M, R, h1, h2, h3, h4, hM, hc⟩

set_option maxRecDepth 100000 in
/-- **The check refuses** a smaller `Ω` (by 1), and `Γ = 0` for table 5: the correction of 056al is needed in this argument. -/
theorem Omega_refused : sideOK NineRequired.table3 [1123009563] J3 [] = false ∧
    sideOK NineRequired.table5 O5 J5 [] = false ∧ sideOK NineRequired.table5 O5 J5 [172409192, 43214369] = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end TwoSidedRepairs.Examples
