import FourPairs.General
import ActivePairs.Examples

/-!
# Controls

* `nine_needed`: thirteen bases of whole-number rays that miss a ray, forbid it at one, and contain a ray at a right angle to it four times: "nine" cannot be dropped.
* `three_reached`: twelve such bases with a ray that occurs three times.
* `forces_needed`: four bases through one ray that do not forbid: "cannot be 1" cannot be dropped.
* `row_needed`: numbers that meet all hypotheses of the finite step except the last one.
* `checker_refuses`: the checker refuses the tree if an excluded set is missing, and a certificate with a wrong sign.
No list of nine bases that forbids a ray is known to us, so nothing here shows that the hypotheses of `at_most_three` can be met.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open QuadrantSwitches.Examples (Z3 sys ob good raysOK sets)
open ActivePairs.Examples (LW TW tri mem_sets mem_tri mem3 bases_ok forbids ob_iff)
open ActivePairs (cut)

namespace FourPairs.Examples

lemma through_eq {n : ℕ} (T : List (Fin n × Fin n × Fin n)) (y : Fin n) : through (sets T) y = sets (T.filter (mem3 y)) := by
  ext t
  rw [mem_through, mem_sets, mem_sets]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, h⟩; exact ⟨s, List.mem_filter.2 ⟨hs, mem_tri.1 h⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, (List.mem_filter.1 hs).1, rfl⟩, mem_tri.2 (List.mem_filter.1 hs).2⟩

/-- The rays of `LW` and two more. -/
def L29 : List Z3 := LW ++ [(1, 3, 0), (3, -1, 0)]
def T12 : List (Fin 29 × Fin 29 × Fin 29) := TW.map fun t => (t.1.castLE (by norm_num), t.2.1.castLE (by norm_num), t.2.2.castLE (by norm_num))
def T13 : List (Fin 29 × Fin 29 × Fin 29) := (26, 27, 28) :: T12
def T4 : List (Fin 29 × Fin 29 × Fin 29) := T13.filter (mem3 26)

theorem rays29 : Cutting.IsRays (sys L29 : Fin 29 → E) := cut (QuadrantSwitches.Examples.isRays L29 (by decide +kernel))

/-- **"Nine" is needed**: thirteen bases, none through `0`, forbid `0`; the ray `26` at a right angle to it lies in four of them. -/
theorem nine_needed : ∃ (x : Fin 29 → E) (F : Finset (Finset (Fin 29))), Cutting.IsRays x ∧ (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧ F.card = 13 ∧
    Cutting.Forces x F 0 ∧ ⟪x 0, x 26⟫_ℝ = 0 ∧ (through F 26).card = 4 :=
  ⟨sys L29, sets T13, rays29, bases_ok L29 T13 (by decide +kernel) (by decide +kernel), by decide +kernel,
    forbids L29 T13 (z := 26) (by decide +kernel) (by decide) (by decide +kernel), (ob_iff L29).1 (by decide +kernel), by rw [through_eq]; decide +kernel⟩

/-- Twelve bases with a ray that occurs three times. -/
theorem three_reached : ∃ (x : Fin 29 → E) (F : Finset (Finset (Fin 29))), Cutting.IsRays x ∧ (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧ F.card = 12 ∧
    Cutting.Forces x F 0 ∧ ⟪x 0, x 26⟫_ℝ = 0 ∧ (through F 26).card = 3 :=
  ⟨sys L29, sets T12, rays29, bases_ok L29 T12 (by decide +kernel) (by decide +kernel), by decide +kernel,
    forbids L29 T12 (z := 26) (by decide +kernel) (by decide) (by decide +kernel), (ob_iff L29).1 (by decide +kernel), by rw [through_eq]; decide +kernel⟩

/-- **"Forbids" is needed.** -/
theorem forces_needed : ∃ (x : Fin 29 → E) (F : Finset (Finset (Fin 29))), Cutting.IsRays x ∧ (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧ F.card ≤ 9 ∧
    ⟪x 0, x 26⟫_ℝ = 0 ∧ (through F 26).card = 4 :=
  ⟨sys L29, sets T4, rays29, bases_ok L29 T4 (by decide +kernel) (by decide +kernel), by decide +kernel, (ob_iff L29).1 (by decide +kernel),
    by rw [through_eq]; decide +kernel⟩

/-! ### The finite step without its last hypothesis -/

/-- The context of a slot in the first partition. -/
def c1 (a : ℕ) : Fin 5 := if a ∈ [0, 5, 10] then 0 else if a ∈ [1, 6, 15] then 1 else if a ∈ [4, 9, 14] then 2 else if a ∈ [7, 8, 13] then 3 else 4

/-- Weights at the slopes 0, 1, 2, 3. -/
def wq (a b : ℕ) : ℚ := let w := wc a b; if 16 ≤ w then 1 + (w / 4 % 4 : ℕ) * (w % 4 : ℕ) else (w % 4 : ℕ) - (w / 4 % 4 : ℕ)

/-- Squares of the lengths. -/
def sq1 (a : ℕ) : ℚ := match a with
  | 0 => wq 5 10 / (wq 0 5 * wq 0 10) | 5 => wq 0 10 / (wq 0 5 * wq 5 10) | 10 => wq 0 5 / (wq 0 10 * wq 5 10)
  | 1 => wq 6 15 / (wq 1 6 * wq 1 15) | 6 => wq 1 15 / (wq 1 6 * wq 6 15) | 15 => wq 1 6 / (wq 1 15 * wq 6 15)
  | 4 => wq 9 14 / (wq 4 9 * wq 4 14) | 9 => wq 4 14 / (wq 4 9 * wq 9 14) | 14 => wq 4 9 / (wq 4 14 * wq 9 14)
  | 7 => wq 8 13 / (wq 7 8 * wq 7 13) | 8 => wq 7 13 / (wq 7 8 * wq 8 13) | 13 => wq 7 8 / (wq 7 13 * wq 8 13)
  | 11 => 1 / (wq 11 12) ^ 2 | _ => 1

theorem sq1_ok : ∀ a ∈ Sl, ∀ b ∈ Sl, a ≠ b → c1 a = c1 b → poss a b = true ∧ sq1 a * sq1 b * wq a b ^ 2 = 1 ∧ 0 < wq a b := by decide +kernel
theorem sq1_pos : ∀ a ∈ Sl, 0 < sq1 a := by decide +kernel

/-- **The last hypothesis of `no_arrangement` is needed**: slopes 0, 1, 2, 3 and suitable lengths meet all the others. -/
theorem row_needed : ∃ (M r : ℕ → ℝ) (H : ℕ → ℕ → Prop) (c : ℕ → Fin 5), M 0 = 0 ∧ M 0 < M 1 ∧ M 1 < M 2 ∧ M 2 < M 3 ∧ (∀ a, 0 < r a) ∧ (∀ a b, H a b → H b a) ∧
    (∀ a b, H a b → poss a b = true ∧ r a * r b * wval M (wc a b) = 1) ∧ (∀ k, (Sl.filter fun a => c a = k).length = if k = 4 then 2 else 3) ∧
    (∀ a ∈ Sl, ∀ b ∈ Sl, a ≠ b → c a = c b → H a b) ∧
    ∀ a ∈ Sl, ∀ b ∈ Sl, ∀ a' ∈ Sl, ∀ b' ∈ Sl, H a b → H a' b' → c a = c a' → c b = c b' → c a ≠ c b → a = a' ∧ b = b' := by
  refine ⟨fun i => i, fun a => if a ∈ Sl then √(sq1 a : ℝ) else 1, fun a b => a ∈ Sl ∧ b ∈ Sl ∧ a ≠ b ∧ c1 a = c1 b, c1, by simp, by norm_num, by norm_num, by norm_num,
    fun a => ?_, fun a b h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩, ?_, by decide, fun a ha b hb n h => ⟨ha, hb, n, h⟩,
    fun a _ b _ a' _ b' _ h _ _ _ n => absurd h.2.2.2 n⟩
  · change 0 < if a ∈ Sl then √(sq1 a : ℝ) else 1
    split_ifs with h
    · exact Real.sqrt_pos.2 (by exact_mod_cast sq1_pos a h)
    · exact one_pos
  · rintro a b ⟨ha, hb, n, h⟩
    obtain ⟨h1, h2, h3⟩ := sq1_ok a ha b hb n h
    refine ⟨h1, ?_⟩
    have e : wval (fun i => (i : ℝ)) (wc a b) = (wq a b : ℝ) := by
      unfold wval wq; dsimp only; split_ifs <;> push_cast <;> ring
    have pa : (0 : ℝ) < sq1 a := by exact_mod_cast sq1_pos a ha
    have w0 : (0 : ℝ) < wq a b := by exact_mod_cast h3
    have h2 : (sq1 a : ℝ) * sq1 b * (wq a b : ℝ) ^ 2 = 1 := by exact_mod_cast h2
    simp only [ha, hb, ite_true]
    rw [e, ← Real.sqrt_mul pa.le, ← Real.sqrt_sq w0.le, ← Real.sqrt_mul' _ (sq_nonneg _), h2, Real.sqrt_one]

/-- **The checker refuses** the first tree without the last excluded set, and a certificate with the opposite sign. -/
theorem checker_refuses : T1.check L1 N1.dropLast [] none = false ∧
    (N1.map fun g => (⟨g.es, g.cs.map fun c => (c.1, neg c.2)⟩ : NG)).all (fun g => !g.ok L1) = true := by
  constructor <;> decide +kernel

end FourPairs.Examples
