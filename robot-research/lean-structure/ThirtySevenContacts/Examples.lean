import ThirtySevenContacts.Main
import ThirtyFiveContacts.Examples

/-!
# Controls

* `rect_one`, `not_two_zero`, `not_height_zero`, `not_any_zero`: the three rectangle bounds hold with the constant 1 and fail with the constant 0:
  the hypothesis is neither contradictory nor empty as a kind of statement (its truth at the printed numbers is what the programs calculate).
* `count_fails`: a list with a colouring, on three rays, for which the count is false: "no colouring" is needed.
* `star_met`: three bases through one ray meet all conditions of the hypothesis 041i (`OneHighRay`), and have a colouring as it says.
* `margins`: 36 contacts are excluded by the three sums, 37 are not.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtySevenContacts.Examples
open ThirtyFiveContacts hiding InBin
open Polygon (Frame)
open TwoWinners (numContacts)

lemma prob2_le_one (a b c : ℝ) : prob2 a b c ≤ 1 := by
  obtain ⟨x, y, z, h⟩ := ThirtyFiveContacts.Examples.exists_frame
  have := frames_row h ({0, 1} : Finset (Fin 2)) a ![b, c]
  rw [probU_pair] at this
  exact this ▸ measureReal_le_one

lemma probAny_le_one (a : ℝ) : probAny a ≤ 1 := by
  obtain ⟨x, y, z, h⟩ := ThirtyFiveContacts.Examples.exists_frame
  rw [← frames_any h]; exact measureReal_le_one

/-- **With the constant 1 the three bounds are true.** -/
theorem rect_one : RectBounds 1 1 1 := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => prob2_le_one _ _ _, ⟨fun _ _ => 0, fun i _ α _ β _ => ?_⟩, fun _ _ _ _ => probAny_le_one _⟩
  have c0 : ∀ q : Fin 128, q ≠ 0 → capG (fun _ _ => 0) q α = 0 := fun q hq => by
    unfold capG InGroup share; simp [Ne.symm hq]
  have c1 : capG (fun _ _ => 0) 0 α = probAny α := by unfold capG probAny InGroup; simp
  calc _ ≤ ∑ q, capG (fun _ _ => 0) q α := Finset.sum_le_sum fun q _ => min_le_left _ _
    _ = probAny α := by rw [Finset.sum_eq_single 0 (fun q _ hq => c0 q hq) (by simp), c1]
    _ ≤ 1 := probAny_le_one α

/-- If no two single bases ever clash, 063b would forbid the system of Conway and Kochen. -/
lemma absurd_zero (H : ∀ x y z : E, Frame x y z → ∀ a b, frames.real (won x y z a ∩ won y x z b) ≤ 0) : False := by
  refine ThirtyFiveContacts.Examples.not_clash_zero fun i j _ _ α β _ _ => ?_
  obtain ⟨x, y, z, h⟩ := ThirtyFiveContacts.Examples.exists_frame
  have k : ∀ a b, prob a b ≤ 0 := fun a b => by rw [← frames_bw h]; exact H x y z h a b
  linarith [k α β, k β α]

lemma row_grow {ι : Type} (I : Finset ι) (S : Set (E × E)) {x y z : E} (b : ℝ) {i : ι} (hi : i ∈ I) :
    S ∩ won y x z b ⊆ S ∩ ⋃ l ∈ I, won y x z ((fun _ => b) l) := fun _ hf => ⟨hf.1, mem_iUnion₂.2 ⟨i, hi, hf.2⟩⟩

theorem not_two_zero : ¬TwoBound 0 := fun H => absurd_zero fun x y z h a b =>
  (measureReal_mono (row_grow _ _ b (i := 0) (by simp))).trans
    (row_all h (M := 512) ({0, 1} : Finset (Fin 2)) (fun a b ha hb => by rw [probU_pair]; exact two_off H ha (hb _) (hb _)) a fun _ => b)

theorem not_height_zero : ¬HeightBound 3 0 := fun H => absurd_zero fun x y z h a b =>
  (measureReal_mono (row_grow _ _ b (i := 0) (by simp))).trans
    (row_all h (M := 128) (Finset.univ : Finset (Fin 3)) (fun a b ha hb => height_off H ⟨0, by simp⟩ (by simp) ha hb) a fun _ => b)

theorem not_any_zero : ¬AnyBound 0 := fun H => absurd_zero fun x y z h a b =>
  (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (by
    filter_upwards [won_high h b] with f hf q using ⟨q.1, hf q.2⟩))).trans (any_all h H a)

/-- **"No colouring" is needed**: one base; three rays, a colouring, no contact. -/
theorem count_fails : ∃ (x : Fin 3 → E) (T : Finset (Finset (Fin 3))), BowTies.IsRays x ∧ Turns.Bases x T ∧ (Partial.raysOf T).card ≤ 30 ∧
    ¬GraphUncolourable (orthGraph x) T ∧ ¬37 ≤ numContacts x T := by
  obtain ⟨x, T, hx, hT, -, h0⟩ := ThirtyFiveContacts.Examples.no_colouring_needed
  have h30 : (Partial.raysOf T).card ≤ 30 := (Finset.card_le_univ _).trans (by simp)
  have a : T.card ≤ 1 := by
    refine Finset.card_le_one.2 fun A hA B hB => ?_
    have e : ∀ {A}, A ∈ T → A = Finset.univ := fun {A} hA => (Finset.card_eq_iff_eq_univ A).1 (by rw [(hT A hA).card_eq]; simp)
    rw [e hA, e hB]
  refine ⟨x, T, hx, hT, h30, fun hu => ?_, by omega⟩
  obtain ⟨t, ht, k⟩ := hu {0} (by rintro v rfl w rfl; exact (orthGraph x).loopless.irrefl _)
  have e : t = Finset.univ := (Finset.card_eq_iff_eq_univ t).1 (by rw [(hT t ht).card_eq]; simp)
  exact k 0 (e ▸ Finset.mem_univ _) rfl

/-! ### Three bases through one ray -/

/-- Whole-number rays: `v = (1,0,0)` and six rays orthogonal to it. -/
def cz : Fin 7 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, -1], ![0, 1, 2], ![0, 2, -1]]
noncomputable def cx (i : Fin 7) : E := WithLp.toLp 2 fun j => (cz i j : ℝ)
/-- The three bases. -/
def star : Finset (Finset (Fin 7)) := {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}}

lemma cx_inner (i j : Fin 7) : ⟪cx i, cx j⟫_ℝ = ((∑ k, cz i k * cz j k : ℤ) : ℝ) := by
  simp [cx, PiLp.inner_apply, mul_comm]

lemma cx_adj (i j : Fin 7) : (orthGraph cx).Adj i j ↔ i ≠ j ∧ ∑ k, cz i k * cz j k = 0 := by
  show i ≠ j ∧ ⟪cx i, cx j⟫_ℝ = 0 ↔ _
  rw [cx_inner, Int.cast_eq_zero]

lemma cx_rays : BowTies.IsRays cx := by
  have nz : ∀ i, ∑ k, cz i k * cz i k ≠ 0 := by decide
  have np : ∀ i j, i ≠ j → (∑ k, cz i k * cz j k) ^ 2 ≠ (∑ k, cz i k * cz i k) * ∑ k, cz j k * cz j k := by decide
  refine ⟨fun i h => nz i ?_, fun i j n r h => np i j n ?_⟩
  · have := cx_inner i i; rw [h, inner_zero_left] at this; exact_mod_cast this.symm
  · have e1 := cx_inner i j
    have e2 := cx_inner i i
    have e3 := cx_inner j j
    rw [h, inner_smul_right] at e1
    rw [h, inner_smul_right, real_inner_smul_left] at e3
    rw [e2] at e1 e3
    have : ((∑ k, cz i k * cz j k : ℤ) : ℝ) ^ 2 = ((∑ k, cz i k * cz i k : ℤ) : ℝ) * ((∑ k, cz j k * cz j k : ℤ) : ℝ) := by
      rw [← e1, ← e3]; ring
    exact_mod_cast this

lemma star_marked (v : Fin 7) : OneException.marked star v = star.filter fun A => v ∈ A := by
  unfold OneException.marked; congr

/-- **The hypothesis 041i is not about nothing**: all its conditions are met by three bases through one ray, and its conclusion is true there. -/
theorem star_met : BowTies.IsRays cx ∧ Turns.Bases cx star ∧ (Partial.raysOf star).card ≤ 31 ∧ 3 ≤ (OneException.marked star 0).card ∧
    (∀ w, w ≠ 0 → 2 ≤ (OneException.marked star w).card → (OneException.marked star w).card = 2 ∧ ∀ u, ¬ExtraN cx star w u) ∧
    {u | ExtraN cx star 0 u ∨ SharedMate star 0 u}.ncard ≤ 2 ∧ ¬GraphUncolourable (orthGraph cx) star := by
  have one : ∀ w, w ≠ 0 → (OneException.marked star w).card = 1 := by simp only [star_marked]; decide +kernel
  have three : 3 ≤ (OneException.marked star 0).card := by simp only [star_marked]; decide +kernel
  have mate : ∀ u : Fin 7, u ≠ 0 → ∃ A ∈ star, 0 ∈ A ∧ u ∈ A := by decide +kernel
  refine ⟨cx_rays, fun B hB => ?_, (Finset.card_le_univ _).trans (by simp), three, fun w hw h2 => ?_, ?_, fun hu => ?_⟩
  · have k : ∀ B ∈ star, B.card = 3 ∧ ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∑ k, cz i k * cz j k = 0 := by decide +kernel
    exact ⟨fun i hi j hj n => (cx_adj i j).2 ⟨n, (k B hB).2 i hi j hj n⟩, (k B hB).1⟩
  · rw [one w hw] at h2; omega
  · have : {u | ExtraN cx star 0 u ∨ SharedMate star 0 u} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun u hu => ?_
      rcases hu with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
      · obtain ⟨A, hA, a, b⟩ := mate u h1.ne'
        exact h3 A hA a b
      · rw [one u h1] at h3; omega
    rw [this]; simp
  · obtain ⟨t, ht, k⟩ := hu {0} (by rintro v rfl w rfl; exact (orthGraph cx).loopless.irrefl _)
    have : ∀ t ∈ star, (0 : Fin 7) ∈ t := by decide +kernel
    exact k 0 (this t ht) rfl

/-- **The margins**: the three sums at 36 contacts are below 1; at 37 contacts all three are above 1. -/
theorem margins : (3 * cTwo + 30 * cMax < 1 ∧ cThree + cTwo + 31 * cMax < 1 ∧ cAny + 32 * cMax < 1) ∧
    1 < 3 * cTwo + 31 * cMax ∧ 1 < cThree + cTwo + 32 * cMax ∧ 1 < cAny + 33 * cMax := by
  unfold cTwo cThree cAny cMax; norm_num

end ThirtySevenContacts.Examples
