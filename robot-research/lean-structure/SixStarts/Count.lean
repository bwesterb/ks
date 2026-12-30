import SixStarts.Contacts

/-!
# Seven starts: the sums over the steps (math-model 034b)

`d`, `t`, `h`: vertices, bases and (ordered) right angles gained in a step, `δ = ff d - d`.
`arith_rest`: seven steps, 30 rays, 13 bases and at least 57 right angles leave three cases.
-/

namespace SixStarts

open Classical NoFourfold SevenStarts

lemma ff_lin {d : ℕ} (h3 : 3 ≤ d) (h9 : d ≤ 9) : d ≤ ff d ∧ (4 < d ∨ ff d ≤ d) ∧ (6 < d ∨ ff d ≤ d + 1) ∧
    (7 < d ∨ ff d ≤ d + 2) ∧ (8 < d ∨ ff d ≤ d + 3) ∧ ff d ≤ d + 4 ∧ 3 * ff d + 6 ≤ 5 * d := by
  interval_cases d <;> simp [ff]

/-- What one step gives: `d` vertices, `t` bases, `h` ordered pairs; `p`: before the last phase. -/
structure Gain (p : Prop) (d t h : ℕ) : Prop where
  three : 3 ≤ d
  bases : t + 2 ≤ d
  pairs : h ≤ 2 * d + 2 * ff d
  pre : p → h + 2 ≤ 2 * d + 2 * ff d
  full : t + 2 = d → p → d ≤ 5 ∧ h + 2 ≤ 4 * d
  last : t + 2 = d → ¬p → d = 3 ∧ h ≤ 12

/-- The first step. -/
structure First (d t h : ℕ) : Prop where
  pairs : h + 4 ≤ 2 * d + 2 * ff d
  full : t + 2 = d → d ≤ 4 ∧ h + 4 ≤ 4 * d

section Arith
variable {P : ℕ} {d t h : ℕ → ℕ} (hP : 1 ≤ P) (hP7 : P ≤ 7) (hg : ∀ i < 7, Gain (i < P) (d i) (t i) (h i))
  (hf : First (d 0) (t 0) (h 0))
include hP hP7 hg hf

omit hP hP7 in
/-- `3h ≤ 16d - 12` in every step. -/
lemma arith_all {n : ℕ} (hn : 3 + ∑ i ∈ Finset.range 7, d i = n) (h30 : n ≤ 30) :
    3 * ∑ i ∈ Finset.range 7, h i + 144 ≤ 16 * n := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hn ⊢
  have a : ∀ i < 7, 3 ≤ d i := fun i hi => (hg i hi).three
  have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega); have a3 := a 3 (by omega)
  have a4 := a 4 (by omega); have a5 := a 5 (by omega); have a6 := a 6 (by omega)
  have b : ∀ i < 7, d i ≤ 9 → 3 * h i + 12 ≤ 16 * d i := fun i hi h9 => by
    have := (ff_lin (a i hi) h9).2.2.2.2.2.2; have := (hg i hi).pairs; omega
  have b1 := b 1 (by omega) (by omega); have b2 := b 2 (by omega) (by omega)
  have b3 := b 3 (by omega) (by omega); have b4 := b 4 (by omega) (by omega)
  have b5 := b 5 (by omega) (by omega); have b6 := b 6 (by omega) (by omega)
  have b0 := (ff_lin a0 (by omega)).2.2.2.2.2.2
  have c0 := hf.pairs
  omega

/-- All steps full: `T = n - 16`. -/
lemma arith_full {n : ℕ} (hn : 3 + ∑ i ∈ Finset.range 7, d i = n)
    (ht : n ≤ 1 + ∑ i ∈ Finset.range 7, t i + 16) :
    ∑ i ∈ Finset.range 7, h i + 16 ≤ 4 * n ∧ (n = 30 → ∑ i ∈ Finset.range 7, h i + 22 ≤ 4 * n) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hn ht ⊢
  have a : ∀ i < 7, t i + 2 ≤ d i := fun i hi => (hg i hi).bases
  have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega); have a3 := a 3 (by omega)
  have a4 := a 4 (by omega); have a5 := a 5 (by omega); have a6 := a 6 (by omega)
  have b : ∀ i < 7, t i + 2 = d i → (i < P ∧ d i ≤ 5 ∧ h i + 2 ≤ 4 * d i) ∨ (P ≤ i ∧ d i = 3 ∧ h i ≤ 12) := by
    intro i hi e
    by_cases p : i < P
    · exact Or.inl ⟨p, (hg i hi).full e p⟩
    · exact Or.inr ⟨by omega, (hg i hi).last e p⟩
  have b1 := b 1 (by omega) (by omega); have b2 := b 2 (by omega) (by omega)
  have b3 := b 3 (by omega) (by omega); have b4 := b 4 (by omega) (by omega)
  have b5 := b 5 (by omega) (by omega); have b6 := b 6 (by omega) (by omega)
  have c0 := hf.full (by omega)
  clear b hg a hf
  constructor
  · omega
  · intro h30
    interval_cases P <;> simp at b1 b2 b3 b4 b5 b6 <;> omega

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
/-- **30 rays, 13 bases, at least 57 right angles.**  One step `j` is not full.  Either at least five loose
bases are left for the last phase, or four and there are 57 right angles, or everything is extreme. -/
lemma arith_rest (hn : ∑ i ∈ Finset.range 7, d i = 27) (ht : 12 ≤ ∑ i ∈ Finset.range 7, t i)
    (ht' : ∑ i ∈ Finset.range 7, t i ≤ 12) (hh : 108 ≤ ∑ i ∈ Finset.range 7, h i)
    (hev : ∃ m, ∑ i ∈ Finset.range 7, h i = 2 * m) :
    ∃ j < 7, (∀ i < 7, i ≠ j → t i + 2 = d i) ∧
      (5 ≤ ((Finset.range 7).filter fun i => P ≤ i ∧ i ≠ j).card ∨
        (((Finset.range 7).filter fun i => P ≤ i ∧ i ≠ j).card = 4 ∧ ∑ i ∈ Finset.range 7, h i = 108) ∨
        (P ≤ 3 ∧ P ≤ ((Finset.range 7).filter fun i => P ≤ i ∧ i ≠ j).card ∧
          ∀ i < P, d i = 3 ∧ t i = 1 ∧ (1 ≤ i → 10 ≤ h i))) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hn ht ht' hh hev ⊢
  obtain ⟨m, hev⟩ := hev
  have a : ∀ i < 7, t i + 2 ≤ d i := fun i hi => (hg i hi).bases
  have a0 := a 0 (by omega); have a1 := a 1 (by omega); have a2 := a 2 (by omega); have a3 := a 3 (by omega)
  have a4 := a 4 (by omega); have a5 := a 5 (by omega); have a6 := a 6 (by omega)
  have g3 : ∀ i < 7, 3 ≤ d i := fun i hi => (hg i hi).three
  have g0 := g3 0 (by omega); have g1 := g3 1 (by omega); have g2 := g3 2 (by omega); have g4 := g3 4 (by omega)
  have g5 := g3 5 (by omega); have g6 := g3 6 (by omega); have g3 := g3 3 (by omega)
  obtain ⟨j, hj, ej⟩ : ∃ j < 7, t j + 3 = d j := by
    by_contra hc
    push Not at hc
    have := hc 0 (by omega); have := hc 1 (by omega); have := hc 2 (by omega); have := hc 3 (by omega)
    have := hc 4 (by omega); have := hc 5 (by omega); have := hc 6 (by omega)
    omega
  have full : ∀ i < 7, i ≠ j → t i + 2 = d i := by
    intro i hi hij
    interval_cases j <;> interval_cases i <;> first | exact absurd rfl hij | omega
  refine ⟨j, hj, full, ?_⟩
  -- the bounds for the steps
  have b : ∀ i < 7, (i ≠ j → (i < P → d i ≤ 5 ∧ h i + 2 ≤ 4 * d i) ∧ (P ≤ i → d i = 3 ∧ h i ≤ 12)) := by
    intro i hi hij
    exact ⟨(hg i hi).full (full i hi hij), fun p => (hg i hi).last (full i hi hij) (by omega)⟩
  have bj : (h j ≤ 2 * d j + 2 * ff (d j)) ∧ (j < P → h j + 2 ≤ 2 * d j + 2 * ff (d j)) :=
    ⟨(hg j hj).pairs, (hg j hj).pre⟩
  have f0 : (0 ≠ j → d 0 ≤ 4 ∧ h 0 + 4 ≤ 4 * d 0) ∧ h 0 + 4 ≤ 2 * d 0 + 2 * ff (d 0) :=
    ⟨fun e => hf.full (full 0 (by omega) e), hf.pairs⟩
  have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega); have b3 := b 3 (by omega)
  have b4 := b 4 (by omega); have b5 := b 5 (by omega); have b6 := b 6 (by omega)
  have d9 : d j ≤ 9 := by interval_cases j <;> omega
  have l := ff_lin (by interval_cases j <;> assumption : 3 ≤ d j) d9
  have T : ∀ i < 7, t i + 2 = d i ∨ i = j := fun i hi => by
    by_cases e : i = j
    · exact Or.inr e
    · exact Or.inl (full i hi e)
  clear b hg hf a full
  interval_cases P <;> interval_cases j <;>
    simp only [ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, forall_true_left, false_implies,
      Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff, true_implies, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero,
      zero_ne_one, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, le_refl, zero_le, lt_irrefl,
      and_true, true_and, implies_true] at b0 b1 b2 b3 b4 b5 b6 bj f0 <;>
    first
    | (exfalso; omega)
    | (left; decide)
    | (right; left; exact ⟨by decide, by omega⟩)
    | (by_cases h8 : h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 = 108
       · right; left; exact ⟨by decide, h8⟩
       · right; right
         refine ⟨by decide, by decide, fun i hi => ?_⟩
         interval_cases i <;> refine ⟨by omega, by omega, fun _ => by omega⟩)
    | (right; right
       refine ⟨by decide, by decide, fun i hi => ?_⟩
       interval_cases i <;> refine ⟨by omega, by omega, fun _ => by omega⟩)

end Arith

end SixStarts
