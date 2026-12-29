import PatternRule.Main

/-! # Weights with three areas only: proof of `three_areas` -/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace PatternRule

open TriangleRules StarBases

variable {V : Type} {G : SimpleGraph V} {x : V → E}

/-- The share of the directions at which a charge is paid. -/
lemma paid_share (hx : IsPosition G x) (k : Charge V) (hk : k.Fits G) :
    dir.real {p | k.Paid (capSet x p)} ≤ k.seen.area := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hk
  have n := hx.ne_zero
  have o := hx.orth
  rw [dir_real]
  have hg : sh (gap (x k.p) (x k.q) (x k.r)) = g :=
    sh_gap (n _) (n _) (n _) (o _ _ h1) (o _ _ h2) (o _ _ h3)
  obtain ⟨c, p, q, r, seen⟩ := k
  cases seen with
  | all =>
    refine (sh_mono fun u hu => ?_).trans hg.le
    exact ⟨hu.1, hu.2.1, hu.2.2.1⟩
  | one v =>
    refine (sh_mono (B := gap (x p) (x q) (x r) ∩ cap (x v)) fun u hu => ?_).trans
      (sh_one_cap (n _) (n _) (n _) (n _) (o _ _ h1) (o _ _ h2) (o _ _ h3) (o _ _ h4.symm))
    exact ⟨⟨hu.1, hu.2.1, hu.2.2.1⟩, hu.2.2.2⟩
  | two v w =>
    refine (sh_mono (B := gap (x r) (x p) (x q) ∩ cap (x v) ∩ cap (x w)) fun u hu => ?_).trans
      (sh_two_caps (n _) (n _) (n _) (n _) (n _) (o _ _ h2.symm) (o _ _ h3.symm) (o _ _ h1)
        (o _ _ h4.1.symm) (o _ _ h4.2.symm))
    exact ⟨⟨⟨hu.2.2.1, hu.1, hu.2.1⟩, hu.2.2.2.1⟩, hu.2.2.2.2⟩

lemma measurable_paid (x : V → E) (k : Charge V) : MeasurableSet {p | k.Paid (capSet x p)} := by
  have m : ∀ v, MeasurableSet {p | v ∈ capSet x p} := measurable_capSet x
  obtain ⟨c, p, q, r, seen⟩ := k
  refine (m p).compl.inter ((m q).compl.inter ((m r).compl.inter ?_))
  cases seen with
  | all => exact MeasurableSet.univ
  | one v => exact m v
  | two v w => exact (m v).inter (m w)

theorem three_areas : ThreeAreas := by
  rintro V ι _ _ G R hR hC hz ⟨x, hx⟩
  have h1 := core dir (measurable_capSet x) Finset.univ
    (fun i D => if (R i).Paid D then (R i).c else 0) 1
    (Filter.Eventually.of_forall fun p => hC _ (indep_capSet hx p))
  have h2 : ∀ i ∈ Finset.univ, ∫ p, (if (R i).Paid (capSet x p) then (R i).c else 0) ∂dir ≤
      (R i).c * (R i).seen.area := by
    intro i _
    have e : (fun p => if (R i).Paid (capSet x p) then (R i).c else 0) =
        {p | (R i).Paid (capSet x p)}.indicator fun _ => (R i).c := by
      ext p; rw [Set.indicator_apply]; rfl
    rw [e, integral_indicator (measurable_paid x (R i)), setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (paid_share hx _ (hR i)) (hR i).1
  linarith [Finset.sum_le_sum h2]

end PatternRule
