import CapRule.Exact
import CapRule.InsideCap
import PatternRule.Examples

/-!
# Controls

* `ck_cap`: Conway and Kochen's 31 rays are a system and satisfy the inequality at every ray (weights
  1): the parts of the gaps inside the cap of `v` add up to at least `c`.
* `ck_charges_cost`: charges for this system that satisfy the condition at `v` always cost at least `c`.
* `ck_cheap`: at the ray `(0,0,1)` there are such charges of cost less than 0.41.  So "contains `v`" in
  the condition cannot be dropped in favour of the bound 1 of the pattern rule: paying for the sets
  that contain `v` does not cost 1.
* `contains_needed`: if the condition is asked for the sets that do NOT contain `v`, the conclusion is
  false.
* `share_sharp`: in Theorem R the bound `c` for the event "`v` is near" is attained.
* `uncolourable_needed`: take-over inside a cap is false for a graph with a colouring.
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace CapRule.Examples

open TriangleRules StarBases PatternRule CapRule TakeOver
open Exchange.Examples (ck ck_isKS)

lemma one_le {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} (h : GraphUncolourable G T)
    {D : Set V} (hD : Indep G D) : (1:ℝ) ≤ ∑ t ∈ T with Misses t D, 1 := by
  obtain ⟨t, ht, hm⟩ := h D hD
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hm⟩⟩

lemma averageAt_one {V : Type} (x : V → E) (v : V) (t : Finset V) :
    averageAt x v (fun _ _ => 1) t = dir.real {p | Near p (x v) ∧ Misses t (capSet x p)} := by
  simp [averageAt]

lemma averageAt_zero {V : Type} [Finite V] (x : V → E) (v : V) (t : Finset V) :
    averageAt x v (fun _ D => if v ∈ D then 0 else 1) t = 0 := by
  unfold averageAt
  have m : MeasurableSet {p | Near p (x v) ∧ Misses t (capSet x p)} :=
    (measurableSet_cap (x v)).inter (measurable_misses x t)
  rw [setIntegral_congr_fun (g := fun _ => 0) m]
  · simp
  · intro p hp
    have : v ∈ capSet x p := hp.1
    simp [this]

/-- The inequality for every system, weights 1. -/
lemma ks_cap {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (v : V) :
    StarAt (orthGraph x) ((orthGraph x).cliqueFinset 3) v (fun _ _ => 1) ∧
    c ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3,
      dir.real {p | Near p (x v) ∧ Misses t (capSet x p)} := by
  have hs : StarAt (orthGraph x) ((orthGraph x).cliqueFinset 3) v (fun _ _ => 1) :=
    fun D hD _ => one_le (PatternRule.Examples.ks_uncolourable h) hD
  have := ks_cap_rule x h v _ hs
  simp only [averageAt_one] at this
  exact ⟨hs, this⟩

/-- **Conway and Kochen's 31 rays are a system and satisfy the inequality, at every ray `v`.** -/
theorem ck_cap : ∃ (V : Type) (_ : Fintype V) (x : V → E), Fintype.card V = 31 ∧ IsKS x ∧ ∀ v : V,
    StarAt (orthGraph x) ((orthGraph x).cliqueFinset 3) v (fun _ _ => 1) ∧
    c ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3,
      dir.real {p | Near p (x v) ∧ Misses t (capSet x p)} :=
  ⟨Fin 31, inferInstance, ck, by simp, ck_isKS, ks_cap ck_isKS⟩

/-- No charges for this system cost less than `c`, whatever true numbers are used. -/
theorem ck_charges_cost {ι : Type} [Fintype ι] (v : Fin 31) (R : ι → Charge (Fin 31)) {k h : ℝ}
    (hn : Numbers k h) (h1 : ∀ i, (R i).Fits (orthGraph ck))
    (h2 : ∀ D : Set (Fin 31), Indep (orthGraph ck) D → v ∈ D →
      1 ≤ ∑ i, if (R i).Paid D then (R i).c else 0) : c ≤ ∑ i, (R i).c * num k h (R i).seen :=
  cap_charges _ v R k h hn h1 h2 ⟨ck, isPosition_orthGraph ck_isKS.ne_zero⟩

/-! A certificate for the ray `(0,0,1)`, made by tools/genck.py. -/

def ckRay : Fin 31 := 0

def ckRows : List Row :=
  [⟨1, 1, 15, 7, 2, 25, 4⟩, ⟨1, 15, 2, 4, 1, 0, 0⟩, ⟨1, 2, 21, 26, 2, 4, 14⟩, ⟨1, 3, 30, 13, 2, 16, 18⟩, ⟨1, 3, 14, 16, 1, 0, 0⟩, ⟨1, 3, 29, 17, 2, 14, 22⟩, ⟨1, 4, 19, 28, 2, 2, 16⟩, ⟨1, 5, 6, 15, 2, 23, 8⟩, ⟨1, 11, 20, 8, 2, 14, 0⟩, ⟨1, 9, 12, 20, 2, 16, 7⟩, ⟨1, 9, 16, 23, 2, 2, 14⟩, ⟨1, 10, 21, 18, 2, 0, 2⟩, ⟨1, 10, 19, 22, 2, 0, 4⟩, ⟨1, 11, 14, 25, 2, 4, 16⟩]

def ckNb : List ℕ :=
  [152077320, 33587328, 69239312, 1610866689, 268994564, 8421440, 4227360, 299010, 1074792512, 9506820, 8126465, 34619664, 537920128, 1342177288, 35719176, 255, 8929800, 603979784, 1075840128, 272696336, 7937, 67388420, 537396288, 134283808, 469762049, 134236162, 19005444, 58720257, 17309712, 4329480, 270600]

def ckTree : List ℕ :=
  [5, 15, 9, 23, 18, 0, 0, 0, 0, 17, 8, 0, 26, 0, 0, 0, 17, 3, 19, 14, 0, 0, 0, 0, 15, 3, 9, 24, 0, 0, 0, 0, 0]

def ckQ : ℕ := 1

lemma ck_good : Good (orthGraph ck) ckNb := by
  have h1 : ∀ i : Fin 31, ckNb.getD i 0 < 2 ^ 31 := by decide +kernel
  have h2 : ∀ i j : Fin 31, jn ckNb i j = true →
      i ≠ j ∧ Exchange.Examples.dot (Exchange.Examples.z i) (Exchange.Examples.z j) = 0 := by
    decide +kernel
  intro i j h
  have hi : i < 31 := by
    by_contra hi
    rw [jn, List.getD_eq_default _ _ (by simp [ckNb]; omega)] at h; simp at h
  have hj : j < 31 := by
    by_contra hj
    have : ckNb.getD i 0 < 2 ^ j :=
      (h1 ⟨i, hi⟩).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [jn, Nat.testBit_lt_two_pow this] at h; cases h
  obtain ⟨h3, h4⟩ := h2 ⟨i, hi⟩ ⟨j, hj⟩ h
  exact ⟨hi, hj, h3, Exchange.Examples.ck_orth.2 h4⟩

/-- **The condition at `v` can be met at a cost below 0.41** in a true system. -/
theorem ck_cheap : ∃ (ι : Type) (_ : Fintype ι) (R : ι → Charge (Fin 31)),
    (∀ i, (R i).Fits (orthGraph ck)) ∧
    (∀ D : Set (Fin 31), Indep (orthGraph ck) D → ckRay ∈ D →
      1 ≤ ∑ i, if (R i).Paid D then (R i).c else 0) ∧
    ∑ i, (R i).c * num kx (kx / 2) (R i).seen < 0.41 := by
  have ok : ckRows.all (Row.ok ckNb) = true := by decide +kernel
  have hN : 0 < 31 := by norm_num
  refine ⟨Fin ckRows.length, inferInstance, fun i => ckRows[i].charge hN ckQ,
    fun i => charge_fits hN ck_good ckQ (List.all_eq_true.1 ok _ (List.getElem_mem _)),
    covers_at hN ck_good (by decide) ckRows ckTree ckRay ok (by decide +kernel), ?_⟩
  refine (cost_le hN (by decide) ckRows (k := kx) (h := kx / 2) (pk := 507200) (ph := 253600)
    (by have := kx_bounds.2; norm_num; linarith)
    (by have := kx_bounds.2; norm_num; linarith)).trans_lt ?_
  have : (ckRows.map (price 507200 253600)).sum = 4057600 := by decide +kernel
  rw [this, show ckQ = 1 from rfl]; norm_num

/-- **"Contains `v`" is needed**: weights that pay at least 1 for every independent set that does not
contain `v`, in any true system (one exists: `ck_isKS`), and the averages in the cap add up to 0. -/
theorem contains_needed {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (v : V) :
    ∃ φ : Finset V → Set V → ℝ,
    (∀ D : Set V, Indep (orthGraph x) D → v ∉ D →
      1 ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3 with Misses t D, φ t D) ∧
    ¬c ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3, averageAt x v φ t := by
  refine ⟨fun _ D => if v ∈ D then 0 else 1, fun D hD hv => ?_, ?_⟩
  · simp only [hv, ite_false]
    exact one_le (PatternRule.Examples.ks_uncolourable h) hD
  · simp only [averageAt_zero, Finset.sum_const_zero, not_le]
    linarith [c_gt]

/-- The bound `c` of Theorem R is attained: one row, the event "`v` is near" itself. -/
theorem share_sharp {V : Type} {x : V → E} (v : V) (h : x v ≠ 0) :
    dir.real {p | capSet x p ∈ {D : Set V | v ∈ D}} = c := cap_share (x v) h

/-- Take-over inside a cap without "no colouring": one ray, no bases, the sum is 0. -/
theorem uncolourable_needed : ∃ x : Fin 1 → E, Position ⊥ x ∧
    ¬c ≤ ∑ t ∈ (∅ : Finset (Finset (Fin 1))) with (0 : Fin 1) ∉ t,
      dir.real (Event ⊥ ∅ x t ∩ {p | Near p (x 0)}) := by
  refine ⟨fun _ => ax 0, ⟨fun _ h => ?_, fun _ _ h => h.elim⟩, ?_⟩
  · have := ax_orthonormal.1 0; rw [h, norm_zero] at this; exact zero_ne_one this
  · simp only [Finset.filter_empty, Finset.sum_empty, not_le]; linarith [c_gt]

end CapRule.Examples
