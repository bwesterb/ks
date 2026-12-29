import TakeOver.Main
import PatternRule.ThreeAreas

/-!
# The three numbers on the sphere

With `g` = share of a gap, `kap < 0.05153`, `g/4` (the upper bounds proved in `StarBases`), every
graph of right angles in 3-space has `VALUE ≥ 1`.
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace TakeOver

open TriangleRules StarBases PatternRule

variable {V : Type} {G : SimpleGraph V} {x : V → E} {t : Finset V}

lemma third (ht : G.IsNClique 3 t) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) :
    ∃ r, G.Adj a r ∧ G.Adj b r ∧ t = {a, b, r} := by
  have h1 : ((t.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha,
      ht.card_eq]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 h1
  have hm : r ∈ (t.erase a).erase b := hr ▸ Finset.mem_singleton_self r
  obtain ⟨hrb, hm⟩ := Finset.mem_erase.1 hm
  obtain ⟨hra, hrt⟩ := Finset.mem_erase.1 hm
  refine ⟨r, ht.isClique ha hrt hra.symm, ht.isClique hb hrt hrb.symm, ?_⟩
  rw [← hr, Finset.insert_erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.insert_erase ha]

lemma others (ht : G.IsNClique 3 t) {a : V} (ha : a ∈ t) :
    ∃ q r, G.Adj a q ∧ G.Adj a r ∧ G.Adj q r ∧ t = {a, q, r} := by
  have h1 : 0 < (t.erase a).card := by rw [Finset.card_erase_of_mem ha, ht.card_eq]; norm_num
  obtain ⟨q, hq⟩ := Finset.card_pos.1 h1
  obtain ⟨hqa, hqt⟩ := Finset.mem_erase.1 hq
  obtain ⟨r, h2, h3, h4⟩ := third ht ha hqt hqa.symm
  exact ⟨q, r, ht.isClique ha hqt hqa.symm, h2, h3, h4⟩

lemma share_all (hx : IsPosition G x) (ht : G.IsNClique 3 t) :
    dir.real {p | Misses t (capSet x p)} ≤ g := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [ht.card_eq]; norm_num : 0 < t.card)
  obtain ⟨q, r, h1, h2, h3, rfl⟩ := others ht ha
  refine le_trans (measureReal_mono fun p hp => ?_)
    (paid_share hx ⟨1, a, q, r, .all⟩ ⟨zero_le_one, h1, h2, h3, trivial⟩)
  exact ⟨hp a (by simp), hp q (by simp), hp r (by simp), trivial⟩

lemma share_one (hx : IsPosition G x) (ht : G.IsNClique 3 t) {v : V} (hv : v ∈ outside G t) :
    dir.real {p | Misses t (capSet x p) ∧ v ∈ capSet x p} ≤ kap := by
  obtain ⟨-, a, ha, hav⟩ := hv
  obtain ⟨q, r, h1, h2, h3, rfl⟩ := others ht ha
  refine le_trans (measureReal_mono fun p hp => ?_)
    (paid_share hx ⟨1, a, q, r, .one v⟩ ⟨zero_le_one, h1, h2, h3, hav⟩)
  exact ⟨hp.1 a (by simp), hp.1 q (by simp), hp.1 r (by simp), hp.2⟩

lemma share_two (hx : IsPosition G x) (ht : G.IsNClique 3 t) {v w a b : V} (ha : a ∈ t)
    (hb : b ∈ t) (hab : a ≠ b) (hv : G.Adj a v) (hw : G.Adj b w) :
    dir.real {p | Misses t (capSet x p) ∧ v ∈ capSet x p ∧ w ∈ capSet x p} ≤ g / 4 := by
  obtain ⟨r, h2, h3, rfl⟩ := third ht ha hb hab
  refine le_trans (measureReal_mono fun p hp => ?_) (paid_share hx ⟨1, a, b, r, .two v w⟩
    ⟨zero_le_one, ht.isClique ha hb hab, h2, h3, hv, hw⟩)
  exact ⟨hp.1 a (by simp), hp.1 b (by simp), hp.1 r (by simp), hp.2⟩

variable [Fintype V]

/-- The average payment of a base is at most its cost. -/
lemma average_le (hx : IsPosition G x) (ht : G.IsNClique 3 t) {w : Weights V} (hw : w.NonNeg) :
    ∫ p, (if Misses t (capSet x p) then pay G t w (capSet x p) else 0) ∂dir ≤
      cost g kap (g / 4) G t w := by
  have hm := measurable_capSet x
  have hM : MeasurableSet {p | Misses t (capSet x p)} := by
    have : {p | Misses t (capSet x p)} = ⋂ v ∈ t, {p | v ∈ capSet x p}ᶜ := by
      ext p; simp [Misses]
    rw [this]
    exact Finset.measurableSet_biInter t fun v _ => (hm v).compl
  have I : ∀ f : Set V → ℝ, Integrable (fun p => f (capSet x p)) dir := integrable_weight dir hm
  have one : ∀ (P : Set V → Prop) [∀ D, Decidable (P D)] (r : ℝ),
      MeasurableSet {p | P (capSet x p)} → ∫ p, (if P (capSet x p) then r else 0) ∂dir = r * dir.real {p | P (capSet x p)} := by
    intro P _ r hP
    have e : (fun p => if P (capSet x p) then r else 0) =
        {p | P (capSet x p)}.indicator fun _ => r := by
      ext p; by_cases h : P (capSet x p) <;> simp [h]
    rw [e, integral_indicator hP, setIntegral_const, smul_eq_mul, mul_comm]
  have split : ∀ D : Set V, (if Misses t D then pay G t w D else 0) =
      (if Misses t D then w.a else 0) +
        ∑ v ∈ nbrs G t, (if Misses t D ∧ v ∈ D then w.b v else 0) +
        ∑ q ∈ pairs G t, (if Misses t D ∧ q.1 ∈ D ∧ q.2 ∈ D then w.c q.1 q.2 else 0) := by
    intro D
    by_cases h : Misses t D
    · simp only [h, ite_true, true_and, pay, Finset.sum_filter]
    · simp [h]
  simp only [split]
  rw [integral_add (I fun D => (if Misses t D then w.a else 0) +
        ∑ v ∈ nbrs G t, (if Misses t D ∧ v ∈ D then w.b v else 0))
      (I fun D => ∑ q ∈ pairs G t, (if Misses t D ∧ q.1 ∈ D ∧ q.2 ∈ D then w.c q.1 q.2 else 0)),
    integral_add (I fun D => if Misses t D then w.a else 0)
      (I fun D => ∑ v ∈ nbrs G t, (if Misses t D ∧ v ∈ D then w.b v else 0)),
    integral_finsetSum _ fun v _ => I fun D => if Misses t D ∧ v ∈ D then w.b v else 0,
    integral_finsetSum _ fun q _ => I fun D =>
      if Misses t D ∧ q.1 ∈ D ∧ q.2 ∈ D then w.c q.1 q.2 else 0, cost, Finset.mul_sum,
    Finset.mul_sum]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun v hv => ?_))
    (Finset.sum_le_sum fun q hq => ?_)
  · rw [one (fun D => Misses t D) _ hM, mul_comm]
    exact mul_le_mul_of_nonneg_right (share_all hx ht) hw.1
  · rw [one (fun D => Misses t D ∧ v ∈ D) _ (hM.inter (hm v)), mul_comm]
    exact mul_le_mul_of_nonneg_right (share_one hx ht (by simpa [nbrs] using hv)) (hw.2.1 v)
  · rw [one (fun D => Misses t D ∧ q.1 ∈ D ∧ q.2 ∈ D) _ (hM.inter ((hm _).inter (hm _))), mul_comm]
    obtain ⟨-, -, -, -, a, ha, b, hb, hab, h1, h2⟩ := (Finset.mem_filter.1 hq).2
    exact mul_le_mul_of_nonneg_right (share_two hx ht ha hb hab h1 h2) (hw.2.2 _ _)

variable {T : Finset (Finset V)}

/-- For right angles in 3-space, weights with (∗) cost at least 1. -/
theorem cost_ge_one (hx : IsPosition G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
    {w : Finset V → Weights V} (hw : Valid G T w) :
    1 ≤ ∑ t ∈ T, cost g kap (g / 4) G t (w t) := by
  refine (core dir (measurable_capSet x) T
    (fun t D => if Misses t D then pay G t (w t) D else 0) 1
    (Filter.Eventually.of_forall fun p => ?_)).trans
    (Finset.sum_le_sum fun t ht => average_le hx (hT t ht) (hw.1 t ht))
  rw [← Finset.sum_filter]
  exact hw.2 _ (indep_capSet hx p)

/-- **Three numbers, two-sided**: if the weights `c t` pay for the sets that fail only at `t`, and
`|T| g + (cost of c) < 2`, no nonzero vectors have all right angles of `G`, not even if some lie on
the same line. -/
theorem half_excludes (hG : GraphUncolourable G T) (hT : ∀ t ∈ T, G.IsNClique 3 t)
    (c : Finset V → Weights V) (hc : ∀ t ∈ T, PaysAlone G T t (c t))
    (h : T.card * g + ∑ t ∈ T, cost g kap (g / 4) G t (c t) < 2) :
    ¬∃ x : V → E, IsPosition G x := by
  rintro ⟨x, hx⟩
  have := cost_ge_one hx hT (half_valid hG c hc)
  rw [half_cost] at this
  linarith

end TakeOver
