import ActivePairs.Statement

/-!
# Arcs with a width for every ray, and the average over the rows and the circle (056aa, sections 2 and 3)

As in `NineRequired.Average`, but the width may depend on the ray and not only on its height, and a contact is a pair of rays (it is
paid for once, even if several pairs of bases supply it).
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares NineRequired

namespace ActivePairs

variable {V : Type} {x : V → E} {v : V}

open Classical in
/-- The arc with centre `dir (x a)` and weighted half width `ω`; empty for `ω ≤ 0`. -/
noncomputable def arc (x : V → E) (dir : E → UnitAddCircle) (p ω : ℝ) (a : V) : Set UnitAddCircle :=
  if 0 < ω then closedBall (dir (x a)) (ω / (2 * p)) else ∅

theorem arc_meas (dir : E → UnitAddCircle) (p ω : ℝ) (a : V) : MeasurableSet (arc x dir p ω a) := by
  unfold arc; split_ifs
  · exact measurableSet_closedBall
  · exact MeasurableSet.empty

theorem arc_mono (dir : E → UnitAddCircle) {p ω ω' : ℝ} (hp : 0 < p) (h : ω ≤ ω') (a : V) : arc x dir p ω a ⊆ arc x dir p ω' a := by
  unfold arc
  by_cases h0 : 0 < ω
  · rw [ite_eq_left h0, ite_eq_left (h0.trans_le h)]
    exact closedBall_subset_closedBall (div_le_div_of_nonneg_right h (by linarith))
  · rw [ite_eq_right h0]; exact empty_subset _

theorem arc_vol (dir : E → UnitAddCircle) {p ω : ℝ} (hp : 0 < p) (h0 : 0 ≤ ω) (h1 : ω ≤ p) (a : V) :
    p * volume.real (arc x dir p ω a) = ω := by
  unfold arc
  by_cases h' : 0 < ω
  · rw [ite_eq_left h', real_ball _ (div_nonneg h0 (by linarith)) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)]
    field_simp
  · rw [ite_eq_right h', measureReal_empty, mul_zero]; exact le_antisymm h0 (not_lt.1 h')

/-- The property of the directions from `NineRequired.exists_dir`. -/
def GoodDir (x : V → E) (v : V) (dir : E → UnitAddCircle) : Prop := ∀ a b : E, a ≠ 0 → b ≠ 0 → ⟪a, b⟫_ℝ = 0 →
    0 < cosSq (x v) a → 0 < cosSq (x v) b → cosSq (x v) a + cosSq (x v) b ≤ 1 → ‖dir b - dir a‖ = D (cosSq (x v) a) (cosSq (x v) b) / 2

/-- **Bound (1) of 027b** for two arcs of any widths. -/
theorem arc_inter {dir : E → UnitAddCircle} (hdir : GoodDir x v dir) (hx : IsRays x) {p α β : ℝ} (hp : 0 < p) (hα : α ≤ p) (hβ : β ≤ p)
    {a b : V} (hab : ⟪x a, x b⟫_ℝ = 0) (ha : 0 < cosSq (x v) (x a)) (hb : 0 < cosSq (x v) (x b)) :
    p * volume.real (arc x dir p α a ∩ arc x dir p β b) ≤
      if 0 < α ∧ 0 < β then ovl p (α + β) (D (cosSq (x v) (x a)) (cosSq (x v) (x b))) else 0 := by
  have hs := cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero v) hab
  unfold arc
  by_cases h1 : 0 < α
  swap
  · rw [ite_eq_right h1, empty_inter, measureReal_empty, mul_zero, ite_eq_right fun h => h1 h.1]
  by_cases h2 : 0 < β
  swap
  · rw [ite_eq_right h2, inter_empty, measureReal_empty, mul_zero, ite_eq_right fun h => h2 h.2]
  rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
  have hh : ∀ c, c ≤ p → c / (2 * p) ≤ 1 / 2 := fun c hc => by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have := overlap (dir (x a)) (dir (x b)) (hh α hα) (hh β hβ)
  rw [hdir _ _ (hx.ne_zero a) (hx.ne_zero b) hab ha hb hs] at this
  refine (mul_le_mul_of_nonneg_left this hp.le).trans ?_
  have dl := D_le_one (cosSq (x v) (x a)) (cosSq (x v) (x b))
  set δ := D (cosSq (x v) (x a)) (cosSq (x v) (x b))
  have e1 : p * (α / (2 * p) + β / (2 * p) - δ / 2) = (α + β - p * δ) / 2 := by field_simp
  have e2 : p * (α / (2 * p) + β / (2 * p) - (1 - δ / 2)) = (α + β - p) - (α + β - p * δ) / 2 := by
    field_simp; ring
  rw [mul_add, mul_max_of_nonneg _ _ hp.le, mul_max_of_nonneg _ _ hp.le, mul_zero, e1, e2]
  unfold ovl
  generalize α + β = s
  have pd : p * δ ≤ p := by nlinarith
  have m0 := le_max_left (0 : ℝ) (max ((s - p * δ) / 2) (s - p))
  have m1 := (le_max_left ((s - p * δ) / 2) (s - p)).trans (le_max_right 0 _)
  have m2 := (le_max_right ((s - p * δ) / 2) (s - p)).trans (le_max_right 0 _)
  rcases le_total 0 ((s - p * δ) / 2) with h | h
  · rw [max_eq_right h]
    rcases le_total 0 (s - p - (s - p * δ) / 2) with h' | h'
    · rw [max_eq_right h']; linarith
    · rw [max_eq_left h']; linarith
  · rw [max_eq_left h, max_eq_left (by linarith)]; linarith

/-- The points of the circle at which the base `t` is missed. -/
def miss (x : V → E) (dir : E → UnitAddCircle) (p : ℝ) (ω : V → ℝ) (t : Finset V) : Set UnitAddCircle := (⋃ a ∈ t, arc x dir p (ω a) a)ᶜ

theorem miss_mono (dir : E → UnitAddCircle) {p : ℝ} (hp : 0 < p) {ω ω' : V → ℝ} {t : Finset V} (h : ∀ a ∈ t, ω a ≤ ω' a) :
    miss x dir p ω' t ⊆ miss x dir p ω t :=
  compl_subset_compl.2 (iUnion₂_mono fun a ha => arc_mono dir hp (h a ha) a)

/-- The miss bound for three rays. -/
theorem miss_three (dir : E → UnitAddCircle) {p : ℝ} (hp : 0 < p) {ω : V → ℝ} (h0 : ∀ a, 0 ≤ ω a) (h1 : ∀ a, ω a ≤ p)
    [DecidableEq V] (a b c : V) :
    p * volume.real (miss x dir p ω {a, b, c}) ≤ p - (ω a + ω b + ω c) +
      (p * volume.real (arc x dir p (ω a) a ∩ arc x dir p (ω b) b) + p * volume.real (arc x dir p (ω a) a ∩ arc x dir p (ω c) c) +
        p * volume.real (arc x dir p (ω b) b ∩ arc x dir p (ω c) c)) := by
  have hb := three_sets _ _ _ (arc_meas (x := x) dir p (ω a) a) (arc_meas (x := x) dir p (ω b) b) (arc_meas (x := x) dir p (ω c) c)
  have em : miss x dir p ω {a, b, c} = (arc x dir p (ω a) a ∪ (arc x dir p (ω b) b ∪ arc x dir p (ω c) c))ᶜ := by
    simp [miss]
  have r1 := arc_vol (x := x) dir hp (h0 a) (h1 a) a
  have r2 := arc_vol (x := x) dir hp (h0 b) (h1 b) b
  have r3 := arc_vol (x := x) dir hp (h0 c) (h1 c) c
  rw [em]
  refine (mul_le_mul_of_nonneg_left hb hp.le).trans (le_of_eq ?_)
  linear_combination -r1 - r2 - r3

section
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {L B C : ℝ}

open Classical in
/-- **A base is hit**: the miss bounds of 027b for the widths of a table. -/
theorem miss_le {dir : E → UnitAddCircle} (hdir : GoodDir x v dir) (hx : IsRays x) (hT : IsTable p w L B C) {t : Finset V}
    (ht : IsBase x t) (hvt : v ∉ t) :
    ∑ i, p i * volume.real (miss x dir (p i) (fun a => if 0 < cosSq (x v) (x a) then w i (cosSq (x v) (x a)) else 0) t) ≤
      ∑ i, p i - if Touched x v t then B else L := by
  have hv := hx.ne_zero v
  have cs := CapCircles.base_cosSq hx.ne_zero hv ht
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  rw [Finset.sum_insert (by simp [h1.1, h2.1]), Finset.sum_insert (by simp [h3.1]), Finset.sum_singleton] at cs
  have int : ∀ i a b, 0 < p i → ⟪x a, x b⟫_ℝ = 0 →
      p i * volume.real (arc x dir (p i) (if 0 < cosSq (x v) (x a) then w i (cosSq (x v) (x a)) else 0) a ∩
        arc x dir (p i) (if 0 < cosSq (x v) (x b) then w i (cosSq (x v) (x b)) else 0) b) ≤
        if 0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x b) then ovt (p i) (w i) (cosSq (x v) (x a)) (cosSq (x v) (x b)) else 0 := by
    intro i a b hp hab
    by_cases ha : 0 < cosSq (x v) (x a)
    · by_cases hb : 0 < cosSq (x v) (x b)
      · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hb⟩]
        exact arc_inter hdir hx hp (hT.w_le i _) (hT.w_le i _) hab ha hb
      · rw [ite_eq_right hb, ite_eq_right (show ¬(0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x b)) from fun h => hb h.2)]
        have : arc x dir (p i) 0 b = ∅ := by unfold arc; rw [ite_eq_right (lt_irrefl _)]
        rw [this, inter_empty, measureReal_empty, mul_zero]
    · rw [ite_eq_right ha, ite_eq_right (show ¬(0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x b)) from fun h => ha h.1)]
      have : arc x dir (p i) 0 a = ∅ := by unfold arc; rw [ite_eq_right (lt_irrefl _)]
      rw [this, empty_inter, measureReal_empty, mul_zero]
  have hb' : ∀ i, p i * volume.real (miss x dir (p i) (fun a => if 0 < cosSq (x v) (x a) then w i (cosSq (x v) (x a)) else 0) {a, b, c}) ≤
      p i - ((if 0 < cosSq (x v) (x a) then w i (cosSq (x v) (x a)) else 0) + (if 0 < cosSq (x v) (x b) then w i (cosSq (x v) (x b)) else 0)
          + (if 0 < cosSq (x v) (x c) then w i (cosSq (x v) (x c)) else 0)) +
        ((if 0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x b) then ovt (p i) (w i) (cosSq (x v) (x a)) (cosSq (x v) (x b)) else 0) +
          (if 0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x c) then ovt (p i) (w i) (cosSq (x v) (x a)) (cosSq (x v) (x c)) else 0) +
          (if 0 < cosSq (x v) (x b) ∧ 0 < cosSq (x v) (x c) then ovt (p i) (w i) (cosSq (x v) (x b)) (cosSq (x v) (x c)) else 0)) := by
    intro i
    rcases (hT.p_nonneg i).eq_or_lt with h | hp
    · have w0 : ∀ c, w i c = 0 := fun c => le_antisymm (h ▸ hT.w_le i c) (hT.w_nonneg i c)
      rw [← h]; simp [w0, ovt]
    refine (miss_three dir hp (fun a => ?_) (fun a => ?_) a b c).trans ?_
    · split_ifs; exacts [hT.w_nonneg i _, le_rfl]
    · split_ifs; exacts [hT.w_le i _, hp.le]
    · have := int i a b hp h1.2
      have := int i a c hp h2.2
      have := int i b c hp h3.2
      linarith
  refine (Finset.sum_le_sum fun i _ => hb' i).trans ?_
  have two : ∀ y ∈ ({a, b, c} : Finset V), ∀ z ∈ ({a, b, c} : Finset V), y ≠ z → ¬0 < cosSq (x v) (x y) → 0 < cosSq (x v) (x z) := by
    intro y hy z hz hyz h
    rw [cosSq_pos_iff hx] at h ⊢
    exact fun h' => hyz (separate hx ht hvt hy hz (not_not.1 h) h')
  have t1 : Touched x v ({a, b, c} : Finset V) ↔
      ¬(0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x b) ∧ 0 < cosSq (x v) (x c)) := by
    simp only [Touched, cosSq_pos_iff hx, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto
  have nn := CapCircles.cosSq_nonneg' (x v)
  have ov' : ∀ c d, ov p w c d = ∑ i, ovt (p i) (w i) c d := fun _ _ => rfl
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  by_cases ha : 0 < cosSq (x v) (x a)
  · by_cases hb : 0 < cosSq (x v) (x b)
    · by_cases hc : 0 < cosSq (x v) (x c)
      · rw [ite_eq_right (by rw [t1, not_not]; exact ⟨ha, hb, hc⟩)]
        simp only [ha, hb, hc, and_self, ite_true, Finset.sum_add_distrib, ← ov']
        have := hT.triple _ _ _ ha hb hc (by linarith)
        simp only [U] at this
        linarith
      · rw [ite_eq_left (by rw [t1]; tauto)]
        have c0 := le_antisymm (not_lt.1 hc) (nn (x c))
        simp only [ha, hb, hc, and_self, and_false, ite_true, ite_false, add_zero, Finset.sum_add_distrib, ← ov']
        have := hT.pair _ _ ha hb (by linarith)
        simp only [U] at this
        linarith
    · rw [ite_eq_left (by rw [t1]; tauto)]
      have hc := two b (by simp) c (by simp) h3.1 hb
      have c0 := le_antisymm (not_lt.1 hb) (nn (x b))
      simp only [ha, hb, hc, and_self, and_false, false_and, ite_true, ite_false, add_zero, zero_add, Finset.sum_add_distrib, ← ov']
      have := hT.pair _ _ ha hc (by linarith)
      simp only [U] at this
      linarith
  · rw [ite_eq_left (by rw [t1]; tauto)]
    have hb := two a (by simp) b (by simp) h1.1 ha
    have hc := two a (by simp) c (by simp) h2.1 ha
    have c0 := le_antisymm (not_lt.1 ha) (nn (x a))
    simp only [ha, hb, hc, and_self, false_and, ite_true, ite_false, zero_add, Finset.sum_add_distrib, ← ov']
    have := hT.pair _ _ hb hc (by linarith)
    simp only [U] at this
    linarith
end

theorem linked_symm {F : Finset (Finset V)} {a b : V} (h : Linked x v F a b) : Linked x v F b a := by
  obtain ⟨A, hA, B, hB, h⟩ := h
  exact ⟨B, hB, A, hA, h.disj.symm, h.memB, h.memA, h.actB, h.actA, by rw [real_inner_comm]; exact h.orth⟩

open Classical in
theorem linked_rays {F : Finset (Finset V)} {a b : V} (h : Linked x v F a b) : a ∈ rays F := by
  obtain ⟨A, hA, B, hB, h⟩ := h
  exact Finset.mem_biUnion.2 ⟨A, hA, h.memA⟩

open Classical in
theorem mem_contacts {F : Finset (Finset V)} {a b : V} : s(a, b) ∈ contacts x v F ↔ Linked x v F a b := by
  unfold contacts
  rw [Finset.mem_filter, Finset.mk_mem_sym2_iff]
  constructor
  · rintro ⟨-, a', b', h, l⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [l, linked_symm l]
  · exact fun l => ⟨⟨linked_rays l, linked_rays (linked_symm l)⟩, a, b, rfl, l⟩

open Classical in
theorem exists_ends {F : Finset (Finset V)} {s : Sym2 V} (h : s ∈ contacts x v F) : ∃ a b, s = s(a, b) ∧ Linked x v F a b :=
  (Finset.mem_filter.1 h).2

/-- Both ends of a contact are selected. -/
def both (x : V → E) (dir : E → UnitAddCircle) (p : ℝ) (ω : V → ℝ) (s : Sym2 V) : Set UnitAddCircle :=
  {y | ∀ a ∈ s, y ∈ arc x dir p (ω a) a}

/-- **The average** (union bound over missed bases and contacts), for any widths. -/
theorem average_gen {ι : Type} [Fintype ι] {p : ι → ℝ} {F : Finset (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t)
    (hf : Forces x F v) (dir : E → UnitAddCircle) (hp : ∀ i, 0 ≤ p i) (ω : ι → V → ℝ) (hω : ∀ i a, ⟪x v, x a⟫_ℝ = 0 → ω i a ≤ 0) :
    ∑ i, p i ≤ ∑ t ∈ F, ∑ i, p i * volume.real (miss x dir (p i) (ω i) t) +
      ∑ s ∈ contacts x v F, ∑ i, p i * volume.real (both x dir (p i) (ω i) s) := by
  have fin : ∀ s : Set UnitAddCircle, volume s ≠ ⊤ := fun s => measure_ne_top _ s
  have row : ∀ i, p i ≤ ∑ t ∈ F, p i * volume.real (miss x dir (p i) (ω i) t) +
      ∑ s ∈ contacts x v F, p i * volume.real (both x dir (p i) (ω i) s) := by
    intro i
    rcases (hp i).eq_or_lt with h | hp
    · rw [← h]; simp
    have cov : (univ : Set UnitAddCircle) ⊆ (⋃ t ∈ F, miss x dir (p i) (ω i) t) ∪ ⋃ s ∈ contacts x v F, both x dir (p i) (ω i) s := by
      intro y _
      by_contra hcon
      simp only [mem_union, mem_iUnion, not_or, not_exists, exists_prop, not_and] at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨A, hA, B', hB, a, b, hc, ha, hb⟩ := select hx hF hf {a | y ∈ arc x dir (p i) (ω i a) a} (fun t ht => by
        have := h1 t ht
        simp only [miss, mem_compl_iff, not_not, mem_iUnion, exists_prop] at this
        obtain ⟨a, ha, hy⟩ := this
        refine ⟨a, ha, hy, fun h0 => ?_⟩
        unfold arc at hy
        rw [ite_eq_right (not_lt.2 (hω i a h0))] at hy
        exact hy)
      refine h2 s(a, b) (mem_contacts.2 ⟨A, hA, B', hB, hc⟩) fun c hc => ?_
      rcases Sym2.mem_iff.1 hc with rfl | rfl
      exacts [ha, hb]
    have u1 : volume.real (univ : Set UnitAddCircle) = 1 := by
      rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal zero_le_one]
    have := (measureReal_mono (μ := volume) cov (fin _)).trans (measureReal_union_le _ _)
    rw [u1] at this
    have := this.trans (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _))
    have := mul_le_mul_of_nonneg_left this hp.le
    rwa [mul_one, mul_add, Finset.mul_sum, Finset.mul_sum] at this
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
  rwa [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := F), Finset.sum_comm (s := Finset.univ) (t := contacts x v F)] at hsum

end ActivePairs
