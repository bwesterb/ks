import NineRequired.Select
import NineRequired.Arc
import NineRequired.Planar

/-!
# Inequality (2) of 027b: averaging over the rows of a table and the circle
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares

namespace NineRequired

/-- The bound (1) of 027b for one row of weight `p`: `s` is the sum of the two weighted half widths, `δ` the distance `D`. -/
noncomputable def ovl (p s δ : ℝ) : ℝ := max 0 (max ((s - p * δ) / 2) (s - p))

section
variable {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ)

/-- The sum of the bounds (1) over the rows; rows in which one of the arcs has no width do not count. -/
noncomputable def ov (c d : ℝ) : ℝ := ∑ t, if 0 < w t c ∧ 0 < w t d then ovl (p t) (w t c + w t d) (D c d) else 0

/-- `U(c)`: the weighted sum of the widths. -/
noncomputable def U (c : ℝ) : ℝ := ∑ t, w t c

/-- **What the tables must satisfy**: `p` are the weights of the rows, `w t c` the weighted half width of the arc in row `t` of
a ray with squared cosine `c`; `L`, `B` bound the chance (times `∑ p`) that an untouched or a touched base is hit, `C` the
chance that both ends of a contact are selected. -/
structure IsTable (L B C : ℝ) : Prop where
  p_nonneg : ∀ t, 0 ≤ p t
  w_nonneg : ∀ t c, 0 ≤ w t c
  w_le : ∀ t c, w t c ≤ p t
  triple : ∀ c d f, 0 < c → 0 < d → 0 < f → c + d + f = 1 → L ≤ U w c + U w d + U w f - ov p w c d - ov p w c f - ov p w d f
  pair : ∀ c d, 0 < c → 0 < d → c + d = 1 → B ≤ U w c + U w d - ov p w c d
  contact : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ov p w c d ≤ C

end

section
variable {V : Type} {x : V → E} {v : V}

theorem contact_unique (hx : IsRays x) {A B : Finset V} (hA : IsBase x A) (hB : IsBase x B) {a b a' b' : V}
    (h : Contact x v A B a b) (h' : Contact x v A B a' b') : a = a' ∧ b = b' := by
  have dj := Finset.disjoint_left.1 h.disj
  have aB : a ∉ B := dj h.memA
  have bA : ∀ b ∈ B, b ∉ A := fun b hb hA => dj hA hb
  by_cases h1 : a = a'
  · subst h1; exact ⟨rfl, separate hx hB aB h.memB h'.memB h.orth h'.orth⟩
  · by_cases h2 : b = b'
    · subst h2
      exact absurd (separate hx hA (bA b h.memB) h.memA h'.memA (by rw [real_inner_comm]; exact h.orth)
        (by rw [real_inner_comm]; exact h'.orth)) h1
    · exfalso
      refine BowTies.no_ring_of_four (bowRays hx) (a := a) (b := b) (c := b') (d := a') ?_ ?_ h.orth
        (hB.isClique h.memB h'.memB h2).2 ?_ (hA.isClique h'.memA h.memA (Ne.symm h1)).2
      · rintro rfl; exact aB h'.memB
      · rintro rfl; exact bA b h.memB h'.memA
      · change ⟪x b', x a'⟫_ℝ = 0
        rw [real_inner_comm]; exact h'.orth

theorem cosSq_pos_iff (hx : IsRays x) (a : V) : 0 < cosSq (x v) (x a) ↔ ⟪x v, x a⟫_ℝ ≠ 0 := by
  have h1 := norm_pos_iff.2 (hx.ne_zero v)
  have h2 := norm_pos_iff.2 (hx.ne_zero a)
  unfold cosSq
  rw [div_pos_iff_of_pos_right (by positivity)]
  exact sq_pos_iff

variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {L B C : ℝ}

open Classical in
/-- The arc of the ray `a` in the row with weight `p` and width function `w`; empty for horizontal rays. -/
noncomputable def arc (x : V → E) (v : V) (dir : E → UnitAddCircle) (p : ℝ) (w : ℝ → ℝ) (a : V) : Set UnitAddCircle :=
  if 0 < cosSq (x v) (x a) ∧ 0 < w (cosSq (x v) (x a)) then closedBall (dir (x a)) (w (cosSq (x v) (x a)) / (2 * p)) else ∅

theorem arc_meas (dir : E → UnitAddCircle) (p : ℝ) (w : ℝ → ℝ) (a : V) : MeasurableSet (arc x v dir p w a) := by
  unfold arc; split_ifs
  · exact measurableSet_closedBall
  · exact MeasurableSet.empty

open Classical in
theorem arc_vol (dir : E → UnitAddCircle) {p : ℝ} (hp : 0 < p) {w : ℝ → ℝ} (h0 : ∀ c, 0 ≤ w c) (h1 : ∀ c, w c ≤ p) (a : V) :
    p * volume.real (arc x v dir p w a) = if 0 < cosSq (x v) (x a) then w (cosSq (x v) (x a)) else 0 := by
  unfold arc
  by_cases h : 0 < cosSq (x v) (x a)
  · by_cases h' : 0 < w (cosSq (x v) (x a))
    · rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h, real_ball _ (div_nonneg (h0 _) (by linarith)) (by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [h1 (cosSq (x v) (x a))])]
      field_simp
    · rw [ite_eq_right (fun q => h' q.2), ite_eq_left h, measureReal_empty, mul_zero]
      exact le_antisymm (h0 _) (not_lt.1 h')
  · rw [ite_eq_right (fun q => h q.1), ite_eq_right h, measureReal_empty, mul_zero]

/-- The term of `ov` for one row. -/
noncomputable def ovt (p : ℝ) (w : ℝ → ℝ) (c d : ℝ) : ℝ := if 0 < w c ∧ 0 < w d then ovl p (w c + w d) (D c d) else 0

open Classical in
theorem arc_inter {dir : E → UnitAddCircle} (hdir : ∀ a b : E, a ≠ 0 → b ≠ 0 → ⟪a, b⟫_ℝ = 0 →
    0 < cosSq (x v) a → 0 < cosSq (x v) b → cosSq (x v) a + cosSq (x v) b ≤ 1 →
      ‖dir b - dir a‖ = D (cosSq (x v) a) (cosSq (x v) b) / 2) (hx : IsRays x)
    {p : ℝ} (hp : 0 < p) {w : ℝ → ℝ} (h1 : ∀ c, w c ≤ p) {a b : V}
    (hab : ⟪x a, x b⟫_ℝ = 0) (hs : cosSq (x v) (x a) + cosSq (x v) (x b) ≤ 1) :
    p * volume.real (arc x v dir p w a ∩ arc x v dir p w b) ≤
      if 0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x b) then ovt p w (cosSq (x v) (x a)) (cosSq (x v) (x b)) else 0 := by
  have nn : ∀ s δ, 0 ≤ ovl p s δ := fun s δ => le_max_left _ _
  have nn' : (0 : ℝ) ≤ if 0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x b) then
      ovt p w (cosSq (x v) (x a)) (cosSq (x v) (x b)) else 0 := by
    unfold ovt; split_ifs <;> first | exact nn _ _ | exact le_rfl
  unfold arc
  by_cases ha : 0 < cosSq (x v) (x a) ∧ 0 < w (cosSq (x v) (x a))
  swap
  · rw [ite_eq_right ha, empty_inter, measureReal_empty, mul_zero]; exact nn'
  by_cases hb : 0 < cosSq (x v) (x b) ∧ 0 < w (cosSq (x v) (x b))
  swap
  · rw [ite_eq_right hb, inter_empty, measureReal_empty, mul_zero]; exact nn'
  rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha.1, hb.1⟩]
  unfold ovt
  rw [ite_eq_left ⟨ha.2, hb.2⟩]
  have hh : ∀ c, w c / (2 * p) ≤ 1 / 2 := fun c => by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [h1 c]
  have := overlap (dir (x a)) (dir (x b)) (hh (cosSq (x v) (x a))) (hh (cosSq (x v) (x b)))
  rw [hdir _ _ (hx.ne_zero a) (hx.ne_zero b) hab ha.1 hb.1 hs] at this
  refine (mul_le_mul_of_nonneg_left this hp.le).trans ?_
  have dl := D_le_one (cosSq (x v) (x a)) (cosSq (x v) (x b))
  set δ := D (cosSq (x v) (x a)) (cosSq (x v) (x b))
  have e1 : p * (w (cosSq (x v) (x a)) / (2 * p) + w (cosSq (x v) (x b)) / (2 * p) - δ / 2) =
      (w (cosSq (x v) (x a)) + w (cosSq (x v) (x b)) - p * δ) / 2 := by field_simp
  have e2 : p * (w (cosSq (x v) (x a)) / (2 * p) + w (cosSq (x v) (x b)) / (2 * p) - (1 - δ / 2)) =
      (w (cosSq (x v) (x a)) + w (cosSq (x v) (x b)) - p) - (w (cosSq (x v) (x a)) + w (cosSq (x v) (x b)) - p * δ) / 2 := by
    field_simp; ring
  rw [mul_add, mul_max_of_nonneg _ _ hp.le, mul_max_of_nonneg _ _ hp.le, mul_zero, e1, e2]
  unfold ovl
  generalize w (cosSq (x v) (x a)) + w (cosSq (x v) (x b)) = s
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

theorem cosSq_add_le {a b u : E} (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (h : ⟪a, b⟫_ℝ = 0) : cosSq u a + cosSq u b ≤ 1 := by
  have na := norm_pos_iff.2 ha
  have nb := norm_pos_iff.2 hb
  have nu := norm_pos_iff.2 hu
  have h' : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  have h0 := real_inner_self_nonneg (x := u - (⟪u, a⟫_ℝ / ‖a‖ ^ 2) • a - (⟪u, b⟫_ℝ / ‖b‖ ^ 2) • b)
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h, h', real_inner_self_eq_norm_sq,
    real_inner_comm u, conj_trivial] at h0
  have e1 : cosSq u a + cosSq u b = (⟪u, a⟫_ℝ ^ 2 / ‖a‖ ^ 2 + ⟪u, b⟫_ℝ ^ 2 / ‖b‖ ^ 2) / ‖u‖ ^ 2 := by unfold cosSq; field_simp
  rw [e1, div_le_one (by positivity)]
  have e2 : ⟪u, a⟫_ℝ / ‖a‖ ^ 2 * (⟪u, a⟫_ℝ / ‖a‖ ^ 2 * ‖a‖ ^ 2) = ⟪u, a⟫_ℝ ^ 2 / ‖a‖ ^ 2 := by field_simp
  have e3 : ⟪u, b⟫_ℝ / ‖b‖ ^ 2 * (⟪u, b⟫_ℝ / ‖b‖ ^ 2 * ‖b‖ ^ 2) = ⟪u, b⟫_ℝ ^ 2 / ‖b‖ ^ 2 := by field_simp
  have e4 : ⟪u, a⟫_ℝ / ‖a‖ ^ 2 * ⟪u, a⟫_ℝ = ⟪u, a⟫_ℝ ^ 2 / ‖a‖ ^ 2 := by ring
  have e5 : ⟪u, b⟫_ℝ / ‖b‖ ^ 2 * ⟪u, b⟫_ℝ = ⟪u, b⟫_ℝ ^ 2 / ‖b‖ ^ 2 := by ring
  linarith

theorem three_sets (X Y Z : Set UnitAddCircle) (hX : MeasurableSet X) (hY : MeasurableSet Y) (hZ : MeasurableSet Z) :
    volume.real (X ∪ (Y ∪ Z))ᶜ ≤ 1 - (volume.real X + volume.real Y + volume.real Z) +
      (volume.real (X ∩ Y) + volume.real (X ∩ Z) + volume.real (Y ∩ Z)) := by
  have u1 : volume.real (univ : Set UnitAddCircle) = 1 := by
    rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal zero_le_one]
  have h1 := measureReal_add_measureReal_compl (μ := (volume : Measure UnitAddCircle)) (hX.union (hY.union hZ))
  rw [u1] at h1
  have h2 := measureReal_union_add_inter (μ := (volume : Measure UnitAddCircle)) (s := X) (hY.union hZ)
  have h3 := measureReal_union_add_inter (μ := (volume : Measure UnitAddCircle)) (s := Y) hZ
  have h4 : volume.real (X ∩ (Y ∪ Z)) ≤ volume.real (X ∩ Y) + volume.real (X ∩ Z) := by
    rw [inter_union_distrib_left]; exact measureReal_union_le _ _
  linarith

open Classical in
/-- **Inequality (2) of 027b.**  `K` lists pairs of bases with at least all contacts in it. -/
theorem average {F : Finset (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v)
    (hT : IsTable p w L B C) (hC : 0 ≤ C) (K : Finset (Finset V × Finset V)) (hKF : ∀ k ∈ K, k.1 ∈ F ∧ k.2 ∈ F)
    (hK : ∀ A ∈ F, ∀ B ∈ F, ∀ a b, Contact x v A B a b → (A, B) ∈ K ∨ (B, A) ∈ K) :
    ∑ t, p t ≤ ∑ t ∈ F, (∑ i, p i - if ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0 then B else L) + K.card * C := by
  have hv := hx.ne_zero v
  obtain ⟨dir, hdir⟩ := exists_dir hv
  have csum : ∀ t ∈ F, ∑ a ∈ t, cosSq (x v) (x a) = 1 := fun t ht => CapCircles.base_cosSq hx.ne_zero hv (hF t ht).1
  have fin : ∀ s : Set UnitAddCircle, volume s ≠ ⊤ := fun s => measure_ne_top _ s
  have cle : ∀ a b, a ≠ b → ⟪x a, x b⟫_ℝ = 0 → cosSq (x v) (x a) + cosSq (x v) (x b) ≤ 1 := by
    intro a b _ h
    exact cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) hv h
  let miss : ι → Finset V → Set UnitAddCircle := fun i t => (⋃ a ∈ t, arc x v dir (p i) (w i) a)ᶜ
  let both : ι → Finset V × Finset V → Set UnitAddCircle := fun i k =>
    ⋃ (a : V) (b : V) (_ : Contact x v k.1 k.2 a b), arc x v dir (p i) (w i) a ∩ arc x v dir (p i) (w i) b
  -- each row
  have row : ∀ i, p i ≤ ∑ t ∈ F, p i * volume.real (miss i t) + ∑ k ∈ K, p i * volume.real (both i k) := by
    intro i
    rcases (hT.p_nonneg i).eq_or_lt with h | hp
    · rw [← h]; simp
    have cov : (univ : Set UnitAddCircle) ⊆ (⋃ t ∈ F, miss i t) ∪ ⋃ k ∈ K, both i k := by
      intro y _
      by_contra hcon
      simp only [mem_union, mem_iUnion, not_or, not_exists, exists_prop, not_and] at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨A, hA, B', hB, a, b, hc, ha, hb⟩ := select hx hF hf {a | y ∈ arc x v dir (p i) (w i) a} (fun t ht => by
        have := h1 t ht
        simp only [miss, mem_compl_iff, not_not, mem_iUnion, exists_prop] at this
        obtain ⟨a, ha, hy⟩ := this
        refine ⟨a, ha, hy, (cosSq_pos_iff hx a).1 ?_⟩
        unfold arc at hy
        split_ifs at hy with h
        · exact h.1
        · exact absurd hy (notMem_empty _))
      rcases hK A hA B' hB a b hc with h | h
      · exact h2 _ h (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨hc, ha, hb⟩⟩⟩)
      · exact h2 _ h (mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨⟨hc.disj.symm, hc.memB, hc.memA, hc.actB, hc.actA,
          by rw [real_inner_comm]; exact hc.orth⟩, hb, ha⟩⟩⟩)
    have u1 : volume.real (univ : Set UnitAddCircle) = 1 := by
      rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal zero_le_one]
    have := (measureReal_mono (μ := volume) cov (fin _)).trans (measureReal_union_le _ _)
    rw [u1] at this
    have := this.trans (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _))
    have := mul_le_mul_of_nonneg_left this hp.le
    rwa [mul_one, mul_add, Finset.mul_sum, Finset.mul_sum] at this
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := F), Finset.sum_comm (s := Finset.univ) (t := K)] at hsum
  refine hsum.trans (add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_)
  · -- a base is hit
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (hF t ht).1
    have cs := csum _ ht
    rw [Finset.sum_insert (by simp [h1.1, h2.1]), Finset.sum_insert (by simp [h3.1]), Finset.sum_singleton] at cs
    have hb := fun i => three_sets _ _ _ (arc_meas (x := x) (v := v) dir (p i) (w i) a) (arc_meas (x := x) (v := v) dir (p i) (w i) b)
      (arc_meas (x := x) (v := v) dir (p i) (w i) c)
    have hb' : ∀ i, p i * volume.real (miss i {a, b, c}) ≤ p i -
        ((if 0 < cosSq (x v) (x a) then w i (cosSq (x v) (x a)) else 0) + (if 0 < cosSq (x v) (x b) then w i (cosSq (x v) (x b)) else 0)
          + (if 0 < cosSq (x v) (x c) then w i (cosSq (x v) (x c)) else 0)) +
        ((if 0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x b) then ovt (p i) (w i) (cosSq (x v) (x a)) (cosSq (x v) (x b)) else 0) +
          (if 0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x c) then ovt (p i) (w i) (cosSq (x v) (x a)) (cosSq (x v) (x c)) else 0) +
          (if 0 < cosSq (x v) (x b) ∧ 0 < cosSq (x v) (x c) then ovt (p i) (w i) (cosSq (x v) (x b)) (cosSq (x v) (x c)) else 0)) := by
      intro i
      have em : miss i {a, b, c} = (arc x v dir (p i) (w i) a ∪ (arc x v dir (p i) (w i) b ∪ arc x v dir (p i) (w i) c))ᶜ := by
        simp [miss]
      rw [em]
      rcases (hT.p_nonneg i).eq_or_lt with h | hp
      · have w0 : ∀ c, w i c = 0 := fun c => le_antisymm (h ▸ hT.w_le i c) (hT.w_nonneg i c)
        rw [← h]; simp [w0, ovt]
      have q1 := arc_inter hdir hx hp (hT.w_le i) h1.2 (cle a b h1.1 h1.2)
      have q2 := arc_inter hdir hx hp (hT.w_le i) h2.2 (cle a c h2.1 h2.2)
      have q3 := arc_inter hdir hx hp (hT.w_le i) h3.2 (cle b c h3.1 h3.2)
      have r1 := arc_vol (x := x) (v := v) dir hp (hT.w_nonneg i) (hT.w_le i) a
      have r2 := arc_vol (x := x) (v := v) dir hp (hT.w_nonneg i) (hT.w_le i) b
      have r3 := arc_vol (x := x) (v := v) dir hp (hT.w_nonneg i) (hT.w_le i) c
      rw [← r1, ← r2, ← r3]
      refine (mul_le_mul_of_nonneg_left (hb i) hp.le).trans ?_
      linarith
    refine (Finset.sum_le_sum fun i _ => hb' i).trans ?_
    have hvt := (hF _ ht).2
    have two : ∀ y ∈ ({a, b, c} : Finset V), ∀ z ∈ ({a, b, c} : Finset V), y ≠ z → ¬0 < cosSq (x v) (x y) → 0 < cosSq (x v) (x z) := by
      intro y hy z hz hyz h
      rw [cosSq_pos_iff hx] at h ⊢
      exact fun h' => hyz (separate hx (hF _ ht).1 hvt hy hz (not_not.1 h) h')
    have t1 : (∃ y ∈ ({a, b, c} : Finset V), ⟪x v, x y⟫_ℝ = 0) ↔
        ¬(0 < cosSq (x v) (x a) ∧ 0 < cosSq (x v) (x b) ∧ 0 < cosSq (x v) (x c)) := by
      simp only [cosSq_pos_iff hx, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto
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
  · -- contacts
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    have ov' : ∀ c d, ov p w c d = ∑ i, ovt (p i) (w i) c d := fun _ _ => rfl
    by_cases h : ∃ a b, Contact x v k.1 k.2 a b
    · obtain ⟨a, b, hc⟩ := h
      have ha := (cosSq_pos_iff hx a).2 hc.actA
      have hb := (cosSq_pos_iff hx b).2 hc.actB
      have hs := cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) hv hc.orth
      refine le_trans ?_ (hT.contact _ _ ha hb hs)
      rw [ov']
      refine Finset.sum_le_sum fun i _ => ?_
      have eb : both i k ⊆ arc x v dir (p i) (w i) a ∩ arc x v dir (p i) (w i) b := by
        intro y hy
        simp only [both, mem_iUnion, exists_prop] at hy
        obtain ⟨a', b', hc', hy⟩ := hy
        obtain ⟨rfl, rfl⟩ := contact_unique hx (hF _ (hKF k hk).1).1 (hF _ (hKF k hk).2).1 hc hc'
        exact hy
      rcases (hT.p_nonneg i).eq_or_lt with h | hp
      · have w0 : ∀ c, w i c = 0 := fun c => le_antisymm (h ▸ hT.w_le i c) (hT.w_nonneg i c)
        rw [← h]; simp [w0, ovt]
      have := arc_inter hdir hx hp (hT.w_le i) hc.orth hs
      rw [ite_eq_left ⟨ha, hb⟩] at this
      exact (mul_le_mul_of_nonneg_left (measureReal_mono eb (fin _)) hp.le).trans this
    · have eb : ∀ i, both i k = ∅ := fun i => by
        rw [eq_empty_iff_forall_notMem]
        intro y hy
        simp only [both, mem_iUnion, exists_prop] at hy
        obtain ⟨a', b', hc', hy⟩ := hy
        exact h ⟨a', b', hc'⟩
      simp only [eb, measureReal_empty, mul_zero, Finset.sum_const_zero]
      exact hC

end

end NineRequired
