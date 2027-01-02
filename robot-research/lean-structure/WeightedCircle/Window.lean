import Independent.Azimuth

/-!
# The clipped count on a circle

`ψ` lists points of a circle of length `π`: monotone, `ψ (j + n) = ψ j + π`.  A point `ψ j` beats the position `(t, θ)` (height, azimuth) when
`t ≤ gg (θ - ψ j)`.  The number of the points that beat, clipped at `r ≤ n`, is at most the number of the windows `[ψ i, ψ (i + r)]` around `θ` with an end
that beats; the integral is `∑ 2 asin (sin (tᵢ / 2) / √2)`.
-/

open MeasureTheory Set

namespace WeightedCircle

open Independent

/-- The number of the points `ψ 0, …, ψ (n - 1)` that beat the position `(t, θ)`. -/
noncomputable def count (ψ : ℕ → ℝ) (n : ℕ) (t θ : ℝ) : ℕ := ((Finset.range n).filter fun j => t ≤ gg (θ - ψ j)).card

theorem initial {L : Finset ℕ} (h : ∀ s ∈ L, ∀ s' ≤ s, s' ∈ L) : L = Finset.range L.card := by
  refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) (by simp)
  have : Finset.range (s + 1) ⊆ L := fun s' hs' => h s hs s' (by have := Finset.mem_range.1 hs'; omega)
  have := Finset.card_le_card this
  rw [Finset.card_range] at this
  exact Finset.mem_range.2 (by omega)

theorem two_ends (r a b : ℕ) : min r (a + b) ≤ ((Finset.range r).filter fun k => k < a ∨ r - 1 - k < b).card := by
  rcases le_or_gt r (a + b) with h | h
  · rw [Finset.filter_true_of_mem fun k hk => by have := Finset.mem_range.1 hk; omega]; simp
  · have s : Finset.range a ∪ Finset.Ico (r - b) r ⊆ (Finset.range r).filter fun k => k < a ∨ r - 1 - k < b := by
      intro k hk
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico, Finset.mem_filter] at hk ⊢
      omega
    have c := Finset.card_le_card s
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun k h1 h2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)] at c
    simp only [Finset.card_range, Nat.card_Ico] at c
    omega

/-- **The list of a circle**: monotone, one turn is `π`. -/
structure Turn (ψ : ℕ → ℝ) (n : ℕ) : Prop where
  mono : Monotone ψ
  turn : ∀ j, ψ (j + n) = ψ j + Real.pi

variable {ψ : ℕ → ℝ} {n r : ℕ}

theorem gg_near {s y : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ y) (h2 : y ≤ Real.pi / 2) : gg y ≤ gg s :=
  gg_mono (abs_cos_le h0 h1 (by linarith))

/-- **The windows.** -/
theorem windows (T : Turn ψ n) (hr : r ≤ n) {m : ℕ} (hm : n ≤ m) {t θ : ℝ} (h0 : ψ m ≤ θ) (h1 : θ < ψ (m + 1)) :
    min r (count ψ n t θ) ≤ ((Finset.range r).filter fun k => t ≤ max (gg (θ - ψ (m - k))) (gg (θ - ψ (m - k + r)))).card := by
  have hπ := Real.pi_pos
  set L := (Finset.range n).filter fun s => θ - ψ (m - s) ≤ Real.pi / 2 ∧ t ≤ gg (θ - ψ (m - s)) with hL
  set R := (Finset.range n).filter fun s => ψ (m + 1 + s) - θ ≤ Real.pi / 2 ∧ t ≤ gg (θ - ψ (m + 1 + s)) with hR
  have iL := initial (L := L) (by
    intro s hs s' le
    obtain ⟨a, b, c⟩ := Finset.mem_filter.1 hs
    have a := Finset.mem_range.1 a
    have e1 : ψ (m - s) ≤ ψ (m - s') := T.mono (by omega)
    have e2 : ψ (m - s') ≤ ψ m := T.mono (by omega)
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by linarith, c.trans (gg_near (by linarith) (by linarith) b)⟩)
  have iR := initial (L := R) (by
    intro s hs s' le
    obtain ⟨a, b, c⟩ := Finset.mem_filter.1 hs
    have a := Finset.mem_range.1 a
    have e1 : ψ (m + 1 + s') ≤ ψ (m + 1 + s) := T.mono (by omega)
    have e2 : ψ (m + 1) ≤ ψ (m + 1 + s') := T.mono (by omega)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by linarith, c.trans ?_⟩
    rw [← gg_neg, ← gg_neg (θ - ψ (m + 1 + s'))]
    exact gg_near (by linarith) (by linarith) (by linarith))
  have N : count ψ n t θ ≤ L.card + R.card := by
    have per : Function.Periodic (fun j => t ≤ gg (θ - ψ j)) n := by
      intro j; simp only [T.turn]
      rw [show θ - ψ j = θ - (ψ j + Real.pi) + Real.pi by ring, gg_pi]
    have e : count ψ n t θ = ((Finset.Ico (m + 1 - n) (m + 1 - n + n)).filter fun j => t ≤ gg (θ - ψ j)).card := by
      rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ per, Nat.count_eq_card_filter_range]; rfl
    rw [e, ← Finset.card_filter_add_card_filter_not (fun j => θ - ψ j ≤ Real.pi / 2)]
    refine add_le_add ?_ ?_
    · refine Finset.card_le_card_of_injOn (fun j => m - j) ?_ ?_
      · intro j hj
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hj
        obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hj
        have : m - (m - j) = j := by omega
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (show m - j < n by omega), ?_, ?_⟩) <;> simp only [this] <;> assumption
      · intro i hi j hj h
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hi hj h
        omega
    · refine Finset.card_le_card_of_injOn (fun j => j + n - (m + 1)) ?_ ?_
      · intro j hj
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq, not_le] at hj
        obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hj
        have : m + 1 + (j + n - (m + 1)) = j + n := by omega
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (show j + n - (m + 1) < n by omega), ?_, ?_⟩) <;> simp only [this, T.turn]
        · linarith
        · rw [show θ - ψ j = θ - (ψ j + Real.pi) + Real.pi by ring, gg_pi] at c; exact c
      · intro i hi j hj h
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq] at hi hj h
        omega
  refine (min_le_min le_rfl N).trans ((two_ends r _ _).trans (Finset.card_le_card ?_))
  intro k hk
  obtain ⟨a, b⟩ := Finset.mem_filter.1 hk
  refine Finset.mem_filter.2 ⟨a, ?_⟩
  have a := Finset.mem_range.1 a
  rcases b with b | b
  · have : k ∈ L := by rw [iL]; exact Finset.mem_range.2 b
    exact (Finset.mem_filter.1 this).2.2.trans (le_max_left _ _)
  · have : r - 1 - k ∈ R := by rw [iR]; exact Finset.mem_range.2 b
    have h := (Finset.mem_filter.1 this).2.2
    rw [show m + 1 + (r - 1 - k) = m - k + r by omega] at h
    exact h.trans (le_max_right _ _)

/-! ### The integral -/

/-- The clipped count. -/
noncomputable def clip (ψ : ℕ → ℝ) (n r : ℕ) (q : ℝ × ℝ) : ℝ := ((min r (count ψ n q.1 q.2) : ℕ) : ℝ)

theorem measurable_count (ψ : ℕ → ℝ) (n : ℕ) : Measurable fun q : ℝ × ℝ => count ψ n q.1 q.2 := by
  have e : (fun q : ℝ × ℝ => count ψ n q.1 q.2) = fun q => ∑ j ∈ Finset.range n, if q.1 ≤ gg (q.2 - ψ j) then 1 else 0 := by
    funext q; unfold count; rw [Finset.card_filter]
  rw [e]
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.ite (measurableSet_le measurable_fst ?_) measurable_const measurable_const
  exact (gg_cont.comp (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 - ψ j)).measurable

theorem measurable_clip (ψ : ℕ → ℝ) (n r : ℕ) : Measurable (clip ψ n r) := by
  have h : Measurable fun k : ℕ => ((min r k : ℕ) : ℝ) := measurable_from_top
  exact h.comp (measurable_count ψ n)

theorem clip_nonneg (ψ : ℕ → ℝ) (n r : ℕ) (q) : 0 ≤ clip ψ n r q := Nat.cast_nonneg _
theorem clip_le (ψ : ℕ → ℝ) (n r : ℕ) (q) : clip ψ n r q ≤ r := Nat.cast_le.2 (min_le_left _ _)

/-- The clipped count, integrated over the height. -/
noncomputable def W (ψ : ℕ → ℝ) (n r : ℕ) (θ : ℝ) : ℝ := ∫ t in Ioo (0:ℝ) 1, clip ψ n r (t, θ)

theorem measurable_W (ψ : ℕ → ℝ) (n r : ℕ) : Measurable (W ψ n r) :=
  ((measurable_clip ψ n r).stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioo (0:ℝ) 1))).measurable

theorem int_clip (ψ : ℕ → ℝ) (n r : ℕ) (θ : ℝ) : Integrable (fun t => clip ψ n r (t, θ)) (volume.restrict (Ioo (0:ℝ) 1)) :=
  Integrable.of_bound ((measurable_clip ψ n r).comp (by fun_prop)).aestronglyMeasurable r
    (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (clip_nonneg _ _ _ _)]; exact clip_le _ _ _ _)

theorem W_nonneg (ψ : ℕ → ℝ) (n r : ℕ) (θ : ℝ) : 0 ≤ W ψ n r θ := integral_nonneg fun _ => clip_nonneg _ _ _ _

theorem W_le (ψ : ℕ → ℝ) (n r : ℕ) (θ : ℝ) : W ψ n r θ ≤ r := by
  have := integral_mono (int_clip ψ n r θ) (integrable_const (r : ℝ)) fun t => clip_le ψ n r (t, θ)
  simpa [W] using this

theorem int_W (ψ : ℕ → ℝ) (n r : ℕ) (a b : ℝ) : IntervalIntegrable (W ψ n r) volume a b := by
  refine (intervalIntegrable_const (c := (r : ℝ))).mono_fun (measurable_W ψ n r).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (W_nonneg ψ n r θ), Nat.abs_cast]
  exact W_le _ _ _ _

theorem W_periodic (ψ : ℕ → ℝ) (n r : ℕ) : Function.Periodic (W ψ n r) Real.pi := by
  intro θ; unfold W clip count; simp only [add_sub_right_comm, gg_pi]

theorem below {M : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1) : ∫ t in Ioo (0:ℝ) 1, (if t ≤ M then (1:ℝ) else 0) = M := by
  have e : (fun t : ℝ => if t ≤ M then (1:ℝ) else 0) = (Iic M).indicator fun _ => 1 := by
    funext t; simp [indicator_apply]
  rw [e, ← integral_Ioc_eq_integral_Ioo, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, inf_eq_right.2 h1]
  simp [h0]

/-- The stronger end of a window. -/
noncomputable def ends (ψ : ℕ → ℝ) (r i : ℕ) (θ : ℝ) : ℝ := max (gg (θ - ψ i)) (gg (θ - ψ (i + r)))

theorem ends_cont (ψ : ℕ → ℝ) (r i : ℕ) : Continuous (ends ψ r i) :=
  (gg_cont.comp (by fun_prop)).max (gg_cont.comp (by fun_prop))

theorem W_windows (T : Turn ψ n) (hr : r ≤ n) {m : ℕ} (hm : n ≤ m) {θ : ℝ} (h0 : ψ m ≤ θ) (h1 : θ < ψ (m + 1)) :
    W ψ n r θ ≤ ∑ k ∈ Finset.range r, ends ψ r (m - k) θ := by
  have b : ∀ k, 0 ≤ ends ψ r (m - k) θ ∧ ends ψ r (m - k) θ ≤ 1 := fun k =>
    ⟨(gg_nonneg _).trans (le_max_left _ _), max_le (gg_lt_one _).le (gg_lt_one _).le⟩
  have i : ∀ k ∈ Finset.range r, Integrable (fun t : ℝ => if t ≤ ends ψ r (m - k) θ then (1:ℝ) else 0) (volume.restrict (Ioo (0:ℝ) 1)) := fun k _ =>
    Integrable.of_bound (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => by split_ifs <;> simp)
  have e : ∑ k ∈ Finset.range r, ends ψ r (m - k) θ = ∫ t in Ioo (0:ℝ) 1, ∑ k ∈ Finset.range r, if t ≤ ends ψ r (m - k) θ then (1:ℝ) else 0 := by
    rw [integral_finsetSum _ i]
    exact Finset.sum_congr rfl fun k _ => (below (b k).1 (b k).2).symm
  rw [e]
  refine integral_mono (int_clip ψ n r θ) (integrable_finsetSum _ i) fun t => ?_
  have := windows T hr hm (t := t) h0 h1
  rw [Finset.card_filter] at this
  have : ((min r (count ψ n t θ) : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 this
  refine this.trans (le_of_eq ?_)
  push_cast; rfl

theorem shift_sum {f : ℕ → ℝ} (h : ∀ j, f (j + n) = f j) (c : ℕ) : ∑ m ∈ Finset.range n, f (c + m) = ∑ m ∈ Finset.range n, f m := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih]
    have a := Finset.sum_range_succ (fun m => f (c + m)) n
    have b := Finset.sum_range_succ' (fun m => f (c + m)) n
    rw [a] at b
    simp only [h, add_zero] at b
    rw [add_right_cancel_iff.1 b]
    exact Finset.sum_congr rfl fun m _ => by congr 1; ring

theorem ends_turn (T : Turn ψ n) (r i : ℕ) (θ : ℝ) : ends ψ r (i + n) (θ + Real.pi) = ends ψ r i θ := by
  unfold ends
  rw [show i + n + r = i + r + n by ring, T.turn, T.turn]; congr 2 <;> ring

/-- One window. -/
theorem one_window (T : Turn ψ n) (hr : r ≤ n) (i : ℕ) : ∫ θ in ψ i..ψ (i + r), ends ψ r i θ ≤ 2 * th (ψ (i + r) - ψ i) := by
  have m : ψ i ≤ ψ (i + r) := T.mono (by omega)
  have m2 : ψ (i + r) ≤ ψ i + Real.pi := by rw [← T.turn]; exact T.mono (by omega)
  set w := (ψ (i + r) - ψ i) / 2 with hw
  have w0 : 0 ≤ w := by linarith
  have w1 : w ≤ Real.pi / 2 := by linarith
  have ii := fun u v => (ends_cont ψ r i).intervalIntegrable (μ := volume) u v
  have L : ∫ θ in ψ i..(ψ i + w), ends ψ r i θ ≤ ∫ s in (0:ℝ)..w, gg s := by
    have e : ∫ θ in ψ i..(ψ i + w), gg (θ - ψ i) = ∫ s in (0:ℝ)..w, gg s := by
      rw [intervalIntegral.integral_comp_sub_right (fun s => gg s)]; congr 1 <;> ring
    rw [← e]
    refine intervalIntegral.integral_mono_on (by linarith) (ii _ _)
      ((gg_cont.comp (by fun_prop : Continuous fun θ => θ - ψ i)).intervalIntegrable _ _) fun θ hθ => max_le le_rfl ?_
    rw [← gg_neg]
    exact gg_mono (abs_cos_le (by linarith [hθ.1]) (by linarith [hθ.2]) (by linarith [hθ.1]))
  have R : ∫ θ in (ψ i + w)..ψ (i + r), ends ψ r i θ ≤ ∫ s in (0:ℝ)..w, gg s := by
    have e : ∫ θ in (ψ i + w)..ψ (i + r), gg (ψ (i + r) - θ) = ∫ s in (0:ℝ)..w, gg s := by
      rw [intervalIntegral.integral_comp_sub_left (fun s => gg s)]; congr 1 <;> linarith
    rw [← e]
    refine intervalIntegral.integral_mono_on (by linarith) (ii _ _)
      ((gg_cont.comp (by fun_prop : Continuous fun θ => ψ (i + r) - θ)).intervalIntegrable _ _) fun θ hθ => max_le ?_ ?_
    · exact gg_mono (abs_cos_le (by linarith [hθ.2]) (by linarith [hθ.1]) (by linarith [hθ.2]))
    · rw [← gg_neg, neg_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii (ψ i) (ψ i + w)) (ii _ _)]
  rw [int_gg w0 w1] at L R
  unfold th; linarith

/-- **The integral of the clipped count over one turn.** -/
theorem int_turn (T : Turn ψ n) (hr : r ≤ n) :
    ∫ θ in ψ n..ψ n + Real.pi, W ψ n r θ ≤ ∑ i ∈ Finset.range n, 2 * th (ψ (i + r) - ψ i) := by
  have s1 : ∫ θ in ψ n..ψ n + Real.pi, W ψ n r θ = ∑ m ∈ Finset.range n, ∫ θ in ψ (n + m)..ψ (n + (m + 1)), W ψ n r θ := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := fun m => ψ (n + m)) (n := n) (f := W ψ n r) (μ := volume) fun k _ => int_W _ _ _ _ _
    rw [this, T.turn]; rfl
  let H : ℕ → ℕ → ℝ := fun k i => ∫ θ in ψ (i + k)..ψ (i + (k + 1)), ends ψ r i θ
  have s2 : ∀ m ∈ Finset.range n, ∫ θ in ψ (n + m)..ψ (n + (m + 1)), W ψ n r θ ≤ ∑ k ∈ Finset.range r, H k (n - k + m) := by
    intro m _
    have e : ∑ k ∈ Finset.range r, H k (n - k + m) = ∫ θ in ψ (n + m)..ψ (n + (m + 1)), ∑ k ∈ Finset.range r, ends ψ r (n + m - k) θ := by
      rw [intervalIntegral.integral_finsetSum fun k _ => (ends_cont ψ r _).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      simp only [H]
      rw [show n - k + m + k = n + m by omega, show n - k + m + (k + 1) = n + (m + 1) by omega, show n - k + m = n + m - k by omega]
    rw [e]
    have le : ψ (n + m) ≤ ψ (n + (m + 1)) := T.mono (by omega)
    refine intervalIntegral.integral_mono_on_of_le_Ioo le (int_W _ _ _ _ _)
      ((continuous_finsetSum _ fun k _ => ends_cont ψ r _).intervalIntegrable _ _) fun θ hθ => ?_
    exact W_windows T hr (by omega) hθ.1.le hθ.2
  rw [s1]
  refine (Finset.sum_le_sum s2).trans ?_
  rw [Finset.sum_comm]
  have s3 : ∀ k ∈ Finset.range r, ∑ m ∈ Finset.range n, H k (n - k + m) = ∑ m ∈ Finset.range n, H k m := by
    intro k _
    refine shift_sum (f := H k) (fun j => ?_) _
    simp only [H]
    rw [show j + n + k = j + k + n by ring, show j + n + (k + 1) = j + (k + 1) + n by ring, T.turn, T.turn,
      ← intervalIntegral.integral_comp_add_right (fun θ => ends ψ r (j + n) θ)]
    simp only [ends_turn T]
  rw [Finset.sum_congr rfl s3, Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k => ψ (i + k)) (n := r) (f := ends ψ r i) (μ := volume)
    fun k _ => (ends_cont ψ r i).intervalIntegrable _ _
  simp only [H]
  rw [this]
  exact one_window T hr i

end WeightedCircle
