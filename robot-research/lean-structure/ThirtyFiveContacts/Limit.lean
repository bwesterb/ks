import ThirtyFiveContacts.Ties

/-! # From the open bins to all contact angles -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtyFiveContacts
open Polygon (Frame)
open PatternRule (dir)

variable {x y z : E}

lemma score_cont {p u : E} (q : E) (hp : p ≠ 0) (hu : perp p u ≠ 0) : ContinuousAt (fun u => score p q u) u := by
  have u0 : u ≠ 0 := by rintro rfl; apply hu; unfold perp; simp
  have cp : Continuous fun u => perp p u := by unfold perp; fun_prop
  have h1 : ContinuousAt (fun u => |⟪p, u⟫_ℝ| / (‖p‖ * ‖u‖)) u :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.2 u0))
  have h2 : ContinuousAt (fun u => InnerProductGeometry.angle (perp p u) (perp p q)) u := by
    by_cases hq : perp p q = 0
    · rw [hq]; simp only [InnerProductGeometry.angle_zero_right]; exact continuousAt_const
    · have t : ContinuousAt (fun u => (perp p u, perp p q)) u := cp.continuousAt.prodMk continuousAt_const
      exact ContinuousAt.comp (f := fun u => (perp p u, perp p q)) (InnerProductGeometry.continuousAt_angle (x := (perp p u, perp p q)) hu hq) t
  unfold score
  exact h1.add (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul h2)))

lemma mx_cont (y z : E) : Continuous (mx y z) := by unfold mx; fun_prop

lemma mx_ne (h : Frame x y z) (a : ℝ) : mx y z a ≠ 0 := fun h0 => by
  have h1 := inner_three h 0 (Real.cos a) (Real.sin a) 0 (Real.cos a) (Real.sin a)
  rw [← mx_eq x, h0, inner_zero_left] at h1
  nlinarith [Real.sin_sq_add_cos_sq a]

/-- A pole that is not orthogonal to `x` is on no mate of `x`. -/
lemma off_mates (h : Frame x y z) {p : E} (hp : ⟪p, x⟫_ℝ ≠ 0) (a : ℝ) : perp p (mx y z a) ≠ 0 := fun h0 => by
  have k := perp_eq_zero h0
  have o : ⟪mx y z a, x⟫_ℝ = 0 := by
    unfold mx; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, h.ab, real_inner_comm, h.ac]; ring
  rw [k, real_inner_smul_left] at o
  rw [(mul_eq_zero.1 o).resolve_right hp, zero_smul] at k
  exact mx_ne h a k

/-- **Fatou**: the clash probability at `(a, b)` is at most the limit of upper bounds along any sequence of angles. -/
theorem prob_limit (h : Frame x y z) {a b c : ℝ} {A B C : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hC : Tendsto C atTop (𝓝 c)) (le : ∀ n, prob (A n) (B n) ≤ C n) : prob a b ≤ c := by
  have h' : Frame y x z := ⟨h.nb, h.na, h.nc, (real_inner_comm x y).trans h.ab, h.bc, h.ac⟩
  let S : ℕ → Set (E × E) := fun N => ⋂ n ≥ N, bw x y z (A n) (B n)
  have mono : Monotone S := fun N M hNM f hf => mem_iInter₂.2 fun n hn => mem_iInter₂.1 hf n (le_trans hNM hn)
  have bound : ∀ N, frames (S N) ≤ ENNReal.ofReal c := fun N => by
    refine ge_of_tendsto (ENNReal.tendsto_ofReal hC) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    calc frames (S N) ≤ frames (bw x y z (A n) (B n)) := measure_mono fun f hf => mem_iInter₂.1 hf n hn
      _ = ENNReal.ofReal (frames.real (bw x y z (A n) (B n))) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C n) := ENNReal.ofReal_le_ofReal (by rw [frames_bw h]; exact le n)
  have good : ∀ᵐ f ∂frames, ⟪f.1, x⟫_ℝ ≠ 0 ∧ ⟪f.1, y⟫_ℝ ≠ 0 := by
    have k : ∀ {w : E}, w ≠ 0 → ∀ᵐ f ∂frames, ⟪f.1, w⟫_ℝ ≠ 0 := fun {w} hw => by
      have : ∀ᵐ p ∂dir, ⟪p, w⟫_ℝ ≠ 0 := by rw [ae_iff]; simpa using plane_null hw
      exact (Measure.quasiMeasurePreserving_fst (μ := dir) (ν := dir)).ae this
    exact (k (frame_ne h)).and (k (frame_ne h'))
  have sub : ∀ᵐ f ∂frames, f ∈ bw x y z a b → f ∈ ⋃ N, S N := by
    filter_upwards [good] with f ⟨fx, fy⟩ hf
    have f0 : f.1 ≠ 0 := fun q => fx (by rw [q, inner_zero_left])
    have lim : ∀ {u w : E} {c c' : ℝ} {D : ℕ → ℝ}, Tendsto D atTop (𝓝 c) → perp f.1 (mx u w c) ≠ 0 →
        score f.1 f.2 (mx u w c) < c' → ∀ᶠ n in atTop, score f.1 f.2 (mx u w (D n)) < c' := fun hD hp hl => by
      have t := (ContinuousAt.tendsto (score_cont f.2 f0 hp)).comp (((mx_cont _ _).tendsto _).comp hD)
      exact t.eventually (gt_mem_nhds hl)
    have ev := ((lim hA (off_mates h fx a) hf.1.1).and (lim (hA.sub_const _) (off_mates h fx _) hf.1.2)).and
      ((lim hB (off_mates h' fy b) hf.2.1).and (lim (hB.sub_const _) (off_mates h' fy _) hf.2.2))
    obtain ⟨N, hN⟩ := eventually_atTop.1 ev
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩
  have c0 : 0 ≤ c := ge_of_tendsto' hC fun n => le_trans (by rw [← frames_bw h]; exact measureReal_nonneg) (le n)
  rw [← frames_bw h]
  refine ENNReal.toReal_le_of_le_ofReal c0 ((measure_mono_ae sub).trans ?_)
  rw [mono.measure_iUnion]
  exact iSup_le bound

lemma both_swap (a m n b m' n' : E) : BothWin a m n b m' n' = BothWin b m' n' a m n := by
  unfold BothWin; ext f; exact and_comm

/-- The probability does not depend on the order of the two bases. -/
lemma prob_symm (h : Frame x y z) (a b : ℝ) : prob a b = prob b a := by
  have h' : Frame y x z := ⟨h.nb, h.na, h.nc, (real_inner_comm x y).trans h.ab, h.bc, h.ac⟩
  rw [← frames_bw h, ← frames_bw h']
  unfold bw; rw [both_swap]

/-- `F` bounds the probability in all pairs of open bins of `frame.cpp`. -/
def BinBound (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ i j : ℕ, j ≤ i → i < 2048 → ∀ α β, InBin i α → InBin j β → (prob α β + prob β α) / 2 ≤ F α β

/-- The borders of the bins. -/
def borders : Set ℝ := range fun k : ℤ => (k : ℝ) * (Real.pi / 8192)

lemma in_bin {α : ℝ} (h : α ∈ Ioo 0 (Real.pi / 4)) (hb : α ∉ borders) : ∃ i < 2048, InBin i α := by
  have hπ := Real.pi_pos
  have w : 0 < Real.pi / 8192 := by positivity
  set i := ⌊α / (Real.pi / 8192)⌋₊ with hi
  have h1 : (i : ℝ) ≤ α / (Real.pi / 8192) := Nat.floor_le (div_nonneg h.1.le w.le)
  have h2 : α / (Real.pi / 8192) < i + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ w] at h1
  rw [div_lt_iff₀ w] at h2
  refine ⟨i, ?_, lt_of_le_of_ne h1 fun q => hb ⟨i, by simpa using q⟩, h2⟩
  by_contra hc
  have : (2048:ℝ) ≤ i := by exact_mod_cast not_lt.1 hc
  have := h.2
  nlinarith

lemma exists_seq {α : ℝ} (h : α ∈ Icc 0 (Real.pi / 4)) : ∃ A : ℕ → ℝ, (∀ n, A n ∈ Ioo 0 (Real.pi / 4) ∧ A n ∉ borders) ∧ Tendsto A atTop (𝓝 α) := by
  have hπ := Real.pi_pos
  have d : Dense (bordersᶜ) := (countable_range _).dense_compl ℝ
  have : α ∈ closure (Ioo 0 (Real.pi / 4) ∩ bordersᶜ) := by
    refine closure_minimal (d.open_subset_closure_inter isOpen_Ioo) isClosed_closure ?_
    rwa [closure_Ioo (by positivity)]
  obtain ⟨A, hA, t⟩ := mem_closure_iff_seq_limit.1 this
  exact ⟨A, hA, t⟩

/-- **All contact angles**, for a continuous symmetric bound. -/
theorem all_angles (h : Frame x y z) {F : ℝ → ℝ → ℝ} (cF : Continuous fun w : ℝ × ℝ => F w.1 w.2) (sF : ∀ a b, F a b = F b a)
    (hF : BinBound F) {α β : ℝ} (hα : α ∈ Icc 0 (Real.pi / 4)) (hβ : β ∈ Icc 0 (Real.pi / 4)) : prob α β ≤ F α β := by
  obtain ⟨A, hA, tA⟩ := exists_seq hα
  obtain ⟨B, hB, tB⟩ := exists_seq hβ
  refine prob_limit h tA tB (C := fun n => F (A n) (B n)) ((cF.tendsto (α, β)).comp (tA.prodMk_nhds tB)) fun n => ?_
  obtain ⟨i, hi, ii⟩ := in_bin (hA n).1 (hA n).2
  obtain ⟨j, hj, jj⟩ := in_bin (hB n).1 (hB n).2
  have s := prob_symm h (A n) (B n)
  rcases le_total j i with q | q
  · have := hF i j q hi _ _ ii jj; linarith
  · have := hF j i q hj _ _ jj ii; rw [sF]; linarith

/-- The angle in `[0, π/4]` from a line to the nearer of two orthogonal lines. -/
lemma nearer {c d : ℝ} (h : c ^ 2 + d ^ 2 = 1) : ∃ α ∈ Icc 0 (Real.pi / 4), Real.cos α ^ 2 = c ^ 2 ∨ Real.cos α ^ 2 = d ^ 2 := by
  have k : ∀ {c d : ℝ}, c ^ 2 + d ^ 2 = 1 → d ^ 2 ≤ c ^ 2 → ∃ α ∈ Icc 0 (Real.pi / 4), Real.cos α ^ 2 = c ^ 2 := by
    intro c d h le
    have c1 : |c| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg d]
    refine ⟨Real.arccos |c|, ⟨Real.arccos_nonneg _, ?_⟩, by rw [Real.cos_arccos (by linarith [abs_nonneg c]) c1, sq_abs]⟩
    have q : √2 / 2 ≤ |c| := by
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg c) |>.2
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)]; linarith
    calc Real.arccos |c| ≤ Real.arccos (√2 / 2) := Real.arccos_le_arccos q
      _ = Real.pi / 4 := by rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rcases le_total (d ^ 2) (c ^ 2) with q | q
  · obtain ⟨α, h1, h2⟩ := k h q; exact ⟨α, h1, .inl h2⟩
  · obtain ⟨α, h1, h2⟩ := k ((add_comm _ _).trans h) q; exact ⟨α, h1, .inr h2⟩

lemma both_mates (a m n b m' n' : E) : BothWin a m n b m' n' = BothWin a n m b m' n' := by
  unfold BothWin; ext f; exact and_congr and_comm Iff.rfl

/-- Two bases `x, m, n` and `y, m', n'` with `x ⟂ y`: the bound at the angles to the nearer mates. -/
theorem both_le {F : ℝ → ℝ → ℝ} (cF : Continuous fun w : ℝ × ℝ => F w.1 w.2) (sF : ∀ a b, F a b = F b a) (hF : BinBound F)
    {m n m' n' : E} (h1 : Frame x m n) (h2 : Frame y m' n') (xy : ⟪x, y⟫_ℝ = 0) :
    ∃ α ∈ Icc 0 (Real.pi / 4), ∃ β ∈ Icc 0 (Real.pi / 4), (Real.cos α ^ 2 = ⟪y, m⟫_ℝ ^ 2 ∨ Real.cos α ^ 2 = ⟪y, n⟫_ℝ ^ 2) ∧
      (Real.cos β ^ 2 = ⟪x, m'⟫_ℝ ^ 2 ∨ Real.cos β ^ 2 = ⟪x, n'⟫_ℝ ^ 2) ∧ frames.real (BothWin x m n y m' n') ≤ F α β := by
  obtain ⟨z, h⟩ := exists_axis h1.na h2.na xy
  have yx := (real_inner_comm x y).trans xy
  obtain ⟨α, a1, a2⟩ := nearer (TwoWinners.frame_two h1 h2.na xy)
  obtain ⟨β, b1, b2⟩ := nearer (TwoWinners.frame_two h2 h1.na yx)
  refine ⟨α, a1, β, b1, a2, b2, le_trans (le_of_eq ?_) (all_angles h cF sF hF a1 b1)⟩
  have h1' : Frame x n m := ⟨h1.na, h1.nc, h1.nb, h1.ac, h1.ab, (real_inner_comm m n).trans h1.bc⟩
  have h2' : Frame y n' m' := ⟨h2.na, h2.nc, h2.nb, h2.ac, h2.ab, (real_inner_comm m' n').trans h2.bc⟩
  have sw := both_mates x m n y m' n'
  have sw' : ∀ m n, BothWin x m n y m' n' = BothWin x m n y n' m' := fun m n => by rw [both_swap, both_mates, both_swap]
  rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2
  · exact reduction _ _ _ _ _ _ h1 h2 xy _ _ a2 b2
  · rw [sw']; exact reduction _ _ _ _ _ _ h1 h2' xy _ _ a2 b2
  · rw [sw]; exact reduction _ _ _ _ _ _ h1' h2 xy _ _ a2 b2
  · rw [sw, sw']; exact reduction _ _ _ _ _ _ h1' h2' xy _ _ a2 b2

end ThirtyFiveContacts
