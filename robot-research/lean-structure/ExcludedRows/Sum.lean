import ExcludedRows.RowChecks

/-!
# The lower bound for the chain saving, as a sum over 240 intervals of heights

`Hs R g0 g1`: the sum for a row `R` of the table (one row for each `B`).  `mark_low`: `4·10⁷` times the probability of "mark and `y`" is at least `12028 / 10¹²` times this sum.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace ExcludedRows

set_option maxRecDepth 100000

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner BlockedCandidates TwentyFiveExtra
open PatternRule (dir)
open TenRequired (cosI cosI_ok)

/-! ### The sum -/

/-- The number of ticks at the height `i`. -/
def ticks (g0 g1 i q q' : ℕ) : ℤ :=
  max 0 (outer (endA g1 i) (endZ g0 i) q) + (if q' = 0 then 0 else max 0 (inner' (endA g1 i) (endZ g0 i) q'))

def go (g0 g1 : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℤ
  | i, w :: ws, r :: rs => w * ticks g0 g1 i r.1 r.2 + go g0 g1 (i + 1) ws rs
  | _, _, _ => 0

def Hs (R : List (ℕ × ℕ)) (g0 g1 : ℕ) : ℤ := go g0 g1 0 Wd R

lemma go_le (g0 g1 : ℕ) : ∀ (ws : List ℕ) (rs : List (ℕ × ℕ)) (i : ℕ), go g0 g1 i ws rs =
    ∑ k ∈ Finset.range (min ws.length rs.length), (ws.getD k 0 : ℤ) * ticks g0 g1 (i + k) (rs.getD k (480, 0)).1 (rs.getD k (480, 0)).2
  | [], rs, i => by simp [go]
  | w :: ws, [], i => by simp [go]
  | w :: ws, r :: rs, i => by
    rw [go, go_le g0 g1 ws rs (i + 1), List.length_cons, List.length_cons, Nat.succ_min_succ, Finset.sum_range_succ']
    rw [add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show i + 1 + k = i + (k + 1) by ring]

/-- **The lower bound.** -/
theorem mark_low {j g0 g1 : ℕ} {β g s ε : ℝ} (hj : j < NB) (b0 : 0 ≤ β) (b1 : β ≤ ((BL.getD j 0 : ℕ) : ℝ) * hE) (hf : Fold s g ε)
    (h0 : g0 * hE ≤ g) (h1 : g ≤ g1 * hE) (hg : g0 ≤ 240) :
    (Hs (Rows.getD j []) g0 g1 : ℝ) * (12028 / 10 ^ 12) ≤ 4 * 10 ^ 7 * dir.real (Mark s ∩ {p | Cand p (at' (ax 1) (ax 2) β)}) := by
  have p := hE_pos'
  have hπ := pi_pos
  have ok := rows_ok hj
  set R := Rows.getD j [] with hR
  set B := BL.getD j 0 with hBd
  have hB : B < 480 := BL_lt hj
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨s1, s2⟩, ok⟩ := ok
  have b2 : β ≤ π / 2 := b1.trans (by rw [← hE480]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB.le) p.le)
  let I : ℕ → Set E := fun i => {p | ht (ax 1) p ∈ Ioo (tau (i + 1) / √3) (tau i / √3)}
  have s0 : 0 < √3 := by positivity
  have dis : ∀ σ, ∑ i ∈ Finset.range 240, dir.real (Up σ β s ∩ I i) ≤ dir.real (Up σ β s) := by
    intro σ
    rw [← measureReal_biUnion_finset (μ := dir) (s := Finset.range 240) (f := fun i => Up σ β s ∩ I i) (fun i hi k hk n => ?_)
      (fun i _ => (m_up σ β s).inter (measurable_ht _ measurableSet_Ioo)) (fun _ _ => measure_ne_top _ _)]
    · exact measureReal_mono (iUnion₂_subset fun i _ => inter_subset_left)
    · have hi := Finset.mem_range.1 hi
      have hk := Finset.mem_range.1 hk
      have key : ∀ {i k : ℕ}, i < k → k < 240 → Disjoint (Up σ β s ∩ I i) (Up σ β s ∩ I k) := fun {i k} h hk => by
        refine disjoint_left.2 fun p h1 h2 => ?_
        have a := h1.2.1; have b := h2.2.2
        have := div_le_div_of_nonneg_right (tau_anti (show i + 1 ≤ k by omega) (by omega)) s0.le
        linarith
      rcases Nat.lt_or_gt_of_ne n with h | h
      · exact key h hk
      · exact (key h hi).symm
  have tn : ∀ i, (0:ℝ) ≤ (ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 : ℤ) := fun i => by
    have : 0 ≤ ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 := by
      unfold ticks; split_ifs
      · simp
      · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast this
  have cell : ∀ i ∈ Finset.range 240, ((Wd.getD i 0 : ℕ) : ℝ) * (ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 : ℤ) / 10 ^ 12 / √3 * hE ≤
      π * dir.real (Up 1 β s ∩ I i) + π * dir.real (Up (-1) β s ∩ I i) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    obtain ⟨e1, e2⟩ := entry_sound hB hi s1 s2 (List.all_eq_true.1 ok i (List.mem_range.2 hi))
    have c := cell_up hB hi b0 b1 hf h0 h1 hg e1 e2
    refine le_trans ?_ c
    have w := w_num hi
    have t0 : (0:ℝ) ≤ (ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 : ℤ) := by
      have : 0 ≤ ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 := by
        unfold ticks; split_ifs
        · simp
        · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
      exact_mod_cast this
    change _ ≤ (tau i / √3 - tau (i + 1) / √3) * ((ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 : ℤ) * hE)
    have e : ((Wd.getD i 0 : ℕ) : ℝ) * (ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 : ℤ) / 10 ^ 12 / √3 * hE =
      ((Wd.getD i 0 : ℕ) : ℝ) / 10 ^ 12 / √3 * ((ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 : ℤ) * hE) := by ring
    rw [e, ← sub_div]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ s0.le) (by positivity)
    rw [div_le_iff₀ (by norm_num)]; linarith
  have tot := Finset.sum_le_sum cell
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div] at tot
  have hs : (Hs R g0 g1 : ℝ) ≤ ∑ i ∈ Finset.range 240, ((Wd.getD i 0 : ℕ) : ℝ) * (ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 : ℤ) := by
    unfold Hs; rw [go_le]; push_cast
    have l : Wd.length = 240 := by decide +kernel
    simp only [zero_add]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk) ((min_le_left _ _).trans l.le))) fun i _ _ => ?_
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    have : 0 ≤ ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 := by
      unfold ticks; split_ifs
      · simp
      · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast this
  have S0 : 0 ≤ ∑ i ∈ Finset.range 240, ((Wd.getD i 0 : ℕ) : ℝ) * (ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 : ℤ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (tn i)
  generalize ∑ i ∈ Finset.range 240, ((Wd.getD i 0 : ℕ) : ℝ) * (ticks g0 g1 i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2 : ℤ) = S at *
  have d1 := dis 1; have d2 := dis (-1)
  have up := two_up (β := β) (s := s) (cos_nonneg_of_mem_Icc ⟨by linarith, b2⟩) (sin_nonneg_of_nonneg_of_le_pi b0 (by linarith))
  generalize dir.real (Mark s ∩ {p | Cand p (at' (ax 1) (ax 2) β)}) = Q at *
  have k : S / 10 ^ 12 / √3 * hE ≤ π * (2 * Q) := by
    refine tot.trans ?_
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hπ.le
  have k : S / 10 ^ 12 / √3 ≤ 1920 * Q := by
    have e : S / 10 ^ 12 / √3 * hE = π * (S / 10 ^ 12 / √3 / 960) := by unfold hE; ring
    rw [e] at k
    have := le_of_mul_le_mul_left k hπ
    linarith
  have r : (0.57735:ℝ) ≤ 1 / √3 := by
    rw [le_div_iff₀ s0]
    have : √3 ≤ 1.7320509 := by rw [sqrt_le_left (by norm_num)]; norm_num
    linarith
  have k2 := mul_le_mul_of_nonneg_left r (show 0 ≤ S / 10 ^ 12 by positivity)
  rw [mul_one_div] at k2
  have h3 : (Hs R g0 g1 : ℝ) * (12028 / 10 ^ 12) ≤ S * (12028 / 10 ^ 12) := mul_le_mul_of_nonneg_right hs (by norm_num)
  norm_num at k2 k h3 ⊢
  linarith

end ExcludedRows
