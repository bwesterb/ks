import CapCircles.Circle

/-!
# A checker in whole numbers for `H(x) ≥ a x - b`, proved sound

The rays with cosine `c` between 0 and 1 are cut into cells at the points `node m = 2mN/(N² + m²)`,
`N = 2^17`, `m = 0, …, N`.  A cell is a pair (end of the cell, packed azimuths): 18 bits for each
circle, the azimuth in units of `2^-16` radian.
-/

open scoped Real

namespace CapCircles

/-- The square of the unit of angle, `(2^16)²`. -/
def U : ℤ := 4294967296

/-- `14! U^7 = 14! · 2^224`: the common denominator of the Taylor sum. -/
def X : ℤ := 87178291200 * U ^ 7

/-- `X` times the Taylor sum of degree 14 of the cosine at `A / 2^16`, with `z = A²`. -/
def cosNum (z : ℤ) : ℤ :=
  ((((((182 * U - z) * z - 24024 * U ^ 2) * z + 2162160 * U ^ 3) * z - 121080960 * U ^ 4) * z
    + 3632428800 * U ^ 5) * z - 43589145600 * U ^ 6) * z + X

/-- From the ray with cosine `node m`, circle `h` is reached up to the azimuth `A / 2^16`. -/
def okArc (m h A : ℕ) : Bool :=
  A == 0 || (decide (A ≤ 205887) && decide (
    (70710679 : ℤ) * ((8192 ^ 2 + (h : ℤ) ^ 2) * ((2 ^ 17) ^ 2 + (m : ℤ) ^ 2)) *
        X ≤
      10 ^ 8 * (2 * m * 2 ^ 17 * (8192 ^ 2 - (h : ℤ) ^ 2) * X +
        ((2 ^ 17) ^ 2 - (m : ℤ) ^ 2) * (2 * 8192 * h) * cosNum ((A : ℤ) ^ 2))))

/-- All circles of a cell. -/
def okArcs (m : ℕ) : Law → ℕ → Bool
  | [], _ => true
  | r :: L, P => okArc m r.1 (P % 2 ^ 18) && okArcs m L (P / 2 ^ 18)

/-- Weighted sum of the azimuths of a cell. -/
def arcSum : Law → ℕ → ℕ
  | [], _ => 0
  | r :: L, P => r.2 * (P % 2 ^ 18) + arcSum L (P / 2 ^ 18)

/-- The comparison with `a x - b` at the end `m` of the cell; `π < 3.141593`. -/
def okEnd (L : Law) (a b m P : ℕ) : Bool :=
  decide ((2 ^ 16 * L.total * 3141593 : ℤ) *
      (a * (2 * m * 2 ^ 17) ^ 2 - b * ((2 ^ 17) ^ 2 + (m : ℤ) ^ 2) ^ 2) ≤
    arcSum L P * 10 ^ 11 * ((2 ^ 17) ^ 2 + (m : ℤ) ^ 2) ^ 2)

/-- The cells from `m` to the end `2^17`. -/
def okCells (L : Law) (a b : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | m, [] => m == 2 ^ 17
  | m, q :: l => decide (m < 2 ^ 17) && okArcs m L q.2 && okEnd L a b q.1 q.2 && okCells L a b q.1 l

/-- Every circle is less than 45 degrees from the pole (and not the pole); the weights are not all 0. -/
def okLaw (L : Law) : Bool :=
  L.all (fun r => decide (0 < r.1) &&
    decide (70710679 * (8192 ^ 2 + (r.1 : ℤ) ^ 2) < 10 ^ 8 * (8192 ^ 2 - (r.1 : ℤ) ^ 2))) &&
  decide (0 < L.total)

/-! ### Soundness -/

theorem U_eq : (U : ℝ) = (2 ^ 16) ^ 2 := by unfold U; norm_num

theorem X_pos : (0 : ℝ) < X := by
  have : (0 : ℝ) < U := by rw [U_eq]; positivity
  unfold X; push_cast; positivity

theorem cosNum_le (A : ℕ) : (cosNum ((A : ℤ) ^ 2) : ℝ) / X ≤ Real.cos ((A : ℝ) / 2 ^ 16) := by
  refine le_trans (le_of_eq ?_) (cos_ge _ (by positivity))
  unfold cosNum X
  push_cast
  rw [U_eq]
  have : (2 : ℝ) ^ 16 ≠ 0 := by positivity
  generalize (2 : ℝ) ^ 16 = y at *
  field_simp
  ring

/-- The node `m`. -/
noncomputable def node (m : ℕ) : ℝ := 2 * m * 2 ^ 17 / ((2 ^ 17) ^ 2 + (m : ℝ) ^ 2)

theorem lat_sq (h : ℕ) : latCos h ^ 2 + latSin h ^ 2 = 1 := by
  unfold latCos latSin
  have : (8192 ^ 2 + (h : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp
  ring

theorem okArc_sound {m h A : ℕ} (hm : m < 2 ^ 17) (hh : 0 < h) (hC : (70710679 / 10 ^ 8 : ℝ) < latCos h)
    (hok : okArc m h A = true) {c : ℝ} (hc : node m ≤ c) (hc1 : c ≤ 1) :
    (A : ℝ) / 2 ^ 16 / π ≤ share (latCos h) (latSin h) c := by
  unfold okArc at hok
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with rfl | ⟨hA, hok⟩
  · simpa using share_nonneg _ _ _
  have hm' : (m : ℝ) < 2 ^ 17 := by exact_mod_cast hm
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have d1 : (0 : ℝ) < 8192 ^ 2 + (h : ℝ) ^ 2 := by positivity
  have d2 : (0 : ℝ) < (2 ^ 17) ^ 2 + (m : ℝ) ^ 2 := by positivity
  have hα : (A : ℝ) / 2 ^ 16 ≤ π := by
    have h1 : (A : ℝ) ≤ 205887 := by exact_mod_cast hA
    have h2 := Real.pi_gt_d6
    rw [div_le_iff₀ (by positivity), show (2 : ℝ) ^ 16 = 65536 by norm_num]
    norm_num at h2
    linarith
  refine share_ge (ρ := 70710679 / 10 ^ 8) (p := node m)
    (q := ((2 ^ 17) ^ 2 - (m : ℝ) ^ 2) / ((2 ^ 17) ^ 2 + (m : ℝ) ^ 2)) (by norm_num) (by norm_num) hC
    (by unfold latSin; positivity) (by unfold node; positivity)
    (div_pos (by nlinarith) d2) ?_ hc hc1 (by positivity) hα (cosNum_le A) ?_
  · unfold node
    field_simp
    ring
  · have hX := X_pos
    have hr : (70710679 : ℝ) * ((8192 ^ 2 + (h : ℝ) ^ 2) * ((2 ^ 17) ^ 2 + (m : ℝ) ^ 2)) *
        X ≤
      10 ^ 8 * (2 * m * 2 ^ 17 * (8192 ^ 2 - (h : ℝ) ^ 2) * X +
        ((2 ^ 17) ^ 2 - (m : ℝ) ^ 2) * (2 * 8192 * h) * (cosNum ((A : ℤ) ^ 2) : ℝ)) := by
      have := (Int.cast_le (R := ℝ)).2 hok
      push_cast at this
      norm_num
      exact this
    generalize (cosNum ((A : ℤ) ^ 2) : ℝ) = k at hr ⊢
    have e : latCos h * node m + latSin h * (k / X) *
        (((2 ^ 17) ^ 2 - (m : ℝ) ^ 2) / ((2 ^ 17) ^ 2 + (m : ℝ) ^ 2)) =
        (2 * m * 2 ^ 17 * (8192 ^ 2 - (h : ℝ) ^ 2) * X +
        ((2 ^ 17) ^ 2 - (m : ℝ) ^ 2) * (2 * 8192 * h) * k) /
        ((8192 ^ 2 + (h : ℝ) ^ 2) * ((2 ^ 17) ^ 2 + (m : ℝ) ^ 2) * X) := by
      unfold latCos latSin node
      field_simp
    rw [e, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- What `okLaw` says of every circle. -/
def Good (L : Law) : Prop := ∀ r ∈ L, 0 < r.1 ∧ (70710679 / 10 ^ 8 : ℝ) < latCos r.1

theorem okLaw_sound {L : Law} (h : okLaw L = true) : Good L ∧ 0 < L.total := by
  unfold okLaw at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun r hr => ⟨(h.1 r hr).1, ?_⟩, h.2⟩
  have h1 := (h.1 r hr).2
  have h2 : (70710679 : ℝ) * (8192 ^ 2 + (r.1 : ℝ) ^ 2) < 10 ^ 8 * (8192 ^ 2 - (r.1 : ℝ) ^ 2) := by
    have := (Int.cast_lt (R := ℝ)).2 h1
    push_cast at this
    norm_num
    exact this
  unfold latCos
  rw [lt_div_iff₀ (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

theorem arcs_sound {m : ℕ} (hm : m < 2 ^ 17) {c : ℝ} (hc : node m ≤ c) (hc1 : c ≤ 1) :
    ∀ (L : Law) (P : ℕ), Good L → okArcs m L P = true → (arcSum L P : ℝ) / 2 ^ 16 / π ≤
      (L.map fun r => (r.2 : ℝ) * share (latCos r.1) (latSin r.1) c).sum
  | [], _, _, _ => by simp [arcSum]
  | r :: L, P, hL, h => by
    simp only [okArcs, Bool.and_eq_true] at h
    have h1 := okArc_sound hm (hL r (by simp)).1 (hL r (by simp)).2 h.1 hc hc1
    have h2 := arcs_sound hm hc hc1 L (P / 2 ^ 18) (fun s hs => hL s (by simp [hs])) h.2
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r.2)
    simp only [arcSum, List.map_cons, List.sum_cons]
    refine le_trans (le_of_eq ?_) (add_le_add h3 h2)
    push_cast
    ring

theorem near_nonneg (L : Law) (x : ℝ) : 0 ≤ L.near x := by
  refine div_nonneg (List.sum_nonneg fun y hy => ?_) (Nat.cast_nonneg _)
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy
  exact mul_nonneg (Nat.cast_nonneg _) (share_nonneg _ _ _)

theorem node_top : node (2 ^ 17) = 1 := by unfold node; norm_num

theorem cells_sound {L : Law} {a b : ℕ} (hL : Good L) (hW : 0 < L.total) :
    ∀ (l : List (ℕ × ℕ)) (m : ℕ), okCells L a b m l = true → ∀ c : ℝ, node m < c → c ≤ 1 →
      a * c ^ 2 - b ≤ 100000 * L.near (c ^ 2)
  | [], m, h, c, hc, hc1 => by
    simp only [okCells, beq_iff_eq] at h
    rw [h, node_top] at hc
    linarith
  | q :: l, m, h, c, hc, hc1 => by
    simp only [okCells, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm, h1⟩, h2⟩, h3⟩ := h
    rcases lt_or_ge (node q.1) c with h4 | h4
    · exact cells_sound hL hW l q.1 h3 c h4 hc1
    have hπ := Real.pi_pos
    have hn0 : 0 ≤ node m := by unfold node; positivity
    have hc0 : 0 ≤ c := hn0.trans hc.le
    have hW' : (0 : ℝ) < L.total := by exact_mod_cast hW
    have h5 := arcs_sound hm hc.le hc1 L q.2 hL h1
    have h6 : (arcSum L q.2 : ℝ) / 2 ^ 16 / π / L.total ≤ L.near (c ^ 2) := by
      unfold Law.near
      rw [Real.sqrt_sq hc0]
      exact div_le_div_of_nonneg_right h5 hW'.le
    rcases le_or_gt ((a : ℝ) * node q.1 ^ 2 - b) 0 with h7 | h7
    · have := near_nonneg L (c ^ 2)
      have : (a : ℝ) * c ^ 2 ≤ a * node q.1 ^ 2 :=
        mul_le_mul_of_nonneg_left (by gcongr) (Nat.cast_nonneg _)
      linarith
    have h8 : (a : ℝ) * c ^ 2 - b ≤ a * node q.1 ^ 2 - b := by
      have : (a : ℝ) * c ^ 2 ≤ a * node q.1 ^ 2 :=
        mul_le_mul_of_nonneg_left (by gcongr) (Nat.cast_nonneg _)
      linarith
    refine h8.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h6 (by norm_num)))
    unfold okEnd at h2
    rw [decide_eq_true_eq] at h2
    have h9 : (2 ^ 16 * L.total * 3141593 : ℝ) *
        (a * (2 * q.1 * 2 ^ 17) ^ 2 - b * ((2 ^ 17) ^ 2 + (q.1 : ℝ) ^ 2) ^ 2) ≤
        arcSum L q.2 * 10 ^ 11 * ((2 ^ 17) ^ 2 + (q.1 : ℝ) ^ 2) ^ 2 := by exact_mod_cast h2
    have d : (0 : ℝ) < (2 ^ 17) ^ 2 + (q.1 : ℝ) ^ 2 := by positivity
    have e : (a * (2 * q.1 * 2 ^ 17) ^ 2 - b * ((2 ^ 17) ^ 2 + (q.1 : ℝ) ^ 2) ^ 2 : ℝ) =
        (a * node q.1 ^ 2 - b) * ((2 ^ 17) ^ 2 + (q.1 : ℝ) ^ 2) ^ 2 := by
      unfold node
      field_simp
    rw [e, ← mul_assoc] at h9
    have h10 := le_of_mul_le_mul_right h9 (by positivity)
    have h11 : (a * node q.1 ^ 2 - b : ℝ) * (2 ^ 16 * L.total * π) ≤ arcSum L q.2 * 100000 := by
      have := mul_le_mul_of_nonneg_left Real.pi_lt_d6.le
        (show (0 : ℝ) ≤ (a * node q.1 ^ 2 - b) * (2 ^ 16 * L.total) by positivity)
      linarith
    have e2 : 100000 * ((arcSum L q.2 : ℝ) / 2 ^ 16 / π / L.total) =
        arcSum L q.2 * 100000 / (2 ^ 16 * L.total * π) := by field_simp
    rw [e2, le_div_iff₀ (by positivity)]
    exact h11

/-- **The checker is sound.** -/
theorem check_sound {L : Law} {a b : ℕ} {l : List (ℕ × ℕ)} (hL : okLaw L = true)
    (h : okCells L a b 0 l = true) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    a * x - b ≤ 100000 * L.near x := by
  obtain ⟨hg, hW⟩ := okLaw_sound hL
  rcases h0.eq_or_lt with rfl | h2
  · have := near_nonneg L 0
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  · have := cells_sound hg hW l 0 h √x (by simpa [node] using h2) (Real.sqrt_le_one.2 h1)
    rwa [Real.sq_sqrt h0] at this

end CapCircles
