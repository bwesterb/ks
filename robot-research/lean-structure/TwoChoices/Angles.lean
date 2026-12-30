import TwoChoices.Estimate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The function `turn x = arcsin √x`

Concave on [0, 1/2]; for numbers `≥ 0` with sum at most 1 the sum of `turn` is largest for equal numbers
(math-model 009, "Averaging the negative steps").
-/

open Real

namespace TwoChoices

theorem turn_zero : turn 0 = 0 := by simp [turn]

theorem turn_nonneg (x : ℝ) : 0 ≤ turn x := arcsin_nonneg.2 (sqrt_nonneg _)

theorem turn_mono {x y : ℝ} (h : x ≤ y) : turn x ≤ turn y := monotone_arcsin (sqrt_le_sqrt h)

theorem sin_turn {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : sin (turn x) ^ 2 = x := by
  rw [turn, sin_arcsin (by linarith [sqrt_nonneg x]) (sqrt_le_one.2 h1), sq_sqrt h0]

theorem le_turn {x θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (h : sin θ ^ 2 ≤ x) : θ ≤ turn x := by
  have h2 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have : arcsin (sin θ) ≤ turn x := monotone_arcsin (le_sqrt_of_sq_le h)
  rwa [arcsin_sin (by linarith [pi_pos]) h1] at this

theorem turn_le {x θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (h : x ≤ sin θ ^ 2) : turn x ≤ θ := by
  have h2 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have : turn x ≤ arcsin (sin θ) := monotone_arcsin (sqrt_le_iff.2 ⟨h2, h⟩)
  rwa [arcsin_sin (by linarith [pi_pos]) h1] at this

theorem turn_le_quarter {x : ℝ} (h : x ≤ 1 / 2) : turn x ≤ π / 4 := by
  refine turn_le (by positivity) (by linarith [pi_pos]) ?_
  rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]; linarith

theorem sqrt_le_turn {x : ℝ} (h1 : x ≤ 1) : √x ≤ turn x := by
  have h2 := sqrt_le_one.2 h1
  refine le_arcsin_iff_sin_le' ⟨by linarith [sqrt_nonneg x, pi_pos], by linarith [pi_gt_three]⟩ |>.2 ?_
  exact sin_le (sqrt_nonneg x)

/-- `arcsin √x` is concave on [0, 1/2]. -/
theorem turn_concave : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) turn := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have tx := turn_nonneg x
  have ty := turn_nonneg y
  have qx := turn_le_quarter hx.2
  have qy := turn_le_quarter hy.2
  have hq : a * turn x + b * turn y ≤ π / 4 := by
    calc _ ≤ a * (π / 4) + b * (π / 4) := by gcongr
      _ = _ := by rw [← add_mul, hab, one_mul]
  refine le_turn (by positivity) (by linarith [pi_pos]) ?_
  have hc := strictConcaveOn_cos_Icc.concaveOn.2 (x := 2 * turn x) (y := 2 * turn y)
    ⟨by linarith [pi_pos], by linarith⟩ ⟨by linarith [pi_pos], by linarith⟩ ha hb hab
  simp only [smul_eq_mul] at hc
  have e1 : cos (2 * turn x) = 1 - 2 * x := by
    rw [cos_two_mul, cos_sq', sin_turn hx.1 (by linarith [hx.2])]; ring
  have e2 : cos (2 * turn y) = 1 - 2 * y := by
    rw [cos_two_mul, cos_sq', sin_turn hy.1 (by linarith [hy.2])]; ring
  have e3 : a * (2 * turn x) + b * (2 * turn y) = 2 * (a * turn x + b * turn y) := by ring
  rw [e1, e2, e3, cos_two_mul, cos_sq'] at hc
  nlinarith

/-- `n turn(S/n)` increases with `n`. -/
theorem turn_count {S : ℝ} (h0 : 0 ≤ S) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) (h : S / n ≤ 1 / 2) :
    n * turn (S / n) ≤ m * turn (S / m) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hm' : (0 : ℝ) < m := by linarith
  have := turn_concave.2 (x := S / n) (y := 0) ⟨by positivity, h⟩ ⟨le_rfl, by norm_num⟩
    (show 0 ≤ (n : ℝ) / m by positivity) (show 0 ≤ 1 - (n : ℝ) / m by
      rw [sub_nonneg, div_le_one hm']; exact hnm') (by ring)
  have e : (n : ℝ) / m * (S / n) = S / m := by field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, turn_zero, e] at this
  calc (n : ℝ) * turn (S / n) = m * (n / m * turn (S / n)) := by field_simp
    _ ≤ _ := by gcongr

/-- Jensen's inequality for numbers up to 1/2. -/
theorem sum_turn_small {κ : Type*} (s : Finset κ) (e : κ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ e i)
    (h1 : ∀ i ∈ s, e i ≤ 1 / 2) {m : ℕ} (hm : s.card ≤ m) :
    ∑ i ∈ s, turn (e i) ≤ m * turn ((∑ i ∈ s, e i) / m) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [turn_zero]
  have hc : 0 < s.card := Finset.card_pos.2 hs
  have hc' : (0 : ℝ) < s.card := by exact_mod_cast hc
  have hS := Finset.sum_nonneg h0
  have hle : (∑ i ∈ s, e i) / s.card ≤ 1 / 2 := by
    rw [div_le_iff₀ hc', mul_comm, ← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ h1
  refine le_trans ?_ (turn_count hS hc hm hle)
  have := turn_concave.le_map_sum (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := e)
    (fun _ _ => by positivity) (by simp [hc'.ne']) (fun i hi => ⟨h0 i hi, h1 i hi⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum] at this
  rw [inv_mul_le_iff₀ hc', inv_mul_eq_div] at this
  exact this

/-- Two numbers with sum at most 1. -/
theorem turn_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) :
    turn x + turn y ≤ 2 * turn ((x + y) / 2) := by
  have sx := sin_turn hx (by linarith)
  have sy := sin_turn hy (by linarith)
  have tx := turn_nonneg x
  have ty := turn_nonneg y
  have qx : turn x ≤ π / 2 := arcsin_le_pi_div_two _
  have qy : turn y ≤ π / 2 := arcsin_le_pi_div_two _
  have e : cos (turn x + turn y) * cos (turn x - turn y) = 1 - x - y := by
    rw [cos_add, cos_sub]
    have a := cos_sq' (turn x)
    have b := cos_sq' (turn y)
    rw [sx] at a; rw [sy] at b
    calc _ = cos (turn x) ^ 2 * cos (turn y) ^ 2 - sin (turn x) ^ 2 * sin (turn y) ^ 2 := by ring
      _ = _ := by rw [a, b, sx, sy]; ring
  have hd : 0 ≤ cos (turn x - turn y) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc : 0 ≤ cos (turn x + turn y) := by
    by_contra! hneg
    have h1 : 1 - x - y ≤ 0 := by rw [← e]; exact mul_nonpos_of_nonpos_of_nonneg hneg.le hd
    have h2 : cos (turn x + turn y) * cos (turn x - turn y) = 0 := by rw [e]; linarith
    have h3 : cos (turn x - turn y) = 0 := (mul_eq_zero.1 h2).resolve_left hneg.ne
    have h4 : turn x + turn y ≤ π / 2 := by
      by_contra! h4
      have : 0 < cos (turn x - turn y) := by
        apply cos_pos_of_mem_Ioo
        constructor
        · by_contra! h5
          have h6 : turn x = 0 := by linarith
          have h7 : turn y = π / 2 := by linarith
          linarith
        · by_contra! h5
          have h6 : turn y = 0 := by linarith
          have h7 : turn x = π / 2 := by linarith
          linarith
      linarith
    exact absurd (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h4⟩) (not_le.2 hneg)
  have : (turn x + turn y) / 2 ≤ turn ((x + y) / 2) := by
    refine le_turn (by positivity) (by linarith) ?_
    have h1 : cos (2 * ((turn x + turn y) / 2)) = cos (turn x + turn y) := by congr 1; ring
    rw [cos_two_mul, cos_sq'] at h1
    have h2 := mul_le_of_le_one_right hc (cos_le_one (turn x - turn y))
    rw [e] at h2
    linarith
  linarith

/-- **Averaging** (math-model 009): at most `m ≥ 2` numbers `≥ 0` with sum at most 1. -/
theorem sum_turn_le {κ : Type*} (s : Finset κ) (e : κ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ e i)
    (h1 : ∑ i ∈ s, e i ≤ 1) {m : ℕ} (hm : s.card ≤ m) (hm2 : 2 ≤ m) :
    ∑ i ∈ s, turn (e i) ≤ m * turn ((∑ i ∈ s, e i) / m) := by
  classical
  by_cases h : ∀ i ∈ s, e i ≤ 1 / 2
  · exact sum_turn_small s e h0 h hm
  push Not at h
  obtain ⟨j, hj, hj2⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set S := ∑ i ∈ s, e i with hS
  have h0' : ∀ i ∈ s.erase j, 0 ≤ e i := fun i hi => h0 i (Finset.mem_of_mem_erase hi)
  have hsplit : e j + ∑ i ∈ s.erase j, e i = S := Finset.add_sum_erase _ _ hj
  set R := ∑ i ∈ s.erase j, e i with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg h0'
  have h2 : ∑ i ∈ s.erase j, turn (e i) ≤ ((n + 1 : ℕ) : ℝ) * turn (R / ((n + 1 : ℕ) : ℝ)) := by
    refine sum_turn_small _ e h0' (fun i hi => ?_) (by rw [Finset.card_erase_of_mem hj]; omega)
    have := Finset.single_le_sum h0' hi
    linarith
  rw [← Finset.add_sum_erase _ _ hj]
  set r := R / ((n + 1 : ℕ) : ℝ) with hr
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := by positivity
  have hrR : ((n : ℝ) + 1) * r = R := by rw [hr]; push_cast; field_simp
  have hrR' : r ≤ R := by nlinarith
  have h3 := turn_pair (x := e j) (y := r) (by linarith) hr0 (by linarith)
  have h4 := turn_concave.2 (x := (e j + r) / 2) (y := r) ⟨by linarith, by linarith⟩ ⟨hr0, by linarith⟩
    (show 0 ≤ 2 / ((n : ℝ) + 2) by positivity) (show 0 ≤ (n : ℝ) / (n + 2) by positivity) (by field_simp; ring)
  have e1 : 2 / ((n : ℝ) + 2) * ((e j + r) / 2) + n / (n + 2) * r = S / (n + 2) := by
    field_simp; linarith
  simp only [smul_eq_mul, e1] at h4
  push_cast at h2 ⊢
  have h5 : ((n : ℝ) + 2) * (2 / (n + 2) * turn ((e j + r) / 2) + n / (n + 2) * turn r)
      = 2 * turn ((e j + r) / 2) + n * turn r := by field_simp
  have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ n + 2 by positivity)
  rw [h5] at h6
  linarith

theorem list_turn_le (l : List ℝ) (h0 : ∀ y ∈ l, 0 ≤ y) (h1 : l.sum ≤ 1) {m : ℕ} (hm : l.length ≤ m)
    (hm2 : 2 ≤ m) : (l.map turn).sum ≤ m * turn (l.sum / m) := by
  have e : l.sum = ∑ i : Fin l.length, l[i.1] := (Fin.sum_univ_getElem l).symm
  have := sum_turn_le Finset.univ (fun i : Fin l.length => l[i.1]) (fun i _ => h0 _ (List.getElem_mem _))
    (by rw [← e]; exact h1) (m := m) (by simpa using hm) hm2
  rw [← e] at this
  rwa [← Fin.sum_univ_fun_getElem l turn]

end TwoChoices
