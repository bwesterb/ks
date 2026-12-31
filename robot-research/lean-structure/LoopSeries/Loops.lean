import LoopSeries.Component

/-!
# Subgraphs of nonzero and of negative weight; the loops through a ray of a critical family
-/

open Finset

namespace LoopSeries

variable {V ι : Type} [Fintype V] [Fintype ι]

theorem siteFactor_values : siteFactor 0 = 1 ∧ siteFactor 1 = 0 ∧ siteFactor 2 = -1 ∧ siteFactor 3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [siteFactor]

/-- With `w = q/(1-q)` the factors of a ray are `1, 0, w, w (1 - w)` for the degrees 0 to 3. -/
theorem rayFactor_values {q : ℝ} (hq : q ≠ 1) :
    rayFactor q 0 = 1 ∧ rayFactor q 1 = 0 ∧ rayFactor q 2 = q / (1 - q) ∧ rayFactor q 3 = q / (1 - q) * (1 - q / (1 - q)) := by
  have : 1 - q ≠ 0 := sub_ne_zero.2 hq.symm
  refine ⟨rayFactor_zero q, ?_, ?_, ?_⟩ <;> unfold rayFactor <;> field_simp <;> ring

theorem siteFactor_neg_iff (d : ℕ) : siteFactor d < 0 ↔ Even d ∧ d ≠ 0 := by
  unfold siteFactor
  rcases Nat.even_or_odd d with h | h
  · rw [h.neg_one_pow, one_mul]
    constructor
    · intro h1; exact ⟨h, fun e => by simp [e] at h1; linarith⟩
    · rintro ⟨-, h0⟩
      have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by obtain ⟨k, rfl⟩ := h; omega)
      linarith
  · rw [h.neg_one_pow]
    have : (1 : ℝ) ≤ d := by exact_mod_cast h.pos
    exact ⟨fun h1 => by linarith, fun h1 => absurd h1.1 (Nat.not_even_iff_odd.2 h)⟩

theorem rayFactor_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) (d : ℕ) : 0 ≤ rayFactor q d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [rayFactor_zero]; norm_num
  have hq : 0 < 1 - q := by linarith
  have w0 : 0 ≤ q / (1 - q) := by positivity
  have w1 : q / (1 - q) ≤ 1 := by rw [div_le_one hq]; linarith
  have h : |(-(q / (1 - q))) ^ d| ≤ q / (1 - q) := by
    rw [abs_pow, abs_neg, abs_of_nonneg w0]; exact pow_le_of_le_one w0 w1 hd.ne'
  have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h) hq.le
  have e : (1 - q) * (q / (1 - q)) = q := by field_simp
  unfold rayFactor; nlinarith

theorem rayFactor_half {d : ℕ} (h : rayFactor (1 / 2) d ≠ 0) : Even d := by
  by_contra hd
  rw [Nat.not_even_iff_odd] at hd
  apply h
  unfold rayFactor
  norm_num [hd.neg_one_pow]

theorem noLeaf_of_weight {p : V → ℝ} (h1 : ∀ x, p x ≠ 1) {L : V → Finset ι} (h : weight p L ≠ 0) : NoLeaf L := by
  refine ⟨fun x hx => ?_, fun F hF => ?_⟩
  · exact prod_ne_zero_iff.1 (right_ne_zero_of_mul h) x (mem_univ x) (by rw [hx]; exact (rayFactor_values (h1 x)).2.1)
  · exact prod_ne_zero_iff.1 (left_ne_zero_of_mul h) F (mem_univ F) (by rw [hF]; exact siteFactor_values.2.1)

theorem even_of_weight {p : V → ℝ} {L : V → Finset ι} (h : weight p L ≠ 0) {x : V} (hx : p x = 1 / 2) : Even (L x).card := by
  have := prod_ne_zero_iff.1 (right_ne_zero_of_mul h) x (mem_univ x)
  rw [hx] at this
  exact rayFactor_half this

theorem odd_of_prod_neg {α : Type} (s : Finset α) (f : α → ℝ) (h : ∏ i ∈ s, f i < 0) : Odd {i ∈ s | f i < 0}.card := by
  have e : ∏ i ∈ s, f i = (-1) ^ {i ∈ s | f i < 0}.card * ∏ i ∈ s, |f i| := by
    rw [← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [abs_of_neg hi]; ring
    · rw [abs_of_nonneg (not_lt.1 hi)]; ring
  by_contra ho
  rw [Nat.not_odd_iff_even] at ho
  rw [e, ho.neg_one_pow, one_mul] at h
  exact absurd h (not_lt.2 (prod_nonneg fun i _ => abs_nonneg _))

open Classical in
/-- **A negative weight needs an odd number of sites of even degree** (not 0), if all `p ≤ 1/2`. -/
theorem odd_even_sites {p : V → ℝ} (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1 / 2) {L : V → Finset ι} (h : weight p L < 0) :
    Odd ({F | Even (siteDegree L F) ∧ siteDegree L F ≠ 0} : Finset ι).card := by
  have hr : 0 ≤ ∏ x, rayFactor (p x) (L x).card := prod_nonneg fun x _ => rayFactor_nonneg (h0 x) (h1 x) _
  have hs : ∏ F, siteFactor (siteDegree L F) < 0 := by
    by_contra hn; exact absurd h (not_lt.2 (mul_nonneg (not_lt.1 hn) hr))
  have := odd_of_prod_neg univ _ hs
  simpa only [siteFactor_neg_iff] using this

open Classical in
/-- The same if every site has at most three rays: an odd number of sites of degree two. -/
theorem odd_sites_two {M : Family V ι} (h3 : ∀ F, (M.rays F).card ≤ 3) {p : V → ℝ} (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1 / 2)
    {S : Finset ι} {U : Finset V} {L : V → Finset ι} (hL : L ∈ subgraphs M S U) (h : weight p L < 0) :
    Odd ({F | siteDegree L F = 2} : Finset ι).card := by
  convert odd_even_sites h0 h1 h using 4 with F
  have : siteDegree L F ≤ 3 := by
    refine le_trans (card_le_card fun x hx => ?_) (h3 F)
    exact ((mem_subgraphs.1 hL x).2 F (mem_filter.1 hx).2).2
  constructor
  · intro e; rw [e]; exact ⟨by decide, by decide⟩
  · rintro ⟨⟨k, hk⟩, h0⟩; omega

/-- If the subgraphs with the property `P` at `x` have a negative sum, one of their components at `x` has negative weight. -/
theorem exists_negative {M : Family V ι} {p : V → ℝ} (h : M.Admissible p) (U : Finset V) (h0 : ∀ x ∈ U, p x ≠ 0) (h1 : ∀ x ∈ U, p x ≠ 1)
    (x : V) (P : Finset ι → Prop) (hP : ¬P ∅) (S : Finset (V → Finset ι)) (hS : ∀ L, L ∈ S ↔ L ∈ subgraphs M univ U ∧ P (L x)) (hs : ∑ L ∈ S, weight p L < 0) :
    ∃ C ∈ subgraphs M univ U, ConnectedThrough C x ∧ P (C x) ∧ weight p C < 0 := by
  classical
  have e := sum_by_comp M p U h0 h1 x P hP
  rw [← sum_congr (show S = _ by ext L; rw [hS, mem_filter]) fun _ _ => rfl] at e
  have hs' := lt_of_eq_of_lt e.symm hs
  obtain ⟨C, hC, hn⟩ := exists_lt_of_sum_lt (lt_of_lt_of_eq hs' sum_const_zero.symm)
  rw [mem_filter] at hC
  obtain ⟨hC, hx, hPC⟩ := hC
  refine ⟨C, hC, hx, hPC, ?_⟩
  by_contra hw
  exact absurd hn (not_lt.2 (mul_nonneg (not_lt.1 hw) (Z_nonneg h _ _)))

open Classical in
/-- **083 (4)**: `Z(U)` is `Z(U - x)` plus the sum over the connected subgraphs through `x` of their weight times `Z_L`. -/
theorem separate (M : Family V ι) (p : V → ℝ) (U : Finset V) (h0 : ∀ x ∈ U, p x ≠ 0) (h1 : ∀ x ∈ U, p x ≠ 1) (x : V) :
    Z M p univ U = Z M p univ (U.erase x)
      + ∑ C ∈ subgraphs M univ U with ConnectedThrough C x, weight p C * Z M p (freeSites C) {y ∈ U | y ∈ freeRays C} := by
  rw [exact_formula M p _ U h0 h1, exact_formula M p _ _ (fun y hy => h0 y (mem_of_mem_erase hy)) fun y hy => h1 y (mem_of_mem_erase hy),
    ← sum_filter_add_sum_filter_not (subgraphs M univ U) (fun L => L x = ∅)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext L
    simp only [mem_filter, mem_subgraphs]
    constructor
    · rintro ⟨h, e⟩ y
      refine ⟨fun hy => ?_, (h y).2⟩
      by_cases hyx : y = x
      · rw [hyx, e]
      · exact (h y).1 fun hU => hy (mem_erase.2 ⟨hyx, hU⟩)
    · intro h
      exact ⟨fun y => ⟨fun hy => (h y).1 fun h' => hy (mem_of_mem_erase h'), (h y).2⟩, (h x).1 (notMem_erase x U)⟩
  · refine (sum_congr (by ext L; simp only [mem_filter]) fun _ _ => rfl).trans
      ((sum_by_comp M p U h0 h1 x (fun J => ¬J = ∅) (by simp)).trans ?_)
    refine sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.2.1⟩⟩

/-- **083, section 3: every ray of a critical family lies in a connected loop of negative weight.** -/
theorem negative_loop {M : Family V ι} {p : V → ℝ} (h : M.Admissible p) (h0 : ∀ v, 0 < p v) (hM : M.Critical) (x : V) :
    ∃ L ∈ subgraphs M univ univ, ConnectedThrough L x ∧ NoLeaf L ∧ weight p L < 0 := by
  classical
  have e := separate M p univ (fun v _ => (h0 v).ne') (fun v _ => (h.lt_one v).ne) x
  obtain ⟨c, hc⟩ := hM.2 x
  have hp := Z_pos_of_without h h0 hc univ (notMem_erase x univ)
  rw [(Z_eq_zero_iff h h0).2 hM.1] at e
  obtain ⟨L, hL, hn⟩ := exists_lt_of_sum_lt (s := {C ∈ subgraphs M univ univ | ConnectedThrough C x})
    (f := fun C => weight p C * Z M p (freeSites C) {y ∈ univ | y ∈ freeRays C}) (g := fun _ => 0) (by rw [sum_const_zero]; linarith)
  obtain ⟨hL, hx⟩ := mem_filter.1 hL
  have hw : weight p L < 0 := by
    by_contra hw; exact absurd hn (not_lt.2 (mul_nonneg (not_lt.1 hw) (Z_nonneg h _ _)))
  exact ⟨L, hL, hx, noLeaf_of_weight (fun v => (h.lt_one v).ne) hw.ne, hw⟩

end LoopSeries
