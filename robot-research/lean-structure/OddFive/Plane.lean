import OddFive.Geometry
import OneFullTriple.Numbers

/-! Section 2 (the table) and section 3: who must use all external pairs.  Then the theorem in the plane. -/

open scoped InnerProductSpace
open Real OneFullTriple AngularRecords

set_option linter.unusedSectionVars false

namespace OddFive

variable {A X : Finset ℂ} {B C U E W V r R Y Z P Q : ℂ} {θ : ℝ} {n : ℕ} {f : ℕ → ℂ}

theorem bound_three : bound 3 < 0.201 := bound_lt_of (t := 3.14 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem bound_four : bound 4 < 0.258 := bound_lt_of (t := 3.14 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### The table of section 2 -/

theorem angle_gt {M m x : ℝ} (M0 : 0 < M) (t0 : 0 ≤ θ) (h : M * cos θ ≤ -1) (hM : M ≤ m) (hx : 1.5708 ≤ x) (hc : m * (x - 1.5707) < 1) : x < θ := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  by_contra hh
  have hh := not_lt.1 hh
  have c : -(x - 1.5707) ≤ cos θ := by
    rcases le_total θ (π / 2) with h' | h'
    · linarith [cos_nonneg_of_mem_Icc ⟨by linarith, h'⟩]
    · have : cos θ = -sin (θ - π / 2) := by rw [← sin_neg, ← cos_pi_div_two_sub]; congr 1; ring
      rw [this]
      linarith [sin_le (show 0 ≤ θ - π / 2 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left c M0.le, mul_le_mul_of_nonneg_right hM (show 0 ≤ x - 1.5707 by linarith)]

/-- `|Y|/|R| ≤ cos(σ/k)^k` for `σ ≤ θ`, with the text's upper bound for the cosine. -/
theorem quot_le {k : ℕ} {σ : ℝ} (hR : 0 < ‖R‖) (hY : 0 < ‖Y‖) (T : Turns k θ (‖Y‖ / ‖R‖)) (k0 : 0 < k) (s0 : 0 < σ) (hs : σ ≤ θ) (s1 : σ / k ≤ 1) :
    ‖Y‖ ≤ (1 - (σ / k) ^ 2 / 2 + (σ / k) ^ 4 / 24) ^ k * ‖R‖ := by
  have kr : (0 : ℝ) < k := by exact_mod_cast k0
  obtain ⟨-, h1, h2⟩ := (T.mono le_rfl hs le_rfl).fits (M := ‖R‖ / ‖Y‖) s0 (by positivity) (le_of_eq (by field_simp))
  have c0 : 0 ≤ cos (σ / k) := cos_nonneg_of_mem_Icc ⟨by linarith [div_pos s0 kr, pi_pos], h1.le⟩
  have := pow_le_pow_left₀ c0 (cos_le_poly (div_pos s0 kr).le s1) k
  rw [div_mul_eq_mul_div, one_le_div hY] at h2
  nlinarith

/-- **First row of the table.** -/
theorem row_five (hi : ⟪R, Y⟫_ℝ ≤ -1) (t0 : 0 ≤ θ) (e : ⟪R, Y⟫_ℝ = ‖R‖ * ‖Y‖ * cos θ) (T : Turns 5 θ (‖Y‖ / ‖R‖)) (h1 : ‖R‖ ≤ 1.696) (h2 : 1.132 ≤ ‖Y‖)
    (h3 : ‖Y‖ ≤ 1.8) : False := by
  have hY : 0 < ‖Y‖ := by linarith
  have hR : 0 < ‖R‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, zero_mul, zero_mul] at e; linarith
  rw [e] at hi
  have a := angle_gt (x := 1.8) (m := 1.696 * 1.8) (by positivity) t0 hi (mul_le_mul h1 h3 hY.le (by norm_num)) (by norm_num) (by norm_num)
  have b := quot_le hR hY T (by norm_num) (by norm_num) a.le (by norm_num)
  norm_num at b
  have c := angle_gt (x := 2) (m := 0.75 * 1.696 ^ 2) (by positivity) t0 hi (by nlinarith) (by norm_num) (by norm_num)
  have d := quot_le hR hY T (by norm_num) (by norm_num) c.le (by norm_num)
  norm_num at d
  linarith

/-- **Second row of the table.** -/
theorem row_four (hi : ⟪R, Y⟫_ℝ ≤ -1) (t0 : 0 ≤ θ) (e : ⟪R, Y⟫_ℝ = ‖R‖ * ‖Y‖ * cos θ) (T : Turns 4 θ (‖Y‖ / ‖R‖)) (h1 : ‖R‖ ≤ 1.976) (h2 : 1.204 ≤ ‖Y‖)
    (h3 : ‖Y‖ ≤ 1.8) : False := by
  have hY : 0 < ‖Y‖ := by linarith
  have hR : 0 < ‖R‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, zero_mul, zero_mul] at e; linarith
  rw [e] at hi
  have a := angle_gt (x := 1.84) (m := 1.976 * 1.8) (by positivity) t0 hi (mul_le_mul h1 h3 hY.le (by norm_num)) (by norm_num) (by norm_num)
  have b := quot_le hR hY T (by norm_num) (by norm_num) a.le (by norm_num)
  norm_num at b
  have c := angle_gt (x := 1.96) (m := 0.65 * 1.976 ^ 2) (by positivity) t0 hi (by nlinarith) (by norm_num) (by norm_num)
  have d := quot_le hR hY T (by norm_num) (by norm_num) c.le (by norm_num)
  norm_num at d
  linarith

theorem norm_le_of {a c : ℝ} (a0 : 0 < a) (hc : 0 ≤ c) (h : a ≤ overlap Y) (k : a⁻¹ - 1 ≤ c ^ 2) : ‖Y‖ ≤ c := by
  refine le_of_sq_le_sq ?_ hc
  rw [sq_eq]
  linarith [inv_anti₀ a0 h]

theorem le_norm_of {a c : ℝ} (h : overlap Y ≤ a) (k : c ^ 2 ≤ a⁻¹ - 1) : c ≤ ‖Y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_eq]
  linarith [inv_anti₀ (overlap_pos Y) h]

/-! ### The first of `B`, `C` on a path -/

open Classical in
theorem first_of (h : Path (insert B (insert C X)) r n f) :
    Path X r n f ∨ ∃ Z, (Z = B ∨ Z = C) ∧ ∃ m, 0 < m ∧ Path (insert Z X) r m f ∧ f m = Z := by
  by_cases ex : ∃ k, 0 < k ∧ k ≤ n ∧ (f k = B ∨ f k = C)
  · right
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec ex
    have mn := fun k (hk : k < Nat.find ex) => Nat.find_min ex hk
    refine ⟨f (Nat.find ex), h3, Nat.find ex, h1, (h.take h2).sub fun k k0 hk => ?_, rfl⟩
    rcases hk.lt_or_eq with lt | e
    · have := mn k lt
      have m := h.mem k k0 (by omega)
      simp only [Finset.mem_insert] at m ⊢
      push Not at this
      have := this k0 (by omega)
      tauto
    · rw [← e]; exact Finset.mem_insert_self _ _
  · left
    refine h.sub fun k k0 hk => ?_
    push Not at ex
    have := ex k k0 hk
    have m := h.mem k k0 hk
    simp only [Finset.mem_insert] at m
    tauto

open Classical in
/-- **Starting at `U`**: both `B` and `C` are in conflict with the root.  Either one of them is reached, by a path that has no other of the two before, or the external pairs alone prevent `U`. -/
theorem start_U (hA : Long (insert B (insert C X))) (h : Blocks (insert B (insert C X)) r) :
    Blocks X r ∨ ∃ Z, (Z = B ∨ Z = C) ∧ ∃ m f, 0 < m ∧ Path (insert Z X) r m f ∧ f m = Z := by
  obtain ⟨n, f, m, g, h1, h2, hc⟩ := exists_paths hA h
  rcases first_of h1 with p | ⟨Z, hZ, m, m0, p, e⟩
  · rcases first_of h2 with q | ⟨Z, hZ, m, m0, p, e⟩
    · exact Or.inl (blocks_of_paths (hA.mono fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) p q hc)
    · exact Or.inr ⟨Z, hZ, m, g, m0, p, e⟩
  · exact Or.inr ⟨Z, hZ, m, f, m0, p, e⟩

theorem recs_card_le (s : ℝ) (f : ℕ → ℂ) (n : ℕ) : (recs s f n).card ≤ n := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)

open Classical in
/-- **From `W` the option `C` is unreachable** when `f ≥ .258`. -/
theorem no_C (hA : Long (insert B (insert C X))) (cX : X.card ≤ 4) (h : Five B C U E W) (hp : 0.297 ≤ overlap B) (hq : 0.236 < overlap C) (hq' : overlap C < 0.438)
    (hf : 0.258 ≤ overlap W) (W0 : W ≠ 0) (p : Path (insert B (insert C X)) W n f) : ∀ k, 0 < k → k ≤ n → f k ≠ C := by
  intro i i0 hi e
  have er : (insert B (insert C X)).erase B ⊆ insert C X := fun x hx => (Finset.mem_insert.1 (Finset.mem_erase.1 hx).2).resolve_left (Finset.mem_erase.1 hx).1
  have cC : (insert C X).card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
  by_cases ex : ∃ j, 0 < j ∧ j ≤ i ∧ f j = B
  · -- `B` itself is obstructed by at most five pairs
    obtain ⟨j, j0, hj, eB⟩ := ex
    have q := (p.take hi).drop hj
    rw [eB] at q
    have bl := blocks_of_paths (hA.mono (Finset.erase_subset _ _)) (Path.nil _ B) q (by
      rw [show j + (i - j) = i by omega, e]; exact h.BC)
    have := OneFullTriple.overlap_le (hA.mono (Finset.erase_subset _ _)).zero bl ((Finset.card_le_card er).trans cC)
    linarith [bound_five]
  · push Not at ex
    have q : Path (insert C X) W i f := (p.take hi).sub fun k k0 hk => er (Finset.mem_erase.2 ⟨ex k k0 hk, p.mem k k0 (by omega)⟩)
    obtain ⟨s, -, θ, t0, -, ei, T⟩ := q.angle (hA.mono (Finset.subset_insert _ _)) W0
    rw [e] at ei T
    exact row_five h.WC.le t0 ei (T.mono ((recs_card_le _ _ _).trans (q.len_le.trans cC)) le_rfl le_rfl) (norm_le_of (by norm_num) (by norm_num) hf (by norm_num))
      (le_norm_of hq'.le (by norm_num)) (norm_le_of (by norm_num) (by norm_num) hq.le (by norm_num))

/-! ### Sections 3 and 4 together -/

theorem t_aux {t s : ℝ} (t0 : 0 < t) (h : t ≤ 0.204) (h1 : 0.406 - 2 * s < t) (h2 : s * (1 + 3 * t) ≤ t * (1 - t)) : False := by
  have a := mul_pos (show 0 < t - (0.406 - 2 * s) by linarith) (show 0 < 1 + 3 * t by linarith)
  have b := mul_nonneg t0.le (sub_nonneg.2 h)
  linarith

open Classical in
/-- `f < .297`. -/
theorem f_lt (hA : Long (insert B (insert C X))) (cX : X.card ≤ 4) (h : Five B C U E W) (hs : 0.06 < overlap E) (hq : 0.236 < overlap C) (hq' : overlap C < 0.438)
    (hW : Blocks (insert B (insert C X)) W) : overlap W < 0.297 := by
  by_contra hh
  have d := h.diff
  have W0 := hW.ne_zero hA.zero
  obtain ⟨n, f, m, g, h1, h2, hc⟩ := exists_paths hA hW
  have n1 := no_C hA cX h (by linarith) hq hq' (by linarith) W0 h1
  have n2 := no_C hA cX h (by linarith) hq hq' (by linarith) W0 h2
  have sub : ∀ {w}, w ∈ insert B (insert C X) → w ≠ C → w ∈ insert B X := by intro w hw; simp only [Finset.mem_insert] at hw ⊢; tauto
  have lo : Long (insert B X) := hA.mono (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  have bl := blocks_of_paths lo (h1.sub fun k k0 hk => sub (h1.mem k k0 hk) (n1 k k0 hk)) (h2.sub fun k k0 hk => sub (h2.mem k k0 hk) (n2 k k0 hk)) hc
  have := OneFullTriple.overlap_le lo.zero bl (b := 5) ((Finset.card_insert_le _ _).trans (by omega))
  linarith [bound_five]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The contradiction**, for `p ≥ q`: at most four external pairs, given by their long options `X`, together with `B` and `C` prevent `U`, `W` and `V`. -/
theorem no_three_blocks (hA : Long (insert B (insert C X))) (BC : B ≠ C) (BX : B ∉ X) (CX : C ∉ X) (cX : X.card ≤ 4) (h : Five B C U E W) (h' : Five C B U E V)
    (hU : Blocks (insert B (insert C X)) U) (hW : Blocks (insert B (insert C X)) W) (hV : Blocks (insert B (insert C X)) V)
    (tb : overlap U < 0.326) (fb : overlap W < 0.326) (pq : overlap C ≤ overlap B) : False := by
  have one := h.one
  have b0 := overlap_pos B
  have c0 := overlap_pos C
  have u0 := overlap_pos U
  have e0 := overlap_pos E
  have dW := h.diff
  have dV := h'.diff
  obtain ⟨s1, s2⟩ := h.s_le
  have p1 : overlap B < 0.438 := by linarith
  have q1 : overlap C < 0.438 := by linarith
  have p2 : 0.236 < overlap B := by linarith
  have q2 : 0.236 < overlap C := by linarith
  have t2 : 0.124 < overlap U := by linarith
  have s3 : 0.06 < overlap E := by
    have i := h.inv
    have a1 := inv_anti₀ (by norm_num) p2.le
    have a2 := inv_anti₀ (by norm_num) q2.le
    have a3 := inv_anti₀ (by norm_num) t2.le
    norm_num at a1 a2 a3
    by_contra hh
    nlinarith [inv_pos.2 b0, inv_pos.2 c0, inv_pos.2 u0]
  have f1 := f_lt hA cX h s3 q2 q1 hW
  have g1 := f_lt (B := C) (C := B) (by rwa [Finset.insert_comm]) cX h' s3 p2 p1 (by rwa [Finset.insert_comm])
  have nU := hU.ne_zero hA.zero
  have nW := hW.ne_zero hA.zero
  have loX : Long X := hA.mono fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have loZ : ∀ Z, (Z = B ∨ Z = C) → Long (insert Z X) ∧ Z ∉ X ∧ ⟪U, Z⟫_ℝ = -1 := by
    rintro Z (rfl | rfl)
    · exact ⟨hA.mono (Finset.insert_subset_insert _ (Finset.subset_insert _ _)), BX, h.UB⟩
    · exact ⟨hA.mono (Finset.subset_insert _ _), CX, h.UC⟩
  -- `t < .258`
  have t1 : overlap U < 0.258 := by
    by_contra hh
    have hh := not_lt.1 hh
    rcases start_U hA hU with bl | ⟨Z, hZ, m, f, m0, p, e⟩
    · linarith [OneFullTriple.overlap_le loX.zero bl cX, bound_four]
    · obtain ⟨lo, -, uz⟩ := loZ Z hZ
      obtain ⟨s, -, θ, t0, -, ei, T⟩ := p.angle lo nU
      rw [e] at ei T
      have z1 : overlap Z ≤ 0.438 ∧ 0.236 ≤ overlap Z := by rcases hZ with rfl | rfl <;> constructor <;> linarith
      exact row_five uz.le t0 ei (T.mono ((recs_card_le _ _ _).trans (p.len_le.trans ((Finset.card_insert_le _ _).trans (by omega)))) le_rfl le_rfl)
        (norm_le_of (by norm_num) (by norm_num) hh (by norm_num)) (le_norm_of z1.1 (by norm_num)) (norm_le_of (by norm_num) (by norm_num) z1.2 (by norm_num))
  -- `t > .204`
  have t3 : 0.204 < overlap U := by
    by_contra hh
    exact t_aux u0 (not_lt.1 hh) (by linarith) s2
  have p3 : overlap B < 0.40812 := by linarith
  have q3 : overlap C < 0.40812 := by linarith
  have p4 : 0.371 ≤ overlap B := by linarith
  have f2 : 0.258 < overlap W := by linarith
  -- from `U` all four external options
  have sU : Swept X U B := by
    rcases start_U hA hU with bl | ⟨Z, hZ, m, f, m0, p, e⟩
    · obtain ⟨n, f, m, g, h1, h2, hc⟩ := exists_paths loX bl
      have ne : ∀ {w}, w ∈ X → w ≠ B := fun hw e => BX (e ▸ hw)
      exact (swept_of_conflict loX nU (b := 3) (by omega) (by linarith [bound_three]) h1 h2 hc (fun k a b e => absurd e (ne (h1.mem k a b)))
        fun k a b e => absurd e (ne (h2.mem k a b))).2
    · obtain ⟨lo, nZ, uz⟩ := loZ Z hZ
      obtain ⟨s, hs, θ, t0, -, ei, T⟩ := p.angle lo nU
      rw [e] at ei T
      have z1 : overlap Z ≤ 0.40812 ∧ 0.236 ≤ overlap Z := by rcases hZ with rfl | rfl <;> constructor <;> linarith
      refine swept_of_path lo nZ nU p e m0 hs ?_ BX
      by_contra hh
      exact row_four uz.le t0 ei (T.mono (by omega) le_rfl le_rfl) (norm_le_of (by norm_num) (by norm_num) t3.le (by norm_num))
        (le_norm_of z1.1 (by norm_num)) (norm_le_of (by norm_num) (by norm_num) z1.2 (by norm_num))
  -- from `W` all four and `B`
  have sW : (insert B X).card = 5 ∧ Swept (insert B X) W B := by
    obtain ⟨n, f, m, g, h1, h2, hc⟩ := exists_paths hA hW
    obtain ⟨n', f', h1, e1, fB⟩ := h1.shortcut h.WB
    obtain ⟨m', g', h2, e2, gB⟩ := h2.shortcut h.WB
    rw [← e1, ← e2] at hc
    have n1 := no_C hA cX h (by linarith) q2 q1 f2.le nW h1
    have n2 := no_C hA cX h (by linarith) q2 q1 f2.le nW h2
    have sub : ∀ {w}, w ∈ insert B (insert C X) → w ≠ C → w ∈ insert B X := by intro w hw; simp only [Finset.mem_insert] at hw ⊢; tauto
    exact swept_of_conflict (loZ B (Or.inl rfl)).1 nW (b := 4) ((Finset.card_insert_le _ _).trans (by omega)) (by linarith [bound_four])
      (h1.sub fun k k0 hk => sub (h1.mem k k0 hk) (n1 k k0 hk)) (h2.sub fun k k0 hk => sub (h2.mem k k0 hk) (n2 k k0 hk)) hc fB gB
  have c4 := sW.1
  rw [Finset.card_insert_of_notMem BX] at c4
  refine no_two_sweeps h (by omega) (fun T hT => (loX T hT).1) ?_ BX sU sW.2 (by linarith) (by linarith) ?_
  · exact lt_of_lt_of_le (by norm_num) (le_norm_of (Y := C) (c := 1.132) q1.le (by norm_num))
  · -- `t f < s`: `s Σ = pqt`, `f Σ = p²(1-p)`, `q > p(1-p)`
    have i := h.inv
    have k : overlap E * (overlap C * overlap U + overlap B * overlap U + overlap B * overlap C) = overlap B * overlap C * overlap U := by
      field_simp at i; linear_combination i
    have S0 : 0 < overlap C * overlap U + overlap B * overlap U + overlap B * overlap C := by positivity
    have k2 : overlap W * (overlap C * overlap U + overlap B * overlap U + overlap B * overlap C) = overlap B ^ 2 * (1 - overlap B) := by
      rw [dW, sub_mul, k, show 1 - overlap B = overlap C + overlap U by linarith]; ring
    have q4 : overlap B * (1 - overlap B) < overlap C := lt_of_le_of_lt (show _ ≤ (1 : ℝ) / 4 by linarith [sq_nonneg (overlap B - 1 / 2)]) (by linarith)
    have : overlap U * overlap W * (overlap C * overlap U + overlap B * overlap U + overlap B * overlap C) <
        overlap E * (overlap C * overlap U + overlap B * overlap U + overlap B * overlap C) := by
      rw [k, mul_assoc, k2]
      nlinarith [mul_pos (mul_pos b0 u0) (sub_pos.2 q4)]
    exact lt_of_mul_lt_mul_right this S0.le

end OddFive
