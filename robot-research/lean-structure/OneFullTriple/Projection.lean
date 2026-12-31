import OneFullTriple.Statement

/-! Section 1: completion by projections, and the shortest chain from a slope to its opposite. -/

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace OneFullTriple

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {A : Finset P} {r u w a b z : P}

/-! ### The opposite option -/

theorem sq_pos (h : a ≠ 0) : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 h) 2

theorem opp_zero : opp (0 : P) = 0 := by simp [opp]

theorem norm_opp (a : P) : ‖opp a‖ = ‖a‖⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [opp]
  · have := norm_pos_iff.2 h
    rw [opp, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp

theorem opp_opp (a : P) : opp (opp a) = a := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [opp_zero, opp_zero]
  · have := norm_pos_iff.2 h
    rw [opp, norm_opp, opp, smul_neg, neg_neg, smul_smul]
    rw [show ((‖a‖⁻¹ ^ 2)⁻¹ * (‖a‖ ^ 2)⁻¹) = 1 by field_simp, one_smul]

theorem opp_ne (h : a ≠ 0) : opp a ≠ 0 := fun e => h (by rw [← opp_opp a, e, opp_zero])

theorem inner_opp (u w : P) : ⟪u, opp w⟫_ℝ = -((‖w‖ ^ 2)⁻¹ * ⟪u, w⟫_ℝ) := by
  rw [opp, inner_neg_right, real_inner_smul_right]

theorem Conflict.symm (h : Conflict u w) : Conflict w u := by unfold Conflict at *; rw [real_inner_comm]; exact h

theorem conflict_opp (h : a ≠ 0) : Conflict a (opp a) := by
  have := sq_pos h
  unfold Conflict
  rw [inner_opp, real_inner_self_eq_norm_sq]; field_simp

theorem not_self (a : P) : ¬Conflict a a := by
  unfold Conflict
  rw [real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖a‖]

theorem ne_opp (h : a ≠ 0) : a ≠ opp a := fun e => not_self a (by have := conflict_opp h; rwa [← e] at this)

/-- The lengths of two slopes in conflict multiply to at least one; if they multiply to at most one, the slopes are opposite. -/
theorem Conflict.one_le (h : Conflict u w) : 1 ≤ ‖u‖ * ‖w‖ := by
  have := abs_real_inner_le_norm u w
  unfold Conflict at h
  rwa [h, abs_neg, abs_one] at this

theorem Conflict.eq_opp (h : Conflict u w) (h1 : ‖u‖ * ‖w‖ ≤ 1) : w = opp u := by
  have h2 := h.one_le
  have u0 : u ≠ 0 := by rintro rfl; rw [norm_zero, zero_mul] at h2; linarith
  have hu := sq_pos u0
  have e : ‖u‖ * ‖w‖ = 1 := le_antisymm h1 h2
  have : ‖w - opp u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, inner_opp, norm_opp, real_inner_comm, h]
    have : ‖w‖ = ‖u‖⁻¹ := eq_inv_of_mul_eq_one_right e
    rw [this]; field_simp; ring
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this

/-! ### Projection steps -/

/-- **A projection step**: `w` is the orthogonal projection of `u` onto the line of `w`. -/
def Step (u w : P) : Prop := ⟪u, w⟫_ℝ = ‖w‖ ^ 2

theorem step_iff (h : w ≠ 0) : Step u w ↔ Conflict u (opp w) := by
  have := sq_pos h
  unfold Step Conflict
  rw [inner_opp, neg_inj, inv_mul_eq_iff_eq_mul₀ this.ne', mul_one]

theorem step_opp_iff (h : w ≠ 0) : Step u (opp w) ↔ Conflict u w := by rw [step_iff (opp_ne h), opp_opp]

/-- The reversed step. -/
theorem Step.reverse (hu : u ≠ 0) (hw : w ≠ 0) (h : Step u w) : Step (opp w) (opp u) :=
  (step_opp_iff hu).2 ((step_iff hw).1 h).symm

theorem Step.norm_le (h : Step u w) : ‖w‖ ≤ ‖u‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [norm_zero]; exact norm_nonneg _
  · have h1 := real_inner_le_norm u w
    have := norm_pos_iff.2 hw
    rw [h, sq] at h1
    exact le_of_mul_le_mul_right h1 this

/-- **The reached slopes**: closure of `r` under projection onto the lines of the pairs, whenever the result is an option. -/
inductive Reach (A : Finset P) (r : P) : P → Prop
  | root : Reach A r r
  | step {u w : P} : Reach A r u → IsOption A w → Step u w → Reach A r w

theorem IsOption.ne_zero (h0 : (0 : P) ∉ A) (h : IsOption A a) : a ≠ 0 := by
  obtain ⟨T, hT, rfl | rfl⟩ := h
  · exact fun e => h0 (e ▸ hT)
  · exact opp_ne fun e => h0 (e ▸ hT)

theorem IsOption.opp (h : IsOption A a) : IsOption A (opp a) := by
  obtain ⟨T, hT, rfl | rfl⟩ := h
  · exact ⟨_, hT, Or.inr rfl⟩
  · exact ⟨T, hT, Or.inl (opp_opp T)⟩

theorem Reach.norm_le (h : Reach A r u) : ‖u‖ ≤ ‖r‖ := by
  induction h with
  | root => exact le_rfl
  | step _ _ s ih => exact s.norm_le.trans ih

/-- Reached slopes are forced. -/
theorem Reach.forced (h0 : (0 : P) ∉ A) {c : Set P} (hc : Free c) (hr : r ∈ c) (hA : ∀ T ∈ A, T ∈ c ∨ OneFullTriple.opp T ∈ c)
    (h : Reach A r u) : u ∈ c := by
  induction h with
  | root => exact hr
  | step _ o s ih =>
    have n := (step_iff (o.ne_zero h0)).1 s
    obtain ⟨T, hT, rfl | rfl⟩ := o
    · exact (hA _ hT).resolve_right fun h => hc _ ih _ h n
    · rw [opp_opp] at n
      exact (hA _ hT).resolve_left fun h => hc _ ih _ h n

open Classical in
/-- **Completion.**  If no two reached slopes conflict, the reached slopes and the shorter options of the remaining pairs give a
selection.  A pair may be given twice, as `T` and as `T*`: ties are broken in the same way for both. -/
theorem not_blocks (h0 : (0 : P) ∉ A) (h : ∀ u w, Reach A r u → Reach A r w → ¬Conflict u w) : ¬Blocks A r := by
  have key : ∀ s : Sym2 P, ∃ x ∈ s, ∀ y ∈ s, ‖x‖ ≤ ‖y‖ := by
    intro s
    induction s with
    | _ a b =>
      rcases le_total ‖a‖ ‖b‖ with h | h
      · exact ⟨a, Sym2.mem_mk_left a b, fun y hy => by rcases Sym2.mem_iff.1 hy with rfl | rfl; exacts [le_rfl, h]⟩
      · exact ⟨b, Sym2.mem_mk_right a b, fun y hy => by rcases Sym2.mem_iff.1 hy with rfl | rfl; exacts [h, le_rfl]⟩
  choose g gm gl using key
  -- the shorter option of the pair of `T`
  have g1 : ∀ T : P, T ≠ 0 → ‖g s(T, opp T)‖ ≤ 1 := by
    intro T hT
    have := norm_pos_iff.2 hT
    rcases le_total ‖T‖ 1 with h | h
    · exact (gl _ T (Sym2.mem_mk_left _ _)).trans h
    · refine (gl _ (opp T) (Sym2.mem_mk_right _ _)).trans ?_
      rw [norm_opp]; exact inv_le_one_of_one_le₀ h
  have gp : ∀ T : P, s(g s(T, opp T), opp (g s(T, opp T))) = s(T, opp T) := by
    intro T
    rcases Sym2.mem_iff.1 (gm s(T, opp T)) with e | e <;> rw [e]
    rw [opp_opp]; exact Sym2.eq_swap
  intro H
  obtain ⟨T, hT, h1, h2⟩ := H ({w | Reach A r w} ∪ {w | ∃ T ∈ A, ¬Reach A r T ∧ ¬Reach A r (opp T) ∧ w = g s(T, opp T)}) (by
    have mix : ∀ u w, Reach A r u → (∃ T ∈ A, ¬Reach A r T ∧ ¬Reach A r (opp T) ∧ w = g s(T, opp T)) → ¬Conflict u w := by
      rintro u w hu ⟨T, hT, n1, n2, rfl⟩ hc
      have T0 : T ≠ 0 := fun e => h0 (e ▸ hT)
      rcases Sym2.mem_iff.1 (gm s(T, opp T)) with e | e <;> rw [e] at hc
      · exact n2 (hu.step ⟨T, hT, Or.inr rfl⟩ ((step_opp_iff T0).2 hc))
      · exact n1 (hu.step ⟨T, hT, Or.inl rfl⟩ ((step_iff T0).2 hc))
    rintro u (hu | hu) w (hw | hw) hc
    · exact h u w hu hw hc
    · exact mix u w hu hw hc
    · exact mix w u hw hu hc.symm
    · obtain ⟨T, hT, -, -, rfl⟩ := hu
      obtain ⟨T', hT', -, -, rfl⟩ := hw
      have a1 := g1 T fun e => h0 (e ▸ hT)
      have a2 := g1 T' fun e => h0 (e ▸ hT')
      have e := hc.eq_opp ((mul_le_mul a1 a2 (norm_nonneg _) zero_le_one).trans (by norm_num))
      have e2 := gp T'
      rw [e, opp_opp, Sym2.eq_swap, gp T] at e2
      rw [e2] at hc
      exact not_self _ hc) (Or.inl Reach.root)
  rw [Set.mem_union, not_or] at h1 h2
  have m : g s(T, opp T) ∈ {w | ∃ T ∈ A, ¬Reach A r T ∧ ¬Reach A r (opp T) ∧ w = g s(T, opp T)} := ⟨T, hT, h1.1, h2.1, rfl⟩
  rcases Sym2.mem_iff.1 (gm s(T, opp T)) with e | e <;> rw [e] at m
  · exact h1.2 m
  · exact h2.2 m

/-! ### Chains of projections -/

/-- **A chain** of `n` projection steps from `f 0` to `f n`; the slopes strictly between are options. -/
structure Chain (A : Finset P) (n : ℕ) (f : ℕ → P) : Prop where
  step : ∀ k < n, Step (f k) (f (k + 1))
  opt : ∀ k, 0 < k → k < n → IsOption A (f k)

theorem Chain.snoc {n : ℕ} {f : ℕ → P} (h : Chain A n f) (hn : 0 < n → IsOption A (f n)) (s : Step (f n) w) :
    Chain A (n + 1) (fun k => if k ≤ n then f k else w) := by
  refine ⟨fun k hk => ?_, fun k h1 h2 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
    · simp only [show k ≤ n by omega, show k + 1 ≤ n by omega, ite_true]; exact h.step k h'
    · simpa using s
  · simp only [show k ≤ n by omega, ite_true]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h' | rfl
    · exact h.opt k h1 h'
    · exact hn h1

/-- A path to a reached slope. -/
theorem Reach.chain (h : Reach A r u) : ∃ n f, Chain A n f ∧ f 0 = r ∧ f n = u ∧ (0 < n → IsOption A u) := by
  induction h with
  | root => exact ⟨0, fun _ => r, ⟨fun k h => absurd h (by omega), fun k h h' => absurd h' (by omega)⟩, rfl, rfl, fun h => absurd h (by omega)⟩
  | step _ o s ih =>
    obtain ⟨n, f, h1, h2, rfl, h4⟩ := ih
    exact ⟨n + 1, _, h1.snoc h4 s, by simpa using h2, by simp, fun _ => o⟩

/-- **The one chain**: two paths from `r` to a conflict, the second one reversed. -/
theorem Reach.close (h0 : (0 : P) ∉ A) (r0 : r ≠ 0) (h : Reach A r w) : ∀ n f, 0 < n → Chain A n f → f n = opp w →
    ∃ m g, 0 < m ∧ Chain A m g ∧ g 0 = f 0 ∧ g m = opp r := by
  induction h with
  | root => exact fun n f h1 h2 h3 => ⟨n, f, h1, h2, rfl, h3⟩
  | @step u w hu o s ih =>
    intro n f h1 h2 h3
    have u0 : u ≠ 0 := by
      cases hu with
      | root => exact r0
      | step _ o _ => exact o.ne_zero h0
    obtain ⟨m, g, a, b, c, d⟩ := ih (n + 1) _ (by omega) (h2.snoc (fun _ => h3 ▸ o.opp) (h3 ▸ s.reverse u0 (o.ne_zero h0))) (by simp)
    exact ⟨m, g, a, b, by simpa using c, d⟩

/-- **A shortest chain from a slope to its opposite.**  If the pairs prevent `r`, then for some reached slope `z` there is a chain
of `n` projections from `z` to `z*` whose `n - 1` inner slopes are options of different pairs. -/
theorem exists_chain (h0 : (0 : P) ∉ A) (h : Blocks A r) : ∃ n f, 0 < n ∧ Chain A n f ∧ f 0 ≠ 0 ∧ Reach A r (f 0) ∧ f n = opp (f 0) ∧
    ∀ i j, 0 < i → i < j → j < n → f i ≠ f j ∧ f i ≠ opp (f j) := by
  classical
  have r0 : r ≠ 0 := by
    rintro rfl
    refine not_blocks h0 (fun u w hu _ hc => ?_) h
    have := hu.norm_le
    rw [norm_zero] at this
    have := hc.one_le
    nlinarith [norm_nonneg w, norm_nonneg u]
  have ex : ∃ n, 0 < n ∧ ∃ f, Chain A n f ∧ Reach A r (f 0) ∧ f n = opp (f 0) := by
    by_contra hh
    refine not_blocks h0 (fun u w hu hw hc => hh ?_) h
    obtain ⟨n, f, h1, h2, rfl, h4⟩ := hu.chain
    have w0 : w ≠ 0 := by rintro rfl; have := hc.one_le; rw [norm_zero, mul_zero] at this; linarith
    obtain ⟨m, g, a, b, c, d⟩ := hw.close h0 r0 (n + 1) _ (by omega) (h1.snoc h4 ((step_opp_iff w0).2 hc)) (by simp)
    have c : g 0 = r := by rw [c]; simpa using h2
    exact ⟨m, a, g, b, c ▸ Reach.root, by rw [d, c]⟩
  obtain ⟨n0, f, hf, hr, he⟩ := Nat.find_spec ex
  have mn := fun m (hm : m < Nat.find ex) => Nat.find_min ex hm
  revert mn hf he n0
  generalize Nat.find ex = n
  intro n0 hf he mn
  refine ⟨n, f, n0, hf, ?_, hr, he, fun i j hi hij hj => ⟨fun e => ?_, fun e => ?_⟩⟩
  · cases hr' : hr with
    | root => exact r0
    | step _ o _ => exact o.ne_zero h0
  · -- equal slopes: leave out the part between
    refine mn (n - (j - i)) (by omega) ⟨by omega, fun k => if k ≤ i then f k else f (k + (j - i)), ⟨fun k hk => ?_, fun k h1 h2 => ?_⟩, ?_, ?_⟩
    · by_cases k1 : k + 1 ≤ i
      · simp only [show k ≤ i by omega, k1, ite_true]; exact hf.step k (by omega)
      · by_cases k2 : k ≤ i
        · obtain rfl : k = i := by omega
          simp only [le_refl, ite_true, k1, ite_false, e]
          rw [show k + 1 + (j - k) = j + 1 by omega]
          exact hf.step j (by omega)
        · simp only [k1, k2, ite_false]
          rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]
          exact hf.step _ (by omega)
    · by_cases k2 : k ≤ i
      · simp only [k2, ite_true]; exact hf.opt k h1 (by omega)
      · simp only [k2, ite_false]; exact hf.opt _ (by omega) (by omega)
    · simpa using hr
    · simp only [show ¬(n - (j - i) ≤ i) by omega, ite_false, Nat.zero_le, ite_true]
      rw [show n - (j - i) + (j - i) = n by omega, he]
  · -- opposite slopes: start at the first of them
    refine mn (j - i) (by omega) ⟨by omega, fun k => f (i + k), ⟨fun k hk => ?_, fun k h1 h2 => ?_⟩, ?_, ?_⟩
    · exact hf.step (i + k) (by omega)
    · exact hf.opt _ (by omega) (by omega)
    · have : ∀ k, k ≤ i → Reach A r (f k) := by
        intro k
        induction k with
        | zero => exact fun _ => hr
        | succ k ih => exact fun hk => (ih (by omega)).step (hf.opt _ (by omega) (by omega)) (hf.step k (by omega))
      simpa using this i le_rfl
    · simp only [add_zero]
      rw [show i + (j - i) = j by omega, e, opp_opp]

/-- **Exact criterion**: the pairs prevent `r` if and only if a chain leads from `r` to `r*`. -/
theorem blocks_iff (h0 : (0 : P) ∉ A) (r0 : r ≠ 0) : Blocks A r ↔ ∃ n f, 0 < n ∧ Chain A n f ∧ f 0 = r ∧ f n = opp r := by
  constructor
  · intro h
    by_contra hh
    refine not_blocks h0 (fun u w hu hw hc => hh ?_) h
    obtain ⟨n, f, h1, h2, rfl, h4⟩ := hu.chain
    have w0 : w ≠ 0 := by rintro rfl; have := hc.one_le; rw [norm_zero, mul_zero] at this; linarith
    obtain ⟨m, g, a, b, c, d⟩ := hw.close h0 r0 (n + 1) _ (by omega) (h1.snoc h4 ((step_opp_iff w0).2 hc)) (by simp)
    exact ⟨m, g, a, b, by rw [c]; simpa using h2, d⟩
  · rintro ⟨n, f, n0, hf, rfl, he⟩ c hc hr
    by_contra hh
    push Not at hh
    have hA : ∀ T ∈ A, T ∈ c ∨ opp T ∈ c := fun T hT => or_iff_not_imp_left.2 (hh T hT)
    have : ∀ k < n, f k ∈ c := by
      intro k
      induction k with
      | zero => exact fun _ => hr
      | succ k ih =>
        intro hk
        have o := hf.opt (k + 1) (by omega) hk
        have := ih (by omega)
        have R : Reach A (f k) (f (k + 1)) := Reach.root.step o (hf.step k (by omega))
        exact R.forced h0 hc this hA
    have s := hf.step (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, he] at s
    exact hc _ (this (n - 1) (by omega)) _ hr ((step_opp_iff r0).1 s)

end OneFullTriple
