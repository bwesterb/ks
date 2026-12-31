import SevenApart.Forced

/-!
# The rows `m = 1, …, 4` of the table (no angular table needed)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace SevenApart

/-- No base is blocked after 0 selections, if `d < 1/3`. -/
theorem no_block0 {v : E} {d : ℝ} (hd : d < 1 / 3) : ∀ X y C, ¬Blocked v 0 d X y C := by
  intro X y C B
  have y3 := B.two 1 le_rfl le_rfl
  have s := sum_one B.unit y3.1 y3.2.1 B.third.1 y3.2.2 B.third.2.1 B.third.2.2
  have c : ∀ i < 3, ⟪v, y 1 i⟫_ℝ ^ 2 ≤ d := fun i hi => by
    rcases B.cause 1 i le_rfl le_rfl hi with h | h
    · exact h.2
    · omega
  linarith [c 0 (by norm_num), c 1 (by norm_num), c 2 (by norm_num)]

/-- No base is blocked after 1 selection, if `d < 1/4`. -/
theorem no_block1 {v : E} {d : ℝ} (hd : d < 1 / 4) : ∀ X y C, ¬Blocked v 1 d X y C := by
  intro X y C B
  have y3 := B.two 2 (by norm_num) le_rfl
  have s := sum_one B.unit y3.1 y3.2.1 B.third.1 y3.2.2 B.third.2.1 B.third.2.2
  have r := B.sel 1 le_rfl le_rfl
  have r' := B.two 1 le_rfl (by norm_num)
  have s' := sum_one B.unit r.1 r'.1 r'.2.1 r.2.1 r.2.2 r'.2.2
  have low : ∀ i < 2, ⟪v, y 1 i⟫_ℝ ^ 2 ≤ d := fun i hi => by
    rcases B.cause 1 i le_rfl (by norm_num) (by unfold size; split_ifs <;> omega) with h | h
    · exact h.2
    · omega
  have l0 := low 0 (by norm_num)
  have l1 := low 1 (by norm_num)
  have nrm : ∀ i < 3, ‖y 2 i‖ = 1 := fun i hi => by interval_cases i <;> [exact y3.1; exact y3.2.1; exact B.third.1]
  have hc : ∀ i < 3, C 2 i = 0 ∧ ⟪v, y 2 i⟫_ℝ ^ 2 ≤ d ∨ C 2 i = 1 ∧ ⟪v, y 2 i⟫_ℝ ^ 2 ≤ 2 * d := fun i hi => by
    rcases B.cause 2 i (by norm_num) le_rfl hi with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · have e : C 2 i = 1 := by omega
      rw [e] at h3
      have := bessel_two (v := v) (nrm i hi) r.1 h3
      rw [B.unit] at this
      exact Or.inr ⟨e, by linarith⟩
  have s01 := B.sorted 2 0 1 (by norm_num) le_rfl (by norm_num) (by unfold size; norm_num)
  have s12 := B.sorted 2 1 2 (by norm_num) le_rfl (by norm_num) (by unfold size; norm_num)
  rcases hc 0 (by norm_num) with a | a <;> rcases hc 1 (by norm_num) with b | b <;> rcases hc 2 (by norm_num) with c | c <;>
    first
      | (exfalso; omega)
      | linarith [a.2, b.2, c.2, B.d_nonneg]

theorem no_block2 {v : E} {d : ℝ} (hd : d ≤ 9 / 46) : ∀ X y C, ¬Blocked v 2 d X y C := fun _ _ _ =>
  not_blocked (P := par 2) go2 (by decide) (by simp only [par]; push_cast; exact hd)

theorem no_block3 {v : E} {d : ℝ} (hd : d ≤ 149 / 1000) : ∀ X y C, ¬Blocked v 3 d X y C := fun _ _ _ =>
  not_blocked (P := par 3) go3 (by decide) (by simp only [par]; push_cast; exact hd)

theorem no_block4 {v : E} {d : ℝ} (hd : d ≤ 37 / 400) : ∀ X y C, ¬Blocked v 4 d X y C := fun _ _ _ =>
  not_blocked (P := par 4) go4 (by decide) (by simp only [par]; push_cast; exact hd)

theorem no_block5 {v : E} {d : ℝ} (hd : d ≤ 1 / 20) : ∀ X y C, ¬Blocked v 5 d X y C := fun _ _ _ =>
  not_blocked (P := par 5) go5 (by decide) (by simp only [par]; push_cast; exact hd)

theorem Margin.mono {m m' : ℕ} {d d' : ℝ} (h : Margin m d) (hm : m' ≤ m) (hd : d' ≤ d) : Margin m' d' := by
  intro V x v F hx hv hF hc
  obtain ⟨c, h1, h2, h3⟩ := h V x v F hx hv hF (hc.trans hm)
  exact ⟨c, h1, h2, fun a ha => hd.trans_lt (h3 a ha)⟩

/-- The frame of all rows: no base can be blocked, and what is left can be finished. -/
theorem margin_of {m : ℕ} {d : ℝ} (hd : 0 ≤ d) (hB : ∀ k, k + 1 ≤ m → ∀ v : E, ∀ X y C, ¬Blocked v k d X y C)
    (hR : ∀ {V : Type} (x : V → E) (v : E) (F : Finset (Finset V)), IsRays x → v ≠ 0 → (∀ t ∈ F, IsBase x t) → F.card ≤ m →
      ∀ k s t, IsChain x v F d k s t → 5 ≤ (unmetB F k s).card →
        (∀ T ∈ unmetB F k s, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Avail x v d k s a ∧ Avail x v d k s b) →
        ∃ c : Set V, (∀ a ∈ c, Avail x v d k s a) ∧ NoRightAngle x c ∧ ∀ T ∈ unmetB F k s, ∃ a ∈ T, a ∈ c) : Margin m d := by
  intro V x v F hx hv hF hc
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, fun a ha => absurd ha (Set.notMem_empty a), by simp, fun a ha => absurd ha (Set.notMem_empty a)⟩
  obtain ⟨k, s, t, h, h2⟩ := procedure hx hv hne hF hd fun k hk => hB k (hk.trans hc) (nn v)
  rcases Nat.lt_or_ge (unmetB F k s).card 5 with h5 | h5
  · exact finish_four hx hF h h2 (by omega)
  · obtain ⟨c, c1, c2, c3⟩ := hR x v F hx hv hF hc k s t h h5 h2
    exact finish h c1 c2 c3

theorem margin_small {m : ℕ} {d : ℝ} (hm : m ≤ 4) (hd : 0 ≤ d) (hB : ∀ k, k + 1 ≤ m → ∀ v : E, ∀ X y C, ¬Blocked v k d X y C) :
    Margin m d :=
  margin_of hd hB fun _ _ _ _ _ _ hc k s t h h5 => by have := h.card; omega

/-- **One base**: every threshold below 1/3. -/
theorem margin_one {d : ℝ} (hd : d < 1 / 3) : Margin 1 d := by
  suffices h : Margin 1 (max d 0) from Margin.mono h le_rfl (le_max_left _ _)
  refine margin_small (by norm_num) (le_max_right _ _) fun k hk v => ?_
  obtain rfl : k = 0 := by omega
  exact no_block0 (max_lt hd (by norm_num))

/-- **Two bases**: every threshold below 1/4. -/
theorem margin_two {d : ℝ} (hd : d < 1 / 4) : Margin 2 d := by
  have h : max d 0 < 1 / 4 := max_lt hd (by norm_num)
  suffices h' : Margin 2 (max d 0) from Margin.mono h' le_rfl (le_max_left _ _)
  refine margin_small (by norm_num) (le_max_right _ _) fun k hk v => ?_
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact no_block0 (by linarith)
  · exact no_block1 h

/-- **Three bases**: 9/46. -/
theorem margin_three : Margin 3 (9 / 46) := by
  refine margin_small (by norm_num) (by norm_num) fun k hk v => ?_
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact no_block0 (by norm_num)
  · exact no_block1 (by norm_num)
  · exact no_block2 (by norm_num)

/-- **Four bases**: 149/1000. -/
theorem margin_four : Margin 4 (149 / 1000) := by
  refine margin_small (by norm_num) (by norm_num) fun k hk v => ?_
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact no_block0 (by norm_num)
  · exact no_block1 (by norm_num)
  · exact no_block2 (by norm_num)
  · exact no_block3 (by norm_num)

end SevenApart
