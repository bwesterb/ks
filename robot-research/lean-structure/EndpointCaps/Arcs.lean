import FlatBudget.Budget

/-!
# The circle claim of math-model 029b: `L ≤ 2 - u`

On the circle of circumference `π` a blocker covers an open arc of half-length `η`.  Two bases, one of
which has a horizontal ray at `φ`; three blockers, one of them that ray.  The azimuths at which a base is
won and a blocker is stronger have total length at most `π - 2η` (`arcs`).  In the units of the text
(circumference 2, `u = 4η/π`) this is `L ≤ 2 - u`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace EndpointCaps

open SharedWinner

/-- Representative in a half-open interval, closed on the right. -/
lemma rep' (a : ℝ) (z : C) : ∃ x, a < x ∧ x ≤ a + Real.pi ∧ (x : C) = z := by
  obtain ⟨x, h1, h2, h3⟩ := rep a z
  rcases h1.eq_or_lt with h | h
  · exact ⟨x + Real.pi, by linarith [Real.pi_pos], by linarith, by simp [h3]⟩
  · exact ⟨x, h, h2.le, h3⟩

/-- A point `x` between `φ + η` and `φ + π - η`, an arc with middle in `[φ, φ + π)`: no wrapping round. -/
lemma mem_lift {η φ s x : ℝ} (h1 : φ ≤ s) (h2 : s < φ + Real.pi) (h3 : φ + η ≤ x)
    (h4 : x ≤ φ + Real.pi - η) (h : (x : C) ∈ Bt η s) : s - η < x ∧ x < s + η := by
  obtain ⟨y, ⟨y1, y2⟩, hy⟩ := h
  have hy : (y : C) = x := hy
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff Real.pi (x := y - x)).1 (by
    rw [AddCircle.coe_sub, hy, sub_self])
  rw [zsmul_eq_mul] at hn
  have hπ := Real.pi_pos
  have a1 : (n : ℝ) * Real.pi < 1 * Real.pi := by linarith
  have a2 : (-1 : ℝ) * Real.pi < n * Real.pi := by linarith
  have b1 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right a1 hπ.le
  have b2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right a2 hπ.le
  have : n = 0 := by
    have b1' : n < (1:ℤ) := by exact_mod_cast b1
    have b2' : (-1:ℤ) < n := by exact_mod_cast b2
    omega
  subst this
  have : y = x := by simp at hn; linarith
  subst this; exact ⟨y1, y2⟩

lemma vol_le {S : Set C} (n : ℕ) (a b : Fin n → ℝ) (h : ∀ i, a i ≤ b i)
    (hS : ∀ z ∈ S, ∃ i, z ∈ im (Icc (a i) (b i))) : volume.real S ≤ ∑ i, (b i - a i) := by
  have hc : S ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), im (Icc (a i) (b i)) := fun z hz => by
    simpa using hS z hz
  exact (measureReal_mono hc (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun i _ => vol_im (h i)))

/-- **`L ≤ 2 - u`**, the middles of the two free blockers in order. -/
lemma arcs_ordered {η φ δ s t : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ Real.pi / 4) (d0 : 0 ≤ δ) (d1 : δ ≤ Real.pi / 2)
    (s0 : φ ≤ s) (t1 : t < φ + Real.pi) (st : s ≤ t) {S : Set C}
    (hW : ∀ z ∈ S, z ∈ Won η φ ∨ z ∈ Won η (φ + δ))
    (hB : ∀ z ∈ S, z ∈ Bt η φ ∨ z ∈ Bt η s ∨ z ∈ Bt η t) : volume.real S ≤ Real.pi - 2 * η := by
  have hπ := Real.pi_pos
  -- the winning piece `[l, r]` of the second base in the arc opposite to `φ`
  obtain ⟨l, r, hl, hr, hlr, hI⟩ : ∃ l r : ℝ, φ + Real.pi / 2 - η ≤ l ∧ r ≤ φ + Real.pi / 2 + η ∧
      r - l ≤ Real.pi / 2 - 2 * η ∧ ∀ y, φ + Real.pi / 2 - η ≤ y → y ≤ φ + Real.pi / 2 + η →
        φ + δ + η ≤ y → y ≤ φ + δ + Real.pi / 2 - η → l ≤ y ∧ y ≤ r :=
    ⟨max (φ + δ + η) (φ + Real.pi / 2 - η), min (φ + δ + Real.pi / 2 - η) (φ + Real.pi / 2 + η),
      le_max_right _ _, min_le_right _ _, by
        have := le_max_left (φ + δ + η) (φ + Real.pi / 2 - η)
        have := min_le_left (φ + δ + Real.pi / 2 - η) (φ + Real.pi / 2 + η)
        linarith, fun y a b c d => ⟨max_le c a, le_min d b⟩⟩
  -- where a point of `S` can be
  have key : ∀ z ∈ S, ∃ x : ℝ, (x : C) = z ∧ ((l ≤ x + Real.pi / 2 ∧ x + Real.pi / 2 ≤ r) ∨
      (φ + η ≤ x ∧ x ≤ φ + Real.pi - η ∧ (s - η < x ∧ x < s + η ∨ t - η < x ∧ x < t + η) ∧
        (x ≤ φ + Real.pi / 2 - η ∨ φ + Real.pi / 2 + η ≤ x ∨ l ≤ x ∧ x ≤ r))) := by
    intro z hz
    obtain ⟨x, x1, x2, rfl⟩ := rep' (φ - η) z
    refine ⟨x, rfl, ?_⟩
    rcases lt_or_ge x (φ + η) with h | h
    · left
      have hw := (hW _ hz).resolve_left fun hw => hw.1 ⟨x, ⟨x1, h⟩, rfl⟩
      have g1 := not_Bt hw.1
      have g2 : (x : C) ∉ Bt η (φ + δ - Real.pi / 2) := by
        rw [← Bt_pi, show φ + δ - Real.pi / 2 + Real.pi = φ + δ + Real.pi / 2 by ring]; exact hw.2
      have g2 := not_Bt g2
      refine hI _ (by linarith) (by linarith) ?_ ?_
      · rcases g2 with g | g <;> linarith
      · rcases g1 with g | g <;> linarith
    · right
      have x3 : x ≤ φ + Real.pi - η := by linarith
      refine ⟨h, x3, ?_, ?_⟩
      · rcases hB _ hz with g | g | g
        · exact absurd (mem_lift le_rfl (by linarith) h x3 g).2 (not_lt.2 h)
        · exact Or.inl (mem_lift s0 (by linarith) h x3 g)
        · exact Or.inr (mem_lift (s0.trans st) t1 h x3 g)
      · rcases le_or_gt x (φ + Real.pi / 2 - η) with h4 | h4
        · exact Or.inl h4
        rcases le_or_gt (φ + Real.pi / 2 + η) x with h5 | h5
        · exact Or.inr (Or.inl h5)
        have hw := (hW _ hz).resolve_left fun hw => hw.2 ⟨x, ⟨h4, h5⟩, rfl⟩
        refine Or.inr (Or.inr (hI _ h4.le h5.le ?_ ?_))
        · rcases not_Bt hw.1 with g | g <;> linarith
        · rcases not_Bt hw.2 with g | g <;> linarith
  -- a cover by `n` intervals
  have cover : ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i ≤ b i) → ∑ i, (b i - a i) ≤ Real.pi - 2 * η →
      (∀ x : ℝ, ((l ≤ x + Real.pi / 2 ∧ x + Real.pi / 2 ≤ r) ∨
      (φ + η ≤ x ∧ x ≤ φ + Real.pi - η ∧ (s - η < x ∧ x < s + η ∨ t - η < x ∧ x < t + η) ∧
        (x ≤ φ + Real.pi / 2 - η ∨ φ + Real.pi / 2 + η ≤ x ∨ l ≤ x ∧ x ≤ r))) →
        ∃ i, a i ≤ x ∧ x ≤ b i) → volume.real S ≤ Real.pi - 2 * η := by
    intro n a b hab hs hc
    refine (vol_le n a b hab fun z hz => ?_).trans hs
    obtain ⟨x, rfl, hx⟩ := key z hz
    obtain ⟨i, hi⟩ := hc x hx
    exact ⟨i, x, hi, rfl⟩
  rcases lt_or_ge r l with e | e
  · -- nothing is won by the second base alone
    refine cover 2 ![φ + η, φ + Real.pi / 2 + η] ![φ + Real.pi / 2 - η, φ + Real.pi - η] ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_two]; linarith
    · rintro x (⟨g1, g2⟩ | ⟨g1, g2, -, g3 | g3 | g3⟩)
      · linarith
      · exact ⟨0, g1, g3⟩
      · exact ⟨1, g3, g2⟩
      · linarith [g3.1, g3.2]
  rcases le_or_gt (s + η) l with g | g
  · -- the first blocker misses the piece
    refine cover 3 ![l - Real.pi / 2, φ + η, t - η] ![r - Real.pi / 2, φ + Real.pi / 2 - η, t + η] ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; linarith
    · rintro x (⟨g1, g2⟩ | ⟨g1, g2, g4 | g4, g3⟩)
      · exact ⟨0, by simp; linarith, by simp; linarith⟩
      · refine ⟨1, g1, ?_⟩
        show x ≤ φ + Real.pi / 2 - η
        rcases g3 with g3 | g3 | g3 <;> [exact g3; linarith [g4.2]; linarith [g4.2, g3.1]]
      · exact ⟨2, g4.1.le, g4.2.le⟩
  rcases le_or_gt r (t - η) with g' | g'
  · -- the second one does
    refine cover 3 ![l - Real.pi / 2, φ + Real.pi / 2 + η, s - η] ![r - Real.pi / 2, φ + Real.pi - η, s + η] ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; linarith
    · rintro x (⟨g1, g2⟩ | ⟨g1, g2, g4 | g4, g3⟩)
      · exact ⟨0, by simp; linarith, by simp; linarith⟩
      · exact ⟨2, g4.1.le, g4.2.le⟩
      · refine ⟨1, ?_, g2⟩
        show φ + Real.pi / 2 + η ≤ x
        rcases g3 with g3 | g3 | g3 <;> [linarith [g4.1]; exact g3; linarith [g4.1, g3.2]]
  rcases le_or_gt (t + η) (φ + Real.pi / 2 + η) with k | k
  · -- both miss the last gap
    refine cover 3 ![l - Real.pi / 2, φ + η, l] ![r - Real.pi / 2, φ + Real.pi / 2 - η, r] ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; linarith
    · rintro x (⟨g1, g2⟩ | ⟨g1, g2, g4, g3 | g3 | g3⟩)
      · exact ⟨0, by simp; linarith, by simp; linarith⟩
      · exact ⟨1, g1, g3⟩
      · rcases g4 with g4 | g4 <;> linarith [g4.2]
      · exact ⟨2, g3.1, g3.2⟩
  rcases le_or_gt (φ + Real.pi / 2 - η) (s - η) with k' | k'
  · -- both miss the first gap
    refine cover 3 ![l - Real.pi / 2, φ + Real.pi / 2 + η, l] ![r - Real.pi / 2, φ + Real.pi - η, r] ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; linarith
    · rintro x (⟨g1, g2⟩ | ⟨g1, g2, g4, g3 | g3 | g3⟩)
      · exact ⟨0, by simp; linarith, by simp; linarith⟩
      · rcases g4 with g4 | g4 <;> linarith [g4.1]
      · exact ⟨1, g3, g2⟩
      · exact ⟨2, g3.1, g3.2⟩
  · -- they join the piece to different gaps
    refine cover 5 ![l - Real.pi / 2, s - η, l, t - η, φ + Real.pi / 2 + η]
      ![r - Real.pi / 2, φ + Real.pi / 2 - η, s + η, r, t + η] ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_five]; linarith
    · rintro x (⟨g1, g2⟩ | ⟨g1, g2, g4 | g4, g3 | g3 | g3⟩)
      · exact ⟨0, by simp; linarith, by simp; linarith⟩
      · exact ⟨1, g4.1.le, g3⟩
      · linarith [g4.2]
      · exact ⟨2, g3.1, g4.2.le⟩
      · linarith [g4.1]
      · exact ⟨4, g3, g4.2.le⟩
      · exact ⟨3, g4.1.le, g3.2⟩

/-- An arc with its middle in `[φ, φ + π)`. -/
lemma Bt_rep (φ t : ℝ) : ∃ t', φ ≤ t' ∧ t' < φ + Real.pi ∧ ∀ η, Bt η t = Bt η t' := by
  obtain ⟨t', h2, h3, h4⟩ := rep φ (t : C)
  refine ⟨t', h2, h3, fun η => ?_⟩
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff Real.pi (x := t - t')).1 (by
    rw [AddCircle.coe_sub, h4, sub_self])
  rw [← Bt_shift η t' n]; congr 1
  rw [zsmul_eq_mul] at hn; linarith

/-- **The claim of 029b**: two bases, the first with a ray at `φ`; blockers at `φ, s, t`. -/
theorem arcs {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ Real.pi / 4) (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ) (h : Θ 0 = Φ 0) :
    volume.real (Good η Φ Θ) ≤ Real.pi - 2 * η := by
  have hπ := Real.pi_pos
  set n := ⌊(Φ 1 - Φ 0) / (Real.pi / 2)⌋ with hn
  have a1 := Int.floor_le ((Φ 1 - Φ 0) / (Real.pi / 2))
  have a2 := Int.lt_floor_add_one ((Φ 1 - Φ 0) / (Real.pi / 2))
  rw [← hn] at a1 a2
  rw [le_div_iff₀ (by positivity)] at a1
  rw [div_lt_iff₀ (by positivity)] at a2
  have w : Won η (Φ 0 + (Φ 1 - Φ 0 - n * (Real.pi / 2))) = Won η (Φ 1) := by
    rw [← Won_int η _ n]; congr 1; ring
  obtain ⟨s, s0, s1, es⟩ := Bt_rep (Φ 0) (Θ 1)
  obtain ⟨t, t0, t1, et⟩ := Bt_rep (Φ 0) (Θ 2)
  have hW : ∀ z ∈ Good η Φ Θ, z ∈ Won η (Φ 0) ∨ z ∈ Won η (Φ 0 + (Φ 1 - Φ 0 - n * (Real.pi / 2))) := by
    rintro z ⟨⟨i, hi⟩, -⟩
    rw [w]; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hB : ∀ z ∈ Good η Φ Θ, z ∈ Bt η (Φ 0) ∨ z ∈ Bt η s ∨ z ∈ Bt η t := by
    rintro z ⟨-, k, hk⟩
    fin_cases k
    · left; rw [← h]; exact hk
    · right; left; rw [← es]; exact hk
    · right; right; rw [← et]; exact hk
  rcases le_total s t with g | g
  · exact arcs_ordered h0 h1 (by linarith) (by linarith) s0 t1 g hW hB
  · exact arcs_ordered h0 h1 (by linarith) (by linarith) t0 s1 g hW fun z hz => by
      rcases hB z hz with h | h | h <;> tauto

end EndpointCaps
