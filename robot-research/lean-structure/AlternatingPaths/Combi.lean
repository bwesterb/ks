import AlternatingPaths.Statement

/-! Sections 4 and 5 without geometry.  `ℓ i j r` stands for the logarithm of the ratio `R_i(r, q)`,
`q = i XOR j`. -/

namespace AlternatingPaths

/-- The coordinate whose sign distinguishes octants `i` and `j` (`i XOR j`, minus one, because Lean counts
coordinates from 0).  The diagonal is not used. -/
def col : Fin 4 → Fin 4 → Fin 3 := ![![0, 0, 1, 2], ![0, 0, 2, 1], ![1, 2, 0, 0], ![2, 1, 0, 0]]

theorem col_symm : ∀ i j, col i j = col j i := by decide
theorem col_ne : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → col i j ≠ col i k := by decide
theorem col_opp : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → col i j = col k l := by
  intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
theorem col_cases : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ r, r ≠ col i k → r = col i j ∨ r = col j k := by
  decide

/-- What section 4 says about the four bases, in logarithms. -/
structure Ratios (ℓ : Fin 4 → Fin 4 → Fin 3 → ℝ) : Prop where
  /-- (3), opposite entries -/
  opp : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < ℓ i j (col i k) + ℓ i k (col i j)
  /-- (3), two entries of one row -/
  row : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < ℓ i j (col j k) + ℓ i k (col j k)
  /-- (4) -/
  four : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < ℓ i j (col j k) + ℓ i k (col j k) + ℓ i j (col i k)
  /-- one entry of each column -/
  three : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → ∀ r s t, r ≠ col i j → s ≠ col i k →
    t ≠ col i l → 0 < ℓ i j r + ℓ i k s + ℓ i l t

/-- (2) for some row. -/
def Short (ℓ : Fin 4 → Fin 4 → Fin 3 → ℝ) (i j : Fin 4) : Prop := ∃ r, r ≠ col i j ∧ ℓ i j r + ℓ j i r ≤ 0

/-- (2) for both rows. -/
def Direct (ℓ : Fin 4 → Fin 4 → Fin 3 → ℝ) (i j : Fin 4) : Prop := ∀ r, r ≠ col i j → ℓ i j r + ℓ j i r ≤ 0

variable {ℓ : Fin 4 → Fin 4 → Fin 3 → ℝ} {i j k l : Fin 4}

theorem Direct.symm (h : Direct ℓ i j) : Direct ℓ j i := fun r hr => by
  rw [add_comm]; exact h r (by rwa [col_symm])

theorem Short.symm (h : Short ℓ i j) : Short ℓ j i := by
  obtain ⟨r, hr, h⟩ := h; exact ⟨r, by rwa [col_symm], by rwa [add_comm]⟩

/-- Two successive direct pairs: the third pair is long. -/
theorem two_direct (H : Ratios ℓ) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h1 : Direct ℓ i j)
    (h2 : Direct ℓ j k) : ¬Short ℓ i k := by
  have key : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k → Direct ℓ i j → Direct ℓ j k →
      ¬ℓ i k (col i j) + ℓ k i (col i j) ≤ 0 := by
    intro i j k ij ik jk h1 h2 h
    have a := h1 (col i k) (col_ne i k j ik ij jk.symm)
    have b := h2 (col i j) (by rw [col_symm i j]; exact col_ne j i k ij.symm jk ik)
    have c := h2 (col i k) (by rw [col_symm i k, col_symm j k]; exact col_ne k i j ik.symm jk.symm ij)
    have u := H.opp i j k ij ik jk
    have v := H.four j k i jk ij.symm ik.symm
    have w := H.four k j i jk.symm ik.symm ij.symm
    simp only [col_symm j i, col_symm k i] at v w
    linarith
  rintro ⟨r, hr, h⟩
  rcases col_cases i j k ij ik jk r hr with rfl | rfl
  · exact key ij ik jk h1 h2 h
  · exact key jk.symm ik.symm ij.symm h2.symm h1.symm (by rw [col_symm k j, add_comm]; exact h)

/-- Three successive direct pairs: the closing pair is long. -/
theorem three_direct (H : Ratios ℓ) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (kl : k ≠ l) (h1 : Direct ℓ i j) (h2 : Direct ℓ j k) (h3 : Direct ℓ k l) : ¬Short ℓ i l := by
  rintro ⟨r, hr, h⟩
  have e1 := col_opp i j k l ij ik il jk jl kl
  have e2 := col_opp i k j l ik ij il jk.symm kl jl
  have e3 := col_opp i l j k il ij ik jl.symm kl.symm jk
  have n1 := col_ne i j k ij ik jk
  have n2 := col_ne i j l ij il jl
  have n3 := col_ne i k l ik il kl
  rcases col_cases i j l ij il jl r hr with rfl | rfl
  · have a := h1 (col i l) n2.symm
    have b := h2 (col i j) (by rw [← e3]; exact n2)
    have c := h3 (col i l) (by rw [← e1]; exact n2.symm)
    have u := H.opp i l j il ij jl.symm
    have v := H.opp j i k ij.symm jk ik
    have w := H.opp k j l jk.symm kl jl
    have z := H.opp l k i kl.symm il.symm ik.symm
    simp only [col_symm j i, col_symm k j, col_symm l k, col_symm l i, ← e1, ← e3] at u v w z
    linarith
  · rw [← e2] at h
    have a := h1 (col i k) n1.symm
    have b := h2 (col i k) (by rw [← e3]; exact n3)
    have c := h3 (col i k) (by rw [← e1]; exact n1.symm)
    have u := H.row i l j il ij jl.symm
    have v := H.row j i k ij.symm jk ik
    have w := H.row k j l jk.symm kl jl
    have z := H.row l k i kl.symm il.symm ik.symm
    simp only [col_symm l j, col_symm k i, ← e2] at u v w z
    linarith

/-- Not all six pairs are short. -/
theorem not_all_short (H : Ratios ℓ) (h : ∀ i j, i < j → Short ℓ i j) : False := by
  obtain ⟨a, ha, ea⟩ := h 0 1 (by decide)
  obtain ⟨b, hb, eb⟩ := h 0 2 (by decide)
  obtain ⟨c, hc, ec⟩ := h 0 3 (by decide)
  obtain ⟨d, hd, ed⟩ := h 1 2 (by decide)
  obtain ⟨e, he, ee⟩ := h 1 3 (by decide)
  obtain ⟨f, hf, ef⟩ := h 2 3 (by decide)
  have u := H.three 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a b c ha hb hc
  have v := H.three 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a d e ha hd he
  have w := H.three 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b d f hb hd hf
  have z := H.three 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c e f hc he hf
  linarith

/-- The choice at a vertex with two short pairs, one of them direct. -/
theorem choose_rows (H : Ratios ℓ) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h1 : Direct ℓ i j)
    (h2 : Short ℓ i k) : ∃ r s, r ≠ col i j ∧ s ≠ col i k ∧ ℓ i j r + ℓ j i r ≤ 0 ∧ ℓ i k s + ℓ k i s ≤ 0 ∧
      0 < ℓ i j r + ℓ i k s := by
  obtain ⟨s, hs, e⟩ := h2
  rcases col_cases i j k ij ik jk s hs with rfl | rfl
  · have n := col_ne i k j ik ij jk.symm
    exact ⟨col i k, _, n, hs, h1 _ n, e, H.opp i j k ij ik jk⟩
  · have n : col j k ≠ col i j := by rw [col_symm i j]; exact col_ne j k i jk ij.symm ik.symm
    exact ⟨col j k, _, n, hs, h1 _ n, e, H.row i j k ij ik jk⟩

/-- Five short pairs (all but `ij`): one of `i`, `j` has no direct pair. -/
theorem one_long (H : Ratios ℓ) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (kl : k ≠ l) (h1 : Short ℓ i k) (h2 : Short ℓ i l) (h3 : Short ℓ j k) (h4 : Short ℓ j l) (h5 : Short ℓ k l)
    (hi : Direct ℓ i k ∨ Direct ℓ i l) (hj : Direct ℓ j k ∨ Direct ℓ j l) : False := by
  have key : ∀ {i : Fin 4}, i ≠ k → i ≠ l → Short ℓ i k → Short ℓ i l → (Direct ℓ i k ∨ Direct ℓ i l) →
      ∃ r s, r ≠ col i k ∧ s ≠ col i l ∧ ℓ i k r + ℓ k i r ≤ 0 ∧ ℓ i l s + ℓ l i s ≤ 0 ∧
        0 < ℓ i k r + ℓ i l s := by
    intro i ik il h1 h2 h
    rcases h with h | h
    · exact choose_rows H ik il kl h h2
    · obtain ⟨r, s, a, b, c, d, e⟩ := choose_rows H il ik kl.symm h h1
      exact ⟨s, r, b, a, d, c, by linarith⟩
  obtain ⟨r, s, hr, hs, a, b, c⟩ := key ik il h1 h2 hi
  obtain ⟨r', s', hr', hs', a', b', c'⟩ := key jk jl h3 h4 hj
  obtain ⟨t, ht, d⟩ := h5
  have u := H.three k i j l ik.symm jk.symm kl ij il jl r r' t (by rwa [col_symm]) (by rwa [col_symm]) ht
  have v := H.three l i j k il.symm jl.symm kl.symm ij ik jk s s' t (by rwa [col_symm]) (by rwa [col_symm])
    (by rwa [col_symm])
  linarith

end AlternatingPaths
