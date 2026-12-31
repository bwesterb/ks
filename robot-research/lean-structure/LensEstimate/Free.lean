import Mathlib

/-!
# Section 4, the lengths: what the marks leave free of a window

`free lo hi d e l ms`: the sum of the lengths of the gaps in the window `[lo, hi]`, when `d x` is taken away on the left and `e x` on the right
of each mark `x`; `l` is the left end of the first gap.
-/

open MeasureTheory Set

namespace LensEstimate

/-- The sum of the free lengths in the gaps. -/
noncomputable def free (lo hi : ℝ) (d e : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | l, [] => max 0 (hi - l)
  | l, x :: xs => max 0 (min hi (x - d x) - l) + free lo hi d e (max lo (x + e x)) xs

variable {lo hi : ℝ}

lemma free_nonneg (d e : ℝ → ℝ) : ∀ (xs : List ℝ) (l : ℝ), 0 ≤ free lo hi d e l xs
  | [], _ => le_max_left _ _
  | _ :: xs, _ => add_nonneg (le_max_left _ _) (free_nonneg d e xs _)

/-- The free part has at most this length.  The marks need not be in order. -/
theorem volume_free (d e : ℝ → ℝ) : ∀ (xs : List ℝ) (l : ℝ),
    volume {θ : ℝ | l ≤ θ ∧ lo ≤ θ ∧ θ ≤ hi ∧ ∀ x ∈ xs, (θ ≤ x → θ ≤ x - d x) ∧ (x ≤ θ → x + e x ≤ θ)} ≤ ENNReal.ofReal (free lo hi d e l xs)
  | [], l => by
      refine (measure_mono (t := Icc l hi) fun θ h => ⟨h.1, h.2.2.1⟩).trans ?_
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  | x :: xs, l => by
      have ih := volume_free d e xs (max lo (x + e x))
      rw [free, ENNReal.ofReal_add (le_max_left _ _) (free_nonneg d e xs _)]
      refine (measure_mono (t := Icc l (min hi (x - d x)) ∪ {θ : ℝ | max lo (x + e x) ≤ θ ∧ lo ≤ θ ∧ θ ≤ hi ∧
        ∀ x ∈ xs, (θ ≤ x → θ ≤ x - d x) ∧ (x ≤ θ → x + e x ≤ θ)}) ?_).trans ((measure_union_le _ _).trans (add_le_add ?_ ih))
      · rintro θ ⟨h1, h2, h3, h4⟩
        obtain ⟨a, b⟩ := h4 x (by simp)
        rcases le_total θ x with h | h
        · exact Or.inl ⟨h1, le_min h3 (a h)⟩
        · exact Or.inr ⟨max_le h2 (b h), h2, h3, fun y hy => h4 y (by simp [hy])⟩
      · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- "Pairing large with large maximises." -/
lemma pair_max {X X' Y Y' : ℝ} (hX : X' ≤ X) (hY : Y ≤ Y') : max 0 (X - Y') + max 0 (X' - Y) ≤ max 0 (X - Y) + max 0 (X' - Y') := by
  rcases max_cases 0 (X - Y') with h | h <;> rcases max_cases 0 (X' - Y) with k | k <;> rcases max_cases 0 (X - Y) with m | m <;>
    rcases max_cases 0 (X' - Y') with n | n <;> linarith [h.1, k.1, m.1, n.1, h.2, k.2, m.2, n.2]

/-- **The two sheets**: at each mark one sheet has the radius `r` on the left and `s` on the right, the other sheet the opposite. -/
theorem two_sheets {r s : ℝ} (rs : r ≤ s) (o : ℝ → Bool) : ∀ (xs : List ℝ) (l l' : ℝ),
    free lo hi (fun x => if o x then r else s) (fun x => if o x then s else r) l xs +
      free lo hi (fun x => if o x then s else r) (fun x => if o x then r else s) l' xs ≤
    free lo hi (fun _ => r) (fun _ => r) (min l l') xs + free lo hi (fun _ => s) (fun _ => s) (max l l') xs
  | [], l, l' => by
      simp only [free]
      rcases le_total l l' with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; linarith
  | x :: xs, l, l' => by
      have ih := two_sheets rs o xs (max lo (x + if o x then s else r)) (max lo (x + if o x then r else s))
      have hX : min hi (x - s) ≤ min hi (x - r) := min_le_min le_rfl (by linarith)
      have hm : max lo (x + r) ≤ max lo (x + s) := max_le_max le_rfl (by linarith)
      have g : max 0 (min hi (x - if o x then r else s) - l) + max 0 (min hi (x - if o x then s else r) - l') ≤
          max 0 (min hi (x - r) - min l l') + max 0 (min hi (x - s) - max l l') := by
        rcases le_total l l' with h | h
        · rw [min_eq_left h, max_eq_right h]
          have := pair_max hX h
          split_ifs <;> linarith
        · rw [min_eq_right h, max_eq_left h]
          have := pair_max hX h
          split_ifs <;> linarith
      have e : min (max lo (x + if o x then s else r)) (max lo (x + if o x then r else s)) = max lo (x + r) ∧
          max (max lo (x + if o x then s else r)) (max lo (x + if o x then r else s)) = max lo (x + s) := by
        split_ifs
        · exact ⟨min_eq_right hm, max_eq_left hm⟩
        · exact ⟨min_eq_left hm, max_eq_right hm⟩
      rw [e.1, e.2] at ih
      simp only [free]
      linarith

end LensEstimate
