import HalfTurn.Potential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # How fast the two parts of `Within` change during a turn about the first axis -/

open Real Filter Topology

namespace HalfTurn

theorem eventually_pos_of_deriv {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 0) (h : 0 < f') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds h)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope f 0 t := h1.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  filter_upwards [h2, self_mem_nhdsWithin] with t h3 h4
  rw [slope_def_field, h0, sub_zero, sub_zero] at h3
  exact (div_pos_iff_of_pos_right h4).1 h3

/-- The angle of an axis changes at most at speed one. -/
theorem angle_le {c m h : ℝ} (c1 : -1 ≤ c) (c2 : c ≤ 1) (hm : m ^ 2 ≤ 1 - c ^ 2) (h0 : 0 ≤ h) :
    arccos (c * cos h + m * sin h) ≤ arccos c + h := by
  by_cases hp : π ≤ arccos c + h
  · exact (arccos_le_pi _).trans hp
  · push Not at hp
    have a0 := arccos_nonneg c
    have hs : 0 ≤ sin h := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    rw [← arccos_cos (by linarith : 0 ≤ arccos c + h) hp.le]
    apply antitone_arccos
    rw [cos_add, cos_arccos c1 c2, sin_arccos]
    have : -√(1 - c ^ 2) ≤ m := (abs_le.1 (abs_le_sqrt hm)).1
    nlinarith

/-- The speed of the angle of an axis that is not on its first line. -/
theorem angle_slope {c m ρ : ℝ} (c1 : -1 < c) (c2 : c < 1) (hρ : 0 ≤ ρ) (hm : -(ρ * √(1 - c ^ 2)) < m) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), arccos (c * cos h + m * sin h) ≤ arccos c + ρ * h := by
  have hd : HasDerivAt (fun h => c * cos h + m * sin h - cos (arccos c + ρ * h)) (m + ρ * √(1 - c ^ 2)) 0 := by
    have h1 := ((hasDerivAt_cos 0).const_mul c).add ((hasDerivAt_sin 0).const_mul m)
    have h2 : HasDerivAt (fun h => arccos c + ρ * h) ρ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ρ).const_add (arccos c)
    have h3 := h1.sub h2.cos
    convert h3 using 1
    simp [sin_arccos]; ring
  have h1 := eventually_pos_of_deriv hd (by simp [cos_arccos c1.le c2.le]) (by linarith)
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), arccos c + ρ * h < π := by
    have : ContinuousAt (fun h : ℝ => arccos c + ρ * h) 0 := by fun_prop
    refine (this.eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simp only [mul_zero, add_zero]
    exact lt_of_le_of_ne (arccos_le_pi c) fun h => by rw [arccos_eq_pi] at h; linarith
  filter_upwards [h1, h2, self_mem_nhdsWithin] with h h3 h4 h5
  have h5 : 0 < h := h5
  have := arccos_nonneg c
  rw [← arccos_cos (by positivity : 0 ≤ arccos c + ρ * h) h4.le]
  exact antitone_arccos (by linarith)

/-- The wall moves: `cos (T/2) - sin (T/2)`. -/
theorem wall_add (T h : ℝ) : cos ((T + h) / 2) - sin ((T + h) / 2) =
    (cos (T / 2) - sin (T / 2)) * cos (h / 2) - (cos (T / 2) + sin (T / 2)) * sin (h / 2) := by
  rw [show (T + h) / 2 = T / 2 + h / 2 by ring, cos_add, sin_add]; ring

theorem wall_anti {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ π / 2) :
    cos (t / 2) - sin (t / 2) ≤ cos (s / 2) - sin (s / 2) := by
  have := pi_pos
  have a := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ s / 2) (by linarith : t / 2 ≤ π) (by linarith)
  have b := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π / 2) ≤ s / 2) (by linarith : t / 2 ≤ π / 2) (by linarith)
  linarith

theorem wall_nonneg {T : ℝ} (T0 : 0 ≤ T) (T1 : T ≤ π / 2) : 0 ≤ cos (T / 2) - sin (T / 2) := by
  have := wall_anti T0 T1 le_rfl
  rw [show π / 2 / 2 = π / 4 by ring, cos_pi_div_four, sin_pi_div_four, sub_self] at this
  exact this

theorem abs3 {c w x y z : ℝ} (h : ∀ e₁ e₂ e₃ : ℝ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) → (e₃ = 1 ∨ e₃ = -1) →
    c ≤ w - e₁ * x - e₂ * y - e₃ * z) : c ≤ w - |x| - |y| - |z| := by
  have s : ∀ x : ℝ, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ |x| = e * x := fun x => by
    rcases abs_choice x with h | h
    exacts [⟨1, Or.inl rfl, by rw [h, one_mul]⟩, ⟨-1, Or.inr rfl, by rw [h]; ring⟩]
  obtain ⟨e₁, h1, h1'⟩ := s x
  obtain ⟨e₂, h2, h2'⟩ := s y
  obtain ⟨e₃, h3, h3'⟩ := s z
  rw [h1', h2', h3']
  exact h _ _ _ h1 h2 h3

theorem sign_le {e x : ℝ} (h : e = 1 ∨ e = -1) : e * x ≤ |x| := by
  rcases h with rfl | rfl
  · rw [one_mul]; exact le_abs_self x
  · have := neg_abs_le x; linarith

/-- The four entries during a turn by `h` about the first axis. -/
noncomputable def tw (w x h : ℝ) : ℝ := w * cos (h / 2) - x * sin (h / 2)
noncomputable def tx (w x h : ℝ) : ℝ := w * sin (h / 2) + x * cos (h / 2)
noncomputable def ty (y z h : ℝ) : ℝ := y * cos (h / 2) + z * sin (h / 2)
noncomputable def tz (y z h : ℝ) : ℝ := z * cos (h / 2) - y * sin (h / 2)

/-- During the turn the condition holds with the bound `T'`. -/
def At (w x y z h T' : ℝ) : Prop := Within (tw w x h) (tx w x h) (ty y z h) (tz y z h) T'

theorem half_sq (h : ℝ) : cos h = cos (h / 2) ^ 2 - sin (h / 2) ^ 2 ∧ sin h = 2 * sin (h / 2) * cos (h / 2) ∧
    cos (h / 2) ^ 2 + sin (h / 2) ^ 2 = 1 := by
  have e : h = 2 * (h / 2) := by ring
  refine ⟨?_, ?_, cos_sq_add_sin_sq _⟩
  · conv_lhs => rw [e, cos_two_mul']
  · conv_lhs => rw [e, sin_two_mul]

theorem unit_at {w x y z : ℝ} (h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) (h : ℝ) :
    tw w x h ^ 2 + tx w x h ^ 2 + ty y z h ^ 2 + tz y z h ^ 2 = 1 := by
  unfold tw tx ty tz
  linear_combination h1 + (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) * (half_sq h).2.2

theorem diag1 (w x y z h : ℝ) : tw w x h ^ 2 + tx w x h ^ 2 - ty y z h ^ 2 - tz y z h ^ 2 = w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2 := by
  unfold tw tx ty tz
  linear_combination (w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) * (half_sq h).2.2

theorem diag2 (w x y z h : ℝ) : tw w x h ^ 2 + ty y z h ^ 2 - tx w x h ^ 2 - tz y z h ^ 2 =
    (w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) * cos h + 2 * (y * z - w * x) * sin h := by
  rw [(half_sq h).1, (half_sq h).2.1]; unfold tw tx ty tz; ring

theorem diag3 (w x y z h : ℝ) : tw w x h ^ 2 + tz y z h ^ 2 - tx w x h ^ 2 - ty y z h ^ 2 =
    (w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) * cos h + -(2 * (y * z + w * x)) * sin h := by
  rw [(half_sq h).1, (half_sq h).2.1]; unfold tw tx ty tz; ring

section
variable {w x y z T : ℝ}

theorem entry2 (h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (2 * (y * z - w * x)) ^ 2 + (2 * (x * y + w * z)) ^ 2 = 1 - (w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) ^ 2 := by
  linear_combination (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 + 1) * h1

theorem entry3 (h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (-(2 * (y * z + w * x))) ^ 2 + (2 * (x * z - w * y)) ^ 2 = 1 - (w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) ^ 2 := by
  linear_combination (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 + 1) * h1

theorem w_pos (h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) (h : 0 ≤ w - |x| - |y| - |z|) : 0 < w := by
  have a := abs_nonneg x
  have b := abs_nonneg y
  have c := abs_nonneg z
  refine lt_of_le_of_ne (by linarith) fun h0 => ?_
  have hx : x = 0 := abs_eq_zero.1 (by linarith)
  have hy : y = 0 := abs_eq_zero.1 (by linarith)
  have hz : z = 0 := abs_eq_zero.1 (by linarith)
  rw [← h0, hx, hy, hz] at h1; norm_num at h1

/-- Either strictly inside the border, or the bound for the angles. -/
theorem pair_cases {a b c : ℝ} (h1 : w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 1) (w0 : 0 ≤ w) (T0 : 0 ≤ T) (T1 : T ≤ π / 2)
    (hl : cos (T / 2) - sin (T / 2) ≤ w - |a| - |b| - |c|) (h : Pair w a b c T) : |a * b| < |w * c| ∨
    |w * c| ≤ |a * b| ∧ arccos (w ^ 2 + a ^ 2 - b ^ 2 - c ^ 2) + arccos (w ^ 2 + b ^ 2 - a ^ 2 - c ^ 2) ≤ T := by
  rcases lt_or_ge |a * b| |w * c| with h2 | h2
  · exact Or.inl h2
  · refine Or.inr ⟨h2, ?_⟩
    rcases h with h | h
    · have e := le_antisymm h h2
      rw [abs_mul, abs_mul, abs_of_nonneg w0] at e
      have := pair_eq (w := w) (a := |a|) (b := |b|) (c := |c|) (by simpa only [sq_abs] using h1) (abs_nonneg _)
        (abs_nonneg _) (abs_nonneg _) w0 e T0 T1 hl
      simpa only [sq_abs] using this
    · exact h

/-- Equality in the first part: all three products are inside the border. -/
theorem inside_of_eq {a b c : ℝ} (h1 : w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 1) (w0 : 0 ≤ w) (T0 : 0 ≤ T) (T1 : T ≤ π / 2)
    (hl : cos (T / 2) - sin (T / 2) = w - |a| - |b| - |c|) (h : Pair w a b c T) : |a| * |b| ≤ w * |c| := by
  rcases h with h | h
  · rwa [abs_mul, abs_mul, abs_of_nonneg w0] at h
  · by_contra hn
    push Not at hn
    exact pair_lt (w := w) (a := |a|) (b := |b|) (c := |c|) (by simpa only [sq_abs] using h1) (abs_nonneg _)
      (abs_nonneg _) (abs_nonneg _) w0 hn T0 T1 hl (by simpa only [sq_abs] using h)

end

end HalfTurn
