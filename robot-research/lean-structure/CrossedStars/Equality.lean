import CrossedStars.Touch
import CrossedStars.Moves

/-!
# `K ≤ 16`, and the positions for 16 and 15 (056bp47, section 1)

READ THIS.  No hypothesis from a computer.  `K_le`: `K ≤ 16`; `sixteen`: for `K = 16` the 25 rays are, up to an orthogonal map, the rays 0 to 22, 29, 30 of Conway and Kochen; `fifteen`: for `K = 15` they are the
positions `pos15`; `centres45`: from 15 contacts on the two pairs of centres are at 45 degrees.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace CrossedStars

variable {V : Type} {x : V → E} {e : Fin 12 → Fin 3 → V}

/-- The logarithms at a centre are different. -/
theorem Frame.card_log {U : E ≃ₗᵢ[ℝ] E} {c d : ℝ} {z : Fin 10 → ℝ} {s : Fin 10 → Fin 2} (h : Crossed x e) (F : Frame x e U c d z s) (k : Fin 4) : ((at_ k).image z).card = ![3, 3, 2, 2] k := by
  rw [card_image_of_injOn fun i hi j hj t => F.log_inj h ((mem_at.1 hi).trans (mem_at.1 hj).symm) t, at_card]

/-- The four blocks of a configuration. -/
theorem Frame.blocks {U : E ≃ₗᵢ[ℝ] E} {c d : ℝ} {z : Fin 10 → ℝ} {s : Fin 10 → Fin 2} (h : Crossed x e) (F : Frame x e U c d z s) :
    K x e ≤ 16 ∧ (15 ≤ K x e → -Real.log c = -Real.log d ∧ ∃ M : Fin 4 → ℝ, (at_ 0).image z = {M 0 - 2 * -Real.log c, M 0, M 0 + 2 * -Real.log c} ∧ (at_ 1).image z = {M 1 - 2 * -Real.log c, M 1, M 1 + 2 * -Real.log c} ∧
      (at_ 2).image z = {M 2 - -Real.log c, M 2 + -Real.log c} ∧ (at_ 3).image z = {M 3 - -Real.log c, M 3 + -Real.log c} ∧ (K x e = 16 → M = ![0, 0, 0, 0]) ∧
      (K x e = 15 → ∃ w, (w = -Real.log c ∨ w = - -Real.log c) ∧ (M = ![w, w, w, w] ∨ M = ![-w, w, w, w] ∨ M = ![w, -w, w, -w] ∨ M = ![w, w, w, -w]))) :=
  four_blocks (neg_pos.2 (Real.log_neg F.cpos F.lt.1)) (neg_pos.2 (Real.log_neg F.dpos F.lt.2)) (F.card_log h 0) (F.card_log h 1) (F.card_log h 2) (F.card_log h 3) (S := K x e)
    (by rw [F.K_blocks h, image_image]; rfl)

/-- **`K ≤ 16`.** -/
theorem K_le (h : Crossed x e) : K x e ≤ 16 := by
  obtain ⟨U, c, d, z, s, F⟩ := exists_frame h
  exact (F.blocks h).1

/-- From 15 contacts on: `c = d = 1/√2`, and equally spaced logarithms. -/
theorem Frame.spaced {U : E ≃ₗᵢ[ℝ] E} {c d : ℝ} {z : Fin 10 → ℝ} {s : Fin 10 → Fin 2} (h : Crossed x e) (F : Frame x e U c d z s) (k : 15 ≤ K x e) : c = (√2)⁻¹ ∧ d = (√2)⁻¹ ∧
    ∃ M : Fin 4 → ℝ, (∀ k, (at_ k).image z = (at_ k).image (pat step M)) ∧ (K x e = 16 → M = ![0, 0, 0, 0]) ∧
      (K x e = 15 → ∃ w, (w = step ∨ w = -step) ∧ (M = ![w, w, w, w] ∨ M = ![-w, w, w, w] ∨ M = ![w, -w, w, -w] ∨ M = ![w, w, w, -w])) := by
  obtain ⟨cd, M, h0, h1, h2, h3, h4, h5⟩ := (F.blocks h).2 k
  have cd : c = d := Real.log_injOn_pos F.cpos F.dpos (neg_injective cd)
  have c2 : c = (√2)⁻¹ := by
    have o := F.one; rw [← cd] at o
    have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine (sq_eq_sq₀ F.cpos.le (by positivity)).1 ?_
    rw [inv_pow, s2]; linarith
  have st : -Real.log c = step := by rw [c2, Real.log_inv, neg_neg]; rfl
  rw [st] at h0 h1 h2 h3 h5
  have p := pat_image (s := step) M
  refine ⟨c2, cd ▸ c2, M, fun k => ?_, h4, h5⟩
  fin_cases k
  exacts [h0.trans p.1.symm, h1.trans p.2.1.symm, h2.trans p.2.2.1.symm, h3.trans p.2.2.2.symm]

/-- The rays of the configuration and their coordinates. -/
theorem Frame.same {U : E ≃ₗᵢ[ℝ] E} {c d : ℝ} {z : Fin 10 → ℝ} {s : Fin 10 → Fin 2} (h : Crossed x e) (F : Frame x e U c d z s) [DecidableEq V] : SamePlaces x (ExtremeEights.old e) (pos c d z) univ := by
  have back : ∀ a b : Fin 2, a - b + b = a := by decide
  refine ⟨U, fun v hv => ?_, fun n _ => ?_⟩
  · rw [h.old_eq] at hv
    obtain ⟨n | ⟨i, a⟩, -, rfl⟩ := mem_image.1 hv
    · exact ⟨_, mem_univ _, F.five n⟩
    · refine ⟨.inr (i, a - s i), mem_univ _, ?_⟩
      have := F.leaves i (a - s i); rwa [back] at this
  · rw [h.old_eq]
    rcases n with n | ⟨i, a⟩
    · exact ⟨_, mem_image_of_mem _ (mem_univ (.inl n)), F.five n⟩
    · exact ⟨name e (.inr (i, a + s i)), mem_image_of_mem _ (mem_univ (Sum.inr (i, a + s i))), F.leaves i a⟩

theorem pos16_pat : pos16 = pos (√2)⁻¹ (√2)⁻¹ (pat step ![0, 0, 0, 0]) := by
  unfold pos16; congr 1; ext i; fin_cases i <;> simp [pat, star, off]

theorem pos15_pat : pos15 = pos (√2)⁻¹ (√2)⁻¹ (pat step ![step, step, step, step]) := by
  unfold pos15; congr 1; ext i; fin_cases i <;> simp [pat, star, off] <;> ring

/-- **`K = 16`: the 25 rays are those of Conway and Kochen**, up to an orthogonal map. -/
theorem sixteen [DecidableEq V] (h : Crossed x e) (k : K x e = 16) : SamePlaces x (ExtremeEights.old e) Exchange.Examples.ck places := by
  obtain ⟨U, c, d, z, s, F⟩ := exists_frame h
  obtain ⟨rfl, rfl, M, hM, m, -⟩ := F.spaced h (by omega)
  refine (F.same h).trans ((same_logs hM).trans ?_)
  rw [m k, ← pos16_pat]; exact pos16_ck

/-- **`K = 15`: the 25 rays have the positions `pos15`**, up to an orthogonal map. -/
theorem fifteen [DecidableEq V] (h : Crossed x e) (k : K x e = 15) : SamePlaces x (ExtremeEights.old e) pos15 univ := by
  obtain ⟨U, c, d, z, s, F⟩ := exists_frame h
  obtain ⟨rfl, rfl, M, hM, -, m⟩ := F.spaced h (by omega)
  refine (F.same h).trans ((same_logs hM).trans ?_)
  obtain ⟨w, hw, m⟩ := m k
  rw [pos15_pat]
  -- first all middles equal to `w` or `-w`
  have al : ∀ w, w = step ∨ w = -step → SamePlaces (pos (√2)⁻¹ (√2)⁻¹ (pat step ![w, w, w, w])) univ (pos (√2)⁻¹ (√2)⁻¹ (pat step ![step, step, step, step])) univ := by
    rintro w (rfl | rfl)
    · exact ⟨LinearIsometryEquiv.refl ℝ E, fun v _ => ⟨v, mem_univ _, 1, one_ne_zero, by simp⟩, fun v _ => ⟨v, mem_univ _, 1, one_ne_zero, by simp⟩⟩
    · have := flipped (c := (√2)⁻¹) (d := (√2)⁻¹) (s := step) (x := -step) (y := -step) (g := -step) (h := -step); simpa only [neg_neg] using this
  have nw : -w = step ∨ -w = -step := by rcases hw with rfl | rfl <;> simp
  rcases m with rfl | rfl | rfl | rfl
  · exact al w hw
  · have := mirrored (c := (√2)⁻¹) (s := step) (x := -w) (y := w) (g := w) (h := w); rw [neg_neg] at this
    exact this.trans (al w hw)
  · have := turned (c := (√2)⁻¹) (s := step) (x := w) (y := -w) (g := w) (h := -w); rw [neg_neg] at this
    exact this.trans (al w hw)
  · have a := turned (c := (√2)⁻¹) (s := step) (x := w) (y := w) (g := w) (h := -w); rw [neg_neg] at a
    have b := mirrored (c := (√2)⁻¹) (s := step) (x := -w) (y := w) (g := w) (h := w); rw [neg_neg] at b
    exact a.trans (b.trans (al w hw))

/-- **From 15 contacts on the centres `X` and `C` are at 45 degrees** (so all neighbours in the plane of the four centres). -/
theorem centres45 (h : Crossed x e) (k : 15 ≤ K x e) : 2 * ⟪x (centre e 0), x (centre e 2)⟫_ℝ ^ 2 = ‖x (centre e 0)‖ ^ 2 * ‖x (centre e 2)‖ ^ 2 := by
  obtain ⟨U, c, d, z, s, F⟩ := exists_frame h
  obtain ⟨rfl, rfl, -⟩ := F.spaced h k
  obtain ⟨r, r0, h1⟩ := F.five 1; obtain ⟨r', r0', h2⟩ := F.five 3
  rw [show centre e 0 = name e (.inl 1) from rfl, show centre e 2 = name e (.inl 3) from rfl, h1, h2, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left, real_inner_smul_right, U.inner_map_map]
  rw [show pos (√2)⁻¹ (√2)⁻¹ z (.inl 1) = !₂[1, 0, 0] from rfl, show pos (√2)⁻¹ (√2)⁻¹ z (.inl 3) = !₂[(√2)⁻¹, (√2)⁻¹, 0] from rfl, inner3, inner3, inner3]
  simp; field_simp; norm_num

end CrossedStars
