import CrossedStars.Frame

/-!
# Orthogonal maps between positions, and the comparison with Conway and Kochen (056bp47, section 1)

READ THIS.  `same_pos`: a map that takes centres to centres and leaves to leaves takes positions to positions; `turned`, `mirrored`, `flipped`: the quarter turn, the reflection in the plane, and the change of the
sign of `H`; `same_logs`: only the SETS of logarithms at the centres matter; `pos16_ck`: the positions `pos16` are the rays 0 to 22, 29, 30 of Conway and Kochen.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace CrossedStars

theorem SamePlaces.trans {V W T : Type} {x : V → E} {y : W → E} {w : T → E} {Q : Finset V} {S : Finset W} {R : Finset T} (h : SamePlaces x Q y S) (h' : SamePlaces y S w R) : SamePlaces x Q w R := by
  obtain ⟨U, a, b⟩ := h; obtain ⟨U', a', b'⟩ := h'
  have m : ∀ {u v w : E} {r r' : ℝ}, u = r • U v → v = r' • U' w → u = (r * r') • (U'.trans U) w := fun h h' => by rw [h, h', map_smul, smul_smul]; rfl
  refine ⟨U'.trans U, fun v hv => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, r, r0, h⟩ := a v hv; obtain ⟨j, hj, r', r0', h'⟩ := a' i hi
    exact ⟨j, hj, r * r', mul_ne_zero r0 r0', m h h'⟩
  · obtain ⟨j, hj, r', r0', h'⟩ := b' i hi; obtain ⟨v, hv, r, r0, h⟩ := b j hj
    exact ⟨v, hv, r * r', mul_ne_zero r0 r0', m h h'⟩

/-- The vector of a centre and of a leaf. -/
def cvec (c d : ℝ) (k : Fin 4) : E := !₂[(cen c d k).1, (cen c d k).2, 0]
noncomputable def lvec (c d : ℝ) (k : Fin 4) (w : ℝ) (a : Fin 2) : E := !₂[(dir c d k).1, (dir c d k).2, if a = 0 then Real.exp w else -Real.exp (-w)]

variable {c d : ℝ}

/-- **Maps of positions.** -/
theorem same_pos (U : E ≃ₗᵢ[ℝ] E) (p : Fin 4 → Fin 4) (sg : Fin 4 → ℤ) (f : Fin 4 → Fin 2) (hp : ∀ k, ∃ k', p k' = k) (hH : ∃ r : ℝ, r ≠ 0 ∧ (!₂[0, 0, 1] : E) = r • U !₂[0, 0, 1])
    (hc : ∀ k, ∃ r : ℝ, r ≠ 0 ∧ cvec c d k = r • U (cvec c d (p k))) (hl : ∀ k w a, ∃ r : ℝ, r ≠ 0 ∧ lvec c d k w a = r • U (lvec c d (p k) (sg k * w) (a + f k))) {z z' : Fin 10 → ℝ}
    (h1 : ∀ i, ∃ j, star j = p (star i) ∧ z' j = sg (star i) * z i) (h2 : ∀ j, ∃ i, star j = p (star i) ∧ z' j = sg (star i) * z i) : SamePlaces (pos c d z) univ (pos c d z') univ := by
  have back : ∀ a b : Fin 2, a + b + b = a := by decide
  refine ⟨U, fun v _ => ?_, fun v _ => ?_⟩
  · rcases v with v | ⟨i, a⟩
    · refine Fin.cases ⟨.inl 0, mem_univ _, hH⟩ (fun k => ⟨.inl (p k).succ, mem_univ _, hc k⟩) v
    · obtain ⟨j, j1, j2⟩ := h1 i
      obtain ⟨r, r0, h⟩ := hl (star i) (z i) a
      exact ⟨.inr (j, a + f (star i)), mem_univ _, r, r0, h.trans (by rw [← j1, ← j2]; rfl)⟩
  · rcases v with v | ⟨j, a⟩
    · refine Fin.cases ⟨.inl 0, mem_univ _, hH⟩ (fun k => ?_) v
      obtain ⟨k', rfl⟩ := hp k
      exact ⟨.inl k'.succ, mem_univ _, hc k'⟩
    · obtain ⟨i, j1, j2⟩ := h2 j
      obtain ⟨r, r0, h⟩ := hl (star i) (z i) (a + f (star i))
      rw [back] at h
      exact ⟨.inr (i, a + f (star i)), mem_univ _, r, r0, h.trans (by rw [← j1, ← j2]; rfl)⟩

/-- The offsets in the stars. -/
def off : Fin 10 → ℤ := ![-2, 0, 2, -2, 0, 2, -1, 1, -1, 1]
/-- Equally spaced logarithms with the middles `M`. -/
def pat (s : ℝ) (M : Fin 4 → ℝ) (i : Fin 10) : ℝ := M (star i) + s * off i

/-- A linear isometry with given axes. -/
theorem turn {X Y H : E} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hH : ‖H‖ = 1) (XY : ⟪X, Y⟫_ℝ = 0) (XH : ⟪X, H⟫_ℝ = 0) (YH : ⟪Y, H⟫_ℝ = 0) : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ a b c : ℝ, U !₂[a, b, c] = a • X + b • Y + c • H := by
  obtain ⟨B, B0, B1, B2⟩ := axes hX hY hH XY XH YH
  exact ⟨B.repr.symm, fun a b c => by rw [← B.sum_repr_symm, Fin.sum_univ_three, B0, B1, B2]; simp⟩

theorem norm_one {v : E} (h : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1) : ‖v‖ = 1 := by
  rw [← inner3, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg v]

/-- The three signed permutations. -/
theorem quarter : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ a b c : ℝ, U !₂[a, b, c] = !₂[b, -a, c] := by
  obtain ⟨U, h⟩ := turn (X := !₂[0, -1, 0]) (Y := !₂[1, 0, 0]) (H := !₂[0, 0, 1]) (norm_one (by simp)) (norm_one (by simp)) (norm_one (by simp)) (by rw [inner3]; simp) (by rw [inner3]; simp) (by rw [inner3]; simp)
  exact ⟨U, fun a b c => by rw [h]; ext i; fin_cases i <;> simp⟩
theorem mirror : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ a b c : ℝ, U !₂[a, b, c] = !₂[a, -b, c] := by
  obtain ⟨U, h⟩ := turn (X := !₂[1, 0, 0]) (Y := !₂[0, -1, 0]) (H := !₂[0, 0, 1]) (norm_one (by simp)) (norm_one (by simp)) (norm_one (by simp)) (by rw [inner3]; simp) (by rw [inner3]; simp) (by rw [inner3]; simp)
  exact ⟨U, fun a b c => by rw [h]; ext i; fin_cases i <;> simp⟩
theorem flip : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ a b c : ℝ, U !₂[a, b, c] = !₂[a, b, -c] := by
  obtain ⟨U, h⟩ := turn (X := !₂[1, 0, 0]) (Y := !₂[0, 1, 0]) (H := !₂[0, 0, -1]) (norm_one (by simp)) (norm_one (by simp)) (norm_one (by simp)) (by rw [inner3]; simp) (by rw [inner3]; simp) (by rw [inner3]; simp)
  exact ⟨U, fun a b c => by rw [h]; ext i; fin_cases i <;> simp⟩

/-- The logarithms of equally spaced stars under a map with signs. -/
theorem pat_move {p : Fin 4 → Fin 4} {sg : Fin 4 → ℤ} {s : ℝ} {M M' : Fin 4 → ℝ} (hM : ∀ k, M' (p k) = sg k * M k)
    (o1 : ∀ i, ∃ j, star j = p (star i) ∧ off j = sg (star i) * off i) (o2 : ∀ j, ∃ i, star j = p (star i) ∧ off j = sg (star i) * off i) :
    (∀ i, ∃ j, star j = p (star i) ∧ pat s M' j = sg (star i) * pat s M i) ∧ ∀ j, ∃ i, star j = p (star i) ∧ pat s M' j = sg (star i) * pat s M i := by
  have k : ∀ i j, star j = p (star i) ∧ off j = sg (star i) * off i → star j = p (star i) ∧ pat s M' j = sg (star i) * pat s M i := fun i j h => ⟨h.1, by unfold pat; rw [h.1, h.2, hM]; push_cast; ring⟩
  exact ⟨fun i => (o1 i).imp fun j => k i j, fun j => (o2 j).imp fun i => k i j⟩

/-- **A quarter turn**: `X → Y → X`, `C → D → C`. -/
theorem turned {s x y g h : ℝ} : SamePlaces (pos c c (pat s ![x, y, g, h])) univ (pos c c (pat s ![-y, x, -h, g])) univ := by
  obtain ⟨U, hU⟩ := quarter
  have m := pat_move (p := ![1, 0, 3, 2]) (sg := ![1, -1, 1, -1]) (s := s) (M := ![x, y, g, h]) (M' := ![-y, x, -h, g]) (by intro k; fin_cases k <;> simp) (by decide) (by decide)
  refine same_pos U ![1, 0, 3, 2] ![1, -1, 1, -1] ![0, 1, 0, 1] (by decide) ⟨1, one_ne_zero, by rw [hU]; simp⟩ (fun k => ⟨![1, -1, 1, -1] k, by fin_cases k <;> simp, ?_⟩) (fun k w a => ⟨![1, -1, 1, -1] k, by fin_cases k <;> simp, ?_⟩) m.1 m.2
  · unfold cvec; rw [hU]; fin_cases k <;> ext i <;> fin_cases i <;> simp [cen]
  · unfold lvec; rw [hU]; fin_cases k <;> rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> ext i <;> fin_cases i <;> simp [dir]

/-- **The reflection** `C ↔ D`. -/
theorem mirrored {s x y g h : ℝ} : SamePlaces (pos c c (pat s ![x, y, g, h])) univ (pos c c (pat s ![-x, y, h, g])) univ := by
  obtain ⟨U, hU⟩ := mirror
  have m := pat_move (p := ![0, 1, 3, 2]) (sg := ![-1, 1, 1, 1]) (s := s) (M := ![x, y, g, h]) (M' := ![-x, y, h, g]) (by intro k; fin_cases k <;> simp) (by decide) (by decide)
  refine same_pos U ![0, 1, 3, 2] ![-1, 1, 1, 1] ![1, 0, 0, 0] (by decide) ⟨1, one_ne_zero, by rw [hU]; simp⟩ (fun k => ⟨![1, -1, -1, -1] k, by fin_cases k <;> simp, ?_⟩) (fun k w a => ⟨![-1, 1, 1, 1] k, by fin_cases k <;> simp, ?_⟩) m.1 m.2
  · unfold cvec; rw [hU]; fin_cases k <;> ext i <;> fin_cases i <;> simp [cen]
  · unfold lvec; rw [hU]; fin_cases k <;> rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> ext i <;> fin_cases i <;> simp [dir]

/-- **The other sign of `H`.** -/
theorem flipped {s x y g h : ℝ} : SamePlaces (pos c d (pat s ![x, y, g, h])) univ (pos c d (pat s ![-x, -y, -g, -h])) univ := by
  obtain ⟨U, hU⟩ := flip
  have m := pat_move (p := id) (sg := fun _ => -1) (s := s) (M := ![x, y, g, h]) (M' := ![-x, -y, -g, -h]) (by intro k; fin_cases k <;> simp) (by decide) (by decide)
  refine same_pos U id (fun _ => -1) (fun _ => 1) (fun k => ⟨k, rfl⟩) ⟨-1, by norm_num, by rw [hU]; ext i; fin_cases i <;> simp⟩ (fun k => ⟨1, one_ne_zero, ?_⟩) (fun k w a => ⟨1, one_ne_zero, ?_⟩) m.1 m.2
  · unfold cvec; rw [hU]; simp
  · unfold lvec; rw [hU]; rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> simp

/-- **Only the sets of logarithms matter.** -/
theorem same_logs {z z' : Fin 10 → ℝ} (h : ∀ k, (univ.filter fun i => star i = k).image z = (univ.filter fun i => star i = k).image z') : SamePlaces (pos c d z) univ (pos c d z') univ := by
  have g : ∀ {z z' : Fin 10 → ℝ}, (∀ k, (univ.filter fun i => star i = k).image z = (univ.filter fun i => star i = k).image z') → ∀ i, ∃ j, star j = star i ∧ z' j = z i := fun {z z'} h i => by
    obtain ⟨j, hj, e⟩ := mem_image.1 (show z i ∈ (univ.filter fun j => star j = star i).image z' by rw [← h (star i)]; exact mem_image_of_mem z (mem_filter.2 ⟨mem_univ i, rfl⟩))
    exact ⟨j, (mem_filter.1 hj).2, e⟩
  refine same_pos (LinearIsometryEquiv.refl ℝ E) id (fun _ => 1) (fun _ => 0) (fun k => ⟨k, rfl⟩) ⟨1, one_ne_zero, by simp⟩ (fun k => ⟨1, one_ne_zero, by simp⟩) (fun k w a => ⟨1, one_ne_zero, by simp⟩) (fun i => ?_) fun j => ?_
  · obtain ⟨j, h1, h2⟩ := g h i; exact ⟨j, h1, by simpa using h2⟩
  · obtain ⟨i, h1, h2⟩ := g (fun k => (h k).symm) j; exact ⟨i, h1.symm, by simpa using h2.symm⟩

/-- The logarithms of equally spaced stars. -/
theorem pat_image {s : ℝ} (M : Fin 4 → ℝ) : (univ.filter fun i => star i = 0).image (pat s M) = {M 0 - 2 * s, M 0, M 0 + 2 * s} ∧ (univ.filter fun i => star i = 1).image (pat s M) = {M 1 - 2 * s, M 1, M 1 + 2 * s} ∧
    (univ.filter fun i => star i = 2).image (pat s M) = {M 2 - s, M 2 + s} ∧ (univ.filter fun i => star i = 3).image (pat s M) = {M 3 - s, M 3 + s} := by
  have a : (univ.filter fun i => star i = 0) = {0, 1, 2} ∧ (univ.filter fun i => star i = 1) = {3, 4, 5} ∧ (univ.filter fun i => star i = 2) = {6, 7} ∧ (univ.filter fun i => star i = 3) = {8, 9} := by decide
  rw [a.1, a.2.1, a.2.2.1, a.2.2.2]
  have p : pat s M = ![M 0 - 2 * s, M 0, M 0 + 2 * s, M 1 - 2 * s, M 1, M 1 + 2 * s, M 2 - s, M 2 + s, M 3 - s, M 3 + s] := by ext i; fin_cases i <;> simp [pat, star, off] <;> ring
  rw [p]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [image_insert, image_singleton] <;> rfl

/-! ### Conway and Kochen -/

theorem exp_step : Real.exp (step * -2) = 2⁻¹ ∧ Real.exp (step * 2) = 2 ∧ Real.exp step = √2 ∧ Real.exp (-step) = (√2)⁻¹ := by
  have h : Real.exp step = √2 := Real.exp_log (by positivity)
  have h2 : Real.exp (step * 2) = 2 := by rw [mul_two, Real.exp_add, h, Real.mul_self_sqrt (by norm_num)]
  exact ⟨by rw [mul_neg, Real.exp_neg, h2], h2, h, by rw [Real.exp_neg, h]⟩

/-- The label of each position. -/
def label : Fin 5 ⊕ Fin 10 × Fin 2 → Fin 31 := Sum.elim ![0, 15, 3, 20, 10] fun p => ![![7, 1], ![4, 2], ![5, 6], ![29, 17], ![14, 16], ![13, 30], ![9, 12], ![8, 11], ![19, 22], ![18, 21]] p.1 p.2
/-- and the factor. -/
noncomputable def factor : Fin 5 ⊕ Fin 10 × Fin 2 → ℝ := Sum.elim ![1, 1, 1, (√2)⁻¹, -(√2)⁻¹] fun p => ![![2⁻¹, 1], ![1, 1], ![1, 2⁻¹], ![-2⁻¹, -1], ![-1, -1], ![-1, -2⁻¹], ![-(√2)⁻¹, -(√2)⁻¹], ![-(√2)⁻¹, -(√2)⁻¹], ![-(√2)⁻¹, -(√2)⁻¹], ![-(√2)⁻¹, -(√2)⁻¹]] p.1 p.2

theorem label_places : (∀ n, label n ∈ places) ∧ ∀ i ∈ places, ∃ n, label n = i := by
  have a : ∀ n, (label n).1 ≤ 22 ∨ 29 ≤ (label n).1 := by decide
  have b : ∀ i : Fin 31, i.1 ≤ 22 ∨ 29 ≤ i.1 → ∃ n, label n = i := by decide +kernel
  exact ⟨fun n => mem_filter.2 ⟨mem_univ _, a n⟩, fun i hi => b i (mem_filter.1 hi).2⟩

theorem factor_ne (n) : factor n ≠ 0 := by
  have : (√2)⁻¹ ≠ 0 := by positivity
  rcases n with n | ⟨i, a⟩
  · fin_cases n <;> simp [factor]
  · fin_cases i <;> fin_cases a <;> simp [factor]

theorem pos16_eq (n) : pos16 n = factor n • Exchange.Examples.ck (label n) := by
  obtain ⟨h1, h2, h3, h4⟩ := exp_step
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s0 : √2 ≠ 0 := by positivity
  have t : √2 = (√2)⁻¹ * 2 := by field_simp; linarith
  rcases n with n | ⟨i, a⟩
  · refine Fin.cases ?_ (fun k => ?_) n
    · ext j; fin_cases j <;> simp [pos16, pos, factor, label, Exchange.Examples.ck, Exchange.Examples.vec, Exchange.Examples.z, Exchange.Examples.rays]
    show (!₂[(cen (√2)⁻¹ (√2)⁻¹ k).1, (cen (√2)⁻¹ (√2)⁻¹ k).2, 0] : E) = _
    fin_cases k <;> ext j <;> fin_cases j <;> simp [cen, factor, label, Exchange.Examples.ck, Exchange.Examples.vec, Exchange.Examples.z, Exchange.Examples.rays]
  · fin_cases i <;> fin_cases a <;> ext j <;> fin_cases j <;>
      simp [pos16, pos, dir, star, factor, label, Exchange.Examples.ck, Exchange.Examples.vec, Exchange.Examples.z, Exchange.Examples.rays, h1, h2, h3, h4, Real.exp_neg] <;> linarith

/-- **The positions for `K = 16` are the rays 0 to 22, 29, 30 of Conway and Kochen.** -/
theorem pos16_ck : SamePlaces pos16 univ Exchange.Examples.ck places := by
  refine ⟨LinearIsometryEquiv.refl ℝ E, fun n _ => ⟨label n, label_places.1 n, factor n, factor_ne n, pos16_eq n⟩, fun i hi => ?_⟩
  obtain ⟨n, rfl⟩ := label_places.2 i hi
  exact ⟨n, mem_univ _, factor n, factor_ne n, pos16_eq n⟩

end CrossedStars
