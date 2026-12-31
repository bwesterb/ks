import OneCopy.Axis

/-! # Three bodies of one copy at right angles to three bodies of the other -/

open TriangleRules BowTies BalancedCuts
open scoped InnerProductSpace

namespace OneCopy

variable {U V : E ≃ₗᵢ[ℝ] E}

theorem frame_orthonormal {p : List (ℤ × ℤ × ℤ)} (hp : p ∈ frames) : Orthonormal ℝ fun i : Fin 3 => U (vec (whole (p.getD i 0))) := by
  have key : ∀ z w : ℤ × ℤ × ℤ, ⟪U (vec (whole z)), U (vec (whole w))⟫_ℝ = Interval.dotZ z w := fun z w => by
    rw [U.inner_map_map, inner_vec]; simp [Num.val, dot, whole, Num.add, Num.mul, Interval.dotZ]
  obtain ⟨⟨h0, h1, h2, h01, h02, h12⟩, -⟩ := frames_ok p hp
  have sy : ∀ z w, Interval.dotZ z w = Interval.dotZ w z := fun z w => by simp only [Interval.dotZ]; ring
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, key]
  · simpa using congrArg (Int.cast (R := ℝ)) h0
  · simpa using congrArg (Int.cast (R := ℝ)) h01
  · simpa using congrArg (Int.cast (R := ℝ)) h02
  · simpa using congrArg (Int.cast (R := ℝ)) ((sy _ _).trans h01)
  · simpa using congrArg (Int.cast (R := ℝ)) h1
  · simpa using congrArg (Int.cast (R := ℝ)) h12
  · simpa using congrArg (Int.cast (R := ℝ)) ((sy _ _).trans h02)
  · simpa using congrArg (Int.cast (R := ℝ)) ((sy _ _).trans h12)
  · simpa using congrArg (Int.cast (R := ℝ)) h2

/-- A combination in a signed frame, with whole coordinates. -/
theorem comb_frame {p : List (ℤ × ℤ × ℤ)} {z a : ℤ × ℤ × ℤ} (h : inFrame p z = a ∨ inFrame p z = neg3 a) : ∃ k : ℝ, k ≠ 0 ∧ comb (fun i : Fin 3 => U (vec (whole (p.getD i 0)))) z = k • U (vec (whole a)) := by
  rcases h with h | h
  · refine ⟨((1 : ℤ) : ℝ), by norm_num, vec_whole U (fun i => p.getD i 0) z a 1 ?_ ?_ ?_⟩ <;> rw [one_mul, ← h] <;> rfl
  · have e : ∀ i : ℤ, -1 * i = -i := fun i => by ring
    refine ⟨((-1 : ℤ) : ℝ), by norm_num, vec_whole U (fun i => p.getD i 0) z a (-1) ?_ ?_ ?_⟩ <;> rw [e]
    · exact congrArg Prod.fst h
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => t.2.2) h

theorem mem_body {p : Ray} (h : p ∈ rays U bodyV) : ∃ a ∈ bodyZ, pt U (whole a) = p := by
  obtain ⟨v, hv, e⟩ := mem_rays.1 h
  have : bodyV = bodyZ.map whole := by decide +kernel
  rw [this] at hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  exact ⟨a, ha, e⟩

theorem good_bodyZ {a : ℤ × ℤ × ℤ} (h : a ∈ bodyZ) : Good (whole a) := (by decide +kernel : ∀ a ∈ bodyZ, Good (whole a)) a h

/-- **Three matched bodies force a common ray of the copies**. -/
theorem three_matched {y z : Fin 3 → Ray} (hy : ∀ i, y i ∈ rays U bodyV) (hz : ∀ i, z i ∈ rays V bodyV) (iy : Function.Injective y) (iz : Function.Injective z) (h : ∀ i, Orth rep (y i) (z i)) :
    ∃ a ∈ copy U, a ∈ copy V := by
  choose a ha ea using fun i => mem_body (hy i)
  choose b hb eb using fun i => mem_body (hz i)
  have ia : ∀ i j, i ≠ j → a i ≠ a j := fun i j hij e => hij (iy (by rw [← ea, ← ea, e]))
  have ib : ∀ i j, i ≠ j → b i ≠ b j := fun i j hij e => hij (iz (by rw [← eb, ← eb, e]))
  obtain ⟨p, hp, p0, p1, p2⟩ := frame_of _ (ha 0) _ (ha 1) _ (ha 2) (ia 0 1 (by decide)) (ia 0 2 (by decide)) (ia 1 2 (by decide))
  obtain ⟨q, hq, q0, q1, q2⟩ := frame_of _ (hb 0) _ (hb 1) _ (hb 2) (ib 0 1 (by decide)) (ib 0 2 (by decide)) (ib 1 2 (by decide))
  have orth : ∀ i w, (inFrame p w = a i ∨ inFrame p w = neg3 (a i)) → (inFrame q w = b i ∨ inFrame q w = neg3 (b i)) →
      ⟪comb (fun i : Fin 3 => U (vec (whole (p.getD i 0)))) w, comb (fun i : Fin 3 => V (vec (whole (q.getD i 0)))) w⟫_ℝ = 0 := by
    intro i w h1 h2
    obtain ⟨k, -, e1⟩ := comb_frame (U := U) h1
    obtain ⟨l, -, e2⟩ := comb_frame (U := V) h2
    have o := h i
    obtain ⟨r, hr, e3⟩ := rep_pt (U := U) (good_bodyZ (ha i))
    obtain ⟨s, hs, e4⟩ := rep_pt (U := V) (good_bodyZ (hb i))
    rw [Orth, ← ea, ← eb, e3, e4, inner_smul_left, inner_smul_right] at o
    have o : ⟪U (vec (whole (a i))), V (vec (whole (b i)))⟫_ℝ = 0 := by simpa [hr, hs] using o
    rw [e1, e2, inner_smul_left, inner_smul_right, o, mul_zero, mul_zero]
  obtain ⟨w, hw, s, e⟩ := axis_frames (frame_orthonormal (U := U) hp) (frame_orthonormal (U := V) hq) (orth 0 _ p0 q0) (orth 1 _ p1 q1) (orth 2 _ p2 q2)
  obtain ⟨u, hu, eu⟩ := (frames_ok p hp).2 w hw
  obtain ⟨v, hv, ev⟩ := (frames_ok q hq).2 w hw
  obtain ⟨k, k0, e1⟩ := comb_frame (U := U) eu
  obtain ⟨l, l0, e2⟩ := comb_frame (U := V) ev
  have mu : whole u ∈ YV := by rw [YV_eq]; exact List.mem_map_of_mem hu
  have mv : whole v ∈ YV := by rw [YV_eq]; exact List.mem_map_of_mem hv
  refine ⟨pt U (whole u), mem_rays.2 ⟨_, mu, rfl⟩, mem_rays.2 ⟨_, mv, ?_⟩⟩
  obtain ⟨r, hr, e3⟩ := rep_pt (U := U) (good_Y mu)
  obtain ⟨t, ht, e4⟩ := rep_pt (U := V) (good_Y mv)
  rw [e1, e2] at e
  by_contra n
  refine rep_rays.not_parallel _ _ (Ne.symm n) (t * (l⁻¹ * (s * k)) * r⁻¹) ?_
  have e5 : V (vec (whole v)) = (l⁻¹ * (s * k)) • U (vec (whole u)) := by
    rw [mul_smul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ l0, one_smul]
  rw [e4, e3, e5, smul_smul, smul_smul]
  congr 1
  field_simp

end OneCopy
