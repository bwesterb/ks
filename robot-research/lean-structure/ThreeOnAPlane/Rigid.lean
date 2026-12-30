import ThreeOnAPlane.ExampleB

/-! # The two graphs A and B have one placement each (math-model 053, sections 4 and 5)

Hypotheses: 21 vectors on different lines with the right angles of the graph; 17, 18, 19 are the marked rays, 20 is
their common perpendicular.  First the algebra for the first few rays, then the rest one after the other: each is at a
right angle to two that are known already. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive

namespace ThreeOnAPlane

/-- The vectors `z 0, ..., z (n-1)` are nonzero, on different lines, and have the right angles of the table. -/
structure Fits (rows : List ℕ) (n : ℕ) (z : ℕ → E) : Prop where
  ne_zero : ∀ i < n, z i ≠ 0
  not_parallel : ∀ i < n, ∀ j < n, i ≠ j → ∀ r : ℝ, z j ≠ r • z i
  orth : ∀ i < n, ∀ j < n, bit rows i j = true → ⟪z i, z j⟫_ℝ = 0

/-- The right angles required in case A (without 14-19). -/
def graphA : List ℕ :=
  [131286, 204801, 262937, 299012, 524325, 527376, 5249, 49217, 10756, 82180, 6240, 9504, 1096, 2306, 98944, 16520,
    16898, 1048579, 1048588, 1048624, 917504]
/-- The right angles required in case B (without 2-14). -/
def graphB : List ℕ :=
  [131142, 131217, 262217, 295684, 524450, 529680, 6149, 27154, 1576, 2440, 8480, 4800, 100448, 17536, 73856, 69640,
    53248, 1048579, 1048588, 1048624, 917504]

theorem Fits.map {rows : List ℕ} {n : ℕ} {z : ℕ → E} (h : Fits rows n z) (L : E ≃ₗᵢ[ℝ] E) :
    Fits rows n fun i => L (z i) where
  ne_zero i hi := (map_ne_zero_iff L L.injective).2 (h.ne_zero i hi)
  not_parallel i hi j hj hij r e := h.not_parallel i hi j hj hij r (L.injective (by rw [e, map_smul]))
  orth i hi j hj hb := by rw [L.inner_map_map]; exact h.orth i hi j hj hb

/-- A vector at right angles to two independent known directions is known. -/
theorem stepv {u v w m1 m2 m : E} (h1 : Dir u m1) (h2 : Dir v m2) (hu : u ≠ 0) (hv : ∀ r : ℝ, v ≠ r • u) (hw : w ≠ 0)
    (o1 : ⟪w, u⟫_ℝ = 0) (o2 : ⟪w, v⟫_ℝ = 0) (hm : m ≠ 0) (e1 : ⟪m, m1⟫_ℝ = 0) (e2 : ⟪m, m2⟫_ℝ = 0) : Dir w m := by
  obtain ⟨r, e⟩ := BowTies.perp_unique hu hm hv (((Dir.refl m).inner h1).2 e1) (((Dir.refl m).inner h2).2 e2) o1 o2
  exact ⟨r, by rintro rfl; exact hw (by rw [e, zero_smul]), e⟩

variable {rows rows' : List ℕ} {n : ℕ} {z X : ℕ → E}

/-- The finite condition: every `(k, i, j)` of the list has `i ≠ j` known before, and `k` at a right angle to both in
both tables. -/
def chain (rows rows' : List ℕ) (n : ℕ) : List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | known, [] => (List.range n).all fun i => known.contains i
  | known, (k, i, j) :: T => (known.contains i && known.contains j && !Nat.beq i j && Nat.blt k n && Nat.blt i n &&
      Nat.blt j n && bit rows k i && bit rows k j && bit rows' k i && bit rows' k j) && chain rows rows' n (k :: known) T

/-- **Propagation**: from the known labels to all. -/
theorem propagate (hz : Fits rows n z) (hX : IsTable rows' n X) (hX0 : ∀ i < n, X i ≠ 0) :
    ∀ (T : List (ℕ × ℕ × ℕ)) (known : List ℕ), chain rows rows' n known T = true →
      (∀ i ∈ known, Dir (z i) (X i)) → ∀ i < n, Dir (z i) (X i) := by
  intro T
  induction T with
  | nil =>
    intro known h hk i hi
    rw [chain, List.all_eq_true] at h
    exact hk i (by simpa using h i (List.mem_range.2 hi))
  | cons t T ih =>
    obtain ⟨k, i, j⟩ := t
    intro known h hk
    simp only [chain, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ki, kj⟩, ij⟩, lk⟩, li⟩, lj⟩, b1⟩, b2⟩, b3⟩, b4⟩, h⟩ := h
    have ij : i ≠ j := fun e => by rw [e] at ij; simp at ij
    refine ih (k :: known) h fun m hm => ?_
    rcases List.mem_cons.1 hm with rfl | hm
    · exact stepv (hk i ki) (hk j kj) (hz.ne_zero i li) (hz.not_parallel i li j lj ij) (hz.ne_zero _ lk)
        (hz.orth _ lk i li b1) (hz.orth _ lk j lj b2) (hX0 _ lk) ((hX _ lk i li).2 b3) ((hX _ lk j lj).2 b4)
    · exact hk m hm

/-! ### Directions in a coordinate plane -/

/-- A nonzero vector whose first coordinate is 0. -/
theorem dir0 {w : E} (h0 : w 0 = 0) (h1 : w 1 ≠ 0) (h2 : w 2 ≠ 0) (hs : 0 ≤ w 1 * w 2) :
    ∃ b : ℝ, 0 < b ∧ Dir w (vec 0 b 1) := by
  have k3 : 0 < w 1 * w 2 := lt_of_le_of_ne hs (mul_ne_zero h1 h2).symm
  refine ⟨w 1 / w 2, ?_, w 2, h2, ?_⟩
  · rw [show w 1 / w 2 = (w 1 * w 2) / (w 2) ^ 2 by field_simp]; positivity
  · rw [smul_vec, mul_div_cancel₀ _ h2]; conv_lhs => rw [eq_vec w, h0]
    simp

/-- The same with the second coordinate 0. -/
theorem dir1 {w : E} (h0 : w 1 = 0) (h1 : w 0 ≠ 0) (h2 : w 2 ≠ 0) (hs : 0 ≤ w 0 * w 2) :
    ∃ b : ℝ, 0 < b ∧ Dir w (vec b 0 1) := by
  have k3 : 0 < w 0 * w 2 := lt_of_le_of_ne hs (mul_ne_zero h1 h2).symm
  refine ⟨w 0 / w 2, ?_, w 2, h2, ?_⟩
  · rw [show w 0 / w 2 = (w 0 * w 2) / (w 2) ^ 2 by field_simp]; positivity
  · rw [smul_vec, mul_div_cancel₀ _ h2]; conv_lhs => rw [eq_vec w, h0]
    simp

/-- The same with the third coordinate 0, no signs. -/
theorem dir2 {w : E} (h0 : w 2 = 0) (h1 : w 0 ≠ 0) (h2 : w 1 ≠ 0) : ∃ c : ℝ, c ≠ 0 ∧ Dir w (vec 1 c 0) := by
  refine ⟨w 1 / w 0, div_ne_zero h2 h1, w 0, h1, ?_⟩
  rw [smul_vec, mul_div_cancel₀ _ h1]; conv_lhs => rw [eq_vec w, h0]
  simp

/-- What a frame gives: a coordinate is 0 at a right angle to its axis, and two coordinates 0 is on the third axis. -/
theorem axis_facts (hz : Fits rows n z) {i0 i1 i2 : ℕ} (l0 : i0 < n) (l1 : i1 < n) (l2 : i2 < n)
    (h0 : Dir (z i0) (vec 1 0 0)) (h1 : Dir (z i1) (vec 0 1 0)) (h2 : Dir (z i2) (vec 0 0 1)) {k : ℕ} (hk : k < n) :
    (⟪z k, z i0⟫_ℝ = 0 → z k 0 = 0) ∧ (⟪z k, z i1⟫_ℝ = 0 → z k 1 = 0) ∧ (⟪z k, z i2⟫_ℝ = 0 → z k 2 = 0) ∧
    (k ≠ i0 → ¬(z k 1 = 0 ∧ z k 2 = 0)) ∧ (k ≠ i1 → ¬(z k 0 = 0 ∧ z k 2 = 0)) ∧
    (k ≠ i2 → ¬(z k 0 = 0 ∧ z k 1 = 0)) := by
  have par : ∀ {i m}, i < n → k ≠ i → Dir (z i) m → ∀ r : ℝ, z k ≠ r • m := by
    rintro i m hi hki ⟨s, hs, e⟩ r e'
    refine hz.not_parallel i hi k hk (Ne.symm hki) (r / s) ?_
    rw [e, e', smul_smul, div_mul_cancel₀ _ hs]
  have co : ∀ {i a b c}, Dir (z i) (vec a b c) → ⟪z k, z i⟫_ℝ = 0 → z k 0 * a + z k 1 * b + z k 2 * c = 0 := by
    intro i a b c h h0
    rw [(Dir.refl _).inner h, eq_vec (z k), inner_vec] at h0
    exact h0
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun hn h => ?_, fun hn h => ?_, fun hn h => ?_⟩
  · simpa using co h0 h
  · simpa using co h1 h
  · simpa using co h2 h
  · refine par l0 hn h0 (z k 0) ?_
    rw [smul_vec]; conv_lhs => rw [eq_vec (z k), h.1, h.2]
    simp
  · refine par l1 hn h1 (z k 1) ?_
    rw [smul_vec]; conv_lhs => rw [eq_vec (z k), h.1, h.2]
    simp
  · refine par l2 hn h2 (z k 2) ?_
    rw [smul_vec]; conv_lhs => rw [eq_vec (z k), h.1, h.2]
    simp

/-! ### Case B -/

/-- **Case B, the algebra** (section 4 of the text; here `a = 1/y`, `b = 1/x`). -/
theorem coordsB_unique (hz : Fits graphB 21 z) (h0 : Dir (z 0) (vec 1 0 0)) (h1 : Dir (z 1) (vec 0 1 0))
    (h17 : Dir (z 17) (vec 0 0 1)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d2 : Dir (z 2) (vec 0 b 1))
    (d4 : Dir (z 4) (vec a 0 1)) : a = axis0 ∧ b = axis1 := by
  have st : ∀ {i j k : ℕ} {m1 m2 m : E}, (Nat.blt i 21 && Nat.blt j 21 && Nat.blt k 21 && !Nat.beq i j &&
      bit graphB k i && bit graphB k j) = true → Dir (z i) m1 → Dir (z j) m2 → m ≠ 0 → ⟪m, m1⟫_ℝ = 0 → ⟪m, m2⟫_ℝ = 0 →
      Dir (z k) m := by
    intro i j k m1 m2 m h g1 g2 hm e1 e2
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨li, lj⟩, lk⟩, ij⟩, b1⟩, b2⟩ := h
    have ij : i ≠ j := fun e => by rw [e] at ij; simp at ij
    exact stepv g1 g2 (hz.ne_zero i li) (hz.not_parallel i li j lj ij) (hz.ne_zero _ lk) (hz.orth _ lk i li b1)
      (hz.orth _ lk j lj b2) hm e1 e2
  have eq : ∀ {i j : ℕ} {a b c a' b' c' : ℝ}, (Nat.blt i 21 && Nat.blt j 21 && bit graphB i j) = true →
      Dir (z i) (vec a b c) → Dir (z j) (vec a' b' c') → a * a' + b * b' + c * c' = 0 := by
    intro i j a b c a' b' c' h g1 g2
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    rw [← inner_vec, ← g1.inner g2]; exact hz.orth i h.1.1 j h.1.2 h.2
  have d6 : Dir (z 6) (vec 0 b (-b ^ 2)) := st (i := 0) (j := 2) (by decide) h0 d2 (vec_ne (by simp [hb.ne']))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d7 : Dir (z 7) (vec a 0 (-a ^ 2)) := st (i := 1) (j := 4) (by decide) h1 d4 (vec_ne (by simp [ha.ne']))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d11 : Dir (z 11) (vec a b 1) := st (i := 6) (j := 7) (by decide) d6 d7 (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d9 : Dir (z 9) (vec (b ^ 2 * a) (-(1 + a ^ 2) * b) (b ^ 2)) := st (i := 7) (j := 11) (by decide) d7 d11
    (vec_ne (by simp [hb.ne'])) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d12 : Dir (z 12) (vec (-(1 + b ^ 2) * a) (a ^ 2 * b) (a ^ 2)) := st (i := 6) (j := 11) (by decide) d6 d11
    (vec_ne (by simp [ha.ne'])) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d3 : Dir (z 3) (vec ((1 + a ^ 2 + b ^ 2) * a) (a ^ 2 * b) (-(a ^ 2 * b ^ 2))) := st (i := 2) (j := 9) (by decide)
    d2 d9 (vec_ne (by right; left; positivity)) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d5 : Dir (z 5) (vec (b ^ 2 * a) ((1 + a ^ 2 + b ^ 2) * b) (-(a ^ 2 * b ^ 2))) := st (i := 4) (j := 12)
    (by decide) d4 d12 (vec_ne (by left; positivity)) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d8 : Dir (z 8) (vec (a ^ 2 * b ^ 2 * a) ((1 + a ^ 2) * (1 + b ^ 2) * b)
      ((1 + a ^ 2) ^ 2 * (1 + b ^ 2) - a ^ 4 * b ^ 2)) := st (i := 3) (j := 9) (by decide) d3 d9
    (vec_ne (by left; positivity)) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  -- 8 is at a right angle to 5
  have hA : a ^ 2 = 1 + b ^ 2 := by
    have := eq (i := 8) (j := 5) (by decide) d8 d5
    have h : (b ^ 2 * (1 + a ^ 2) * (1 + a ^ 2 + b ^ 2)) * (1 + b ^ 2 - a ^ 2) = 0 := by linear_combination this
    linarith [(mul_eq_zero.1 h).resolve_left (by positivity)]
  have d18 : Dir (z 18) (vec (-(b ^ 2 * (1 + b ^ 2)) * a) ((1 + a ^ 2 + b ^ 2) * b) (-(b ^ 2 * (1 + a ^ 2 + b ^ 2)))) :=
    st (i := 2) (j := 3) (by decide) d2 d3 (vec_ne (by right; left; positivity)) (by rw [inner_vec]; ring)
      (by rw [inner_vec]; ring)
  have d19 : Dir (z 19) (vec ((1 + a ^ 2 + b ^ 2) * a) (-(a ^ 2 * (1 + a ^ 2)) * b) (-(a ^ 2 * (1 + a ^ 2 + b ^ 2)))) :=
    st (i := 4) (j := 5) (by decide) d4 d5 (vec_ne (by left; positivity)) (by rw [inner_vec]; ring)
      (by rw [inner_vec]; ring)
  -- 17, 18, 19 have a common perpendicular
  have d20 : Dir (z 20) (vec ((1 + a ^ 2 + b ^ 2) * a) (a ^ 2 * (1 + b ^ 2) * b) 0) :=
    st (i := 17) (j := 18) (by decide) h17 d18 (vec_ne (by left; positivity)) (by rw [inner_vec]; ring)
      (by rw [inner_vec]; ring)
  have hB : b ^ 2 * (b ^ 2 + 2) = 4 := by
    have := eq (i := 20) (j := 19) (by decide) d20 d19
    rw [hA] at this
    have h : ((1 + b ^ 2) ^ 3) * (4 - b ^ 2 * (b ^ 2 + 2)) = 0 := by
      linear_combination this - 4 * (1 + b ^ 2) ^ 2 * hA
    linarith [(mul_eq_zero.1 h).resolve_left (by positivity)]
  have e5 := sqrt5_sq
  have g5 := sqrt5_gt
  have hB' : b ^ 2 = Real.sqrt 5 - 1 := by
    have h : (b ^ 2 - (Real.sqrt 5 - 1)) * (b ^ 2 + Real.sqrt 5 + 1) = 0 := by linear_combination hB - e5
    linarith [(mul_eq_zero.1 h).resolve_right (by positivity)]
  constructor
  · rw [axis0, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) ha.le]; linarith
  · rw [axis1, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by linarith) hb.le]; linarith

/-- The frame of the example, moved back. -/
theorem to_frame {L : E ≃ₗᵢ[ℝ] E} {w m : E} (h : Dir w (L m)) : Dir (L.symm w) m := by
  obtain ⟨r, hr, rfl⟩ := h; exact ⟨r, hr, by simp⟩

theorem from_frame {L : E ≃ₗᵢ[ℝ] E} {w m : E} (h : Dir (L.symm w) m) : Dir w (L m) := by
  obtain ⟨r, hr, e⟩ := h; exact ⟨r, hr, by rw [← map_smul, ← e, L.apply_symm_apply]⟩

theorem inner_frame (L : E ≃ₗᵢ[ℝ] E) (u m : E) : ⟪u, L m⟫_ℝ = ⟪L.symm u, m⟫_ℝ := by
  rw [← L.symm.inner_map_map, L.symm_apply_apply]

/-- **Case B has one placement**: the example B, with the pole 20, up to an orthogonal map and lengths. -/
theorem rigidB (hz : Fits graphB 21 z) : ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i < 21, Dir (z i) (L (exB i)) := by
  have o : ∀ {i j}, (Nat.blt i 21 && Nat.blt j 21 && bit graphB i j) = true → ⟪z i, z j⟫_ℝ = 0 := by
    intro i j h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    exact hz.orth i h.1.1 j h.1.2 h.2
  obtain ⟨L, h0, h1, h2, s2, s4⟩ := exists_frame (u := z 2) (v := z 4) (hz.ne_zero 0 (by norm_num))
    (hz.ne_zero 1 (by norm_num)) (hz.ne_zero 17 (by norm_num)) (o (by decide)) (o (by decide)) (o (by decide))
  rw [inner_frame, inner_frame, eq_vec (L.symm _), inner_vec, inner_vec] at s2 s4
  have hy := hz.map L.symm
  have h0 := to_frame h0
  have h1 := to_frame h1
  have h2 := to_frame h2
  have f2 := axis_facts hy (i0 := 0) (i1 := 1) (i2 := 17) (by norm_num) (by norm_num) (by norm_num) h0 h1 h2 (k := 2)
    (by norm_num)
  have f4 := axis_facts hy (i0 := 0) (i1 := 1) (i2 := 17) (by norm_num) (by norm_num) (by norm_num) h0 h1 h2 (k := 4)
    (by norm_num)
  have z2 := f2.1 (hy.orth 2 (by norm_num) 0 (by norm_num) (by decide))
  have z4 := f4.2.1 (hy.orth 4 (by norm_num) 1 (by norm_num) (by decide))
  obtain ⟨b, hb, d2⟩ := dir0 z2 (fun h => f2.2.2.2.2.2 (by norm_num) ⟨z2, h⟩) (fun h => f2.2.2.2.2.1 (by norm_num) ⟨z2, h⟩)
    (by simpa using s2)
  obtain ⟨a, ha, d4⟩ := dir1 z4 (fun h => f4.2.2.2.2.2 (by norm_num) ⟨h, z4⟩) (fun h => f4.2.2.2.1 (by norm_num) ⟨z4, h⟩)
    (by simpa using s4)
  obtain ⟨rfl, rfl⟩ := coordsB_unique hy h0 h1 h2 ha hb d2 d4
  refine ⟨L, fun i hi => from_frame (propagate hy isTableB (fun i hi => raysB21.ne_zero ⟨i, hi⟩)
    [(6, 0, 2), (7, 1, 4), (11, 6, 7), (9, 7, 11), (12, 6, 11), (3, 2, 9), (5, 4, 12), (18, 2, 3), (19, 4, 5),
      (20, 17, 18), (8, 3, 9), (10, 5, 8), (13, 7, 10), (14, 7, 13), (15, 3, 12), (16, 12, 15)] [0, 1, 17, 2, 4]
    (by decide +kernel) ?_ i hi)⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have e : ∀ i, exB i = vec ((coordsB i 0).val * axis0) ((coordsB i 1).val * axis1) (coordsB i 2).val := fun i => rfl
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · refine (h0.trans ⟨axis0⁻¹, inv_ne_zero axis0_pos.ne', ?_⟩)
    rw [e, smul_vec]; simp [coordsB, Zf.val, axis0_pos.ne']
  · refine (h1.trans ⟨axis1⁻¹, inv_ne_zero axis1_pos.ne', ?_⟩)
    rw [e, smul_vec]; simp [coordsB, Zf.val, axis1_pos.ne']
  · rw [e]; simpa [coordsB, Zf.val] using h2
  · rw [e]; simpa [coordsB, Zf.val] using d2
  · rw [e]; simpa [coordsB, Zf.val] using d4

/-! ### Case A -/

theorem isTableA : IsTable TwoZeros.rows21 21 TwoZeros.vec20 := fun _ hi _ hj => TwoZeros.orth_iff hi hj

/-- **Case A, the algebra** (section 5 of the text; `c` is its `-z`). -/
theorem coordsA_unique (hz : Fits graphA 21 z) (h0 : Dir (z 0) (vec 1 0 0)) (h2 : Dir (z 2) (vec 0 1 0))
    (h4 : Dir (z 4) (vec 0 0 1)) {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : c ≠ 0) (d7 : Dir (z 7) (vec 0 1 p))
    (d9 : Dir (z 9) (vec 1 0 q)) (d5 : Dir (z 5) (vec 1 c 0)) :
    p = Real.sqrt 2 ∧ q = Real.sqrt 2 ∧ c = 1 := by
  have st : ∀ {i j k : ℕ} {m1 m2 m : E}, (Nat.blt i 21 && Nat.blt j 21 && Nat.blt k 21 && !Nat.beq i j &&
      bit graphA k i && bit graphA k j) = true → Dir (z i) m1 → Dir (z j) m2 → m ≠ 0 → ⟪m, m1⟫_ℝ = 0 → ⟪m, m2⟫_ℝ = 0 →
      Dir (z k) m := by
    intro i j k m1 m2 m h g1 g2 hm e1 e2
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨li, lj⟩, lk⟩, ij⟩, b1⟩, b2⟩ := h
    have ij : i ≠ j := fun e => by rw [e] at ij; simp at ij
    exact stepv g1 g2 (hz.ne_zero i li) (hz.not_parallel i li j lj ij) (hz.ne_zero _ lk) (hz.orth _ lk i li b1)
      (hz.orth _ lk j lj b2) hm e1 e2
  have eq : ∀ {i j : ℕ} {a b c a' b' c' : ℝ}, (Nat.blt i 21 && Nat.blt j 21 && bit graphA i j) = true →
      Dir (z i) (vec a b c) → Dir (z j) (vec a' b' c') → a * a' + b * b' + c * c' = 0 := by
    intro i j a b c a' b' c' h g1 g2
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    rw [← inner_vec, ← g1.inner g2]; exact hz.orth i h.1.1 j h.1.2 h.2
  have d6 : Dir (z 6) (vec 0 (-p) 1) := st (i := 0) (j := 7) (by decide) h0 d7 (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d8 : Dir (z 8) (vec (-q) 0 1) := st (i := 2) (j := 9) (by decide) h2 d9 (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d10 : Dir (z 10) (vec (-c) 1 p) := st (i := 5) (j := 6) (by decide) d5 d6 (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d11 : Dir (z 11) (vec (-c) 1 (-(c * q))) := st (i := 5) (j := 8) (by decide) d5 d8 (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have e1 : c ^ 2 + 1 = c * p * q := by
    linear_combination eq (i := 10) (j := 11) (by decide) d10 d11
  have d12 : Dir (z 12) (vec (1 + p ^ 2) c (p * c)) := st (i := 6) (j := 10) (by decide) d6 d10
    (vec_ne (by simp [hc])) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d14 : Dir (z 14) (vec q p (-1)) := st (i := 7) (j := 9) (by decide) d7 d9 (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d15 : Dir (z 15) (vec (1 + p ^ 2) (-(p * q)) q) := st (i := 7) (j := 14) (by decide) d7 d14
    (vec_ne (by simp [hq.ne'])) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d16 : Dir (z 16) (vec (-(p * q)) (1 + q ^ 2) p) := st (i := 9) (j := 14) (by decide) d9 d14
    (vec_ne (by simp [hp.ne'])) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d3 : Dir (z 3) (vec (-q) 0 (1 + p ^ 2)) := st (i := 2) (j := 15) (by decide) h2 d15
    (vec_ne (by simp [hq.ne'])) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have e2 : q = p * c := by
    have := eq (i := 3) (j := 12) (by decide) d3 d12
    have h : (1 + p ^ 2) * (p * c - q) = 0 := by linear_combination this
    linarith [(mul_eq_zero.1 h).resolve_left (by positivity)]
  have hc0 : 0 < c := (pos_iff_pos_of_mul_pos (by rw [← e2]; exact hq)).1 hp
  have d1 : Dir (z 1) (vec 0 (-p) (1 + q ^ 2)) := st (i := 0) (j := 16) (by decide) h0 d16
    (vec_ne (by simp [hp.ne'])) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d17 : Dir (z 17) (vec 0 (1 + q ^ 2) p) := st (i := 0) (j := 1) (by decide) h0 d1
    (vec_ne (by simp [hp.ne'])) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d18 : Dir (z 18) (vec (1 + p ^ 2) 0 q) := st (i := 2) (j := 3) (by decide) h2 d3
    (vec_ne (by simp [hq.ne'])) (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d19 : Dir (z 19) (vec (-c) 1 0) := st (i := 4) (j := 5) (by decide) h4 d5 (vec_ne (by simp))
    (by rw [inner_vec]; ring) (by rw [inner_vec]; ring)
  have d20 : Dir (z 20) (vec (-(q * (1 + q ^ 2))) (-(p * (1 + p ^ 2))) ((1 + p ^ 2) * (1 + q ^ 2))) :=
    st (i := 17) (j := 18) (by decide) d17 d18 (vec_ne (by right; right; positivity)) (by rw [inner_vec]; ring)
      (by rw [inner_vec]; ring)
  have e3 := eq (i := 20) (j := 19) (by decide) d20 d19
  subst e2
  have e4 : c ^ 2 + 1 = c ^ 2 * p ^ 2 := by linear_combination e1
  have e5 : c ^ 2 * (1 + p ^ 2 * c ^ 2) = 1 + p ^ 2 := by
    apply mul_left_cancel₀ hp.ne'; linear_combination e3
  have hu : c ^ 2 = 1 := by
    have h : (c ^ 2 - 1) * (c ^ 4 + 3 * c ^ 2 + 1) = 0 := by
      linear_combination c ^ 2 * e5 + (c ^ 4 - 1) * e4
    linarith [(mul_eq_zero.1 h).resolve_right (by positivity)]
  have hc1 : c = 1 := by nlinarith
  subst hc1
  have hp2 : p = Real.sqrt 2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) hp.le]; linarith
  exact ⟨hp2, by rw [mul_one]; exact hp2, rfl⟩

/-- **Case A has one placement**: the example of 051c with the common perpendicular of its two boundary rays. -/
theorem rigidA (hz : Fits graphA 21 z) : ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i < 21, Dir (z i) (L (TwoZeros.vec20 i)) := by
  have o : ∀ {i j}, (Nat.blt i 21 && Nat.blt j 21 && bit graphA i j) = true → ⟪z i, z j⟫_ℝ = 0 := by
    intro i j h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    exact hz.orth i h.1.1 j h.1.2 h.2
  obtain ⟨L, h0, h1, h2, s7, s9⟩ := exists_frame (u := z 7) (v := z 9) (hz.ne_zero 0 (by norm_num))
    (hz.ne_zero 2 (by norm_num)) (hz.ne_zero 4 (by norm_num)) (o (by decide)) (o (by decide)) (o (by decide))
  rw [inner_frame, inner_frame, eq_vec (L.symm _), inner_vec, inner_vec] at s7 s9
  have hy := hz.map L.symm
  have h0 := to_frame h0
  have h1 := to_frame h1
  have h2 := to_frame h2
  have f := fun k (hk : k < 21) => axis_facts hy (i0 := 0) (i1 := 2) (i2 := 4) (by norm_num) (by norm_num)
    (by norm_num) h0 h1 h2 (k := k) hk
  have f7 := f 7 (by norm_num)
  have f9 := f 9 (by norm_num)
  have f5 := f 5 (by norm_num)
  have z7 := f7.1 (hy.orth 7 (by norm_num) 0 (by norm_num) (by decide))
  have z9 := f9.2.1 (hy.orth 9 (by norm_num) 2 (by norm_num) (by decide))
  have z5 := f5.2.2.1 (hy.orth 5 (by norm_num) 4 (by norm_num) (by decide))
  obtain ⟨p', hp', d7⟩ := dir0 z7 (fun h => f7.2.2.2.2.2 (by norm_num) ⟨z7, h⟩)
    (fun h => f7.2.2.2.2.1 (by norm_num) ⟨z7, h⟩) (by simpa using s7)
  obtain ⟨q', hq', d9⟩ := dir1 z9 (fun h => f9.2.2.2.2.2 (by norm_num) ⟨h, z9⟩)
    (fun h => f9.2.2.2.1 (by norm_num) ⟨z9, h⟩) (by simpa using s9)
  obtain ⟨c, hc, d5⟩ := dir2 z5 (fun h => f5.2.2.2.2.1 (by norm_num) ⟨h, z5⟩)
    (fun h => f5.2.2.2.1 (by norm_num) ⟨h, z5⟩)
  have d7 : Dir (L.symm (z 7)) (vec 0 1 p'⁻¹) := d7.trans ⟨p', hp'.ne', by rw [smul_vec]; simp [hp'.ne']⟩
  have d9 : Dir (L.symm (z 9)) (vec 1 0 q'⁻¹) := d9.trans ⟨q', hq'.ne', by rw [smul_vec]; simp [hq'.ne']⟩
  obtain ⟨e1, e2, rfl⟩ := coordsA_unique hy h0 h1 h2 (inv_pos.2 hp') (inv_pos.2 hq') hc d7 d9 d5
  rw [e1] at d7
  rw [e2] at d9
  refine ⟨L, fun i hi => from_frame (propagate hy isTableA (fun i hi => TwoZeros.vec_rays.ne_zero ⟨i, hi⟩)
    [(6, 0, 7), (8, 2, 9), (10, 5, 6), (11, 5, 8), (12, 6, 10), (13, 8, 11), (14, 7, 9), (15, 7, 14), (16, 9, 14),
      (3, 2, 15), (1, 0, 16), (17, 0, 1), (18, 2, 3), (19, 4, 5), (20, 17, 18)] [0, 2, 4, 7, 9, 5]
    (by decide +kernel) ?_ i hi)⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have e : ∀ i, TwoZeros.vec20 i = vec (TwoZeros.coords i 0).val (TwoZeros.coords i 1).val (TwoZeros.coords i 2).val :=
    fun i => rfl
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [e]
  · simpa [TwoZeros.coords, TwoZeros.Zr.val] using h0
  · simpa [TwoZeros.coords, TwoZeros.Zr.val] using h1
  · simpa [TwoZeros.coords, TwoZeros.Zr.val] using h2
  · simpa [TwoZeros.coords, TwoZeros.Zr.val] using d7
  · simpa [TwoZeros.coords, TwoZeros.Zr.val] using d9
  · simpa [TwoZeros.coords, TwoZeros.Zr.val] using d5

end ThreeOnAPlane
