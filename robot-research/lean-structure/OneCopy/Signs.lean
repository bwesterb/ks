import OneCopy.Matrices

/-! # Matrices with equal absolute values (049zze, section 2); every position is a listed one -/

open TriangleRules BowTies BalancedCuts Interval
open scoped Classical InnerProductSpace

namespace OneCopy

/-! ### The signs -/

/-- Two rows: they do not overlap in just one place, and the products of the signs agree where they overlap. -/
def rowOK (n0 n1 n2 m0 m1 m2 e0 e1 e2 f0 f1 f2 : Bool) : Bool :=
  let a := n0 && m0
  let b := n1 && m1
  let c := n2 && m2
  let x := xor e0 f0
  let y := xor e1 f1
  let z := xor e2 f2
  (!(a && b) || (x == y)) && (!(a && c) || (x == z)) && (!(b && c) || (y == z))

def onceOK (n0 n1 n2 m0 m1 m2 : Bool) : Bool :=
  let a := n0 && m0
  let b := n1 && m1
  let c := n2 && m2
  !(a && !b && !c) && !(!a && b && !c) && !(!a && !b && c)

/-- **Consistency of the signs**: over all patterns of zeros. -/
theorem signs_bool : ∀ n0 n1 n2 n3 n4 n5 n6 n7 n8 : Bool,
    (onceOK n0 n1 n2 n3 n4 n5 && onceOK n0 n1 n2 n6 n7 n8 && onceOK n3 n4 n5 n6 n7 n8 && onceOK n0 n3 n6 n1 n4 n7 && onceOK n0 n3 n6 n2 n5 n8 && onceOK n1 n4 n7 n2 n5 n8) = true →
    ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 : Bool,
    (rowOK n0 n1 n2 n3 n4 n5 e0 e1 e2 e3 e4 e5 && rowOK n0 n1 n2 n6 n7 n8 e0 e1 e2 e6 e7 e8 && rowOK n3 n4 n5 n6 n7 n8 e3 e4 e5 e6 e7 e8 &&
      rowOK n0 n3 n6 n1 n4 n7 e0 e3 e6 e1 e4 e7 && rowOK n0 n3 n6 n2 n5 n8 e0 e3 e6 e2 e5 e8 && rowOK n1 n4 n7 n2 n5 n8 e1 e4 e7 e2 e5 e8) = true →
    ∃ s0 s1 s2 t0 t1 t2 : Bool, ((!n0 || (e0 == xor s0 t0)) && (!n1 || (e1 == xor s0 t1)) && (!n2 || (e2 == xor s0 t2)) && (!n3 || (e3 == xor s1 t0)) && (!n4 || (e4 == xor s1 t1)) && (!n5 || (e5 == xor s1 t2)) &&
      (!n6 || (e6 == xor s2 t0)) && (!n7 || (e7 == xor s2 t1)) && (!n8 || (e8 == xor s2 t2))) = true := by decide +kernel

/-- The sign. -/
def sg (e : Bool) : ℝ := if e then -1 else 1

theorem sg_mul (a b : Bool) : sg (xor a b) = sg a * sg b := by cases a <;> cases b <;> simp [sg]

theorem two_rows {a0 a1 a2 b0 b1 b2 : ℝ} {e0 e1 e2 f0 f1 f2 : Bool} (h : a0 * b0 + a1 * b1 + a2 * b2 = 0) (h' : sg e0 * a0 * (sg f0 * b0) + sg e1 * a1 * (sg f1 * b1) + sg e2 * a2 * (sg f2 * b2) = 0) :
    onceOK (decide (a0 ≠ 0)) (decide (a1 ≠ 0)) (decide (a2 ≠ 0)) (decide (b0 ≠ 0)) (decide (b1 ≠ 0)) (decide (b2 ≠ 0)) = true ∧
    rowOK (decide (a0 ≠ 0)) (decide (a1 ≠ 0)) (decide (a2 ≠ 0)) (decide (b0 ≠ 0)) (decide (b1 ≠ 0)) (decide (b2 ≠ 0)) e0 e1 e2 f0 f1 f2 = true := by
  have e : ∀ a b : ℝ, (decide (a ≠ 0) && decide (b ≠ 0)) = decide (a * b ≠ 0) := fun a b => by rw [← Bool.decide_and]; exact decide_eq_decide.2 (by rw [mul_ne_zero_iff])
  have g : ∀ (a b : ℝ) e f, sg e * a * (sg f * b) = sg (xor e f) * (a * b) := fun a b e f => by rw [sg_mul]; ring
  rw [g, g, g] at h'
  simp only [onceOK, rowOK, e]
  generalize a0 * b0 = x at *
  generalize a1 * b1 = y at *
  generalize a2 * b2 = z at *
  generalize xor e0 f0 = i at *
  generalize xor e1 f1 = j at *
  generalize xor e2 f2 = k at *
  constructor
  · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;> simp [hx, hy, hz]
    · subst hx hy; exact hz (by linarith)
    · subst hx hz; exact hy (by linarith)
    · subst hy hz; exact hx (by linarith)
  · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;> simp [hx, hy, hz] <;> cases i <;> cases j <;> cases k <;> simp [sg] at h' ⊢ <;>
      first | exact hx (by linarith) | exact hy (by linarith) | exact hz (by linarith)

/-- **Equal absolute values**: the matrices agree up to the signs of rows and columns. -/
theorem signs {A B : Fin 3 → Fin 3 → ℝ} (h : ∀ i j, |B i j| = |A i j|) (rA : ∀ i k, i ≠ k → A i 0 * A k 0 + A i 1 * A k 1 + A i 2 * A k 2 = 0) (cA : ∀ i k, i ≠ k → A 0 i * A 0 k + A 1 i * A 1 k + A 2 i * A 2 k = 0)
    (rB : ∀ i k, i ≠ k → B i 0 * B k 0 + B i 1 * B k 1 + B i 2 * B k 2 = 0) (cB : ∀ i k, i ≠ k → B 0 i * B 0 k + B 1 i * B 1 k + B 2 i * B 2 k = 0) : ∃ s t : Fin 3 → Bool, ∀ i j, B i j = sg (s i) * sg (t j) * A i j := by
  have : ∀ i j, ∃ e, B i j = sg e * A i j := fun i j => by
    rcases abs_eq_abs.1 (h i j) with k | k
    exacts [⟨false, by simp [sg, k]⟩, ⟨true, by simp [sg, k]⟩]
  choose e he using this
  simp only [he] at rB cB
  have R := fun i k (n : i ≠ k) => two_rows (rA i k n) (rB i k n)
  have C := fun i k (n : i ≠ k) => two_rows (cA i k n) (cB i k n)
  obtain ⟨s0, s1, s2, t0, t1, t2, H⟩ := signs_bool _ _ _ _ _ _ _ _ _
    (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨⟨(R 0 1 (by decide)).1, (R 0 2 (by decide)).1⟩, (R 1 2 (by decide)).1⟩, (C 0 1 (by decide)).1⟩, (C 0 2 (by decide)).1⟩, (C 1 2 (by decide)).1⟩)
    _ _ _ _ _ _ _ _ _
    (by simp only [Bool.and_eq_true]; exact ⟨⟨⟨⟨⟨(R 0 1 (by decide)).2, (R 0 2 (by decide)).2⟩, (R 1 2 (by decide)).2⟩, (C 0 1 (by decide)).2⟩, (C 0 2 (by decide)).2⟩, (C 1 2 (by decide)).2⟩)
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := H
  have fin : ∀ {a : ℝ} {e s t : Bool}, (!decide (a ≠ 0) || (e == xor s t)) = true → sg e * a = sg s * sg t * a := fun {a e s t} h => by
    by_cases ha : a = 0
    · simp [ha]
    · have : e = xor s t := by simpa [ha] using h
      rw [this, sg_mul]
  refine ⟨![s0, s1, s2], ![t0, t1, t2], fun i j => ?_⟩
  rw [he]
  fin_cases i <;> fin_cases j
  exacts [fin h0, fin h1, fin h2, fin h3, fin h4, fin h5, fin h6, fin h7, fin h8]

/-! ### From equal absolute values to the same position -/

theorem inner3 (a b : E) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

theorem mat_symm (V : E ≃ₗᵢ[ℝ] E) (i j : Fin 3) : mat V.symm i j = mat V j i := by
  have h := V.inner_map_map (EuclideanSpace.single i 1) (V.symm (EuclideanSpace.single j 1))
  rw [V.apply_symm_apply] at h
  have e1 : ⟪V (EuclideanSpace.single i 1), (EuclideanSpace.single j 1 : E)⟫_ℝ = mat V j i := by simp [mat, EuclideanSpace.inner_single_right]
  have e2 : ⟪(EuclideanSpace.single i 1 : E), V.symm (EuclideanSpace.single j 1)⟫_ℝ = mat V.symm i j := by simp [mat, EuclideanSpace.inner_single_left]
  rw [← e1, ← e2, h]

theorem mat_cols (V : E ≃ₗᵢ[ℝ] E) {i k : Fin 3} (h : i ≠ k) : mat V 0 i * mat V 0 k + mat V 1 i * mat V 1 k + mat V 2 i * mat V 2 k = 0 := by
  have := V.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  rw [inner3] at this
  rw [mat, mat, mat, mat, mat, mat, this]
  simp [EuclideanSpace.inner_single_left, h]

theorem mat_rows (V : E ≃ₗᵢ[ℝ] E) {i k : Fin 3} (h : i ≠ k) : mat V i 0 * mat V k 0 + mat V i 1 * mat V k 1 + mat V i 2 * mat V k 2 = 0 := by
  simpa only [mat_symm] using mat_cols V.symm h

theorem mat_apply (V : E ≃ₗᵢ[ℝ] E) (x : E) (i : Fin 3) : V x i = x 0 * mat V i 0 + x 1 * mat V i 1 + x 2 * mat V i 2 := by
  have e : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 + x 2 • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [e]
  simp [mat]

theorem signed_apply (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (x : E) (k : Fin 3) : YuOh.signed σ s x k = sg (s k) * x (σ.symm k) := by
  simp only [YuOh.signed, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrRight_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  cases h : s k <;> simp [sg, h, Equiv.piCongrLeft']

theorem signed_symm_copy (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : copy base = (copy base).image (move (YuOh.signed σ s).symm) := by
  have h := signed_copy (U := (YuOh.signed σ s).symm) σ s
  have e : (YuOh.signed σ s).trans (YuOh.signed σ s).symm = base := by ext v; simp
  rw [move_copy, ← e, h]
  congr 1; ext v; simp

/-- Permutations and signs on both sides do not change the position. -/
theorem rel_signed {V V' : E ≃ₗᵢ[ℝ] E} {σ τ : Equiv.Perm (Fin 3)} {s t : Fin 3 → Bool} (h : V = ((YuOh.signed τ t).trans V').trans (YuOh.signed σ s)) : Rel base V base V' := by
  refine ⟨(YuOh.signed σ s).symm, Or.inl ⟨signed_symm_copy σ s, ?_⟩⟩
  rw [move_copy, h, ← signed_copy (U := V') τ t]
  congr 1; ext v; simp

/-- **Equal absolute values up to permutation and transposition give the same position.** -/
theorem alike_rel {V V' : E ≃ₗᵢ[ℝ] E} (h : Alike (mat V) (mat V')) : Rel base V base V' := by
  obtain ⟨σ, τ, h⟩ := h
  have key : ∀ V' : E ≃ₗᵢ[ℝ] E, (∀ i j, |mat V i j| = |mat V' (σ i) (τ j)|) → Rel base V base V' := by
    intro V' h
    have cs : ∀ (f : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)), f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := fun f σ => by
      have := Equiv.sum_comp σ f
      simpa [Fin.sum_univ_three] using this
    obtain ⟨s, t, H⟩ := signs (A := fun i j => mat V' (σ i) (τ j)) (B := mat V) h
      (fun i k n => by rw [← mat_rows V' (σ.injective.ne n)]; exact cs (fun j => mat V' (σ i) j * mat V' (σ k) j) τ)
      (fun i k n => by rw [← mat_cols V' (τ.injective.ne n)]; exact cs (fun j => mat V' j (τ i) * mat V' j (τ k)) σ)
      (fun i k n => mat_rows V n) (fun i k n => mat_cols V n)
    refine rel_signed (σ := σ.symm) (τ := τ) (s := s) (t := fun k => t (τ.symm k)) ?_
    ext x i
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, signed_apply, mat_apply V, mat_apply V', H, H, H]
    simp only [signed_apply, Equiv.symm_symm]
    have := cs (fun j => sg (t (τ.symm j)) * x (τ.symm j) * mat V' (σ i) j) τ
    simp only [Equiv.symm_apply_apply] at this
    rw [← this]; ring
  rcases h with h | h
  · exact key V' h
  · exact (key V'.symm fun i j => by rw [h, mat_symm]).trans (by simpa using rel_symm V'.symm)

theorem mat_matrixR : mat matrixR = matR := by
  funext i j
  rw [mat, matrixR_apply]
  fin_cases i <;> fin_cases j <;> simp [matR] <;> ring

end OneCopy
