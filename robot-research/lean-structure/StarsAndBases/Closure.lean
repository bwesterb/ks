import StarsAndBases.Statement

/-! # Pair contexts and the closure of forced leaves -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles

namespace StarsAndBases

variable {J : Type} {X : E} {L : J → Bool → E} {Q : Set E}

theorem sy {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

/-- The heights of the two leaves add up to 1. -/
theorem Contexts.heights (C : Contexts X L) (nX : ‖X‖ = 1) (j : J) (b : Bool) : ⟪X, L j b⟫_ℝ ^ 2 + ⟪X, L j (!b)⟫_ℝ ^ 2 = 1 := by
  have h := congrArg (fun v => ⟪X, v⟫_ℝ) (C.plane j b)
  simp only [inner_add_right, real_inner_smul_right, inner_self_one nX] at h
  linarith

/-- The inner product of `X` with a vector at a right angle to one leaf. -/
theorem Contexts.other (C : Contexts X L) {j : J} {b : Bool} {y : E} (h : ⟪y, L j b⟫_ℝ = 0) : ⟪X, y⟫_ℝ = ⟪X, L j (!b)⟫_ℝ * ⟪y, L j (!b)⟫_ℝ := by
  have h' := congrArg (fun v => ⟪y, v⟫_ℝ) (C.plane j b)
  simp only [inner_add_right, real_inner_smul_right, h, mul_zero, zero_add] at h'
  rw [real_inner_comm]; exact h'

/-- **The preferred leaf of each pair**: the higher one, ties broken by an order of the rays. -/
theorem exists_pref (C : Contexts X L) (nX : ‖X‖ = 1) : ∃ s : J → Bool, ∀ i j, ⟪L i (s i), L j (s j)⟫_ℝ ≠ 0 := by
  classical
  have n0 : ∀ j b, L j b ≠ 0 := fun j b e => by have := C.unit j b; rw [e, norm_zero] at this; exact zero_ne_one this
  let P : J → Bool → Projectivization ℝ E := fun j b => Projectivization.mk ℝ (L j b) (n0 j b)
  let R : Projectivization ℝ E → Projectivization ℝ E → Prop := WellOrderingRel
  have pne : ∀ j b, P j b ≠ P j (!b) := fun j b e => by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ (n0 j b) (n0 j (!b))).1 e
    have := C.orth j b
    rw [← ha, real_inner_smul_left, inner_self_one (C.unit j (!b)), mul_one] at this
    rw [this, zero_smul] at ha; exact n0 j b ha.symm
  have ex : ∀ j, ∃ b, ⟪X, L j (!b)⟫_ℝ ^ 2 < ⟪X, L j b⟫_ℝ ^ 2 ∨ ⟪X, L j (!b)⟫_ℝ ^ 2 = ⟪X, L j b⟫_ℝ ^ 2 ∧ R (P j b) (P j (!b)) := by
    intro j
    rcases lt_trichotomy (⟪X, L j true⟫_ℝ ^ 2) (⟪X, L j false⟫_ℝ ^ 2) with h | h | h
    · exact ⟨false, Or.inl h⟩
    · rcases trichotomous_of R (P j false) (P j true) with r | r | r
      · exact ⟨false, Or.inr ⟨h, r⟩⟩
      · exact absurd r (pne j false)
      · exact ⟨true, Or.inr ⟨h.symm, r⟩⟩
    · exact ⟨true, Or.inl h⟩
  choose s hs using ex
  refine ⟨s, fun i j o => ?_⟩
  have hi := C.heights nX i (s i); have hj := C.heights nX j (s j)
  have le := MissedAngles.height_le (C.unit i (s i)) (C.unit j (s j)) nX o
  have gi : 1 / 2 ≤ ⟪X, L i (s i)⟫_ℝ ^ 2 := by rcases hs i with h | ⟨h, -⟩ <;> linarith
  have gj : 1 / 2 ≤ ⟪X, L j (s j)⟫_ℝ ^ 2 := by rcases hs j with h | ⟨h, -⟩ <;> linarith
  have ei : ⟪X, L i (!s i)⟫_ℝ ^ 2 = ⟪X, L i (s i)⟫_ℝ ^ 2 := by linarith
  have ej : ⟪X, L j (!s j)⟫_ℝ ^ 2 = ⟪X, L j (s j)⟫_ℝ ^ 2 := by linarith
  have ri := ((hs i).resolve_left (by rw [ei]; exact lt_irrefl _)).2
  have rj := ((hs j).resolve_left (by rw [ej]; exact lt_irrefl _)).2
  -- each of the two rays is the partner of the other
  have part : ∀ i j, ⟪L i (s i), L j (s j)⟫_ℝ = 0 → ⟪X, L i (s i)⟫_ℝ ^ 2 + ⟪X, L j (s j)⟫_ℝ ^ 2 = 1 → P i (!s i) = P j (s j) := by
    intro i j o e
    have k := C.other (y := L j (s j)) (sy o)
    have k2 := C.heights nX i (s i)
    have n1 : ⟪L j (s j), L i (!s i)⟫_ℝ ^ 2 = 1 := by
      have a1 : ⟪X, L i (!s i)⟫_ℝ ^ 2 ≠ 0 := pow_ne_zero 2 (C.active i _)
      have : ⟪X, L i (!s i)⟫_ℝ ^ 2 * ⟪L j (s j), L i (!s i)⟫_ℝ ^ 2 = ⟪X, L i (!s i)⟫_ℝ ^ 2 * 1 := by rw [← mul_pow, ← k]; linarith
      exact mul_left_cancel₀ a1 this
    have v0 : L j (s j) - ⟪L j (s j), L i (!s i)⟫_ℝ • L i (!s i) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_self_one (C.unit _ _), real_inner_comm (L j (s j)) (L i (!s i))]
      linear_combination -n1
    refine ((Projectivization.mk_eq_mk_iff' ℝ _ _ (n0 j (s j)) (n0 i (!s i))).2 ⟨_, (sub_eq_zero.1 v0).symm⟩).symm
  have p1 := part i j o (by linarith)
  have p2 := part j i (sy o) (by linarith)
  rw [p1] at ri; rw [p2] at rj
  exact asymm_of R ri rj

/-- **The extension lemma**: if no two rays of the closure of `Q` are at a right angle, `Q` and one leaf of every pair can be selected together. -/
theorem extend (C : Contexts X L) (nX : ‖X‖ = 1) (h : ∀ y w, Forced L Q y → Forced L Q w → ⟪y, w⟫_ℝ ≠ 0) :
    ∃ s : J → Bool, (∀ q ∈ Q, ∀ j, ⟪q, L j (s j)⟫_ℝ ≠ 0) ∧ ∀ i j, ⟪L i (s i), L j (s j)⟫_ℝ ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := exists_pref C nX
  have ex : ∀ j, ∃ b, Forced L Q (L j b) ∨ (∀ b, ¬Forced L Q (L j b)) ∧ b = p j := by
    intro j
    by_cases k : ∃ b, Forced L Q (L j b)
    · obtain ⟨b, hb⟩ := k; exact ⟨b, Or.inl hb⟩
    · exact ⟨p j, Or.inr ⟨not_exists.1 k, rfl⟩⟩
  choose s hs using ex
  have key : ∀ y j, Forced L Q y → ⟪y, L j (s j)⟫_ℝ ≠ 0 := by
    intro y j hy o
    rcases hs j with k | k
    · exact h _ _ hy k o
    · exact k.1 _ (Forced.step hy o)
  refine ⟨s, fun q hq j => key q j (Forced.base hq), fun i j o => ?_⟩
  rcases hs i with k | k
  · exact key _ j k o
  · rcases hs j with k' | k'
    · exact key _ i k' (sy o)
    · rw [k.2, k'.2] at o; exact hp i j o

/-- Every forced ray comes from one prescribed ray. -/
theorem Forced.single {y : E} (h : Forced L Q y) : ∃ q ∈ Q, Forced L {q} y := by
  induction h with
  | base hq => exact ⟨_, hq, Forced.base rfl⟩
  | step _ o ih => obtain ⟨q, hq, k⟩ := ih; exact ⟨q, hq, Forced.step k o⟩

/-- **Unwinding**: if rays of two closures are at a right angle, a ray of the first closure is at a right angle to the second prescribed ray. -/
theorem Forced.unwind {q y w : E} {P : Set E} (hw : Forced L {q} w) (hy : Forced L P y) (o : ⟪y, w⟫_ℝ = 0) : ∃ y', Forced L P y' ∧ ⟪y', q⟫_ℝ = 0 := by
  induction hw generalizing y with
  | base hq => exact ⟨y, hy, by rw [← (show _ = q from hq)]; exact o⟩
  | @step w j b _ o' ih =>
    have := Forced.step (b := !b) hy o
    rw [Bool.not_not] at this
    exact ih this (sy o')

/-- **Several prescribed rays can be selected with the pairs** if no closure of one of them has a ray at a right angle to one of them. -/
theorem extend_of (C : Contexts X L) (nX : ‖X‖ = 1) (h : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ y, Forced L {q} y → ⟪y, q'⟫_ℝ ≠ 0) :
    ∃ s : J → Bool, (∀ q ∈ Q, ∀ j, ⟪q, L j (s j)⟫_ℝ ≠ 0) ∧ ∀ i j, ⟪L i (s i), L j (s j)⟫_ℝ ≠ 0 := by
  refine extend C nX fun y w hy hw o => ?_
  obtain ⟨q, hq, hy⟩ := hy.single
  obtain ⟨q', hq', hw⟩ := hw.single
  obtain ⟨y', k, o'⟩ := hw.unwind hy o
  exact h q hq q' hq' y' k o'

/-- A forced partner is the projection to the plane of the pair: for the unit vector `W` of this plane at a right angle to `X`. -/
theorem partner (C : Contexts X L) (nX : ‖X‖ = 1) {j : J} {b : Bool} {W y : E} (nW : ‖W‖ = 1) (XW : ⟪X, W⟫_ℝ = 0)
    (hW : ∀ b, L j b = ⟪X, L j b⟫_ℝ • X + ⟪W, L j b⟫_ℝ • W) (o : ⟪y, L j b⟫_ℝ = 0) (y0 : ⟪X, y⟫_ℝ ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ L j (!b) = c • (⟪X, y⟫_ℝ • X + ⟪W, y⟫_ℝ • W) := by
  have hX := C.other o
  have k0 : ⟪y, L j (!b)⟫_ℝ ≠ 0 := fun e => y0 (by rw [hX, e, mul_zero])
  -- `W` in the basis of the two leaves
  have W1 : ⟪W, L j b⟫_ℝ * ⟪X, L j b⟫_ℝ + ⟪W, L j (!b)⟫_ℝ * ⟪X, L j (!b)⟫_ℝ = 0 := by
    have := congrArg (fun v => ⟪W, v⟫_ℝ) (C.plane j b)
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm X W] at this
    rw [XW] at this
    linarith
  have hh := C.heights nX j b
  have u1 : ⟪X, L j b⟫_ℝ ^ 2 + ⟪W, L j b⟫_ℝ ^ 2 = 1 := by
    have := inner_self_one (C.unit j b)
    nth_rw 2 [hW b] at this
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm X, real_inner_comm W] at this
    linarith
  have u2 : ⟪X, L j (!b)⟫_ℝ ^ 2 + ⟪W, L j (!b)⟫_ℝ ^ 2 = 1 := by
    have := inner_self_one (C.unit j (!b))
    nth_rw 2 [hW (!b)] at this
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm X, real_inner_comm W] at this
    linarith
  have a0 := C.active j b
  -- the coefficient of `W`
  have yb : ⟪X, L j b⟫_ℝ * ⟪X, y⟫_ℝ + ⟪W, L j b⟫_ℝ * ⟪W, y⟫_ℝ = 0 := by
    have := o
    rw [hW b, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm X y, real_inner_comm W y] at this
    exact this
  have yb' : ⟪X, L j (!b)⟫_ℝ * ⟪X, y⟫_ℝ + ⟪W, L j (!b)⟫_ℝ * ⟪W, y⟫_ℝ = ⟪y, L j (!b)⟫_ℝ := by
    nth_rw 3 [hW (!b)]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm X y, real_inner_comm W y]
  have hWy : ⟪W, y⟫_ℝ = ⟪W, L j (!b)⟫_ℝ * ⟪y, L j (!b)⟫_ℝ := by
    rw [← yb']
    have t : ⟪W, L j b⟫_ℝ ^ 2 + ⟪W, L j (!b)⟫_ℝ ^ 2 = 1 := by linarith
    linear_combination -⟪W, y⟫_ℝ * t + ⟪W, L j b⟫_ℝ * yb - ⟪X, y⟫_ℝ * W1
  refine ⟨(⟪y, L j (!b)⟫_ℝ)⁻¹, inv_ne_zero k0, ?_⟩
  rw [hX, hWy, smul_add, smul_smul, smul_smul, mul_comm ⟪X, L j (!b)⟫_ℝ, mul_comm ⟪W, L j (!b)⟫_ℝ, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ k0, one_mul, one_mul]
  exact hW (!b)

end StarsAndBases
