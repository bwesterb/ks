import RigidCorner.Main

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace RigidCorner

/-- The assumptions can be met, also with three extra pairs between `Y` and `Z`. -/
theorem hypotheses_met : ∃ (x : Fin 3 × Fin 5 → E) (X Y Z : Fin 5 → Fin 3 × Fin 5),
    Corner x X Y Z ∧ (extraPairs x Y Z).card = 3 := by
  obtain ⟨r, -, c, e, -⟩ := rigid_exists
  exact ⟨_, _, _, _, c, e⟩

lemma two_of {h g t s : ℝ} {S : Finset (Fin 5 × Fin 5)}
    (H : ∀ i j, (i, j) ∈ extraPairs (sys h g t s) (place 1) (place 2) ↔ tab h g t s i j = 0)
    (_ : S ⊆ extraPairs (sys h g t s) (place 1) (place 2)) (P : Params h g t s) (s0 : 0 < s)
    (F : IsForm h g t s S) (c : S.card = 2) (n : ¬(t = s ∧ h = (t * s) ^ 2 ∧ (t * s) ^ 3 + t * s = 1)) :
    extraPairs (sys h g t s) (place 1) (place 2) = S := by
  obtain ⟨S', m, s1, z⟩ := zeros P s0 F
  have e : extraPairs (sys h g t s) (place 1) (place 2) = S'.toFinset := by
    ext ⟨i, j⟩; rw [H, z, List.mem_toFinset]
  rw [e]
  have : S' ≠ [(2, 3), (3, 2), (4, 4)] := by
    rintro rfl
    exact n (solveBCG P ((z 2 3).2 (by decide)) ((z 3 2).2 (by decide)) ((z 4 4).2 (by decide)))
  have c' : S'.toFinset.card = 2 := by
    have fin : ∀ S' ∈ ([[(2, 3), (3, 2)], [(2, 3), (4, 4)], [(3, 2), (4, 4)],
      [(2, 2), (4, 4)], [(2, 3), (3, 2), (4, 4)]] : List (List (Fin 5 × Fin 5))),
      S' ≠ [(2, 3), (3, 2), (4, 4)] → S'.toFinset.card = 2 := by decide
    exact fin S' m this
  exact (Finset.eq_of_subset_of_card_le s1 (by rw [c, c'])).symm

/-- `BC` occurs with exactly two pairs: `h = 1/2`, `t² = s² = 1/2`. -/
theorem occurs_BC : Corner (sys (1 / 2) √(3 / 4) √(1 / 2) √(1 / 2)) (place 0) (place 1) (place 2) ∧
    extraPairs (sys (1 / 2) √(3 / 4) √(1 / 2) √(1 / 2)) (place 1) (place 2) = {(2, 3), (3, 2)} := by
  have gg : √(3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have tt : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ts : √(1 / 2 : ℝ) * √(1 / 2) = 1 / 2 := by rw [← sq, tt]
  have g0 : 0 < √(3 / 4 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have t0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have F : IsForm (1 / 2) √(3 / 4) √(1 / 2) √(1 / 2) {(2, 3), (3, 2)} :=
    .inl ⟨rfl, rfl, by rw [tt, gg]; norm_num⟩
  have one : (1 / 2 : ℝ) ^ 2 + √(3 / 4) ^ 2 = 1 := by rw [gg]; norm_num
  have a : √(1 / 2 : ℝ) ≠ 1 / 2 * √(1 / 2) := by intro e; linarith
  obtain ⟨c, sub, H⟩ := form_corner (by norm_num) g0 one t0 t0 a a F
  exact ⟨c, two_of H sub ⟨by norm_num, g0, one, t0, t0.ne', by positivity, fun e => a (by linarith),
    fun e => a (by linarith)⟩ t0 F (by decide) (by rw [ts]; norm_num)⟩

/-- `BG` occurs with exactly two pairs: `h = 3/7`, `r = 5/7`, `t² = 3/5`, `s² = 125/147`. -/
theorem occurs_BG : Corner (sys (3 / 7) √(40 / 49) √(3 / 5) √(125 / 147)) (place 0) (place 1) (place 2) ∧
    extraPairs (sys (3 / 7) √(40 / 49) √(3 / 5) √(125 / 147)) (place 1) (place 2) = {(2, 3), (4, 4)} := by
  have gg : √(40 / 49 : ℝ) ^ 2 = 40 / 49 := Real.sq_sqrt (by norm_num)
  have tt : √(3 / 5 : ℝ) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have ss : √(125 / 147 : ℝ) ^ 2 = 125 / 147 := Real.sq_sqrt (by norm_num)
  have ts : √(3 / 5 : ℝ) * √(125 / 147) = 5 / 7 := by
    rw [← Real.sqrt_mul (by norm_num), show (3 / 5 * (125 / 147) : ℝ) = (5 / 7) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have g0 : 0 < √(40 / 49 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have t0 : 0 < √(3 / 5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have s0 : 0 < √(125 / 147 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have F : IsForm (3 / 7) √(40 / 49) √(3 / 5) √(125 / 147) {(2, 3), (4, 4)} :=
    .inr (.inl ⟨rfl, by rw [ts, gg]; norm_num, by rw [ts, tt]; norm_num, by rw [ts, ss]; norm_num⟩)
  have one : (3 / 7 : ℝ) ^ 2 + √(40 / 49) ^ 2 = 1 := by rw [gg]; norm_num
  have n : (3 / 7 : ℝ) ^ 2 ≠ 1 / 3 := by norm_num
  have a : √(125 / 147 : ℝ) ≠ 3 / 7 * √(3 / 5) := fun e =>
    n (exception (by norm_num) g0 one t0 s0 F (.inl e))
  have b : √(3 / 5 : ℝ) ≠ 3 / 7 * √(125 / 147) := fun e =>
    n (exception (by norm_num) g0 one t0 s0 F (.inr e))
  obtain ⟨c, sub, H⟩ := form_corner (by norm_num) g0 one t0 s0 a b F
  exact ⟨c, two_of H sub ⟨by norm_num, g0, one, t0, s0.ne', by positivity, fun e => a (by linarith),
    fun e => b (by linarith)⟩ s0 F (by decide) (by rw [ts]; norm_num)⟩

/-- `AG` occurs with exactly two pairs, at `h = 9/61`, `r = 56/61`. -/
theorem occurs_AG : ∃ h g t s : ℝ, Corner (sys h g t s) (place 0) (place 1) (place 2) ∧
    extraPairs (sys h g t s) (place 1) (place 2) = {(2, 2), (4, 4)} := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (56 / 61) ^ 3 / (9 / 61) - (9 / 61) ^ 2 := ⟨_, rfl⟩
  have K1 : 2 * (56 / 61) < K := by rw [hK]; norm_num
  have p2 : √(K + 2 * (56 / 61)) ^ 2 = K + 2 * (56 / 61) := Real.sq_sqrt (by linarith)
  have q2 : √(K - 2 * (56 / 61)) ^ 2 = K - 2 * (56 / 61) := Real.sq_sqrt (by linarith)
  have q0 : 0 < √(K - 2 * (56 / 61)) := Real.sqrt_pos.2 (by linarith)
  have pq : √(K - 2 * (56 / 61)) < √(K + 2 * (56 / 61)) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  generalize √(K + 2 * (56 / 61)) = p at *
  generalize √(K - 2 * (56 / 61)) = q at *
  have gg : √(3640 / 3721 : ℝ) ^ 2 = 3640 / 3721 := Real.sq_sqrt (by norm_num)
  have g0 : 0 < √(3640 / 3721 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  generalize √(3640 / 3721 : ℝ) = g at *
  have t0 : 0 < (p + q) / 2 := by linarith
  have s0 : 0 < (p - q) / 2 := by linarith
  have ts : (p + q) / 2 * ((p - q) / 2) = 56 / 61 := by linear_combination (p2 - q2) / 4
  have F : IsForm (9 / 61) g ((p + q) / 2) ((p - q) / 2) {(2, 2), (4, 4)} :=
    .inr (.inr (.inr (.inl ⟨rfl, by rw [ts, gg]; norm_num, by
      rw [ts, ← hK]; linear_combination (p2 + q2) / 2⟩)))
  have one : (9 / 61 : ℝ) ^ 2 + g ^ 2 = 1 := by rw [gg]; norm_num
  have n : (9 / 61 : ℝ) ^ 2 ≠ 1 / 3 := by norm_num
  have a : (p - q) / 2 ≠ 9 / 61 * ((p + q) / 2) := fun e =>
    n (exception (by norm_num) g0 one t0 s0 F (.inl e))
  have b : (p + q) / 2 ≠ 9 / 61 * ((p - q) / 2) := fun e =>
    n (exception (by norm_num) g0 one t0 s0 F (.inr e))
  obtain ⟨c, sub, H⟩ := form_corner (by norm_num) g0 one t0 s0 a b F
  exact ⟨_, _, _, _, c, two_of H sub ⟨by norm_num, g0, one, t0, s0.ne', by positivity,
    fun e => a (by linarith), fun e => b (by linarith)⟩ s0 F (by decide) (by rw [ts]; norm_num)⟩

/-- **"In no triple" is needed**, and the exception in the form `BG`: at `h = r = 1/√3`, `t = 1`,
`s = 1/√3` there are fifteen different rays, three disjoint bow-ties, right angles from the centres
of `Y` and `Z` to wings in different bases of `X`, exactly three right angles in `XY` and in `XZ`, but
a right angle between the centre of `Y` and a wing of `Z` together with one between wings.
The centre of `Y`, its target in `X` and that wing of `Z` form a triple. -/
theorem extra_needed : ∃ x : Fin 3 × Fin 5 → E, IsRays x ∧
    IsBowTie x (place 0) ∧ IsBowTie x (place 1) ∧ IsBowTie x (place 2) ∧
    Orth x (1, 0) (0, 1) ∧ Orth x (2, 0) (0, 3) ∧
    (pairs x (place 0) (place 1)).card = 3 ∧ (pairs x (place 0) (place 2)).card = 3 ∧
    Orth x (1, 0) (2, 1) ∧ Orth x (1, 2) (2, 3) ∧ Orth x (1, 4) (2, 4) ∧ Orth x (0, 1) (2, 1) := by
  obtain ⟨h, h0, hh⟩ : ∃ h : ℝ, 0 < h ∧ h ^ 2 = 1 / 3 :=
    ⟨√(1 / 3), Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩
  obtain ⟨g, g0, gg⟩ : ∃ h : ℝ, 0 < h ∧ h ^ 2 = 2 / 3 :=
    ⟨√(2 / 3), Real.sqrt_pos.2 (by norm_num), Real.sq_sqrt (by norm_num)⟩
  have one : h ^ 2 + g ^ 2 = 1 := by rw [hh, gg]; norm_num
  have h1 : h < 1 := by nlinarith
  have hz : ∀ i j, tab h g 1 h i j = 0 ↔ (i, j) ∈ ([(0, 1), (2, 3), (4, 4)] : List (Fin 5 × Fin 5)) := by
    have a1 : h + h ≠ 0 := by positivity
    have a2 : h * h - 1 ≠ 0 := by nlinarith
    have a3 : g ^ 2 + h ^ 2 - h * h ≠ 0 := by rw [gg]; nlinarith
    have a4 : g ^ 2 + 1 - h * h ≠ 0 := by rw [gg]; nlinarith
    have a5 : h * (h ^ 2 + 1 + h ^ 2 + h ^ 2) - g ^ 2 * h ≠ 0 := by rw [gg, hh]; nlinarith
    have a6 : h * h * (1 + 1) - g ^ 2 = 0 := by rw [gg]; nlinarith
    have a7 : h ^ 2 + 1 + h ^ 2 + h * h ≠ 0 := by positivity
    have a8 : h * (1 + h ^ 2) - g ^ 2 * h ≠ 0 := by rw [gg, hh]; nlinarith
    have a9 : h * h - g ^ 2 ≠ 0 := by rw [gg]; nlinarith
    have b1 : 1 + h ^ 2 + h * h ≠ 0 := by positivity
    have b2 : h ^ 2 + h ^ 2 + h ^ 2 + h * h ≠ 0 := by positivity
    have b3 : h * (1 + 1) + h ≠ 0 := by positivity
    have b4 : h ^ 2 + h * h - g ^ 2 = 0 := by rw [gg]; nlinarith
    intro i j
    fin_cases i <;> fin_cases j <;> simp [tab, h0.ne', g0.ne', a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4]
  have pat := pattern h0 g0 one one_pos h0 hz
  have nz := sys_ne_zero (t := 1) (s := h) h0 g0 one
  have card : ∀ k l : Fin 3, (pairs (sys h g 1 h) (place k) (place l)) =
      Finset.univ.filter fun p => adj [(0, 1), (2, 3), (4, 4)] (k, p.1) (l, p.2) = true := fun k l => by
    classical
    ext p; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]; exact pat _ _
  refine ⟨sys h g 1 h, rays_of pat nz (by decide +kernel), bow_of pat 0 (by decide +kernel),
    bow_of pat 1 (by decide +kernel), bow_of pat 2 (by decide +kernel), (pat _ _).2 (by decide), (pat _ _).2 (by decide),
    ?_, ?_, (pat _ _).2 (by decide), (pat _ _).2 (by decide), (pat _ _).2 (by decide), (pat _ _).2 (by decide)⟩
  · rw [card]; decide +kernel
  · rw [card]; decide +kernel

end RigidCorner
