import IslandField.Main
import OneFailure.Obstacle

/-!
# The degree 2 is attained (36 rays), and `D` is not always 0

In the moving system of 36 rays (`CriticalFields.motion`) the selection {3, 4, 5, 10, 17, 22, 23, 26, 32, 34} misses only the base {29, 30, 35}.  Only the ray 34 depends on
`t`, and only the three rays of the missed base depend on `s = sOf t`.  So for rational `t` the field `L` is `ℚ` and `K = ℚ(s)`; `s` is a root of an equation of degree 2 whose
discriminant is not a square for `t = 4/5 + 1/11^k`.
-/

open scoped InnerProductSpace
open TriangleRules PathsGenerate.Checker CriticalFields SevenPairs CosineField LinearRelations OneFailure OneFailure.Check

namespace IslandField.Sharp

set_option maxRecDepth 100000

def s36 : ℕ := 21554660408
def S : Set (Fin 36) := bits 36 s36
def F : Fin 3 → Fin 36 := ![29, 30, 35]
def list : List (Fin 36) := [3, 4, 5, 10, 17, 22, 23, 26, 32, 34]

theorem mem_iff : ∀ v : Fin 36, v ∈ S ↔ v ∈ list := by
  have : ∀ v : Fin 36, s36.testBit v = true ↔ v ∈ list := by decide +kernel
  exact this

theorem oneFailure : IsOneFailure (orthGraph start36) S F := by
  have h0 : ((29, 30, 35) : Tri 36) ∈ Fields.tris := by decide +kernel
  exact valid_sound Obstacle36.model h0 (by decide +kernel)

theorem with_axis {t : ℝ} (e : orthGraph (motion t) = orthGraph start36) : reached (motion t) (insert (F 0) S) = Set.univ := by
  have h : insert (F 0) S = bits 36 (s36 ||| 2 ^ 29) := by
    ext v
    have : ∀ v : Fin 36, (v = 29 ∨ s36.testBit v = true) ↔ (s36 ||| 2 ^ 29).testBit v = true := by decide +kernel
    exact this v
  rw [h]
  exact reached_of_close (adj := Obstacle36.adj) (by rw [e]; exact Obstacle36.adj_ok) (by decide +kernel)

/-! ### `L` is rational, all products are positive -/

/-- The rays of `S` do not depend on `s`. -/
theorem vec_eq (t s : ℝ) {v : Fin 36} (hv : v ∈ S) : rays36 t s v = if v = 34 then ![6 * t ^ 2 + 7 * t + 4, 3 * t ^ 2 + 2 * t - 1, -4 * t - 1] else
    fun i => (Fields.moving36 v i : ℝ) := by
  have n : v ≠ 27 ∧ v ≠ 31 ∧ v ≠ 30 ∧ v ≠ 35 ∧ v ≠ 29 := by
    have : ∀ v ∈ list, v ≠ 27 ∧ v ≠ 31 ∧ v ≠ 30 ∧ v ≠ 35 ∧ v ≠ 29 := by decide +kernel
    exact this v ((mem_iff v).1 hv)
  obtain ⟨n1, n2, n3, n4, n5⟩ := n
  unfold rays36
  rw [ite_eq_right n1, ite_eq_right n2]
  by_cases h : v = 34
  · rw [ite_eq_left h, ite_eq_left h]
    funext i
    fin_cases i <;> simp [rayZ, X, rayB, cross_apply] <;> ring
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right n3, ite_eq_right n4, ite_eq_right n5]

/-- The rational numbers as a subfield of the real numbers. -/
noncomputable def Rat' : Subfield ℝ := (Rat.castHom ℝ).fieldRange

theorem partField_rational (q : ℚ) : partField (motion q) S ≤ Rat' := by
  have co : ∀ v ∈ S, ∀ i, rays36 (q : ℝ) (sOf q) v i ∈ Rat' := fun v hv i => by
    rw [vec_eq _ _ hv]
    have hq : (q : ℝ) ∈ Rat' := ⟨q, rfl⟩
    have num : ∀ n : ℕ, (n : ℝ) ∈ Rat' := fun n => natCast_mem _ n
    split_ifs
    · fin_cases i
      · exact Rat'.add_mem (Rat'.add_mem (Rat'.mul_mem (by exact_mod_cast num 6) (Rat'.pow_mem hq 2)) (Rat'.mul_mem (by exact_mod_cast num 7) hq)) (by exact_mod_cast num 4)
      · exact Rat'.sub_mem (Rat'.add_mem (Rat'.mul_mem (by exact_mod_cast num 3) (Rat'.pow_mem hq 2)) (Rat'.mul_mem (by exact_mod_cast num 2) hq)) Rat'.one_mem
      · exact Rat'.sub_mem (Rat'.mul_mem (Rat'.neg_mem (by exact_mod_cast num 4)) hq) Rat'.one_mem
    · exact intCast_mem Rat' _
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨v, hv, w, hw, rfl⟩
  have ip : ∀ v ∈ S, ∀ w ∈ S, ⟪motion q v, motion q w⟫_ℝ ∈ Rat' := fun v hv w hw => by
    rw [motion, motion, Fields.inner_toE]
    exact Rat'.add_mem (Rat'.add_mem (Rat'.mul_mem (co v hv 0) (co w hw 0)) (Rat'.mul_mem (co v hv 1) (co w hw 1))) (Rat'.mul_mem (co v hv 2) (co w hw 2))
  show cosSq _ _ ∈ Rat'
  rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact Rat'.div_mem (Rat'.pow_mem (ip v hv w hw) 2) (Rat'.mul_mem (ip v hv v hv) (ip w hw w hw))

theorem positive {t : ℝ} (ht : |t - 4 / 5| < 1 / 10) : Positive (motion t) S := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have fix : ∀ v ∈ list, ∀ w ∈ list, v ≠ 34 → w ≠ 34 → 0 < ∑ i, Fields.moving36 v i * Fields.moving36 w i := by decide +kernel
  have p34 : ∀ v ∈ list, v ≠ 34 → 0 < (Fields.moving36 v 0 : ℝ) * (6 * t ^ 2 + 7 * t + 4) + Fields.moving36 v 1 * (3 * t ^ 2 + 2 * t - 1) + Fields.moving36 v 2 * (-4 * t - 1) := by
    intro v hv hn
    simp only [list, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hn | (simp [Fields.moving36]; nlinarith)
  refine ⟨fun _ => 1, fun v hv w hw => ?_⟩
  rw [one_smul, one_smul, motion, motion, Fields.inner_toE, vec_eq _ _ hv, vec_eq _ _ hw]
  have lv := (mem_iff v).1 hv; have lw := (mem_iff w).1 hw
  by_cases a : v = 34 <;> by_cases b : w = 34
  · rw [ite_eq_left a, ite_eq_left b]
    show 0 < (6 * t ^ 2 + 7 * t + 4) * (6 * t ^ 2 + 7 * t + 4) + (3 * t ^ 2 + 2 * t - 1) * (3 * t ^ 2 + 2 * t - 1) + (-4 * t - 1) * (-4 * t - 1)
    have : 0 < 6 * t ^ 2 + 7 * t + 4 := by nlinarith
    nlinarith [mul_pos this this, mul_self_nonneg (3 * t ^ 2 + 2 * t - 1), mul_self_nonneg (-4 * t - 1)]
  · rw [ite_eq_left a, ite_eq_right b]
    have := p34 w lw b
    show 0 < (6 * t ^ 2 + 7 * t + 4) * (Fields.moving36 w 0 : ℝ) + (3 * t ^ 2 + 2 * t - 1) * (Fields.moving36 w 1 : ℝ) + (-4 * t - 1) * (Fields.moving36 w 2 : ℝ)
    linarith
  · rw [ite_eq_right a, ite_eq_left b]
    exact p34 v lv a
  · rw [ite_eq_right a, ite_eq_right b]
    have := fix v lv w lw a b
    rw [Fin.sum_univ_three] at this
    exact_mod_cast this

/-! ### `K` is not rational -/

/-- `disc t` is not a rational square for `t = 4/5 + 1/11^k`, `k ≥ 1`. -/
theorem disc_not_square (k : ℕ) (r : ℚ) : ((21 * (4 / 5 + 1 / 11 ^ (k + 1) : ℚ) ^ 2 + 16 * (4 / 5 + 1 / 11 ^ (k + 1)) + 4) ^ 2 -
    4 * (15 * (4 / 5 + 1 / 11 ^ (k + 1)) ^ 2 - 4 * (4 / 5 + 1 / 11 ^ (k + 1)) + 2) * (12 * (4 / 5 + 1 / 11 ^ (k + 1)) ^ 2 + 14 * (4 / 5 + 1 / 11 ^ (k + 1)) + 8)) ≠ r ^ 2 := by
  intro h
  let m : ℤ := 11 ^ (k + 1)
  let N : ℤ := -279 * (4 * m + 5) ^ 4 + 24 * (4 * m + 5) ^ 3 * (5 * m) + 72 * (4 * m + 5) ^ 2 * (5 * m) ^ 2 + 144 * (4 * m + 5) * (5 * m) ^ 3 - 48 * (5 * m) ^ 4
  have m0 : ((11 : ℚ) ^ (k + 1)) ≠ 0 := by positivity
  have e : ((N : ℤ) : ℚ) = (r * (5 * 11 ^ (k + 1)) ^ 2) * (r * (5 * 11 ^ (k + 1)) ^ 2) := by
    have : (r * (5 * 11 ^ (k + 1)) ^ 2) * (r * (5 * 11 ^ (k + 1)) ^ 2) = r ^ 2 * (5 * 11 ^ (k + 1)) ^ 4 := by ring
    rw [this, ← h]
    simp only [N, m]; push_cast
    field_simp
    ring
  have sq : IsSquare N := Rat.isSquare_intCast_iff.1 ⟨_, e⟩
  obtain ⟨n, hn⟩ := sq
  have z := congrArg (Int.cast : ℤ → ZMod 11) hn
  have m1 : ((m : ℤ) : ZMod 11) = 0 := by
    simp only [m]; push_cast; rw [pow_succ, show (11 : ZMod 11) = 0 from by decide, mul_zero]
  simp only [N] at z
  push_cast at z
  rw [m1] at z
  revert z
  generalize ((n : ℤ) : ZMod 11) = a
  revert a; decide

/-- **The degree 2 is attained**: a ray-critical system of 36 rays and a selection with one failure, positive products, generating with one axis, `[K : L] = 2`.
So `S` does not generate alone, and `D` is not a square in `L`. -/
theorem degree_two_attained : ∃ x : Fin 36 → E, OneCut.RayCritical x ∧ ∃ (S : Set (Fin 36)) (F : Fin 3 → Fin 36), IsOneFailure (orthGraph x) S F ∧ Positive x S ∧
    (∀ i, reached x (insert (F i) S) = Set.univ) ∧ reached x S ≠ Set.univ ∧ (partField x S).relfinrank (cosField x) = 2 := by
  obtain ⟨-, -, ⟨ε, hε, near⟩, -⟩ := motion36
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hε (by norm_num : (0 : ℝ) < 1 / 10)) (by norm_num : (1 / 11 : ℝ) < 1)
  let q : ℚ := 4 / 5 + 1 / 11 ^ (k + 1)
  have hq : (q : ℝ) = 4 / 5 + 1 / 11 ^ (k + 1) := by simp only [q]; push_cast; ring
  have small : |(q : ℝ) - 4 / 5| < min ε (1 / 10) := by
    rw [hq, add_sub_cancel_left, abs_of_pos (by positivity)]
    refine lt_of_le_of_lt ?_ hk
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  obtain ⟨crit, gr, eq1, fld⟩ := near q (lt_of_lt_of_le small (min_le_left _ _))
  have one : IsOneFailure (orthGraph (motion q)) S F := by rw [gr]; exact oneFailure
  have pos := positive (lt_of_lt_of_le small (min_le_right _ _))
  have r0 := with_axis gr
  have ne : cosField (motion q) ≠ partField (motion q) S := fun e => by
    have hs : sOf q ∈ Rat' := partField_rational q (e ▸ fld ▸ Subfield.subset_closure (by simp))
    obtain ⟨s, hs⟩ := hs
    have hs : (s : ℝ) = sOf q := hs
    rw [← hs] at eq1
    refine disc_not_square k (2 * (15 * q ^ 2 - 4 * q + 2) * s + (21 * q ^ 2 + 16 * q + 4)) ?_
    show (21 * q ^ 2 + 16 * q + 4) ^ 2 - 4 * (15 * q ^ 2 - 4 * q + 2) * (12 * q ^ 2 + 14 * q + 8) = _
    unfold eqOne at eq1
    have eq2 : (15 * q ^ 2 - 4 * q + 2) * s ^ 2 + (21 * q ^ 2 + 16 * q + 4) * s + 12 * q ^ 2 + 14 * q + 8 = 0 := by exact_mod_cast eq1
    linear_combination (-4 * (15 * q ^ 2 - 4 * q + 2)) * eq2
  refine ⟨motion q, ⟨crit.ks, crit.critical.needed⟩, S, F, one, pos, fun i => ?_, fun r => ne (field_eq crit.ks one pos r), (degree crit.ks one pos r0).resolve_left fun h => ne h.1⟩
  have sub : S ⊆ reached (motion q) (insert (F i) S) := fun v hv => .start v (Or.inr hv)
  refine Set.eq_univ_of_univ_subset (r0 ▸ reached_mono fun v hv => ?_)
  rcases hv with rfl | hv
  exacts [axes_reached crit.ks one sub (.start _ (Or.inl rfl)) 0, sub hv]

/-- In the 36-ray system itself: every ray of the missed base has just one neighbour outside the base in what `S` reaches, so `S` does not generate alone. -/
theorem closed : ∀ i, F i ∉ reached start36 S := by
  have k : ∀ v : Fin 36, (v = 29 ∨ v = 30 ∨ v = 35) → ∀ a, Fields.joined v a = true → ∀ b, Fields.joined v b = true → a ≠ b → (a = 29 ∨ a = 30 ∨ a = 35) ∨ (b = 29 ∨ b = 30 ∨ b = 35) := by
    decide +kernel
  have sub : reached start36 S ⊆ {v | ¬(v = 29 ∨ v = 30 ∨ v = 35)} := by
    refine reached_least (fun v hv => ?_) fun v a ha b hb hab h1 h2 hv => ?_
    · have : ∀ v ∈ list, ¬(v = 29 ∨ v = 30 ∨ v = 35) := by decide +kernel
      exact this v ((mem_iff v).1 hv)
    · rcases k v hv a ((start36_joined _ _).1 h1) b ((start36_joined _ _).1 h2) hab with h | h
      exacts [ha h, hb h]
  have m : ∀ i, F i = 29 ∨ F i = 30 ∨ F i = 35 := by decide
  exact fun i hi => sub hi (m i)

/-- The three single blockers. -/
def u : Fin 3 → Fin 36 := ![34, 26, 5]

/-- **`D` need not be 0**: 1936/1703025 for the three single blockers 34, 26, 5 of the axes 29, 30, 35 in the whole-number system of 36 rays (a square in `ℚ`, so there `K = L`,
although `S` does not generate alone: see `closed`). -/
theorem disc_not_zero : (∀ i a, a ∈ blockers (orthGraph start36) S (F i) ↔ a = u i) ∧ discOf start36 (u 0) (u 1) (u 2) = 1936 / 1703025 := by
  refine ⟨fun i a => ?_, ?_⟩
  · have k : ∀ (i : Fin 3) (a : Fin 36), (s36.testBit a = true ∧ Fields.joined (F i) a = true) ↔ a = u i := by decide +kernel
    rw [← k, ← start36_joined]; exact Iff.rfl
  show discOf start36 34 26 5 = _
  have c : ∀ v w, cosSq (start36 v) (start36 w) = ((∑ i, Fields.moving36 v i * Fields.moving36 w i : ℤ) : ℝ) ^ 2 /
      (((∑ i, Fields.moving36 v i * Fields.moving36 v i : ℤ) : ℝ) * ((∑ i, Fields.moving36 w i * Fields.moving36 w i : ℤ) : ℝ)) := fun v w => by
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, start36, start36, Fields.inner_intRay, Fields.inner_intRay, Fields.inner_intRay]
  have e1 : (∑ i, Fields.moving36 34 i * Fields.moving36 26 i) = 30 := by decide +kernel
  have e2 : (∑ i, Fields.moving36 34 i * Fields.moving36 5 i) = 8 := by decide +kernel
  have e3 : (∑ i, Fields.moving36 26 i * Fields.moving36 5 i) = 2 := by decide +kernel
  have n1 : (∑ i, Fields.moving36 34 i * Fields.moving36 34 i) = 290 := by decide +kernel
  have n2 : (∑ i, Fields.moving36 26 i * Fields.moving36 26 i) = 6 := by decide +kernel
  have n3 : (∑ i, Fields.moving36 5 i * Fields.moving36 5 i) = 3 := by decide +kernel
  rw [discOf, disc, c, c, c, e1, e2, e3, n1, n2, n3]; norm_num

end IslandField.Sharp
