import TouchingIslands.Main
import Islands.Examples

/-!
# Controls

* `ck_system`, `ck_touch`: the hypotheses can be met.  In the 31 rays of Conway and Kochen with all their 17 bases the islands of (1,2,0) and (1,4,-1)
  miss different bases and touch; the exchanged rays are (1,1,1) and (0,1,-1).
* `weak_test_false`: with `≥` in place of `>` the inequality (2) does not suffice: three unit vectors with scalar products 1/4 give equality, and no
  direction is less than 45 degrees from all three.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake Exchange.Examples

namespace TouchingIslands.Examples

theorem ck_system : RaySystem ck (bases ck) := ⟨ck_isKS.isRays, Islands.Examples.ck_uncolourable⟩

/-- Whole-number test: `i` is less than 45 degrees from `p`. -/
def nr (p : ℤ × ℤ × ℤ) (i : Fin 31) : Bool := decide (dot p p * dot (z i) (z i) < 2 * dot p (z i) ^ 2)

lemma nr_iff {p : ℤ × ℤ × ℤ} {i : Fin 31} : Exchange.Near (vec p) (ck i) ↔ nr p i = true := by rw [near_vec, nr, decide_eq_true_iff]

lemma failing_at {p : ℤ × ℤ × ℤ} {a b d : Fin 31} (h1 : a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ dot (z a) (z b) = 0 ∧ dot (z a) (z d) = 0 ∧ dot (z b) (z d) = 0)
    (h2 : nr p a = false ∧ nr p b = false ∧ nr p d = false)
    (h3 : ∀ a' b' : Fin 31, nr p a' = false → nr p b' = false → a' ≠ b' → dot (z a') (z b') = 0 → ∀ d', nr p d' = false → a' ≠ d' → b' ≠ d' →
      dot (z a') (z d') = 0 → dot (z b') (z d') = 0 → ({a', b', d'} : Finset (Fin 31)) = {a, b, d}) :
    failing (bases ck) (cap ck (vec p)) = {{a, b, d}} := by
  ext t
  rw [mem_failing, Finset.mem_singleton]
  have nn : ∀ i, i ∉ cap ck (vec p) ↔ nr p i = false := fun i => by
    rw [← Bool.not_eq_true, ← nr_iff]; exact Iff.rfl
  constructor
  · rintro ⟨ht, k⟩
    obtain ⟨a', b', d', rfl, q1, q2, q3, q4, q5, q6⟩ := base_iff (mem_bases.1 ht)
    exact h3 a' b' ((nn a').1 (k a' (by simp))) ((nn b').1 (k b' (by simp))) q1 q4 d' ((nn d').1 (k d' (by simp))) q2 q3 q5 q6
  · rintro rfl
    refine ⟨mem_bases.2 (SimpleGraph.is3Clique_iff.2 ⟨a, b, d, ⟨h1.1, ck_orth.2 h1.2.2.2.1⟩, ⟨h1.2.1, ck_orth.2 h1.2.2.2.2.1⟩,
      ⟨h1.2.2.1, ck_orth.2 h1.2.2.2.2.2⟩, rfl⟩), fun v hv => (nn v).2 ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [h2.1, h2.2.1, h2.2.2]

theorem fail1 : failing (bases ck) (cap ck (vec (1, 2, 0))) = {{2, 4, 15}} :=
  failing_at (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fail2 : failing (bases ck) (cap ck (vec (1, 4, -1))) = {{10, 18, 21}} :=
  failing_at (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The common point, not yet of length 1: `√2 (1,1,1) + √3 (0,1,-1)`. -/
noncomputable def con : E := √2 • ck 21 + √3 • ck 2

/-- Every ray near (1,2,0) or (1,4,-1) is at most 45 degrees from `con`: with `a`, `b` the scalar products with (1,1,1) and (0,1,-1) and `n` the
square of the length, `4a² + 6b² + 4ab√6 ≥ 12n`. -/
lemma check : ∀ i : Fin 31, (nr (1, 2, 0) i = true ∨ nr (1, 4, -1) i = true) →
    0 ≤ dot (z 21) (z i) * dot (z 2) (z i) ∧
    12000 * dot (z i) (z i) ≤ 4000 * dot (z 21) (z i) ^ 2 + 6000 * dot (z 2) (z i) ^ 2 + 9796 * (dot (z 21) (z i) * dot (z 2) (z i)) := by
  decide +kernel

lemma con_near {i : Fin 31} (h : nr (1, 2, 0) i = true ∨ nr (1, 4, -1) i = true) : ‖con‖ ^ 2 * ‖ck i‖ ^ 2 ≤ 2 * ⟪con, ck i⟫_ℝ ^ 2 := by
  obtain ⟨h1, h2⟩ := check i h
  have s2 : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s3 : √(3:ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have n : ‖con‖ ^ 2 = 12 := by
    rw [← real_inner_self_eq_norm_sq, con]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ck, inner_vec]
    rw [show dot (z 21) (z 21) = 3 by decide +kernel, show dot (z 21) (z 2) = 0 by decide +kernel, show dot (z 2) (z 21) = 0 by decide +kernel,
      show dot (z 2) (z 2) = 2 by decide +kernel]
    push_cast; nlinarith
  have s6 : (2.449 : ℝ) ≤ √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have i1 : ⟪con, ck i⟫_ℝ = √2 * (dot (z 21) (z i) : ℝ) + √3 * (dot (z 2) (z i) : ℝ) := by
    rw [con, inner_add_left, real_inner_smul_left, real_inner_smul_left]; simp only [ck, inner_vec]
  rw [n, i1, show ‖ck i‖ ^ 2 = (dot (z i) (z i) : ℝ) from norm_vec _]
  have h1' : (0:ℝ) ≤ (dot (z 21) (z i) : ℝ) * (dot (z 2) (z i) : ℝ) := by exact_mod_cast h1
  have h2' : 12000 * (dot (z i) (z i) : ℝ) ≤ 4000 * (dot (z 21) (z i) : ℝ) ^ 2 + 6000 * (dot (z 2) (z i) : ℝ) ^ 2 +
    9796 * ((dot (z 21) (z i) : ℝ) * (dot (z 2) (z i) : ℝ)) := by exact_mod_cast h2
  set A := (dot (z 21) (z i) : ℝ)
  set B := (dot (z 2) (z i) : ℝ)
  have e : (√2 * A + √3 * B) ^ 2 = 2 * A ^ 2 + 3 * B ^ 2 + 2 * (√2 * √3 * (A * B)) := by linear_combination A ^ 2 * s2 + B ^ 2 * s3
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right s6 h1']

lemma island_at {p : ℤ × ℤ × ℤ} {F : Finset (Fin 31)} (h : failing (bases ck) (cap ck (vec p)) = {F}) :
    IsIsland ck (bases ck) (Islands.island ck (bases ck) (vec p)) (sel ck (bases ck) (vec p)) F :=
  ⟨vec p, by change (failing _ _).card = 1; rw [h]; simp, rfl, rfl, h⟩

lemma con_border {p : ℤ × ℤ × ℤ} (hp : ∀ i, nr p i = true → nr (1, 2, 0) i = true ∨ nr (1, 4, -1) i = true) {F : Finset (Fin 31)}
    (h : failing (bases ck) (cap ck (vec p)) = {F}) : StarBases.un con ∈ border (Islands.island ck (bases ck) (vec p)) := by
  have c0 : con ≠ 0 := by
    intro e
    have := con_near (i := 21) (by decide +kernel)
    have n : ⟪con, ck 21⟫_ℝ = √2 * 3 := by
      rw [con, inner_add_left, real_inner_smul_left, real_inner_smul_left]; simp only [ck, inner_vec]
      rw [show dot (z 21) (z 21) = 3 by decide +kernel, show dot (z 2) (z 21) = 0 by decide +kernel]; simp
    rw [e, inner_zero_left] at n
    have : 0 < √(2:ℝ) := by positivity
    linarith
  rw [(island_at h).border ck_system]
  refine ⟨StarBases.norm_un c0, fun v hv => ?_⟩
  have k := con_near (hp v (nr_iff.1 hv.2))
  have n1 := norm_pos_iff.2 c0
  have n2 := norm_pos_iff.2 (ck_isKS.ne_zero v)
  unfold ray StarBases.un
  rw [real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, inv_pow, inv_pow, ← mul_assoc, ← mul_inv, inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  linarith

/-- Two islands of the 31 rays that touch and miss different bases. -/
theorem ck_touch : ∃ P Q S S', IsIsland ck (bases ck) P S {2, 4, 15} ∧ IsIsland ck (bases ck) Q S' {10, 18, 21} ∧ P ≠ Q ∧ Touch P Q ∧
    ({2, 4, 15} : Finset (Fin 31)) ≠ {10, 18, 21} := by
  have ne : ({2, 4, 15} : Finset (Fin 31)) ≠ {10, 18, 21} := by decide
  refine ⟨_, _, _, _, island_at fail1, island_at fail2, fun e => ?_, ⟨_, con_border (fun i h => .inl h) fail1, con_border (fun i h => .inr h) fail2⟩, ne⟩
  have h1 := island_at fail1
  rw [e] at h1
  exact ne (h1.unique ck_system (island_at fail2)).2

/-- Equality in (2) is not enough. -/
theorem weak_test_false : ∃ a b c : E, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ 0 < ⟪a, b⟫_ℝ * ⟪b, c⟫_ℝ * ⟪c, a⟫_ℝ ∧
    1 ≤ |⟪a, b⟫_ℝ| + |⟪b, c⟫_ℝ| + |⟪c, a⟫_ℝ| + 2 * √(|⟪a, b⟫_ℝ| * |⟪b, c⟫_ℝ| * |⟪c, a⟫_ℝ|) ∧
    ¬∃ p : E, ‖p‖ = 1 ∧ 1 / 2 < ⟪p, a⟫_ℝ ^ 2 ∧ 1 / 2 < ⟪p, b⟫_ℝ ^ 2 ∧ 1 / 2 < ⟪p, c⟫_ℝ ^ 2 := by
  -- on the cone of half-angle 45 degrees around (1,1,1)
  have key : ∃ y : Fin 3 → E, (∀ i, ‖y i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪y i, y j⟫_ℝ = 1 / 4 := by
    obtain ⟨α, s1⟩ : ∃ α : ℝ, α ^ 2 = 3 / 4 := ⟨√(3/4), Real.sq_sqrt (by norm_num)⟩
    obtain ⟨β, s2⟩ : ∃ β : ℝ, 2 * α * β + 3 * β ^ 2 = 1 / 4 := ⟨(√(3/2) - α) / 3, by
      have : √(3/2 : ℝ) ^ 2 = 3/2 := Real.sq_sqrt (by norm_num)
      linear_combination this / 3 - s1 / 3⟩
    let y : Fin 3 → E := ![!₂[α + β, β, β], !₂[β, α + β, β], !₂[β, β, α + β]]
    have inn : ∀ i j, ⟪y i, y j⟫_ℝ = if i = j then 1 else 1 / 4 := by
      intro i j
      rw [BowTies.inner_coord]
      fin_cases i <;> fin_cases j <;> simp [y] <;> first | linear_combination s2 | linear_combination s1 + s2
    refine ⟨y, fun i => ?_, fun i j h => by rw [inn, ite_eq_right h]⟩
    have := inn i i
    rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at this
    rcases sq_eq_one_iff_of_side this with e | e
    · exact e
    · linarith [norm_nonneg (y i)]
  obtain ⟨y, h1, h2⟩ := key
  have q : √(1 / 4 * (1 / 4) * (1 / 4) : ℝ) = 1 / 8 := by
    rw [show (1 / 4 * (1 / 4) * (1 / 4) : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ab : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
  refine ⟨y 0, y 1, y 2, h1 0, h1 1, h1 2, ?_, ?_, ?_⟩
  · rw [h2 0 1 (by decide), h2 1 2 (by decide), h2 2 0 (by decide)]; norm_num
  · rw [h2 0 1 (by decide), h2 1 2 (by decide), h2 2 0 (by decide), ab, q]; norm_num
  · rintro ⟨p, hp, k0, k1, k2⟩
    have := (triple_test Finset.univ y (fun i _ => h1 i) (by simp)).1 ⟨p, hp, fun i _ => by fin_cases i <;> assumption⟩ 0 (by simp) 1 (by simp) 2
      (by simp) (by decide) (by decide) (by decide)
    have := this.2
    rw [h2 0 1 (by decide), h2 1 2 (by decide), h2 2 0 (by decide), ab, q] at this
    norm_num at this

end TouchingIslands.Examples
