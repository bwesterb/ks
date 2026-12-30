import TwoStarsOut.Orbit

/-!
# One base seen from two centres (math-model 023, "A missing loose edge")

`e` an orthonormal basis, `v`, `w` unit vectors, not orthogonal, not parallel, no `e i` orthogonal to one of
them.  If the half-turns about `v` and `w` give the same base, then the angle of `v` and `w` is 60 degrees
(`sixty`), a quarter-turn of `e` about `v` has no ray orthogonal to `w` (`untouched`), and no quarter-turn
about `v` gives the same base as one about `w` (`no_common_quarter`).
Differences from the text: traces are replaced by sums of three scalar products.
-/

open scoped InnerProductSpace

namespace TwoStarsOut

open TriangleRules (E)
open BowTies (cross)

/-- Orthonormal. -/
def ON (e : Fin 3 → E) : Prop := ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0

section
variable {e : Fin 3 → E} (he : ON e)
include he

lemma ON.orthonormal : Orthonormal ℝ e := orthonormal_iff_ite.2 he

/-- Parseval. -/
lemma ON.sum (x y : E) : ∑ i, ⟪x, e i⟫_ℝ * ⟪y, e i⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    rw [LinearIndependent.span_eq_top_of_card_eq_finrank he.orthonormal.linearIndependent (by simp)]
  have := (OrthonormalBasis.mk he.orthonormal hs).sum_inner_mul_inner x y
  simp only [OrthonormalBasis.coe_mk] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (e i) y]

lemma ON.one (i : Fin 3) : ⟪e i, e i⟫_ℝ = 1 := by rw [he]; simp
lemma ON.ne {i j : Fin 3} (h : i ≠ j) : ⟪e i, e j⟫_ℝ = 0 := by rw [he]; simp [h]
end

lemma fin3 {j : Fin 3 → Fin 3} (inj : Function.Injective j) (nf : ∀ i, j i ≠ i) :
    (j 0 = 1 ∧ j 1 = 2 ∧ j 2 = 0) ∨ (j 0 = 2 ∧ j 1 = 0 ∧ j 2 = 1) := by
  revert j; decide

lemma third3 (i j : Fin 3) (h : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k ∧ (∀ a, a = i ∨ a = j ∨ a = k) ∧
    ∀ f : Fin 3 → ℝ, f i + f j + f k = f 0 + f 1 + f 2 := by
  have h1 : ∃ k, i ≠ k ∧ j ≠ k ∧ ∀ a, a = i ∨ a = j ∨ a = k := by revert i j; decide
  obtain ⟨k, ik, jk, all⟩ := h1
  refine ⟨k, ik, jk, all, fun f => ?_⟩
  have : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by ext a; simpa using all a
  rw [← Fin.sum_univ_three, this, Finset.sum_insert (by simp [h, ik]), Finset.sum_pair jk]; ring

/-- A number that is ±1 or 0 in each term has a whole sum. -/
lemma whole {f : Fin 3 → ℝ} (h : ∀ i, f i = 0 ∨ f i = 1 ∨ f i = -1) : ∃ n : ℤ, ∑ i, f i = n := by
  have : ∀ i, ∃ n : ℤ, f i = n := fun i => by
    rcases h i with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose n hn using this
  exact ⟨∑ i, n i, by push_cast; exact Finset.sum_congr rfl fun i _ => hn i⟩

section
variable {e : Fin 3 → E} (he : ON e) {v w : E} (hv : ⟪v, v⟫_ℝ = 1) (hw : ⟪w, w⟫_ℝ = 1)
include he hv hw

omit he in
lemma norm_cross_sq : ⟪cross w v, cross w v⟫_ℝ = 1 - ⟪v, w⟫_ℝ ^ 2 := by
  rw [cross_cross_inner, hv, hw, real_inner_comm v w]; ring

/-- **Sixty degrees.**  Both half-turns give the same three lines. -/
theorem sixty (hc : ⟪v, w⟫_ℝ ≠ 0) (hp : ∀ r : ℝ, v ≠ r • w) (ve : ∀ i, ⟪v, e i⟫_ℝ ≠ 0)
    (we : ∀ i, ⟪w, e i⟫_ℝ ≠ 0) (h : ∀ i, ∃ j, ∃ r : ℝ, half v (e i) = r • half w (e j)) :
    ⟪v, w⟫_ℝ ^ 2 = 1 / 4 ∧ ∀ i, ⟪cross w v, e i⟫_ℝ ^ 2 = 1 / 4 := by
  choose j r hr using h
  have r2 : ∀ i, r i ^ 2 = 1 := fun i => by
    have := half_inner hv (e i) (e i)
    rw [hr, inner_smul_left, inner_smul_right, half_inner hw, he.one, he.one, conj_trivial] at this
    linarith
  have inj : Function.Injective j := fun a b hab => by
    by_contra hne
    have := half_inner hv (e a) (e b)
    rw [hr, hr b, hab, inner_smul_left, inner_smul_right, half_inner hw, he.one, he.ne hne,
      conj_trivial] at this
    have ra := r2 a; have rb := r2 b
    have z : r a * r b = 0 := by linarith
    have : (r a * r b) ^ 2 = 1 := by rw [mul_pow, ra, rb]; norm_num
    rw [z] at this; norm_num at this
  have nf : ∀ i, j i ≠ i := fun i hi => by
    have h1 := hr i
    rw [hi] at h1
    have q : r i * r i = 1 := by rw [← pow_two]; exact r2 i
    rcases mul_self_eq_one_iff.1 q with s | s
    · rw [s, one_smul] at h1
      unfold half at h1
      have h2 : (2 * ⟪v, e i⟫_ℝ) • v = (2 * ⟪w, e i⟫_ℝ) • w := by
        have := congrArg (· + e i) h1; simpa using this
      refine hp ((2 * ⟪v, e i⟫_ℝ)⁻¹ * (2 * ⟪w, e i⟫_ℝ)) ?_
      rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (ve i)), one_smul]
    · rw [s] at h1
      have h2 := congrArg (fun z => ⟪v, z⟫_ℝ) h1
      simp only [half, inner_sub_right, inner_smul_right, hv] at h2
      have : ⟪w, e i⟫_ℝ * ⟪v, w⟫_ℝ = 0 := by linarith
      exact mul_ne_zero (we i) hc this
  have c4 : ⟪v, w⟫_ℝ ^ 2 = 1 / 4 := by
    have z : ∀ i, ⟪half v (e i), half w (e i)⟫_ℝ = 0 := fun i => by
      rw [hr, inner_smul_left, half_inner hw, he.ne (nf i), mul_zero]
    have t : ∀ i, ⟪half v (e i), half w (e i)⟫_ℝ = 4 * ⟪v, w⟫_ℝ * (⟪v, e i⟫_ℝ * ⟪w, e i⟫_ℝ)
        - 2 * (⟪v, e i⟫_ℝ * ⟪v, e i⟫_ℝ) - 2 * (⟪w, e i⟫_ℝ * ⟪w, e i⟫_ℝ) + 1 := fun i => by
      simp only [half, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, he.one, real_inner_comm w (e i)]
      ring
    have s : ∑ i, ⟪half v (e i), half w (e i)⟫_ℝ = 0 := Finset.sum_eq_zero fun i _ => z i
    simp only [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, he.sum, hv, hw,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    push_cast at s
    linarith
  refine ⟨c4, ?_⟩
  set n := cross w v with hn
  have nv : ⟪n, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact cross_right w v
  have nw : ⟪n, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact cross_left w v
  have step : ∀ i, ⟪n, e i⟫_ℝ ^ 2 = ⟪n, e (j i)⟫_ℝ ^ 2 := fun i => by
    have h1 := congrArg (fun z => ⟪n, z⟫_ℝ) (hr i)
    simp only [half, inner_sub_right, inner_smul_right, nv, nw] at h1
    have : ⟪n, e i⟫_ℝ = r i * ⟪n, e (j i)⟫_ℝ := by linarith
    rw [this, mul_pow, r2, one_mul]
  have tot : ⟪n, e 0⟫_ℝ ^ 2 + ⟪n, e 1⟫_ℝ ^ 2 + ⟪n, e 2⟫_ℝ ^ 2 = 3 / 4 := by
    have := he.sum n n
    rw [Fin.sum_univ_three, norm_cross_sq hv hw, c4] at this
    linarith
  have s0 := step 0; have s1 := step 1; have s2 := step 2
  rcases fin3 inj nf with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a] at s0 <;> rw [b] at s1 <;> rw [c] at s2 <;>
    intro i <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

omit hw in
/-- At 60 degrees the quarter-turns of `e` about `v` have no ray orthogonal to `w`. -/
theorem untouched (ve : ∀ i, ⟪v, e i⟫_ℝ ≠ 0) (c4 : ⟪v, w⟫_ℝ ^ 2 = 1 / 4)
    (n4 : ∀ i, ⟪cross w v, e i⟫_ℝ ^ 2 = 1 / 4) (i : Fin 3) : ⟪w, turn v (e i)⟫_ℝ ≠ 0 := by
  intro h
  unfold turn at h
  rw [inner_add_right, inner_smul_right, cross_cyc, real_inner_comm, real_inner_comm] at h
  have key : ⟪v, e i⟫_ℝ ^ 2 * ⟪v, w⟫_ℝ ^ 2 = ⟪cross w v, e i⟫_ℝ ^ 2 := by
    have : ⟪v, e i⟫_ℝ * ⟪v, w⟫_ℝ = -⟪cross w v, e i⟫_ℝ := by
      have := real_inner_comm v w; have := real_inner_comm (e i) (cross w v)
      simp only [real_inner_comm w v, real_inner_comm (cross w v) (e i)] at *
      linarith
    rw [← mul_pow, this]; ring
  rw [c4, n4] at key
  have s := he.sum v v
  rw [Fin.sum_univ_three, hv] at s
  have p0 := mul_self_pos.2 (ve 0); have p1 := mul_self_pos.2 (ve 1); have p2 := mul_self_pos.2 (ve 2)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at key <;> nlinarith

/-- **No common quarter-turn** at 60 degrees. -/
theorem no_common_quarter (c4 : ⟪v, w⟫_ℝ ^ 2 = 1 / 4)
    (h : ∀ i, ∃ j, ∃ r : ℝ, turn v (e i) = r • turn w (e j)) : False := by
  have val : ∀ i, ⟪turn v (e i), turn w (e i)⟫_ℝ = 0 ∨ ⟪turn v (e i), turn w (e i)⟫_ℝ = 1 ∨
      ⟪turn v (e i), turn w (e i)⟫_ℝ = -1 := fun i => by
    obtain ⟨j, r, hr⟩ := h i
    have r2 := turn_inner hv (e i) (e i)
    rw [hr, inner_smul_left, inner_smul_right, turn_inner hw, he.one, he.one, conj_trivial] at r2
    rw [hr, inner_smul_left, turn_inner hw, conj_trivial, he]
    split_ifs
    · right; rw [mul_one]; exact mul_self_eq_one_iff.1 (by linarith)
    · left; ring
  obtain ⟨n, hn⟩ := whole val
  have t : ∀ i, ⟪turn v (e i), turn w (e i)⟫_ℝ = ⟪v, w⟫_ℝ * (⟪v, e i⟫_ℝ * ⟪w, e i⟫_ℝ)
      + ⟪cross v w, v⟫_ℝ * 0 + ⟪v, e i⟫_ℝ * ⟪cross v w, e i⟫_ℝ + ⟪w, e i⟫_ℝ * ⟪cross w v, e i⟫_ℝ
      + (⟪v, w⟫_ℝ - ⟪v, e i⟫_ℝ * ⟪w, e i⟫_ℝ) := fun i => by
    simp only [turn, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, cross_cross_inner, he.one]
    rw [cross_cyc w v (e i), real_inner_comm w (cross v (e i)), cross_cyc v w (e i),
      real_inner_comm (cross v w) (e i), real_inner_comm (cross w v) (e i), real_inner_comm w (e i)]
    ring
  have z1 : ⟪v, cross v w⟫_ℝ = 0 := cross_left v w
  have z2 : ⟪w, cross w v⟫_ℝ = 0 := cross_left w v
  simp only [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, he.sum, z1, z2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero] at hn
  push_cast at hn
  have h1 : ⟪v, w⟫_ℝ * ⟪v, w⟫_ℝ + 2 * ⟪v, w⟫_ℝ = n := by linarith
  have : (2 * ⟪v, w⟫_ℝ - 1) * (2 * ⟪v, w⟫_ℝ + 1) = 0 := by linear_combination 4 * c4
  rcases mul_eq_zero.1 this with h2 | h2
  · have h3 : ((4 * n : ℤ) : ℝ) = (5 : ℤ) := by
      push_cast; rw [← h1, show ⟪v, w⟫_ℝ = 1 / 2 by linarith]; norm_num
    have := Int.cast_injective h3; omega
  · have h3 : ((4 * n : ℤ) : ℝ) = (-3 : ℤ) := by
      push_cast; rw [← h1, show ⟪v, w⟫_ℝ = -1 / 2 by linarith]; norm_num
    have := Int.cast_injective h3; omega
end

/-! ### Joins inside an orbit -/

section
variable {e : Fin 3 → E} (he : ON e) {v : E} (hv : ⟪v, v⟫_ℝ = 1)
include he hv

omit hv in
/-- A right angle between `e` and its opposite: the same index, and `⟪v, e i⟫² = 1/2`. -/
lemma opposite_join (ve : ∀ i, ⟪v, e i⟫_ℝ ≠ 0) {i j : Fin 3} (h : ⟪e i, half v (e j)⟫_ℝ = 0) :
    i = j ∧ ⟪v, e i⟫_ℝ ^ 2 = 1 / 2 := by
  unfold half at h
  rw [inner_sub_right, inner_smul_right, he, real_inner_comm v (e i)] at h
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl] at h
    exact ⟨rfl, by linarith⟩
  · rw [ite_eq_right hij] at h
    exact absurd h (by simpa using ⟨ve j, ve i⟩)

/-- A right angle between `e` and its image under the quarter-turn: `cᵢ cⱼ = cₖ`, `i, j, k` all different,
with `c = ⟪v, e ·⟫²`. -/
lemma quarter_join (ve : ∀ i, ⟪v, e i⟫_ℝ ≠ 0) {i j : Fin 3} (h : ⟪e i, turn v (e j)⟫_ℝ = 0) :
    i ≠ j ∧ ⟪v, e i⟫_ℝ ^ 2 * ⟪v, e j⟫_ℝ ^ 2 = 1 - ⟪v, e i⟫_ℝ ^ 2 - ⟪v, e j⟫_ℝ ^ 2 := by
  unfold turn at h
  rw [inner_add_right, inner_smul_right, real_inner_comm v (e i)] at h
  by_cases hij : i = j
  · subst hij; rw [cross_right, add_zero] at h
    exact absurd h (mul_self_ne_zero.2 (ve i))
  · refine ⟨hij, ?_⟩
    have g := gram v (e j) (e i) (e i)
    rw [hv, he.one, he.one, he.ne (Ne.symm hij), real_inner_comm (e i) (cross v (e j)),
      he.ne hij, real_inner_comm v (e j), real_inner_comm v (e i)] at g
    have : ⟪e i, cross v (e j)⟫_ℝ = -(⟪v, e j⟫_ℝ * ⟪v, e i⟫_ℝ) := by linarith
    rw [this] at g
    linear_combination g

/-- **1/2, 1/3, 1/6.**  With both joins, some `⟪v, e k⟫²` is `1/6`. -/
theorem sixth (ve : ∀ i, ⟪v, e i⟫_ℝ ≠ 0) (h1 : ∃ i j, ⟪e i, half v (e j)⟫_ℝ = 0)
    (h2 : ∃ i j, ⟪e i, turn v (e j)⟫_ℝ = 0) : ∃ k, ⟪v, e k⟫_ℝ ^ 2 = 1 / 6 := by
  obtain ⟨a, b, h1⟩ := h1
  obtain ⟨i, j, h2⟩ := h2
  obtain ⟨-, h1⟩ := opposite_join he ve h1
  obtain ⟨hij, h2⟩ := quarter_join he hv ve h2
  have s := he.sum v v
  rw [hv, Fin.sum_univ_three] at s
  have p : ∀ i, 0 < ⟪v, e i⟫_ℝ ^ 2 := fun i => by have := ve i; positivity
  obtain ⟨k, hik, hjk, all, tot⟩ := third3 i j hij
  have s' := tot fun a => ⟪v, e a⟫_ℝ * ⟪v, e a⟫_ℝ
  rw [s] at s'
  have pi := p i; have pj := p j; have pk := p k
  rcases all a with rfl | rfl | rfl
  · exact ⟨k, by nlinarith⟩
  · exact ⟨k, by nlinarith⟩
  · nlinarith
end

end TwoStarsOut
