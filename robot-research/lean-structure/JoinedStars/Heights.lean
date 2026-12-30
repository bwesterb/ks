import TwoStarsOut.Centres

/-!
# The orbit of a saturating base, and its squared heights (math-model 023b)

Vectors only.  `v` a unit vector; `z`, `z'` the two mates of `v` in one base of its star; `e`, `f`
orthonormal bases.  `Sat v l l' e`: `e i` is orthogonal to `l i` or to `l' i`, and no `e i` is orthogonal to
`v`.  Uses the orbit lemma, `opposite_join` and `quarter_join` of `TwoStarsOut` (math-model 023).
-/

open scoped InnerProductSpace

namespace JoinedStars

open TriangleRules (E)
open BowTies (cross)
open TwoStarsOut

/-- `v` a unit vector, `l i`, `l' i` its two mates in the base number `i` of its star. -/
structure Star (v : E) (l l' : Fin 3 → E) : Prop where
  one : ⟪v, v⟫_ℝ = 1
  ne : ∀ i, l i ≠ 0
  ne' : ∀ i, l' i ≠ 0
  orth : ∀ i, ⟪v, l i⟫_ℝ = 0
  orth' : ∀ i, ⟪v, l' i⟫_ℝ = 0
  mates : ∀ i, ⟪l i, l' i⟫_ℝ = 0

/-- The orthonormal basis `e` saturates the star. -/
structure Sat (v : E) (l l' e : Fin 3 → E) : Prop where
  on : ON e
  ne : ∀ i, ⟪v, e i⟫_ℝ ≠ 0
  meets : ∀ i, ⟪e i, l i⟫_ℝ = 0 ∨ ⟪e i, l' i⟫_ℝ = 0

/-- A pair of mates of `v`, in any order. -/
structure Pair (v z z' : E) : Prop where
  ne : z ≠ 0
  ne' : z' ≠ 0
  orth : ⟪v, z⟫_ℝ = 0
  orth' : ⟪v, z'⟫_ℝ = 0
  mates : ⟪z, z'⟫_ℝ = 0

lemma Pair.symm {v z z' : E} (h : Pair v z z') : Pair v z' z :=
  ⟨h.ne', h.ne, h.orth', h.orth, by rw [real_inner_comm]; exact h.mates⟩

lemma Star.pair {v : E} {l l' : Fin 3 → E} (h : Star v l l') (i : Fin 3) : Pair v (l i) (l' i) :=
  ⟨h.ne i, h.ne' i, h.orth i, h.orth' i, h.mates i⟩

lemma Par.of_inner {a b z : E} (h : Par a b) (h0 : ⟪a, z⟫_ℝ = 0) : ⟪b, z⟫_ℝ = 0 := by
  obtain ⟨r, r0, rfl⟩ := h
  rw [inner_smul_left] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by simpa using r0)

section
variable {v : E} {l l' e f : Fin 3 → E} (hs : Star v l l') (he : Sat v l l' e) (hf : Sat v l l' f)
include hs he

lemma not_both {z z' : E} (hz : Pair v z z') (h1 : ⟪e 0, z⟫_ℝ = 0) (h2 : ⟪e 0, z'⟫_ℝ = 0) : False := by
  have hv := hs.one
  have a := gram v z (e 0) (e 0)
  obtain ⟨s, h3⟩ := plane hv hz.orth hz.orth' hz.ne (by rw [real_inner_comm]; exact hz.mates)
  have h4 : ⟪cross v z, e 0⟫_ℝ = 0 := by
    have s0 : s ≠ 0 := by rintro rfl; exact hz.ne' (by rw [h3, zero_smul])
    rw [h3, inner_smul_right] at h2
    rw [real_inner_comm]; exact (mul_eq_zero.1 h2).resolve_left s0
  have zz : ⟪z, z⟫_ℝ ≠ 0 := fun h => hz.ne (inner_self_eq_zero.1 h)
  rw [h4, hv, hz.orth, h1, real_inner_comm v (e 0), he.on.one] at a
  have : ⟪v, e 0⟫_ℝ ^ 2 = 1 := by
    have : ⟪z, z⟫_ℝ * (1 - ⟪v, e 0⟫_ℝ ^ 2) = 0 := by linear_combination -a
    linarith [(mul_eq_zero.1 this).resolve_left zz]
  have s := he.on.sum v v
  rw [hv, Fin.sum_univ_three] at s
  have p := mul_self_pos.2 (he.ne 1)
  have q := mul_self_nonneg ⟪v, e 2⟫_ℝ
  nlinarith

omit hs he in
lemma turn_perp {z z' a : E} (hv : ⟪v, v⟫_ℝ = 1) (hz : Pair v z z') (h : ⟪turn v a, z⟫_ℝ = 0) :
    ⟪a, z'⟫_ℝ = 0 := by
  obtain ⟨s, h3⟩ := plane hv hz.orth hz.orth' hz.ne (by rw [real_inner_comm]; exact hz.mates)
  unfold turn at h
  rw [inner_add_left, inner_smul_left, hz.orth, mul_zero, zero_add, real_inner_comm, cross_swap] at h
  rw [h3, inner_smul_right, neg_eq_zero.1 h, mul_zero]

omit hs he in
lemma half_perp {z a : E} (hz : ⟪v, z⟫_ℝ = 0) (h : ⟪half v a, z⟫_ℝ = 0) : ⟪a, z⟫_ℝ = 0 := by
  unfold half at h
  rw [inner_sub_left, inner_smul_left, hz, mul_zero, zero_sub] at h; exact neg_eq_zero.1 h

omit hs he in
lemma Pair.neg {z z' : E} (h : Pair v z z') : Pair (-v) z z' :=
  ⟨h.ne, h.ne', by rw [inner_neg_left, h.orth, neg_zero], by rw [inner_neg_left, h.orth', neg_zero], h.mates⟩

include hf

lemma orbit4 : (∀ i, Par (f i) (e i)) ∨ (∀ i, Par (f i) (half v (e i))) ∨
    (∀ i, Par (f i) (turn v (e i))) ∨ ∀ i, Par (f i) (turn (-v) (e i)) :=
  orbit hs.one hs.ne hs.ne' hs.orth hs.orth' hs.mates (fun _ _ h => he.on.ne h) (fun _ _ h => hf.on.ne h)
    he.ne hf.ne he.meets hf.meets

/-- Two saturating bases that touch the same mate are equal or opposite. -/
theorem same {z z' : E} (hz : Pair v z z') (h1 : ⟪e 0, z⟫_ℝ = 0) (h2 : ⟪f 0, z⟫_ℝ = 0) :
    (∀ i, Par (f i) (e i)) ∨ ∀ i, Par (f i) (half v (e i)) := by
  have hv := hs.one
  rcases orbit4 hs he hf with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (not_both hs he hz h1 (turn_perp hv hz (Par.of_inner (h 0) h2))).elim
  · exact (not_both hs he hz h1 (turn_perp (v := -v) (by simpa using hv) hz.neg
      (Par.of_inner (h 0) h2))).elim

/-- Two saturating bases that touch different mates are adjacent. -/
theorem diff {z z' : E} (hz : Pair v z z') (h1 : ⟪e 0, z⟫_ℝ = 0) (h2 : ⟪f 0, z'⟫_ℝ = 0) :
    ∃ u, (u = v ∨ u = -v) ∧ ∀ i, Par (f i) (turn u (e i)) := by
  rcases orbit4 hs he hf with h | h | h | h
  · exact (not_both hs he hz h1 (Par.of_inner (h 0) h2)).elim
  · exact (not_both hs he hz h1 (half_perp hz.orth' (Par.of_inner (h 0) h2))).elim
  · exact ⟨v, Or.inl rfl, h⟩
  · exact ⟨-v, Or.inr rfl, h⟩

/-- All saturating bases have the same squared heights. -/
theorem heights (i : Fin 3) : ⟪v, f i⟫_ℝ ^ 2 = ⟪v, e i⟫_ℝ ^ 2 := by
  have hv := hs.one
  have hv' : ⟪-v, -v⟫_ℝ = 1 := by simpa using hv
  have key : ∀ b : E, ⟪b, b⟫_ℝ = 1 → ⟪v, b⟫_ℝ ^ 2 = ⟪v, e i⟫_ℝ ^ 2 → Par (f i) b →
      ⟪v, f i⟫_ℝ ^ 2 = ⟪v, e i⟫_ℝ ^ 2 := by
    rintro b hb h ⟨r, -, hr⟩
    have h1 := hf.on.one i
    rw [hr, inner_smul_left, inner_smul_right, hb, conj_trivial] at h1
    rw [hr, inner_smul_right, mul_pow, h]
    have : r ^ 2 = 1 := by linarith
    rw [this, one_mul]
  have eo := he.on.one i
  rcases orbit4 hs he hf with h | h | h | h
  · exact key _ eo rfl (h i)
  · refine key _ (by rw [half_inner hv]; exact eo) ?_ (h i)
    unfold half; rw [inner_sub_right, inner_smul_right, hv]; ring
  · refine key _ (by rw [turn_inner hv]; exact eo) ?_ (h i)
    unfold turn; rw [inner_add_right, inner_smul_right, hv, cross_left]; ring
  · refine key _ (by rw [turn_inner hv']; exact eo) ?_ (h i)
    have : ⟪-v, turn (-v) (e i)⟫_ℝ = ⟪-v, e i⟫_ℝ := by
      unfold turn; rw [inner_add_right, inner_smul_right, hv', cross_left]; ring
    rw [inner_neg_left, inner_neg_left] at this
    rw [neg_inj.1 this]
end

section
variable {v : E} {e f : Fin 3 → E} (hv : ⟪v, v⟫_ℝ = 1) (he : ON e) (ve : ∀ i, ⟪v, e i⟫_ℝ ≠ 0)
include he ve

/-- An opposite join. -/
theorem half_join (h : ∀ i, Par (f i) (half v (e i))) (hj : ∃ i j, ⟪e i, f j⟫_ℝ = 0) :
    ∃ i, ⟪v, e i⟫_ℝ ^ 2 = 1 / 2 := by
  obtain ⟨i, j, hj⟩ := hj
  rw [real_inner_comm] at hj
  have := Par.of_inner (h j) hj
  rw [real_inner_comm] at this
  exact ⟨i, (opposite_join he ve this).2⟩

include hv
/-- An adjacent join. -/
theorem turn_join {u : E} (hu : u = v ∨ u = -v) (h : ∀ i, Par (f i) (turn u (e i)))
    (hj : ∃ i j, ⟪e i, f j⟫_ℝ = 0) : ∃ i j, i ≠ j ∧
      ⟪v, e i⟫_ℝ ^ 2 * ⟪v, e j⟫_ℝ ^ 2 = 1 - ⟪v, e i⟫_ℝ ^ 2 - ⟪v, e j⟫_ℝ ^ 2 := by
  obtain ⟨i, j, hj⟩ := hj
  rw [real_inner_comm] at hj
  have := Par.of_inner (h j) hj
  rw [real_inner_comm] at this
  refine ⟨i, j, ?_⟩
  rcases hu with rfl | rfl
  · exact quarter_join he hv ve this
  · have := quarter_join (v := -v) he (by simpa using hv) (fun i => by simpa using ve i) this
    simpa only [inner_neg_left, neg_sq] using this
end

/-! ### Three numbers -/

/-- Three positive numbers with sum 1. -/
structure Three (c : Fin 3 → ℝ) : Prop where
  pos : ∀ i, 0 < c i
  sum : c 0 + c 1 + c 2 = 1

/-- An adjacent join, in terms of the squared heights. -/
def Adj (c : Fin 3 → ℝ) : Prop := ∃ i j, i ≠ j ∧ c i * c j = 1 - c i - c j

lemma three_of {v : E} {e : Fin 3 → E} (hv : ⟪v, v⟫_ℝ = 1) (he : ON e) (ve : ∀ i, ⟪v, e i⟫_ℝ ≠ 0) :
    Three fun i => ⟪v, e i⟫_ℝ ^ 2 := by
  refine ⟨fun i => by have := ve i; positivity, ?_⟩
  have := he.sum v v
  rw [hv, Fin.sum_univ_three] at this
  linarith

/-- Both joins: the numbers are `1/2`, `1/3`, `1/6`. -/
theorem both_joins {c : Fin 3 → ℝ} (h : Three c) (h1 : ∃ i, c i = 1 / 2) (h2 : Adj c) :
    ∃ i j k, (∀ a, a = i ∨ a = j ∨ a = k) ∧ j ≠ k ∧ c i = 1 / 2 ∧ c j = 1 / 3 ∧ c k = 1 / 6 := by
  obtain ⟨a, h1⟩ := h1
  obtain ⟨i, j, hij, h2⟩ := h2
  obtain ⟨k, hik, hjk, all, tot⟩ := third3 i j hij
  have s := tot c
  rw [h.sum] at s
  have pi := h.pos i; have pj := h.pos j; have pk := h.pos k
  rcases all a with rfl | rfl | rfl
  · exact ⟨a, j, k, all, hjk, h1, by nlinarith, by nlinarith⟩
  · exact ⟨a, i, k, fun b => by have := all b; tauto, hik, h1, by nlinarith, by nlinarith⟩
  · nlinarith

/-- An adjacent join when two of the heights are equal: the third is less than 1/4, and none is 1/2. -/
theorem adj_equal {c : Fin 3 → ℝ} (h : Three c) (e : c 1 = c 2) (h2 : Adj c) :
    c 0 < 1 / 4 ∧ ∀ i, c i ≠ 1 / 2 := by
  have s := h.sum
  have p0 := h.pos 0; have p1 := h.pos 1; have p2 := h.pos 2
  obtain ⟨i, j, hij, h2⟩ := h2
  have key : c 1 * c 1 = c 0 := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
      not_true_eq_false] at hij h2
    all_goals nlinarith
  have q : c 1 < 1 / 2 := by linarith
  have q0 : c 0 < 1 / 4 := by nlinarith
  refine ⟨q0, fun i => ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> intro h' <;> linarith

/-- **The product of two half-turns.**  `v, w, y` orthonormal, `e 0` orthogonal to `y`, and the line of `e 1`
goes to a line of `e` under the half-turns about `v` and then `w`: `e 1` and `e 2` have the same heights. -/
theorem half_half_heights {v w y : E} {e : Fin 3 → E} (hv : ⟪v, v⟫_ℝ = 1) (hw : ⟪w, w⟫_ℝ = 1)
    (hy : ⟪y, y⟫_ℝ = 1) (vw : ⟪v, w⟫_ℝ = 0) (vy : ⟪v, y⟫_ℝ = 0) (wy : ⟪w, y⟫_ℝ = 0) (he : ON e)
    (ve : ∀ i, ⟪v, e i⟫_ℝ ≠ 0) (h0 : ⟪y, e 0⟫_ℝ = 0) {j : Fin 3} (h : Par (half w (half v (e 1))) (e j)) :
    ⟪v, e 1⟫_ℝ ^ 2 = ⟪v, e 2⟫_ℝ ^ 2 ∧ ⟪w, e 1⟫_ℝ ^ 2 = ⟪w, e 2⟫_ℝ ^ 2 := by
  obtain ⟨r, r0, hr⟩ := h
  have r2 : r ^ 2 = 1 := by
    have := half_inner hw (half v (e 1)) (half v (e 1))
    rw [half_inner hv, he.one, hr, inner_smul_left, inner_smul_right, he.one, conj_trivial] at this
    linarith
  have wv : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact vw
  have yv : ⟪y, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact vy
  have yw : ⟪y, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact wy
  have iv := congrArg (fun z => ⟪v, z⟫_ℝ) hr
  have iw := congrArg (fun z => ⟪w, z⟫_ℝ) hr
  have iy := congrArg (fun z => ⟪y, z⟫_ℝ) hr
  simp only [half, inner_sub_right, inner_smul_right, hv, hw, vw, wv, yv, yw] at iv iw iy
  have no : ⟪y, e 1⟫_ℝ ≠ 0 := by
    intro h1
    have s := he.sum v y
    have t := he.sum y y
    rw [Fin.sum_univ_three, h0, h1, vy] at s
    rw [Fin.sum_univ_three, h0, h1, hy] at t
    have : ⟪y, e 2⟫_ℝ = 0 := (mul_eq_zero.1 (by linarith : ⟪v, e 2⟫_ℝ * ⟪y, e 2⟫_ℝ = 0)).resolve_left (ve 2)
    rw [this] at t; norm_num at t
  have q : ∀ {a b : ℝ}, -a = r * b → a ^ 2 = b ^ 2 := fun {a b} h => by
    have : a = -(r * b) := by linarith
    rw [this, neg_sq, mul_pow, r2, one_mul]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 :=
    (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
  rcases hj with rfl | rfl | rfl
  · rw [h0] at iy; exact absurd (by linarith) no
  · have : ⟪v, e 1⟫_ℝ * (r + 1) = 0 := by linarith
    have r1 : r = -1 := by linarith [(mul_eq_zero.1 this).resolve_left (ve 1)]
    rw [r1] at iy; exact absurd (by linarith) no
  · exact ⟨q (by linarith), q (by linarith)⟩

end JoinedStars
