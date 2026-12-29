import Polygon.Statement
import Polygon.Sector

/-!
# The hand proof

Unit vectors `b₀, b₁, b₂` (the base).  `Q i` = directions nearer to `b i` than to the two other rays
of the base and to all neighbours of `b i`.  The sets `Q 0, Q 1, Q 2` and the event are pairwise
disjoint, so the event has at most the share `1 - ∑ Q i`.  `Q i` is a pair of opposite polygons with
`2n` sides, `n = d i + 2`, all touching the circle of 45 degrees around `b i`; it is smallest when it
is regular.  Proof of the last statement (`polygon_le`): in a cap `C` around `b i` that contains the
regular polygon and touches its corners, each pair of sides cuts off the same share `K`
wherever it lies, so what is left is at least `C - n K`; for the regular one this is an equality.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Polygon

open TriangleRules (E)
open StarBases TakeOver PatternRule

/-- The cap around `a` of the directions with `cos w * tan(angle to a) < 1`, one side only. -/
def Cone (w : ℝ) (a : E) : Set E :=
  {p | 0 < ⟪p, a⟫_ℝ ∧ Real.cos w ^ 2 * (‖p‖ ^ 2 - ⟪p, a⟫_ℝ ^ 2) < ⟪p, a⟫_ℝ ^ 2}

lemma measurable_Cone (w : ℝ) (a : E) : MeasurableSet (Cone w a) := by
  unfold Cone; rw [ofPred_and]
  exact (measurable_side a).inter (measurableSet_lt (by fun_prop) (by fun_prop))

/-- The share of the triangle: pole `a`, angle `2w` there, opposite side touching the circle of
45 degrees at its middle. -/
noncomputable def tt (w : ℝ) : ℝ :=
  w / (2 * Real.pi) - 1 / 4 + Real.arccos (Real.sin w / √2) / (2 * Real.pi)

lemma tri_piece {a b c : E} (h : Frame a b c) {w : ℝ} (w0 : 0 < w) (w1 : w < Real.pi / 2) :
    tt w ≤ sh {p | ⟪p, b⟫_ℝ < ⟪p, a⟫_ℝ ∧
      |⟪p, c⟫_ℝ| * Real.cos w < ⟪p, b⟫_ℝ * Real.sin w} := by
  have hπ := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi w0 (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, w1⟩
  have sq := Real.sin_sq_add_cos_sq w
  have aa := inner_self_one h.na
  have bb := inner_self_one h.nb
  have cc := inner_self_one h.nc
  have ab := h.ab
  have ac := h.ac
  have bc := h.bc
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have r0 : (0:ℝ) < (√2)⁻¹ := by positivity
  have r2 : (√2)⁻¹ * (√2)⁻¹ = (1:ℝ) / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have r1 : (√2)⁻¹ < (1:ℝ) := by nlinarith
  have c2 : Real.cos (Real.pi - 2 * w) = Real.sin w ^ 2 - Real.cos w ^ 2 := by
    rw [Real.cos_pi_sub, Real.cos_two_mul]; linarith
  have a2 : Real.arccos (Real.sin w ^ 2 - Real.cos w ^ 2) = Real.pi - 2 * w := by
    rw [← c2, Real.arccos_cos (by linarith) (by linarith)]
  set s := Real.sin w with hs'
  set k := Real.cos w
  set r := (√2)⁻¹ with hr
  have i1 : ⟪r • (a - b), s • b + k • c⟫_ℝ = -(s / √2) := by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right, bb, ab, ac,
      bc, conj_trivial, div_eq_mul_inv, ← hr]; ring
  have i2 : ⟪r • (a - b), s • b - k • c⟫_ℝ = -(s / √2) := by
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, bb, ab, ac,
      bc, conj_trivial, div_eq_mul_inv, ← hr]; ring
  have i3 : ⟪s • b + k • c, s • b - k • c⟫_ℝ = s ^ 2 - k ^ 2 := by
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, bb, cc, bc, cb,
      conj_trivial]; ring
  have b1 : |-(s / √2)| < 1 := by
    rw [abs_neg, abs_of_pos (by positivity), div_eq_mul_inv, ← hr]; nlinarith
  have t := sh_tri (u := r • (a - b)) (v := s • b + k • c) (w := s • b - k • c)
    (norm_one (by
      simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, aa, bb, ab,
        ba, conj_trivial]; linear_combination 2 * r2))
    (norm_one (by
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, bb, cc, bc,
        cb, conj_trivial]; linear_combination sq))
    (norm_one (by
      simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, bb, cc, bc,
        cb, conj_trivial]; linear_combination sq))
    (by rw [i1]; exact b1) (by rw [i2]; exact b1)
    (by rw [i3, abs_lt]; constructor <;> nlinarith)
  rw [i1, i2, i3, a2, Real.arccos_neg] at t
  refine le_trans (le_of_eq ?_) (t.trans (sh_mono ?_))
  · unfold tt; rw [← hs']; field_simp; ring
  · rintro p ⟨h1, h2, h3⟩
    simp only [inner_smul_right, inner_sub_right, inner_add_right] at h1 h2 h3
    refine ⟨by nlinarith [(mul_pos_iff_of_pos_left r0).1 h1], ?_⟩
    rw [show |⟪p, c⟫_ℝ| * k = |⟪p, c⟫_ℝ * k| by rw [abs_mul, abs_of_pos hc], abs_lt]
    constructor <;> linarith

/-- What one side cuts off from the cone, on the positive side of `b`: at most the difference between
a sector of the cone and the triangle. -/
lemma piece {a b c : E} (h : Frame a b c) {w : ℝ} (w0 : 0 < w) (w1 : w < Real.pi / 2) :
    sh {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ} ≤ w / Real.pi * sh (Cone w a) - tt w := by
  have hs := Real.sin_pos_of_pos_of_lt_pi w0 (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, w1⟩
  have sq := Real.sin_sq_add_cos_sq w
  have t := tri_piece h w0 w1
  have sec := sh_sector h (D := {x | 0 < x.1 ∧ Real.cos w ^ 2 * x.2 ^ 2 < x.1 ^ 2})
    (by
      rw [ofPred_and]
      exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))) w0.le w1.le
  have e : ∀ p : E, ((⟪p, a⟫_ℝ, √(⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2)) : ℝ × ℝ) ∈
      {x : ℝ × ℝ | 0 < x.1 ∧ Real.cos w ^ 2 * x.2 ^ 2 < x.1 ^ 2} ↔ p ∈ Cone w a := by
    intro p
    simp only [Cone, mem_ofPred_eq]
    rw [Real.sq_sqrt (by positivity), h.norm_sq p,
      show ⟪p, a⟫_ℝ ^ 2 + ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 - ⟪p, a⟫_ℝ ^ 2
        = ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 by ring]
  simp only [e, ofPred_mem_eq] at sec
  rw [← sec]
  have mT : MeasurableSet {p : E | ⟪p, b⟫_ℝ < ⟪p, a⟫_ℝ ∧
      |⟪p, c⟫_ℝ| * Real.cos w < ⟪p, b⟫_ℝ * Real.sin w} := by
    rw [ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
  have dis : Disjoint {p : E | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ} {p : E | ⟪p, b⟫_ℝ < ⟪p, a⟫_ℝ ∧
      |⟪p, c⟫_ℝ| * Real.cos w < ⟪p, b⟫_ℝ * Real.sin w} :=
    disjoint_left.2 fun p h h' => absurd h'.1 (not_lt.2 h.2)
  have u := sh_union dis mT
  have m := sh_mono (A := {p : E | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ} ∪
      {p : E | ⟪p, b⟫_ℝ < ⟪p, a⟫_ℝ ∧ |⟪p, c⟫_ℝ| * Real.cos w < ⟪p, b⟫_ℝ * Real.sin w})
      (B := {p | p ∈ Cone w a ∧ |⟪p, c⟫_ℝ| * Real.cos w < ⟪p, b⟫_ℝ * Real.sin w}) (by
    rintro p (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
    · refine ⟨⟨h1, h2⟩, ?_⟩
      rw [h.norm_sq p] at h2
      have hb : 0 < ⟪p, b⟫_ℝ := by linarith
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [mul_pow, mul_pow, sq_abs]
      nlinarith [mul_self_le_mul_self h1.le h3]
    · have hb : 0 < ⟪p, b⟫_ℝ := by
        have : 0 < ⟪p, b⟫_ℝ * Real.sin w := lt_of_le_of_lt (by positivity) h2
        exact (pos_iff_pos_of_mul_pos this).2 hs
      have h4 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
      rw [mul_pow, mul_pow, sq_abs] at h4
      refine ⟨⟨by linarith, ?_⟩, h2⟩
      rw [h.norm_sq p]
      nlinarith [mul_self_lt_mul_self hb.le h1])
  linarith

lemma Cone_neg (w : ℝ) (a p : E) : p ∈ Cone w (-a) ↔ -p ∈ Cone w a := by
  simp [Cone]

lemma sh_Cone_neg (w : ℝ) (a : E) : sh (Cone w (-a)) = sh (Cone w a) := by
  rw [← sh_neg (Cone w a)]; congr 1; ext p; exact Cone_neg w a p

lemma Frame.neg_left {a b c : E} (h : Frame a b c) : Frame (-a) b c :=
  ⟨by rw [norm_neg]; exact h.na, h.nb, h.nc, by rw [inner_neg_left, h.ab, neg_zero],
    by rw [inner_neg_left, h.ac, neg_zero], h.bc⟩

lemma Frame.neg_mid {a b c : E} (h : Frame a b c) : Frame a (-b) c :=
  ⟨h.na, by rw [norm_neg]; exact h.nb, h.nc, by rw [inner_neg_right, h.ab, neg_zero], h.ac,
    by rw [inner_neg_left, h.bc, neg_zero]⟩

/-- Both cones around the line of `a`. -/
def Cone2 (w : ℝ) (a : E) : Set E := {p | p ∈ Cone w a ∨ p ∈ Cone w (-a)}

/-- What a pair of opposite sides cuts off: the same bound for every `u ⟂ a`. -/
lemma cut_le {a u : E} (na : ‖a‖ = 1) (nu : ‖u‖ = 1) (au : ⟪a, u⟫_ℝ = 0) {w : ℝ} (w0 : 0 < w)
    (w1 : w < Real.pi / 2) :
    sh {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2}
      ≤ 4 * (w / Real.pi * sh (Cone w a) - tt w) := by
  obtain ⟨c, hc⟩ := exists_third na nu au
  have h : Frame a u c := ⟨na, nu, hc.na, au, by rw [real_inner_comm]; exact hc.ab,
    by rw [real_inner_comm]; exact hc.ac⟩
  have p1 := piece h w0 w1
  have p2 := piece h.neg_mid w0 w1
  have p3 := piece h.neg_left w0 w1
  have p4 := piece h.neg_left.neg_mid w0 w1
  rw [sh_Cone_neg] at p3 p4
  have m := sh_mono (A := {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u⟫_ℝ ^ 2})
    (B := (({p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, u⟫_ℝ} ∪ {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, -u⟫_ℝ}) ∪
      {p | p ∈ Cone w (-a) ∧ ⟪p, -a⟫_ℝ ≤ ⟪p, u⟫_ℝ}) ∪
      {p | p ∈ Cone w (-a) ∧ ⟪p, -a⟫_ℝ ≤ ⟪p, -u⟫_ℝ}) (by
    rintro p ⟨h1 | h1, h2⟩
    · have h3 := sq_le_sq.1 h2
      rw [abs_of_pos h1.1] at h3
      rcases le_abs.1 h3 with h4 | h4
      · exact Or.inl (Or.inl (Or.inl ⟨h1, h4⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h1, by rw [inner_neg_right (y := u)]; exact h4⟩))
    · have h3 := sq_le_sq.1 h2
      rw [← abs_neg, ← inner_neg_right, abs_of_pos h1.1] at h3
      rcases le_abs.1 h3 with h4 | h4
      · exact Or.inl (Or.inr ⟨h1, h4⟩)
      · exact Or.inr ⟨h1, by rw [inner_neg_right (y := u)]; exact h4⟩)
  have u1 := sh_union_le (({p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, u⟫_ℝ} ∪
      {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, -u⟫_ℝ}) ∪
      {p | p ∈ Cone w (-a) ∧ ⟪p, -a⟫_ℝ ≤ ⟪p, u⟫_ℝ})
      {p | p ∈ Cone w (-a) ∧ ⟪p, -a⟫_ℝ ≤ ⟪p, -u⟫_ℝ}
  have u2 := sh_union_le ({p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, u⟫_ℝ} ∪
      {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, -u⟫_ℝ})
      {p | p ∈ Cone w (-a) ∧ ⟪p, -a⟫_ℝ ≤ ⟪p, u⟫_ℝ}
  have u3 := sh_union_le {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, u⟫_ℝ}
      {p | p ∈ Cone w a ∧ ⟪p, a⟫_ℝ ≤ ⟪p, -u⟫_ℝ}
  linarith

/-- The polygon: the directions nearer to `a` than to every `u j`. -/
def Poly {ι : Type} (a : E) (u : ι → E) : Set E := {p | ∀ j, ⟪p, u j⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

lemma measurable_Poly {ι : Type} [Countable ι] (a : E) (u : ι → E) : MeasurableSet (Poly a u) := by
  unfold Poly
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)

/-- **The regular polygon is the smallest**: `n ≥ 2` lines orthogonal to `a`, in any position: the
directions nearer to `a` than to each of them have at least the share `q n`. -/
theorem polygon_le {ι : Type} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n) (n2 : 2 ≤ n) {a : E}
    {u : ι → E} (na : ‖a‖ = 1) (nu : ∀ j, ‖u j‖ = 1) (au : ∀ j, ⟪a, u j⟫_ℝ = 0) :
    q n ≤ sh (Poly a u) := by
  have hπ := Real.pi_pos
  have n2' : (2:ℝ) ≤ n := by exact_mod_cast n2
  set w := Real.pi / (2 * n) with hw
  have w0 : 0 < w := by positivity
  have w1 : w < Real.pi / 2 := by
    rw [hw]; apply div_lt_div_of_pos_left hπ two_pos; linarith
  have mC : MeasurableSet (Cone w (-a)) := measurable_Cone _ _
  have c := sh_union (A := Cone w a) (B := Cone w (-a)) (disjoint_left.2 fun p h h' => by
    have := h.1; have := h'.1; rw [inner_neg_right] at this; linarith) mC
  rw [sh_Cone_neg] at c
  have m := sh_mono (A := Cone w a ∪ Cone w (-a))
    (B := Poly a u ∪ ⋃ j ∈ (Finset.univ : Finset ι),
      {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u j⟫_ℝ ^ 2}) (by
    intro p hp
    by_cases h : p ∈ Poly a u
    · exact Or.inl h
    · obtain ⟨j, hj⟩ := not_forall.1 h
      exact Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ j)) ⟨hp, not_lt.1 hj⟩))
  have u1 := sh_union_le (Poly a u) (⋃ j ∈ (Finset.univ : Finset ι),
      {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u j⟫_ℝ ^ 2})
  have u2 := sh_biUnion_le (Finset.univ : Finset ι)
      fun j => {p | p ∈ Cone2 w a ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, u j⟫_ℝ ^ 2}
  have u3 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
    cut_le na (nu j) (au j) w0 w1
  rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul] at u3
  have e : (n : ℝ) * (4 * (w / Real.pi * sh (Cone w a) - tt w)) = 2 * sh (Cone w a) - q n := by
    unfold q tt; rw [← hw]
    have : (n:ℝ) * w = Real.pi / 2 := by rw [hw]; field_simp
    clear_value w
    field_simp
    linear_combination (8 * sh (Cone w a) - 4) * this
  linarith

/-! ### The base -/

lemma share_un {p v : E} : share p v = ⟪p, un v⟫_ℝ ^ 2 := by
  unfold share un
  rw [inner_smul_right, mul_pow, inv_pow, div_eq_inv_mul]

/-- The two other rays of the base and the neighbours of `b i`, as unit vectors. -/
noncomputable def lines {d : Fin 3 → ℕ} (b : Fin 3 → E) (u : ∀ i, Fin (d i) → E) (i : Fin 3) :
    Fin 2 ⊕ Fin (d i) → E :=
  Sum.elim (fun k => un (b (i + 1 + k.castSucc))) fun j => un (u i j)

/-- **The bound for every position of the neighbours.**  (The condition of 45 degrees is not used.) -/
theorem wrong_le {d : Fin 3 → ℕ} {b : Fin 3 → E} {u : ∀ i, Fin (d i) → E} (h : Position b u) :
    dir.real (Wrong b u) ≤ 1 - ∑ i, q (d i + 2) := by
  rw [dir_real]
  have hQ : ∀ i, q (d i + 2) ≤ sh (Poly (un (b i)) (lines b u i)) := by
    intro i
    refine polygon_le (by simp [add_comm]) (by omega) (norm_un (h.base_ne i)) ?_ ?_
    · rintro (k | j)
      · exact norm_un (h.base_ne _)
      · exact norm_un (h.ne _ _)
    · rintro (k | j)
      · exact inner_un (h.base_orth _ _ (by revert i k; decide))
      · exact inner_un (h.orth _ _)
  have mQ : ∀ i, MeasurableSet (Poly (un (b i)) (lines b u i)) := fun i => measurable_Poly _ _
  have base : ∀ i j, i ≠ j → ∀ p ∈ Poly (un (b i)) (lines b u i),
      ⟪p, un (b j)⟫_ℝ ^ 2 < ⟪p, un (b i)⟫_ℝ ^ 2 := by
    intro i j hij p hp
    have : ∃ k : Fin 2, i + 1 + k.castSucc = j := by clear hp; revert i j; decide
    obtain ⟨k, hk⟩ := this
    have := hp (Sum.inl k)
    simpa only [lines, Sum.elim_inl, hk] using this
  have dQ : ∀ i j, i ≠ j →
      Disjoint (Poly (un (b i)) (lines b u i)) (Poly (un (b j)) (lines b u j)) :=
    fun i j hij => disjoint_left.2 fun p h1 h2 =>
      lt_asymm (base i j hij p h1) (base j i hij.symm p h2)
  have dW : ∀ i, Disjoint (Wrong b u) (Poly (un (b i)) (lines b u i)) :=
    fun i => disjoint_left.2 fun p h1 h2 => by
      obtain ⟨-, j, hj⟩ := h1 i
      rw [share_un, share_un] at hj
      exact lt_asymm hj (h2 (Sum.inr j))
  have s1 := sh_union (dW 0) (mQ 0)
  have s2 := sh_union (disjoint_union_left.2 ⟨dW 1, dQ 0 1 (by decide)⟩) (mQ 1)
  have s3 := sh_union (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dW 2, dQ 0 2 (by decide)⟩,
    dQ 1 2 (by decide)⟩) (mQ 2)
  have s4 := sh_mono (subset_univ (((Wrong b u ∪ Poly (un (b 0)) (lines b u 0)) ∪
    Poly (un (b 1)) (lines b u 1)) ∪ Poly (un (b 2)) (lines b u 2)))
  rw [sh_univ] at s4
  rw [Fin.sum_univ_three]
  linarith [hQ 0, hQ 1, hQ 2]

/-- **The table is right.** -/
theorem isTable : TableTheorem := by
  intro b d u hb ho hu huo
  have h : Position b u := ⟨hb, ho, hu, huo⟩
  unfold table
  split_ifs with h0
  · obtain ⟨i, hi⟩ := h0
    refine le_of_eq ((congrArg dir.real ?_).trans measureReal_empty)
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨-, j, -⟩ := hp i
    exact absurd j.2 (by omega)
  · exact wrong_le h

end Polygon
