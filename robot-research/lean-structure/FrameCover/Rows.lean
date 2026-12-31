import FrameCover.Single
import SingleOrbit.Examples

/-! # Exact examples (062, section 5): a checker for frames with whole-number axes and rays with coordinates in `ℤ[√2]` -/

open scoped InnerProductSpace
open TriangleRules

namespace FrameCover.Rows

/-! ### Numbers `a + b√2` -/

/-- `a + b√2 > 0`, decided with whole numbers. -/
def pos (a b : ℤ) : Bool :=
  if 0 ≤ a then (if 0 ≤ b then decide (0 < a + b) else decide (2 * b ^ 2 < a ^ 2)) else (if 0 ≤ b then decide (a ^ 2 < 2 * b ^ 2) else false)

lemma pos_sound {a b : ℤ} (h : pos a b = true) : 0 < (a:ℝ) + b * √2 := by
  have s := sq2; have s0 : 0 < √2 := by positivity
  unfold pos at h
  split_ifs at h with h1 h2 h2
  · have h := of_decide_eq_true h
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h1
    have b0 : (0:ℝ) ≤ b := by exact_mod_cast h2
    have ab : (0:ℝ) < a + b := by exact_mod_cast h
    have := s2_gt
    nlinarith
  · have h := of_decide_eq_true h
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h1
    have b0 : (b:ℝ) < 0 := by exact_mod_cast not_le.1 h2
    have ab : (2:ℝ) * b ^ 2 < a ^ 2 := by exact_mod_cast h
    have : (-b * √2) < (a:ℝ) := lt_of_pow_lt_pow_left₀ 2 a0 (by rw [mul_pow, s]; linarith)
    linarith
  · have h := of_decide_eq_true h
    have a0 : (a:ℝ) < 0 := by exact_mod_cast not_le.1 h1
    have b0 : (0:ℝ) ≤ b := by exact_mod_cast h2
    have ab : (a:ℝ) ^ 2 < 2 * b ^ 2 := by exact_mod_cast h
    have : (-a:ℝ) < b * √2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow, s]; linarith)
    linarith

lemma zero_iff {a b : ℤ} : (a:ℝ) + b * √2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have irr := irrational_sqrt_two
    have b0 : b = 0 := by
      by_contra n
      refine irr ⟨-a / b, ?_⟩
      have : (b:ℝ) ≠ 0 := by exact_mod_cast n
      push_cast; field_simp; linarith
    subst b0
    simp at h; exact ⟨h, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp

/-! ### The data -/

variable {n : ℕ} (xa xb : Fin n → Fin 3 → ℤ) (a : Fin 3 → Fin 3 → ℤ) (l : ℤ)

/-- The ray with coordinates `xa + xb √2`. -/
noncomputable def ray (k : Fin n) : E := WithLp.toLp 2 fun j => (xa k j : ℝ) + xb k j * √2

/-- The frame with axes `a i / l`. -/
noncomputable def frm (i : Fin 3) : E := WithLp.toLp 2 fun j => (a i j : ℝ) / l

/-- The axes given by a quaternion `(x, y, z, w)`, scalar last, as in `frames.py`; the length is `x²+y²+z²+w²`. -/
def quat (x y z w : ℤ) : Fin 3 → Fin 3 → ℤ :=
  let l := x * x + y * y + z * z + w * w
  ![![l - 2 * (y * y + z * z), 2 * (x * y + z * w), 2 * (x * z - y * w)],
    ![2 * (x * y - z * w), l - 2 * (x * x + z * z), 2 * (y * z + x * w)],
    ![2 * (x * z + y * w), 2 * (y * z - x * w), l - 2 * (x * x + y * y)]]

def ia (k m : Fin n) : ℤ := (xa k 0 * xa m 0 + 2 * (xb k 0 * xb m 0)) + (xa k 1 * xa m 1 + 2 * (xb k 1 * xb m 1)) + (xa k 2 * xa m 2 + 2 * (xb k 2 * xb m 2))
def ib (k m : Fin n) : ℤ := (xa k 0 * xb m 0 + xb k 0 * xa m 0) + (xa k 1 * xb m 1 + xb k 1 * xa m 1) + (xa k 2 * xb m 2 + xb k 2 * xa m 2)

lemma inner_E (p q : E) : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

lemma inner_ray (k m : Fin n) : ⟪ray xa xb k, ray xa xb m⟫_ℝ = (ia xa xb k m : ℝ) + ib xa xb k m * √2 := by
  have s := sq2
  rw [inner_E]; simp only [ray, ia, ib]; push_cast
  linear_combination ((xb k 0 : ℝ) * xb m 0 + xb k 1 * xb m 1 + xb k 2 * xb m 2) * s

def da (k : Fin n) (i : Fin 3) : ℤ := xa k 0 * a i 0 + xa k 1 * a i 1 + xa k 2 * a i 2
def db (k : Fin n) (i : Fin 3) : ℤ := xb k 0 * a i 0 + xb k 1 * a i 1 + xb k 2 * a i 2

/-- `2 (u · aᵢ)² - l² |u|² = va + vb √2`. -/
def va (k : Fin n) (i : Fin 3) : ℤ := 2 * (da xa a k i ^ 2 + 2 * db xb a k i ^ 2) - l ^ 2 * ia xa xb k k
def vb (k : Fin n) (i : Fin 3) : ℤ := 4 * (da xa a k i * db xb a k i) - l ^ 2 * ib xa xb k k

/-- The ray `k` has the label `i`. -/
def lab (k : Fin n) (i : Fin 3) : Bool := pos (va xa xb a l k i) (vb xa xb a l k i)
/-- Its square `i` is below `1/2`. -/
def nol (k : Fin n) (i : Fin 3) : Bool := pos (-va xa xb a l k i) (-vb xa xb a l k i)

variable {xa xb a l}

lemma value (hl : 0 < l) {k : Fin n} (h0 : ray xa xb k ≠ 0) (i : Fin 3) :
    2 * l ^ 2 * ‖ray xa xb k‖ ^ 2 * (ab (frm a l) (ray xa xb k) i ^ 2 - 1 / 2) = (va xa xb a l k i : ℝ) + vb xa xb a l k i * √2 := by
  have s := sq2
  have np : ‖ray xa xb k‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have l0 : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have e1 : ⟪ray xa xb k, frm a l i⟫_ℝ = ((da xa a k i : ℝ) + db xb a k i * √2) / l := by
    rw [inner_E]; simp only [ray, frm, da, db]; push_cast; field_simp; ring
  have e2 : ‖ray xa xb k‖ ^ 2 = (ia xa xb k k : ℝ) + ib xa xb k k * √2 := by rw [← real_inner_self_eq_norm_sq, inner_ray]
  rw [ab_sq, e1]
  have : 2 * (l:ℝ) ^ 2 * ‖ray xa xb k‖ ^ 2 * ((((da xa a k i : ℝ) + db xb a k i * √2) / l) ^ 2 / ‖ray xa xb k‖ ^ 2 - 1 / 2) =
      2 * ((da xa a k i : ℝ) + db xb a k i * √2) ^ 2 - l ^ 2 * ‖ray xa xb k‖ ^ 2 := by field_simp
  rw [this, e2]; unfold va vb; push_cast
  linear_combination 2 * (db xb a k i : ℝ) ^ 2 * s

lemma factor_pos (hl : 0 < l) {k : Fin n} (h0 : ray xa xb k ≠ 0) : 0 < 2 * (l:ℝ) ^ 2 * ‖ray xa xb k‖ ^ 2 := by
  have np : 0 < ‖ray xa xb k‖ := norm_pos_iff.2 h0
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  positivity

lemma lab_sound (hl : 0 < l) {k : Fin n} (h0 : ray xa xb k ≠ 0) {i : Fin 3} (h : lab xa xb a l k i = true) :
    Label (frm a l) (ray xa xb k) i := by
  have v := value (a := a) hl h0 i
  have p := pos_sound h
  rw [← v] at p
  have := (mul_pos_iff_of_pos_left (factor_pos hl h0)).1 p
  unfold Label; linarith

lemma nol_sound (hl : 0 < l) {k : Fin n} (h0 : ray xa xb k ≠ 0) {i : Fin 3} (h : nol xa xb a l k i = true) :
    ab (frm a l) (ray xa xb k) i ^ 2 < 1 / 2 := by
  have v := value (a := a) hl h0 i
  have p := pos_sound h
  push_cast at p
  have p' : 0 < 2 * (l:ℝ) ^ 2 * ‖ray xa xb k‖ ^ 2 * (1 / 2 - ab (frm a l) (ray xa xb k) i ^ 2) := by linarith
  have := (mul_pos_iff_of_pos_left (factor_pos hl h0)).1 p'
  linarith

lemma frm_on (hl : 0 < l) (h : ∀ i j, a i 0 * a j 0 + a i 1 * a j 1 + a i 2 * a j 2 = if i = j then l ^ 2 else 0) : Orthonormal ℝ (frm a l) := by
  have l0 : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [orthonormal_iff_ite]
  intro i j
  have e : ⟪frm a l i, frm a l j⟫_ℝ = ((a i 0 * a j 0 + a i 1 * a j 1 + a i 2 * a j 2 : ℤ) : ℝ) / l ^ 2 := by
    rw [inner_E]; simp only [frm]; push_cast; field_simp
  rw [e, h i j]
  split_ifs
  · push_cast; field_simp
  · simp

/-! ### All bases -/

/-- The bases as a list of triples. -/
def lst (L : List (Fin n × Fin n × Fin n)) : Finset (Finset (Fin n)) := (L.map fun t => {t.1, t.2.1, t.2.2}).toFinset

lemma bases_eq (L : List (Fin n × Fin n × Fin n)) (tb : List ℕ)
    (h0 : ∀ i j : Fin n, i < j → (ia xa xb i j = 0 ∧ ib xa xb i j = 0 ↔ (tb.getD i 0).testBit j = true))
    (h1 : (L.all fun t => decide (t.1 < t.2.1) && decide (t.2.1 < t.2.2) && (tb.getD t.1 0).testBit t.2.1 && (tb.getD t.1 0).testBit t.2.2 &&
      (tb.getD t.2.1 0).testBit t.2.2) = true)
    (h2 : ∀ i j k : Fin n, i < j → (tb.getD i 0).testBit j = true → j < k → (tb.getD i 0).testBit k = true →
      (tb.getD j 0).testBit k = true → (i, j, k) ∈ L) : OneMistake.bases (ray xa xb) = lst L := by
  replace h2 : ∀ i j k : Fin n, i < j → (ia xa xb i j = 0 ∧ ib xa xb i j = 0) → j < k → (ia xa xb i k = 0 ∧ ib xa xb i k = 0) →
      (ia xa xb j k = 0 ∧ ib xa xb j k = 0) → (i, j, k) ∈ L := fun i j k p a q b c =>
    h2 i j k p ((h0 i j p).1 a) q ((h0 i k (p.trans q)).1 b) ((h0 j k q).1 c)
  have o : ∀ i j, ⟪ray xa xb i, ray xa xb j⟫_ℝ = 0 ↔ ia xa xb i j = 0 ∧ ib xa xb i j = 0 := fun i j => by rw [inner_ray, zero_iff]
  ext t
  rw [OneMistake.mem_bases, lst, List.mem_toFinset, List.mem_map]
  constructor
  · intro h
    obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
    have c : ∀ {i j}, (orthGraph (ray xa xb)).Adj i j → ia xa xb i j = 0 ∧ ib xa xb i j = 0 := fun h => (o _ _).1 h.2
    rcases lt_or_gt_of_ne ij.1 with p | p <;> rcases lt_or_gt_of_ne ik.1 with q | q <;> rcases lt_or_gt_of_ne jk.1 with r | r
    · exact ⟨_, h2 i j k p (c ij) r (c ik) (c jk), rfl⟩
    · exact ⟨_, h2 i k j q (c ik) r (c ij) (c jk.symm), by ext; simp; tauto⟩
    · exact absurd (p.trans r) q.not_gt
    · exact ⟨_, h2 k i j q (c ik.symm) p (c jk.symm) (c ij), by ext; simp; tauto⟩
    · exact ⟨_, h2 j i k p (c ij.symm) q (c jk) (c ik), by ext; simp; tauto⟩
    · exact absurd (r.trans p) q.not_gt
    · exact ⟨_, h2 j k i r (c jk) q (c ij.symm) (c ik.symm), by ext; simp; tauto⟩
    · exact ⟨_, h2 k j i r (c jk.symm) p (c ik.symm) (c ij.symm), by ext; simp; tauto⟩
  · rintro ⟨⟨i, j, k⟩, ht, rfl⟩
    have m := List.all_eq_true.1 h1 _ ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at m
    obtain ⟨⟨⟨⟨p, q⟩, r1⟩, r2⟩, r3⟩ := m
    replace r1 := (h0 i j p).2 r1
    replace r2 := (h0 i k (p.trans q)).2 r2
    replace r3 := (h0 j k q).2 r3
    exact SimpleGraph.is3Clique_iff.2 ⟨i, j, k, ⟨p.ne, (o _ _).2 r1⟩, ⟨(p.trans q).ne, (o _ _).2 r2⟩, ⟨q.ne, (o _ _).2 r3⟩, rfl⟩

/-- **One row of the table.**  `e` is a generic frame for the system `(x, T)`; the gaps, with their numbers of bases, are the pairs in `gp`; the
number of bases without the label `i` is `ms i`. -/
structure Row {V : Type} (x : V → E) (T : Finset (Finset V)) (e : Fin 3 → E) (gp : Finset (V × ℕ)) (ms : Fin 3 → ℕ) : Prop where
  frame : Orthonormal ℝ e
  generic : Generic x T e
  gaps : ∀ v m, (v, m) ∈ gp ↔ v ∈ rays T ∧ Gp (ab e (x v)) ∧ r T v = m
  missing : ∀ i, Set.ncard {t | t ∈ T ∧ ∀ u ∈ t, ¬Label e (x u) i} = ms i

theorem row (h0 : ∀ k, ray xa xb k ≠ 0) (hl : 0 < l) (h : ∀ i j, a i 0 * a j 0 + a i 1 * a j 1 + a i 2 * a j 2 = if i = j then l ^ 2 else 0)
    {T : Finset (Finset (Fin n))} {gp : Finset (Fin n × ℕ)} {ms : Fin 3 → ℕ}
    (h1 : ∀ k i, lab xa xb a l k i = !nol xa xb a l k i)
    (h2 : ∀ k, (∃ t ∈ T, k ∈ t) ∧ (∀ i, nol xa xb a l k i = true) ↔ (k, (T.filter fun t => k ∈ t).card) ∈ gp)
    (h2' : ∀ q ∈ gp, q.2 = (T.filter fun t => q.1 ∈ t).card)
    (h3 : ∀ i, (T.filter fun t => ∀ u ∈ t, lab xa xb a l u i = false).card = ms i) : Row (ray xa xb) T (frm a l) gp ms := by
  have L : ∀ k i, Label (frm a l) (ray xa xb k) i ↔ lab xa xb a l k i = true := fun k i => by
    refine ⟨fun q => ?_, lab_sound hl (h0 k)⟩
    by_contra n
    have : nol xa xb a l k i = true := by have := h1 k i; revert this n; cases lab xa xb a l k i <;> cases nol xa xb a l k i <;> simp
    exact absurd (nol_sound hl (h0 k) this) (not_lt.2 q.le)
  have N : ∀ k i, ab (frm a l) (ray xa xb k) i ^ 2 < 1 / 2 ↔ nol xa xb a l k i = true := fun k i => by
    refine ⟨fun q => ?_, nol_sound hl (h0 k)⟩
    by_contra n
    have : lab xa xb a l k i = true := by rw [h1 k i]; simpa using n
    exact absurd (lab_sound hl (h0 k) this) (not_lt.2 q.le)
  have rr : ∀ k, r T k = (T.filter fun t => k ∈ t).card := fun k => by unfold r OneMistake.through; congr
  refine ⟨frm_on hl h, fun k _ i q => ?_, fun k m => ?_, fun i => ?_⟩
  · by_cases c : lab xa xb a l k i = true
    · have := (L k i).2 c; unfold Label at this; linarith
    · have := (N k i).2 (by have := h1 k i; revert this c; cases lab xa xb a l k i <;> cases nol xa xb a l k i <;> simp)
      linarith
  · rw [rr, mem_rays]
    unfold Gp
    simp only [N]
    constructor
    · intro q
      have e := h2' _ q
      simp only at e
      rw [e] at q
      obtain ⟨q1, q2⟩ := (h2 k).2 q
      exact ⟨q1, q2, e.symm⟩
    · rintro ⟨q1, q2, rfl⟩; exact (h2 k).1 ⟨q1, q2⟩
  · rw [← h3 i, ← Set.ncard_coe_finset]
    congr 1; ext t
    simp only [Finset.coe_filter, L, Bool.not_eq_true]

end FrameCover.Rows
