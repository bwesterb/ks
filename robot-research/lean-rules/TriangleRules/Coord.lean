import TriangleRules.Statement
import Mathlib.Tactic

/-! Lemmas 1 and 2 of the hand proof, in coordinates. -/

namespace TriangleRules

theorem Pos.sign {x y z : ℝ} (h : Pos x y z) :
    (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases mul_nonneg_iff.1 h1 with a | a <;> rcases mul_nonneg_iff.1 h2 with b | b <;>
    rcases mul_nonneg_iff.1 h3 with c | c
  all_goals first
    | exact Or.inl ⟨a.1, a.2, b.2⟩
    | exact Or.inr ⟨a.1, a.2, b.2⟩
    | (exfalso; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
       have hx : x = 0 := by linarith
       have : y * z = 0 := by first
         | (have : y = 0 := by linarith
            simp [this])
         | (have : z = 0 := by linarith
            simp [this])
       rw [hx] at h4; linarith)

theorem Pos.two {x y z : ℝ} (h : Pos x y z) :
    (x ≠ 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ z ≠ 0) ∨ (y ≠ 0 ∧ z ≠ 0) := by
  obtain ⟨_, _, _, h4⟩ := h
  by_contra hc
  push Not at hc
  obtain ⟨a, b, c⟩ := hc
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · simp [hx, hy] at h4
    · simp [hx, c hy] at h4
  · simp [a hx, b hx] at h4

/-- What `Pos` says. -/
theorem pos_iff {x y z : ℝ} : Pos x y z ↔
    ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) ∧
    ((x ≠ 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ z ≠ 0) ∨ (y ≠ 0 ∧ z ≠ 0)) := by
  refine ⟨fun h => ⟨h.sign, h.two⟩, ?_⟩
  rintro ⟨hs, ht⟩
  have h1 : 0 ≤ x * y := mul_nonneg_iff.2 (by tauto)
  have h2 : 0 ≤ x * z := mul_nonneg_iff.2 (by tauto)
  have h3 : 0 ≤ y * z := mul_nonneg_iff.2 (by tauto)
  refine ⟨h1, h2, h3, ?_⟩
  rcases ht with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have := lt_of_le_of_ne h1 (mul_ne_zero a b).symm; linarith
  · have := lt_of_le_of_ne h2 (mul_ne_zero a b).symm; linarith
  · have := lt_of_le_of_ne h3 (mul_ne_zero a b).symm; linarith

/-- Lemma 1: two rays of one class are not orthogonal. -/
theorem pos_not_orth {x y z x' y' z' : ℝ} (h : Pos x y z) (h' : Pos x' y' z') :
    x * x' + y * y' + z * z' ≠ 0 := by
  intro h0
  have key : x * x' = 0 ∧ y * y' = 0 ∧ z * z' = 0 := by
    rcases h.sign with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rcases h'.sign with ⟨a', b', c'⟩ | ⟨a', b', c'⟩
    · have := mul_nonneg a a'; have := mul_nonneg b b'; have := mul_nonneg c c'
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have := mul_nonpos_of_nonneg_of_nonpos a a'
      have := mul_nonpos_of_nonneg_of_nonpos b b'
      have := mul_nonpos_of_nonneg_of_nonpos c c'
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have := mul_nonpos_of_nonpos_of_nonneg a a'
      have := mul_nonpos_of_nonpos_of_nonneg b b'
      have := mul_nonpos_of_nonpos_of_nonneg c c'
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have := mul_nonneg_of_nonpos_of_nonpos a a'
      have := mul_nonneg_of_nonpos_of_nonpos b b'
      have := mul_nonneg_of_nonpos_of_nonpos c c'
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  simp only [mul_eq_zero] at key
  have := h.two
  have := h'.two
  tauto

/-- At least two of the coordinates are 0. -/
def Axis (x y z : ℝ) : Prop := (y = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 0)

/-- `y z < 0` and `(q₂, q₃)` orthogonal to `(y, z)`: then `q₂ q₃ > 0` or both are 0. -/
private theorem opp {y z q2 q3 : ℝ} (hyz : y * z < 0) (h : y * q2 + z * q3 = 0) :
    (q2 = 0 ∧ q3 = 0) ∨ 0 < q2 * q3 := by
  by_cases h3 : q3 = 0
  · left
    have hy : y ≠ 0 := by rintro rfl; simp at hyz
    refine ⟨?_, h3⟩
    rw [h3] at h
    simpa [hy] using h
  · right
    have hz : 0 < z ^ 2 := by
      have : z ≠ 0 := by rintro rfl; simp at hyz
      positivity
    have e : (y * z) * (q2 * q3) = -(z ^ 2 * q3 ^ 2) := by linear_combination z * q3 * h
    have : 0 < z ^ 2 * q3 ^ 2 := by positivity
    by_contra hc
    have := mul_nonneg_of_nonpos_of_nonpos hyz.le (not_lt.1 hc)
    linarith

/-- The case of an axis in the base. -/
private theorem axis_case {q1 q2 r1 r2 : ℝ} (hq : q1 ≠ 0 ∨ q2 ≠ 0) (hr : r1 ≠ 0 ∨ r2 ≠ 0)
    (h : q1 * r1 + q2 * r2 = 0) (nq : q1 * q2 ≤ 0) (nr : r1 * r2 ≤ 0) :
    (q1 = 0 ∧ r2 = 0) ∨ (q2 = 0 ∧ r1 = 0) := by
  have e : (q1 * q2) * (r1 * r2) = -(q1 * r1) ^ 2 := by linear_combination q1 * r1 * h
  have h1 : q1 * r1 = 0 := by
    have := mul_nonneg_of_nonpos_of_nonpos nq nr
    have := sq_nonneg (q1 * r1)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  have h2 : q2 * r2 = 0 := by linarith
  simp only [mul_eq_zero] at h1 h2
  tauto

/-- Lemma 2 (a), (b), (d): an orthogonal triple with a member in the plane `x₁ = 0` and
without a member in the class is the frame. -/
theorem plane_case {y z q1 q2 q3 r1 r2 r3 : ℝ}
    (hp : ¬(y = 0 ∧ z = 0)) (hq : ¬(q1 = 0 ∧ q2 = 0 ∧ q3 = 0)) (hr : ¬(r1 = 0 ∧ r2 = 0 ∧ r3 = 0))
    (pq : y * q2 + z * q3 = 0) (pr : y * r2 + z * r3 = 0) (qr : q1 * r1 + q2 * r2 + q3 * r3 = 0)
    (np : ¬Pos 0 y z) (nq : ¬Pos q1 q2 q3) (nr : ¬Pos r1 r2 r3) :
    Axis 0 y z ∧ Axis q1 q2 q3 ∧ Axis r1 r2 r3 := by
  have hyz : y * z ≤ 0 := by
    by_contra hc; push Not at hc
    exact np ⟨by simp, by simp, hc.le, by simpa using hc⟩
  rcases hyz.lt_or_eq with hlt | heq
  · exfalso
    rcases opp hlt pq with ⟨a, b⟩ | hq'
    · have q1n : q1 ≠ 0 := fun h => hq ⟨h, a, b⟩
      have r0 : r1 = 0 := by simpa [a, b, q1n] using qr
      rcases opp hlt pr with ⟨a', b'⟩ | hr'
      · exact hr ⟨r0, a', b'⟩
      · exact nr ⟨by simp [r0], by simp [r0], hr'.le, by simpa [r0] using hr'⟩
    · rcases opp hlt pr with ⟨a', b'⟩ | hr'
      · have r1n : r1 ≠ 0 := fun h => hr ⟨h, a', b'⟩
        have q0 : q1 = 0 := by simpa [a', b', r1n] using qr
        exact nq ⟨by simp [q0], by simp [q0], hq'.le, by simpa [q0] using hq'⟩
      · -- all of `q₂, q₃, r₂, r₃` nonzero
        have aux : ∀ {s1 s2 s3 : ℝ}, 0 < s2 * s3 → ¬Pos s1 s2 s3 → s1 * s2 < 0 := by
          intro s1 s2 s3 h hn
          by_contra hc; push Not at hc
          have : 0 ≤ s1 * s3 := by
            have e : (s1 * s2) * (s2 * s3) = s2 ^ 2 * (s1 * s3) := by ring
            have h2 : 0 < s2 ^ 2 := by
              have : s2 ≠ 0 := by rintro rfl; simp at h
              positivity
            have := mul_nonneg hc h.le
            rw [e] at this
            exact nonneg_of_mul_nonneg_right this h2
          exact hn ⟨hc, this, h.le, by linarith⟩
        have Q := aux hq' nq
        have R := aux hr' nr
        have hy : y ≠ 0 := by rintro rfl; simp at hlt
        have hz : z ≠ 0 := by rintro rfl; simp at hlt
        have e1 : z ^ 2 * (q3 * r3) = y ^ 2 * (q2 * r2) := by
          linear_combination (z * r3) * pq - (y * q2) * pr
        have pos := mul_pos_of_neg_of_neg Q R
        have e2 : z ^ 2 * ((q1 * q2) * (r1 * r2)) = -((y ^ 2 + z ^ 2) * (q2 * r2) ^ 2) := by
          linear_combination (z ^ 2 * (q2 * r2)) * qr - (q2 * r2) * e1
        have : 0 < z ^ 2 * ((q1 * q2) * (r1 * r2)) := by positivity
        have : 0 ≤ (y ^ 2 + z ^ 2) * (q2 * r2) ^ 2 := by positivity
        linarith
  · rcases mul_eq_zero.1 heq with rfl | rfl
    · have hz : z ≠ 0 := fun h => hp ⟨rfl, h⟩
      have q0 : q3 = 0 := by simpa [hz] using pq
      have r0 : r3 = 0 := by simpa [hz] using pr
      subst q0 r0
      have a := axis_case (q1 := q1) (q2 := q2) (r1 := r1) (r2 := r2) (by tauto) (by tauto)
        (by simpa using qr)
        (by by_contra hc; push Not at hc
            exact nq ⟨hc.le, by simp, by simp, by simpa using hc⟩)
        (by by_contra hc; push Not at hc
            exact nr ⟨hc.le, by simp, by simp, by simpa using hc⟩)
      unfold Axis; tauto
    · have hy : y ≠ 0 := fun h => hp ⟨h, rfl⟩
      have q0 : q2 = 0 := by simpa [hy] using pq
      have r0 : r2 = 0 := by simpa [hy] using pr
      subst q0 r0
      have a := axis_case (q1 := q1) (q2 := q3) (r1 := r1) (r2 := r3) (by tauto) (by tauto)
        (by simpa using qr)
        (by by_contra hc; push Not at hc
            exact nq ⟨by simp, hc.le, by simp, by simpa using hc⟩)
        (by by_contra hc; push Not at hc
            exact nr ⟨by simp, hc.le, by simp, by simpa using hc⟩)
      unfold Axis; tauto

theorem pos_swap12 {x y z : ℝ} : Pos y x z ↔ Pos x y z := by
  unfold Pos; rw [mul_comm y x]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, by linarith⟩

theorem pos_swap13 {x y z : ℝ} : Pos z y x ↔ Pos x y z := by
  unfold Pos; rw [mul_comm z y, mul_comm z x, mul_comm y x]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨c, b, a, by linarith⟩

theorem axis_swap12 {x y z : ℝ} (h : Axis y x z) : Axis x y z := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem axis_swap13 {x y z : ℝ} (h : Axis z y x) : Axis x y z := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm

/-- Lemma 2 for one member of the base: if it has a coordinate 0 and no member is in the
class, the triple is the frame. -/
theorem triple_case {p1 p2 p3 q1 q2 q3 r1 r2 r3 : ℝ}
    (hp : ¬(p1 = 0 ∧ p2 = 0 ∧ p3 = 0)) (hq : ¬(q1 = 0 ∧ q2 = 0 ∧ q3 = 0))
    (hr : ¬(r1 = 0 ∧ r2 = 0 ∧ r3 = 0))
    (pq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (pr : p1 * r1 + p2 * r2 + p3 * r3 = 0)
    (qr : q1 * r1 + q2 * r2 + q3 * r3 = 0)
    (np : ¬Pos p1 p2 p3) (nq : ¬Pos q1 q2 q3) (nr : ¬Pos r1 r2 r3)
    (h0 : p1 = 0 ∨ p2 = 0 ∨ p3 = 0) : Axis p1 p2 p3 ∧ Axis q1 q2 q3 ∧ Axis r1 r2 r3 := by
  rcases h0 with rfl | rfl | rfl
  · exact plane_case (fun h => hp ⟨rfl, h⟩) hq hr (by linarith) (by linarith) qr np nq nr
  · obtain ⟨a, b, c⟩ := plane_case (y := p1) (z := p3) (q1 := q2) (q2 := q1) (q3 := q3)
      (r1 := r2) (r2 := r1) (r3 := r3)
      (fun h => hp ⟨h.1, rfl, h.2⟩) (fun h => hq ⟨h.2.1, h.1, h.2.2⟩)
      (fun h => hr ⟨h.2.1, h.1, h.2.2⟩) (by linarith) (by linarith) (by linarith)
      (by rwa [pos_swap12]) (by rwa [pos_swap12]) (by rwa [pos_swap12])
    exact ⟨axis_swap12 a, axis_swap12 b, axis_swap12 c⟩
  · obtain ⟨a, b, c⟩ := plane_case (y := p2) (z := p1) (q1 := q3) (q2 := q2) (q3 := q1)
      (r1 := r3) (r2 := r2) (r3 := r1)
      (fun h => hp ⟨h.2, h.1, rfl⟩) (fun h => hq ⟨h.2.2, h.2.1, h.1⟩)
      (fun h => hr ⟨h.2.2, h.2.1, h.1⟩) (by linarith) (by linarith) (by linarith)
      (by rwa [pos_swap13]) (by rwa [pos_swap13]) (by rwa [pos_swap13])
    exact ⟨axis_swap13 a, axis_swap13 b, axis_swap13 c⟩

/-- The members of a triple of axes: one on the first axis, one on the second. -/
theorem axes_all {p1 p2 p3 q1 q2 q3 r1 r2 r3 : ℝ}
    (hp : ¬(p1 = 0 ∧ p2 = 0 ∧ p3 = 0)) (hq : ¬(q1 = 0 ∧ q2 = 0 ∧ q3 = 0))
    (hr : ¬(r1 = 0 ∧ r2 = 0 ∧ r3 = 0))
    (pq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (pr : p1 * r1 + p2 * r2 + p3 * r3 = 0)
    (qr : q1 * r1 + q2 * r2 + q3 * r3 = 0)
    (ap : Axis p1 p2 p3) (aq : Axis q1 q2 q3) (ar : Axis r1 r2 r3) :
    ((p2 = 0 ∧ p3 = 0) ∨ (q2 = 0 ∧ q3 = 0) ∨ (r2 = 0 ∧ r3 = 0)) ∧
    ((p1 = 0 ∧ p3 = 0) ∨ (q1 = 0 ∧ q3 = 0) ∨ (r1 = 0 ∧ r3 = 0)) := by
  rcases ap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases aq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases ar with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first
    | (constructor <;> simp <;> done)
    | (exfalso; simp at hp hq hr; simp [hp, hq, hr] at pq pr qr)

/-- A ray off the planes is in some class. -/
theorem exists_class {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ k : Fin 4, Pos (sg k 0 * x) (sg k 1 * y) (sg k 2 * z) := by
  rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b <;>
    rcases lt_or_gt_of_ne hz with c | c
  · exact ⟨0, pos_iff.2 (by simp [sg, a.le, b.le, c.le, hx, hy])⟩
  · exact ⟨3, pos_iff.2 (by simp [sg, a.le, b.le, c.le, hx, hy])⟩
  · exact ⟨2, pos_iff.2 (by simp [sg, a.le, b.le, c.le, hx, hy])⟩
  · exact ⟨1, pos_iff.2 (by simp [sg, a.le, b.le, c.le, hx, hy])⟩
  · exact ⟨1, pos_iff.2 (by simp [sg, a.le, b.le, c.le, hx, hy])⟩
  · exact ⟨2, pos_iff.2 (by simp [sg, a.le, b.le, c.le, hx, hy])⟩
  · exact ⟨3, pos_iff.2 (by simp [sg, a.le, b.le, c.le, hx, hy])⟩
  · exact ⟨0, pos_iff.2 (by simp [sg, a.le, b.le, c.le, hx, hy])⟩

theorem sg_ne (k : Fin 4) (i : Fin 3) : sg k i ≠ 0 := by unfold sg; split_ifs <;> norm_num

theorem sg_sq (k : Fin 4) (i : Fin 3) : sg k i * sg k i = 1 := by
  unfold sg; split_ifs <;> norm_num

end TriangleRules
