import TriangleRules.Coord

/-! Rule B, coordinates: the colouring "closed octant without the plane of the first axis"
and the bases that it does not colour. -/

namespace TriangleRules

/-- First coordinate not 0 and the other two of its sign or 0: the closed octant `+++` (or
its opposite) without the plane `x = 0`.  The first axis is in it. -/
def InA (x y z : ℝ) : Prop := x ≠ 0 ∧ 0 ≤ x * y ∧ 0 ≤ x * z

theorem inA_swap {x y z : ℝ} : InA x z y ↔ InA x y z := by unfold InA; tauto

/-- Two rays with `InA` are not orthogonal. -/
theorem inA_not_orth {x y z x' y' z' : ℝ} (h : InA x y z) (h' : InA x' y' z') :
    x * x' + y * y' + z * z' ≠ 0 := by
  intro h0
  have e : (x * x') ^ 2 + (x * y) * (x' * y') + (x * z) * (x' * z') = 0 := by
    linear_combination (x * x') * h0
  have : 0 < (x * x') ^ 2 := by have := mul_ne_zero h.1 h'.1; positivity
  have := mul_nonneg h.2.1 h'.2.1
  have := mul_nonneg h.2.2 h'.2.2
  linarith

theorem pos_inA {x y z : ℝ} (h : Pos x y z) (hx : x ≠ 0) : InA x y z := ⟨hx, h.1, h.2.1⟩

/-- Not `InA`, first coordinate not 0: a coordinate of the other sign. -/
theorem not_inA {x y z : ℝ} (h : ¬InA x y z) (hx : x ≠ 0) : x * y < 0 ∨ x * z < 0 := by
  unfold InA at h; by_contra hc; push Not at hc; exact h ⟨hx, hc.1, hc.2⟩

private theorem sum_prod {a b : ℝ} (h : a + b = 0) : a * b ≤ 0 := by
  have : a * b = -(a ^ 2) := by linear_combination a * h
  have := sq_nonneg a
  linarith

/-- `y z < 0` and `(q₂, q₃)` orthogonal to `(y, z)`: then `q₂ q₃ > 0` or both are 0. -/
theorem opp_neg {y z q2 q3 : ℝ} (hyz : y * z < 0) (h : y * q2 + z * q3 = 0) :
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

theorem opp_pos {y z q2 q3 : ℝ} (hyz : 0 < y * z) (h : y * q2 + z * q3 = 0) :
    (q2 = 0 ∧ q3 = 0) ∨ q2 * q3 < 0 := by
  rcases opp_neg (y := y) (z := -z) (q2 := q2) (q3 := -q3) (by linarith) (by linarith) with h1 | h1
  · left; exact ⟨h1.1, by linarith [h1.2]⟩
  · right; linarith

/-- A base with a ray in the plane `x = 0` and no ray with `InA`: that ray has `y z > 0` and
the other two have no coordinate 0. -/
theorem planeA {p2 p3 q1 q2 q3 r1 r2 r3 : ℝ}
    (hp : ¬(p2 = 0 ∧ p3 = 0)) (hq : ¬(q1 = 0 ∧ q2 = 0 ∧ q3 = 0)) (hr : ¬(r1 = 0 ∧ r2 = 0 ∧ r3 = 0))
    (pq : p2 * q2 + p3 * q3 = 0) (pr : p2 * r2 + p3 * r3 = 0) (qr : q1 * r1 + q2 * r2 + q3 * r3 = 0)
    (nq : ¬InA q1 q2 q3) (nr : ¬InA r1 r2 r3) :
    0 < p2 * p3 ∧ (q1 ≠ 0 ∧ q2 ≠ 0 ∧ q3 ≠ 0) ∧ (r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0) := by
  -- a ray with `y = z = 0` is the first axis
  have axq : ¬(q2 = 0 ∧ q3 = 0) := fun h => nq ⟨fun h1 => hq ⟨h1, h⟩, by simp [h.1], by simp [h.2]⟩
  have axr : ¬(r2 = 0 ∧ r3 = 0) := fun h => nr ⟨fun h1 => hr ⟨h1, h⟩, by simp [h.1], by simp [h.2]⟩
  rcases lt_trichotomy (p2 * p3) 0 with hlt | heq | hgt
  · -- then `q₂ q₃ > 0`, `r₂ r₃ > 0`
    exfalso
    have Q : 0 < q2 * q3 := (opp_neg hlt pq).resolve_left axq
    have R : 0 < r2 * r3 := (opp_neg hlt pr).resolve_left axr
    have key : ∀ {s1 s2 s3 : ℝ}, 0 < s2 * s3 → ¬InA s1 s2 s3 → s1 ≠ 0 → s1 * s2 < 0 ∧ s1 * s3 < 0 := by
      intro s1 s2 s3 h hn h1
      have e : (s1 * s2) * (s1 * s3) = s1 ^ 2 * (s2 * s3) := by ring
      have : 0 < s1 ^ 2 * (s2 * s3) := by positivity
      rcases not_inA hn h1 with h2 | h2
      · exact ⟨h2, by by_contra hc; have := mul_nonpos_of_nonpos_of_nonneg h2.le (not_lt.1 hc); linarith⟩
      · exact ⟨by by_contra hc; have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hc) h2.le; linarith, h2⟩
    by_cases q0 : q1 = 0
    · have := sum_prod (a := q2 * r2) (b := q3 * r3) (by rw [q0] at qr; linarith)
      have : 0 < (q2 * q3) * (r2 * r3) := mul_pos Q R
      linarith
    by_cases r0 : r1 = 0
    · have := sum_prod (a := q2 * r2) (b := q3 * r3) (by rw [r0] at qr; linarith)
      have : 0 < (q2 * q3) * (r2 * r3) := mul_pos Q R
      linarith
    obtain ⟨a1, a2⟩ := key Q nq q0
    obtain ⟨b1, b2⟩ := key R nr r0
    have e : (q1 * r1) ^ 2 + (q1 * q2) * (r1 * r2) + (q1 * q3) * (r1 * r3) = 0 := by
      linear_combination (q1 * r1) * qr
    have := mul_pos_of_neg_of_neg a1 b1
    have := mul_pos_of_neg_of_neg a2 b2
    have := sq_nonneg (q1 * r1)
    linarith
  · -- `p` is the second or third axis
    exfalso
    have aux : ∀ {q1 q2 r1 r2 : ℝ}, ¬(q1 = 0 ∧ q2 = 0) → ¬(r1 = 0 ∧ r2 = 0) →
        q1 * r1 + q2 * r2 = 0 → ¬(q1 ≠ 0 ∧ 0 ≤ q1 * q2) → ¬(r1 ≠ 0 ∧ 0 ≤ r1 * r2) → False := by
      intro q1 q2 r1 r2 hq hr h nq nr
      by_cases q0 : q1 = 0
      · have q2n : q2 ≠ 0 := fun h => hq ⟨q0, h⟩
        have r2z : r2 = 0 := by simpa [q0, q2n] using h
        exact nr ⟨fun h => hr ⟨h, r2z⟩, by simp [r2z]⟩
      by_cases r0 : r1 = 0
      · have r2n : r2 ≠ 0 := fun h => hr ⟨r0, h⟩
        have q2z : q2 = 0 := by simpa [r0, r2n] using h
        exact nq ⟨q0, by simp [q2z]⟩
      have a : q1 * q2 < 0 := by by_contra hc; exact nq ⟨q0, not_lt.1 hc⟩
      have b : r1 * r2 < 0 := by by_contra hc; exact nr ⟨r0, not_lt.1 hc⟩
      have := sum_prod h
      have := mul_pos_of_neg_of_neg a b
      linarith
    rcases mul_eq_zero.1 heq with rfl | rfl
    · have hz : p3 ≠ 0 := fun h => hp ⟨rfl, h⟩
      have q0 : q3 = 0 := by simpa [hz] using pq
      have r0 : r3 = 0 := by simpa [hz] using pr
      subst q0 r0
      exact aux (q1 := q1) (q2 := q2) (r1 := r1) (r2 := r2) (fun h => hq ⟨h.1, h.2, rfl⟩)
        (fun h => hr ⟨h.1, h.2, rfl⟩) (by linarith) (fun h => nq ⟨h.1, h.2, by simp⟩)
        (fun h => nr ⟨h.1, h.2, by simp⟩)
    · have hy : p2 ≠ 0 := fun h => hp ⟨h, rfl⟩
      have q0 : q2 = 0 := by simpa [hy] using pq
      have r0 : r2 = 0 := by simpa [hy] using pr
      subst q0 r0
      exact aux (q1 := q1) (q2 := q3) (r1 := r1) (r2 := r3) (fun h => hq ⟨h.1, rfl, h.2⟩)
        (fun h => hr ⟨h.1, rfl, h.2⟩) (by linarith) (fun h => nq ⟨h.1, by simp, h.2⟩)
        (fun h => nr ⟨h.1, by simp, h.2⟩)
  · have Q : q2 * q3 < 0 := (opp_pos hgt pq).resolve_left axq
    have R : r2 * r3 < 0 := (opp_pos hgt pr).resolve_left axr
    have q2n : q2 ≠ 0 := by rintro rfl; simp at Q
    have q3n : q3 ≠ 0 := by rintro rfl; simp at Q
    have r2n : r2 ≠ 0 := by rintro rfl; simp at R
    have r3n : r3 ≠ 0 := by rintro rfl; simp at R
    refine ⟨hgt, ⟨?_, q2n, q3n⟩, ⟨?_, r2n, r3n⟩⟩
    · intro q0
      have := sum_prod (a := q2 * r2) (b := q3 * r3) (by rw [q0] at qr; linarith)
      have : 0 < (q2 * q3) * (r2 * r3) := mul_pos_of_neg_of_neg Q R
      linarith
    · intro r0
      have := sum_prod (a := q2 * r2) (b := q3 * r3) (by rw [r0] at qr; linarith)
      have : 0 < (q2 * q3) * (r2 * r3) := mul_pos_of_neg_of_neg Q R
      linarith

/-- A base with no ray in the plane `x = 0` and no ray with `InA`: no ray has `y = 0`. -/
theorem no_y {p1 p3 q1 q2 q3 r1 r2 r3 : ℝ} (p1n : p1 ≠ 0) (q1n : q1 ≠ 0) (r1n : r1 ≠ 0)
    (pq : p1 * q1 + p3 * q3 = 0) (pr : p1 * r1 + p3 * r3 = 0) (qr : q1 * r1 + q2 * r2 + q3 * r3 = 0)
    (np : ¬InA p1 0 p3) (nq : ¬InA q1 q2 q3) (nr : ¬InA r1 r2 r3) : False := by
  have P : p1 * p3 < 0 := by
    rcases not_inA np p1n with h | h
    · simp at h
    · exact h
  have Q : 0 < q1 * q3 := (opp_neg P pq).resolve_left (fun h => q1n h.1)
  have R : 0 < r1 * r3 := (opp_neg P pr).resolve_left (fun h => r1n h.1)
  have Q2 : q1 * q2 < 0 := by
    rcases not_inA nq q1n with h | h
    · exact h
    · linarith
  have R2 : r1 * r2 < 0 := by
    rcases not_inA nr r1n with h | h
    · exact h
    · linarith
  have e : (q1 * r1) ^ 2 + (q1 * q2) * (r1 * r2) + (q1 * q3) * (r1 * r3) = 0 := by
    linear_combination (q1 * r1) * qr
  have := mul_pos_of_neg_of_neg Q2 R2
  have := mul_pos Q R
  have := sq_nonneg (q1 * r1)
  linarith

/-- **The bases that the colouring `InA` leaves without a 1.**  Either no ray has a
coordinate 0 and no ray is in the closed octant, or one ray has `x = 0` and `y z > 0` and
the other two have no coordinate 0. -/
theorem base_coord {p1 p2 p3 q1 q2 q3 r1 r2 r3 : ℝ}
    (hp : ¬(p1 = 0 ∧ p2 = 0 ∧ p3 = 0)) (hq : ¬(q1 = 0 ∧ q2 = 0 ∧ q3 = 0))
    (hr : ¬(r1 = 0 ∧ r2 = 0 ∧ r3 = 0))
    (pq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (pr : p1 * r1 + p2 * r2 + p3 * r3 = 0)
    (qr : q1 * r1 + q2 * r2 + q3 * r3 = 0)
    (np : ¬InA p1 p2 p3) (nq : ¬InA q1 q2 q3) (nr : ¬InA r1 r2 r3) :
    ((p1 ≠ 0 ∧ p2 ≠ 0 ∧ p3 ≠ 0) ∧ (q1 ≠ 0 ∧ q2 ≠ 0 ∧ q3 ≠ 0) ∧ (r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0) ∧
      ¬Pos p1 p2 p3 ∧ ¬Pos q1 q2 q3 ∧ ¬Pos r1 r2 r3) ∨
    (p1 = 0 ∧ 0 < p2 * p3 ∧ (q1 ≠ 0 ∧ q2 ≠ 0 ∧ q3 ≠ 0) ∧ (r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0)) ∨
    (q1 = 0 ∧ 0 < q2 * q3 ∧ (p1 ≠ 0 ∧ p2 ≠ 0 ∧ p3 ≠ 0) ∧ (r1 ≠ 0 ∧ r2 ≠ 0 ∧ r3 ≠ 0)) ∨
    (r1 = 0 ∧ 0 < r2 * r3 ∧ (p1 ≠ 0 ∧ p2 ≠ 0 ∧ p3 ≠ 0) ∧ (q1 ≠ 0 ∧ q2 ≠ 0 ∧ q3 ≠ 0)) := by
  by_cases p0 : p1 = 0
  · subst p0
    exact Or.inr (Or.inl ⟨rfl, planeA (fun h => hp ⟨rfl, h⟩) hq hr (by linarith) (by linarith) qr nq nr⟩)
  by_cases q0 : q1 = 0
  · subst q0
    exact Or.inr (Or.inr (Or.inl ⟨rfl, planeA (fun h => hq ⟨rfl, h⟩) hp hr (by linarith) (by linarith)
      pr np nr⟩))
  by_cases r0 : r1 = 0
  · subst r0
    exact Or.inr (Or.inr (Or.inr ⟨rfl, planeA (fun h => hr ⟨rfl, h⟩) hp hq (by linarith) (by linarith)
      pq np nq⟩))
  left
  have sw : ∀ {x y z : ℝ}, ¬InA x y z → ¬InA x z y := fun h h' => h (inA_swap.1 h')
  refine ⟨⟨p0, ?_, ?_⟩, ⟨q0, ?_, ?_⟩, ⟨r0, ?_, ?_⟩, fun h => np (pos_inA h p0),
    fun h => nq (pos_inA h q0), fun h => nr (pos_inA h r0)⟩
  · rintro rfl; exact no_y p0 q0 r0 (by linarith) (by linarith) qr np nq nr
  · rintro rfl
    exact no_y (q2 := q3) (q3 := q2) (r2 := r3) (r3 := r2) p0 q0 r0 (by linarith) (by linarith)
      (by linarith) (sw np) (sw nq) (sw nr)
  · rintro rfl; exact no_y q0 p0 r0 (by linarith) (by linarith) pr nq np nr
  · rintro rfl
    exact no_y (q2 := p3) (q3 := p2) (r2 := r3) (r3 := r2) q0 p0 r0 (by linarith) (by linarith)
      (by linarith) (sw nq) (sw np) (sw nr)
  · rintro rfl; exact no_y r0 p0 q0 (by linarith) (by linarith) pq nr np nq
  · rintro rfl
    exact no_y (q2 := p3) (q3 := p2) (r2 := q3) (r3 := q2) r0 p0 q0 (by linarith) (by linarith)
      (by linarith) (sw nr) (sw np) (sw nq)

end TriangleRules
