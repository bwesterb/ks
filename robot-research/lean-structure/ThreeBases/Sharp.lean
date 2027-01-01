import ThreeBases.Main

/-! # Sharpness (088b, section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles

namespace ThreeBases

/-- The unit vectors of three explicit vectors at right angles. -/
theorem base_of {a b c a' b' c' a'' b'' c'' : ℝ} (n1 : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (n2 : a' ≠ 0 ∨ b' ≠ 0 ∨ c' ≠ 0) (n3 : a'' ≠ 0 ∨ b'' ≠ 0 ∨ c'' ≠ 0)
    (o1 : a * a' + b * b' + c * c' = 0) (o2 : a * a'' + b * b'' + c * c'' = 0) (o3 : a' * a'' + b' * b'' + c' * c'' = 0) :
    Orthonormal ℝ ![nz (!₂[a, b, c] : E), nz !₂[a', b', c'], nz !₂[a'', b'', c'']] := by
  have q1 : ⟪nz (!₂[a, b, c] : E), nz !₂[a', b', c']⟫_ℝ = 0 := inner_nz_zero (by rw [in3]; exact o1)
  have q2 : ⟪nz (!₂[a, b, c] : E), nz !₂[a'', b'', c'']⟫_ℝ = 0 := inner_nz_zero (by rw [in3]; exact o2)
  have q3 : ⟪nz (!₂[a', b', c'] : E), nz !₂[a'', b'', c'']⟫_ℝ = 0 := inner_nz_zero (by rw [in3]; exact o3)
  constructor
  · intro i; fin_cases i; exacts [norm_nz (ne3 n1), norm_nz (ne3 n2), norm_nz (ne3 n3)]
  · intro i j ij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ij
      | exact q1 | exact q2 | exact q3
      | (rw [real_inner_comm]; first | exact q1 | exact q2 | exact q3)

/-- The height of an explicit ray. -/
theorem height3 (a b c a' b' c' : ℝ) : ⟪nz (!₂[a, b, c] : E), nz !₂[a', b', c']⟫_ℝ ^ 2 =
    (a * a' + b * b' + c * c') ^ 2 / ((a ^ 2 + b ^ 2 + c ^ 2) * (a' ^ 2 + b' ^ 2 + c' ^ 2)) := by
  rw [← cosSq_nz, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, in3, in3, in3]; congr 1; ring

/-- **The configuration of section 3**, for every `t` between 0 and 1/2: three bases `(x, ·, ·)`, `(y, u, v)`, `(z, u', w)` with `x ⟂ u, u'`, `y ⟂ z`, and a pole
at which the two other slots of the first base, `v` and `w` all have height exactly `D(t)`. -/
theorem configuration {t : ℝ} (t0 : 0 < t) (t1 : t < 1 / 2) : ∃ (h : E) (F : Fin 3 → Fin 3 → E), ‖h‖ = 1 ∧ (∀ k, Orthonormal ℝ (F k)) ∧
    ⟪F 1 0, F 2 0⟫_ℝ = 0 ∧ ⟪F 0 0, F 1 1⟫_ℝ = 0 ∧ ⟪F 0 0, F 2 1⟫_ℝ = 0 ∧
    ⟪h, F 0 1⟫_ℝ ^ 2 = D t ∧ ⟪h, F 0 2⟫_ℝ ^ 2 = D t ∧ ⟪h, F 1 2⟫_ℝ ^ 2 = D t ∧ ⟪h, F 2 2⟫_ℝ ^ 2 = D t := by
  have a2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have b2 : √t ^ 2 = t := Real.sq_sqrt t0.le
  have c2 : √(1 - 2 * t) ^ 2 = 1 - 2 * t := Real.sq_sqrt (by linarith)
  have hK : K t = √(1 - t) + √t * √(1 - 2 * t) := by rw [K, Real.sqrt_mul t0.le]
  have a0 : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have b0 : 0 < √t := Real.sqrt_pos.2 t0
  have c0 : 0 < √(1 - 2 * t) := Real.sqrt_pos.2 (by linarith)
  unfold D
  generalize K t = k at *
  generalize √(1 - t) = a at *; generalize √t = b at *; generalize √(1 - 2 * t) = c at *
  have abc : a ^ 2 = b ^ 2 + c ^ 2 := by linarith
  have bc : c ^ 2 + 2 * b ^ 2 = 1 := by linarith
  have nn : (k * c + b) ^ 2 + 0 ^ 2 + (k * b - c) ^ 2 = (k ^ 2 + 1) * a ^ 2 := by rw [abc]; ring
  have h0 : (k * c + b) ≠ 0 ∨ (0:ℝ) ≠ 0 ∨ (k * b - c) ≠ 0 := by
    by_contra n
    push Not at n
    rw [n.1, n.2.2] at nn
    have : 0 < (k ^ 2 + 1) * a ^ 2 := by positivity
    norm_num at nn; rcases nn with nn | nn
    · nlinarith
    · exact a0.ne' nn
  refine ⟨nz !₂[k * c + b, 0, k * b - c], ![![nz !₂[c, 0, b], nz !₂[b, a, -c], nz !₂[b, -a, -c]], ![nz !₂[1, 1, 0], nz !₂[b, -b, -c], nz !₂[c, -c, 2 * b]],
    ![nz !₂[1, -1, 0], nz !₂[b, b, -c], nz !₂[c, c, 2 * b]]], norm_nz (ne3 h0), fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact base_of (Or.inl c0.ne') (Or.inl b0.ne') (Or.inl b0.ne') (by ring) (by ring) (by linear_combination -abc)
    · exact base_of (Or.inl one_ne_zero) (Or.inl b0.ne') (Or.inl c0.ne') (by ring) (by ring) (by ring)
    · exact base_of (Or.inl one_ne_zero) (Or.inl b0.ne') (Or.inl c0.ne') (by ring) (by ring) (by ring)
  · exact inner_nz_zero (by rw [in3]; norm_num)
  · exact inner_nz_zero (by rw [in3]; ring)
  · exact inner_nz_zero (by rw [in3]; ring)
  · change ⟪nz (!₂[_, _, _] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [height3, nn, div_eq_div_iff (by positivity) (by positivity), show (k * c + b) * b + 0 * a + (k * b - c) * -c = a ^ 2 by rw [abc]; ring,
      show b ^ 2 + a ^ 2 + (-c) ^ 2 = 2 * a ^ 2 by linear_combination -abc]
    ring
  · change ⟪nz (!₂[_, _, _] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [height3, nn, div_eq_div_iff (by positivity) (by positivity), show (k * c + b) * b + 0 * -a + (k * b - c) * -c = a ^ 2 by rw [abc]; ring,
      show b ^ 2 + (-a) ^ 2 + (-c) ^ 2 = 2 * a ^ 2 by linear_combination -abc]
    ring
  · change ⟪nz (!₂[_, _, _] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [height3, nn, div_eq_div_iff (by positivity) (by positivity), show (k * c + b) * c + 0 * -c + (k * b - c) * (2 * b) = a by rw [hK]; linear_combination (a + b * c) * bc,
      show c ^ 2 + (-c) ^ 2 + (2 * b) ^ 2 = 2 by linear_combination 2 * bc]
    ring
  · change ⟪nz (!₂[_, _, _] : E), nz !₂[_, _, _]⟫_ℝ ^ 2 = _
    rw [height3, nn, div_eq_div_iff (by positivity) (by positivity), show (k * c + b) * c + 0 * c + (k * b - c) * (2 * b) = a by rw [hK]; linear_combination (a + b * c) * bc,
      show c ^ 2 + c ^ 2 + (2 * b) ^ 2 = 2 by linear_combination 2 * bc]
    ring

/-- **The constant is best possible**: three bases and a pole without a compatible choice of heights above `D`. -/
theorem sharp {t₀ : ℝ} (ht : IsT0 t₀) : ∃ (h : E) (F : Fin 3 → Fin 3 → E), ‖h‖ = 1 ∧ (∀ k, Orthonormal ℝ (F k)) ∧ ¬StrictChoice h (D t₀) F := by
  obtain ⟨h, F, nh, hF, yz, xu, xu', h1, h2, h3, h4⟩ := configuration ht.1 (by linarith [ht.2.1])
  refine ⟨h, F, nh, hF, ?_⟩
  rintro ⟨c, c1, c2⟩
  have third : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have e0 : c 0 = 0 := by
    rcases third (c 0) with e | e | e
    · exact e
    · have := c1 0; rw [e, h1] at this; exact absurd this (lt_irrefl _)
    · have := c1 0; rw [e, h2] at this; exact absurd this (lt_irrefl _)
  have e1 : c 1 = 0 := by
    rcases third (c 1) with e | e | e
    · exact e
    · have := c2 0 1; rw [e0, e] at this; exact absurd xu this
    · have := c1 1; rw [e, h3] at this; exact absurd this (lt_irrefl _)
  have e2 : c 2 = 0 := by
    rcases third (c 2) with e | e | e
    · exact e
    · have := c2 0 2; rw [e0, e] at this; exact absurd xu' this
    · have := c1 2; rw [e, h4] at this; exact absurd this (lt_irrefl _)
  have := c2 1 2
  rw [e1, e2] at this
  exact this yz

/-- **The closed cap fails for extension**: four rays of height exactly `1 - D`, no two at a right angle, and three bases to which they cannot be extended. -/
theorem closed_cap_fails {t₀ : ℝ} (ht : IsT0 t₀) : ∃ (h : E) (S : Set E) (F : Fin 3 → Fin 3 → E), ‖h‖ = 1 ∧ S.ncard ≤ 4 ∧
    (∀ s ∈ S, ‖s‖ = 1 ∧ ⟪h, s⟫_ℝ ^ 2 = 1 - D t₀) ∧ (∀ a ∈ S, ∀ b ∈ S, ⟪a, b⟫_ℝ ≠ 0) ∧ (∀ k, Orthonormal ℝ (F k)) ∧ ¬Extends S F := by
  obtain ⟨-, -, -, D5⟩ := D_bounds ht
  obtain ⟨h, F, nh, hF, yz, xu, xu', h1, h2, h3, h4⟩ := configuration ht.1 (by linarith [ht.2.1])
  obtain ⟨p, np, op, hp⟩ := avail_cap.project nh ((hF 0).1 1)
  obtain ⟨q, nq, oq, hq⟩ := avail_cap.project nh ((hF 0).1 2)
  obtain ⟨r, nr, or, hr⟩ := avail_cap.project nh ((hF 1).1 2)
  obtain ⟨s, ns, os, hs⟩ := avail_cap.project nh ((hF 2).1 2)
  rw [h1] at hp; rw [h2] at hq; rw [h3] at hr; rw [h4] at hs
  have all : ∀ a ∈ ({p, q, r, s} : Set E), ‖a‖ = 1 ∧ ⟪h, a⟫_ℝ ^ 2 = 1 - D t₀ := by
    rintro a (rfl | rfl | rfl | rfl); exacts [⟨np, hp⟩, ⟨nq, hq⟩, ⟨nr, hr⟩, ⟨ns, hs⟩]
  refine ⟨h, {p, q, r, s}, F, nh, ?_, all, fun a ha b hb o => ?_, hF, ?_⟩
  · refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)))
    exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  · have := height_le (all a ha).1 (all b hb).1 nh o
    rw [(all a ha).2, (all b hb).2] at this
    linarith
  · rintro ⟨c, c1, c2⟩
    have third : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have e0 : c 0 = 0 := by
      rcases third (c 0) with e | e | e
      · exact e
      · have := c1 0 p (by simp); rw [e] at this; exact absurd op this
      · have := c1 0 q (by simp); rw [e] at this; exact absurd oq this
    have e1 : c 1 = 0 := by
      rcases third (c 1) with e | e | e
      · exact e
      · have := c2 0 1; rw [e0, e] at this; exact absurd xu this
      · have := c1 1 r (by simp); rw [e] at this; exact absurd or this
    have e2 : c 2 = 0 := by
      rcases third (c 2) with e | e | e
      · exact e
      · have := c2 0 2; rw [e0, e] at this; exact absurd xu' this
      · have := c1 2 s (by simp); rw [e] at this; exact absurd os this
    have := c2 1 2
    rw [e1, e2] at this
    exact this yz

end ThreeBases
