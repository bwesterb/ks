import SevenApart.Main

/-!
# Two rays missed together by one or two bases (027e, "Applications", the remark on `m = 1, 2`)

`pair_one`: missed by at most one base: a right angle.  `pair_two`: missed by at most two bases: `|cos| ≤ 1/3`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace SevenApart

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {a b : V}

/-- Rays of a base that can be chosen together with `a` and `b`. -/
def Free (x : V → E) (a b : V) (T : Finset V) (y : V) : Prop := y ∈ T ∧ ⟪x a, x y⟫_ℝ ≠ 0 ∧ ⟪x b, x y⟫_ℝ ≠ 0

theorem exists_free (hx : IsRays x) {T : Finset V} (hT : IsBase x T) (ha : a ∉ T) (hb : b ∉ T) : ∃ y, Free x a b T y := by
  classical
  by_contra hcon
  have h : ∀ y ∈ T, ⟪x a, x y⟫_ℝ = 0 ∨ ⟪x b, x y⟫_ℝ = 0 := fun y hy => by
    by_contra h; rw [not_or] at h; exact hcon ⟨y, hy, h.1, h.2⟩
  obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 hT
  have sa := fun {y z} => separate hx hT ha (a := y) (b := z)
  have sb := fun {y z} => separate hx hT hb (a := y) (b := z)
  have mp : p ∈ ({p, q, r} : Finset V) := by simp
  have mq : q ∈ ({p, q, r} : Finset V) := by simp
  have mr : r ∈ ({p, q, r} : Finset V) := by simp
  rcases h p mp with u | u <;> rcases h q mq with w | w <;> rcases h r mr with z | z <;>
    first
      | exact h1.ne (sa mp mq u w)
      | exact h1.ne (sb mp mq u w)
      | exact h2.ne (sa mp mr u z)
      | exact h2.ne (sb mp mr u z)
      | exact h3.ne (sa mq mr w z)
      | exact h3.ne (sb mq mr w z)

/-- `a`, `b` and a set of free rays, no two at a right angle, miss a base. -/
theorem miss (hU : Uncolourable x F) (hab : ⟪x a, x b⟫_ℝ ≠ 0) (c : Set V) (hc : NoRightAngle x c)
    (hf : ∀ y ∈ c, ⟪x a, x y⟫_ℝ ≠ 0 ∧ ⟪x b, x y⟫_ℝ ≠ 0) : ∃ T ∈ F, a ∉ T ∧ b ∉ T ∧ ∀ y ∈ T, y ∉ c := by
  obtain ⟨T, hT, h⟩ := hU ({a, b} ∪ c) (by
    have cm : ∀ {y z : V}, ⟪x y, x z⟫_ℝ ≠ 0 → ⟪x z, x y⟫_ℝ ≠ 0 := fun h => by rwa [real_inner_comm]
    rintro y ((rfl | rfl) | hy) z ((rfl | rfl) | hz) hyz
    · exact absurd rfl hyz
    · exact hab
    · exact (hf z hz).1
    · exact cm hab
    · exact absurd rfl hyz
    · exact (hf z hz).2
    · exact cm (hf y hy).1
    · exact cm (hf y hy).2
    · exact hc y hy z hz hyz)
  exact ⟨T, hT, fun h' => h a h' (by simp), fun h' => h b h' (by simp), fun y hy hyc => h y hy (Or.inr hyc)⟩

open Classical in
/-- **Missed together by at most one base: a right angle.** -/
theorem pair_one (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 1) :
    ⟪x a, x b⟫_ℝ = 0 := by
  by_contra hab
  obtain ⟨T, hT, aT, bT, -⟩ := miss hU hab ∅ (by simp [NoRightAngle]) (by simp)
  obtain ⟨y, yT, y1, y2⟩ := exists_free hx (hF T hT) aT bT
  obtain ⟨T', hT', aT', bT', h'⟩ := miss hU hab {y} (by rintro u rfl w rfl h; exact absurd rfl h) (by rintro u rfl; exact ⟨y1, y2⟩)
  have := Finset.card_le_one.1 h T (Finset.mem_filter.2 ⟨hT, aT, bT⟩) T' (Finset.mem_filter.2 ⟨hT', aT', bT'⟩)
  exact h' y (this ▸ yT) rfl

/-- `a ⟂ y₁, y₂`, `b ⟂ z₁, z₂` for bases `w₁ y₁ z₁`, `w₂ y₂ z₂` with `w₁ ⟂ w₂`: `|a·b| ≤ 1/3`. -/
theorem third_bound {a b w₁ w₂ : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1) (hw : ⟪w₁, w₂⟫_ℝ = 0)
    (e₁ : ⟪a, b⟫_ℝ = ⟪a, w₁⟫_ℝ * ⟪b, w₁⟫_ℝ) (e₂ : ⟪a, b⟫_ℝ = ⟪a, w₂⟫_ℝ * ⟪b, w₂⟫_ℝ) : |⟪a, b⟫_ℝ| ≤ 1 / 3 := by
  have o1 : ⟪w₁, w₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h₁]; norm_num
  have o2 : ⟪w₂, w₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h₂]; norm_num
  have hw' : ⟪w₂, w₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw
  let R : E → E := fun u => u - ⟪u, w₁⟫_ℝ • w₁ - ⟪u, w₂⟫_ℝ • w₂
  have key : ∀ u u' : E, ⟪R u, R u'⟫_ℝ = ⟪u, u'⟫_ℝ - ⟪u, w₁⟫_ℝ * ⟪u', w₁⟫_ℝ - ⟪u, w₂⟫_ℝ * ⟪u', w₂⟫_ℝ := by
    intro u u'
    simp only [R, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, o1, o2, hw, hw', real_inner_comm u' w₁,
      real_inner_comm u' w₂]
    ring
  have q1 := key a a
  have q2 := key b b
  have q3 := key a b
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha] at q1
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb] at q2
  have cs := abs_real_inner_le_norm (R a) (R b)
  rw [q3, ← e₁, ← e₂, show ⟪a, b⟫_ℝ - ⟪a, b⟫_ℝ - ⟪a, b⟫_ℝ = -⟪a, b⟫_ℝ by ring, abs_neg] at cs
  have a1 : |⟪a, b⟫_ℝ| ≤ (⟪a, w₁⟫_ℝ ^ 2 + ⟪b, w₁⟫_ℝ ^ 2) / 2 := by
    rw [e₁, abs_le]; constructor <;> nlinarith [sq_nonneg (⟪a, w₁⟫_ℝ - ⟪b, w₁⟫_ℝ), sq_nonneg (⟪a, w₁⟫_ℝ + ⟪b, w₁⟫_ℝ)]
  have a2 : |⟪a, b⟫_ℝ| ≤ (⟪a, w₂⟫_ℝ ^ 2 + ⟪b, w₂⟫_ℝ ^ 2) / 2 := by
    rw [e₂, abs_le]; constructor <;> nlinarith [sq_nonneg (⟪a, w₂⟫_ℝ - ⟪b, w₂⟫_ℝ), sq_nonneg (⟪a, w₂⟫_ℝ + ⟪b, w₂⟫_ℝ)]
  nlinarith [sq_nonneg (‖R a‖ - ‖R b‖)]

/-- In a base with exactly one free ray `w` the other two are at right angles to `a` and to `b`: `a·b = (a·w)(b·w)`. -/
theorem through_free (hx : IsRays x) {T : Finset V} (hT : IsBase x T) {w : V} (hw : Free x a b T w)
    (h1 : ∀ y, Free x a b T y → y = w) : ⟪nn (x a), nn (x b)⟫_ℝ = ⟪nn (x a), nn (x w)⟫_ℝ * ⟪nn (x b), nn (x w)⟫_ℝ := by
  obtain ⟨y, yT, hy⟩ : ∃ y ∈ T, y ≠ w := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_one.2 fun p hp q hq => (hcon p hp).trans (hcon q hq).symm
    have := hT.card_eq
    omega
  obtain ⟨z, zT, wz, yz⟩ := third_of hT w y
  have bad : ∀ y ∈ T, y ≠ w → ⟪x a, x y⟫_ℝ = 0 ∨ ⟪x b, x y⟫_ℝ = 0 := fun y yT hy => by
    by_contra h; rw [not_or] at h; exact hy (h1 y ⟨yT, h.1, h.2⟩)
  have ex := expand (nn_norm (hx.ne_zero w)) (nn_norm (hx.ne_zero y)) (nn_norm (hx.ne_zero z)) (nn_orth (hT.isClique hw.1 yT hy.symm).2)
    (nn_orth (hT.isClique hw.1 zT wz).2) (nn_orth (hT.isClique yT zT yz).2) (nn (x b))
  have e : ⟪nn (x a), nn (x b)⟫_ℝ = ⟪nn (x b), nn (x w)⟫_ℝ * ⟪nn (x a), nn (x w)⟫_ℝ + ⟪nn (x b), nn (x y)⟫_ℝ * ⟪nn (x a), nn (x y)⟫_ℝ +
      ⟪nn (x b), nn (x z)⟫_ℝ * ⟪nn (x a), nn (x z)⟫_ℝ := by
    conv_lhs => rw [ex]
    simp only [inner_add_right, real_inner_smul_right]
  have zero : ∀ y ∈ T, y ≠ w → ⟪nn (x b), nn (x y)⟫_ℝ * ⟪nn (x a), nn (x y)⟫_ℝ = 0 := fun y yT hy => by
    rcases bad y yT hy with h | h <;> rw [nn_orth h] <;> ring
  rw [e, zero y yT hy, zero z zT wz.symm]; ring

open Classical in
/-- **Missed together by at most two bases: `|cos| ≤ 1/3`.** -/
theorem pair_two (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 2) :
    √(cosSq (x a) (x b)) ≤ 1 / 3 := by
  by_cases hab : ⟪x a, x b⟫_ℝ = 0
  · unfold cosSq; rw [hab]; norm_num
  obtain ⟨T, hT, aT, bT, -⟩ := miss hU hab ∅ (by simp [NoRightAngle]) (by simp)
  obtain ⟨w, hw⟩ := exists_free hx (hF T hT) aT bT
  obtain ⟨T', hT', aT', bT', h'⟩ := miss hU hab {w} (by rintro u rfl w rfl h; exact absurd rfl h) (by rintro u rfl; exact hw.2)
  have hne : T ≠ T' := fun e => h' w (e ▸ hw.1) rfl
  have only : ∀ S ∈ F, a ∉ S → b ∉ S → S = T ∨ S = T' := by
    intro S hS aS bS
    by_contra hcon
    rw [not_or] at hcon
    have : ({S, T, T'} : Finset (Finset V)).card ≤ {t ∈ F | a ∉ t ∧ b ∉ t}.card := Finset.card_le_card (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [Finset.mem_filter]
      rcases hz with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩)
    rw [Finset.card_insert_of_notMem (by simp [hcon.1, hcon.2]), Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton] at this
    omega
  -- free rays of the two bases are different and at a right angle
  have cross : ∀ y z, Free x a b T y → Free x a b T' z → y ≠ z ∧ ⟪x y, x z⟫_ℝ = 0 := by
    intro y z hy hz
    by_contra hcon
    have hyz : y ≠ z → ⟪x y, x z⟫_ℝ ≠ 0 := fun h1 h2 => hcon ⟨h1, h2⟩
    obtain ⟨S, hS, aS, bS, hm⟩ := miss hU hab {y, z} (by
      rintro u (rfl | rfl) t (rfl | rfl) hut
      · exact absurd rfl hut
      · exact hyz hut
      · rw [real_inner_comm]; exact hyz hut.symm
      · exact absurd rfl hut) (by rintro u (rfl | rfl); exacts [hy.2, hz.2])
    rcases only S hS aS bS with rfl | rfl
    · exact hm y hy.1 (by simp)
    · exact hm z hz.1 (by simp)
  obtain ⟨w', hw'⟩ := exists_free hx (hF T' hT') aT' bT'
  have o1 : ∀ y, Free x a b T y → y = w := fun y hy => by
    by_cases hin : w' ∈ T
    · exact absurd rfl (cross w' w' ⟨hin, hw'.2⟩ hw').1
    · exact separate hx (hF T hT) hin hy.1 hw.1 (by rw [real_inner_comm]; exact (cross y w' hy hw').2)
        (by rw [real_inner_comm]; exact (cross w w' hw hw').2)
  have o2 : ∀ z, Free x a b T' z → z = w' := fun z hz => by
    by_cases hin : w ∈ T'
    · exact absurd rfl (cross w w hw ⟨hin, hw.2⟩).1
    · exact separate hx (hF T' hT') hin hz.1 hw'.1 (cross w z hw hz).2 (cross w w' hw hw').2
  rw [← nn_sq, Real.sqrt_sq_eq_abs]
  exact third_bound (nn_norm (hx.ne_zero a)) (nn_norm (hx.ne_zero b)) (nn_norm (hx.ne_zero w)) (nn_norm (hx.ne_zero w'))
    (nn_orth (cross w w' hw hw').2) (through_free hx (hF T hT) hw o1) (through_free hx (hF T' hT') hw' o2)

end SevenApart
