import IslandField.Statement

/-! # The algebra of 064b: numbers in a subfield of the real numbers -/

namespace IslandField

variable {L : Subfield ℝ}

theorem two_mem : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2

/-- From `U²`, `V²` and the norm equation: `U` and `V`, if `U/α + V/β` is not 0. -/
theorem solve_uv {α β m U V : ℝ} (hα : α ∈ L) (hβ : β ∈ L) (hm : m ∈ L) (α0 : α ≠ 0) (β0 : β ≠ 0) (hU : U ^ 2 ∈ L) (hV : V ^ 2 ∈ L)
    (e : m - 1 = (U - 1) ^ 2 / α + (V - 1) ^ 2 / β) (hN : U / α + V / β ≠ 0) : U ∈ L ∧ V ∈ L := by
  have h1 : U / α + V / β ∈ L := by
    have : U / α + V / β = (U ^ 2 / α + V ^ 2 / β + 1 / α + 1 / β + 1 - m) / 2 := by
      have : m = 1 + ((U - 1) ^ 2 / α + (V - 1) ^ 2 / β) := by linarith
      rw [this]; ring
    rw [this]
    exact L.div_mem (L.sub_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.div_mem hU hα) (L.div_mem hV hβ)) (L.div_mem L.one_mem hα))
      (L.div_mem L.one_mem hβ)) L.one_mem) hm) two_mem
  have h2 : U / α - V / β ∈ L := by
    have : U / α - V / β = (U ^ 2 / α ^ 2 - V ^ 2 / β ^ 2) / (U / α + V / β) := by
      rw [eq_div_iff hN]; ring
    rw [this]
    exact L.div_mem (L.sub_mem (L.div_mem hU (L.pow_mem hα 2)) (L.div_mem hV (L.pow_mem hβ 2))) h1
  constructor
  · have : U = α * ((U / α + V / β) + (U / α - V / β)) / 2 := by field_simp; ring
    rw [this]; exact L.div_mem (L.mul_mem hα (L.add_mem h1 h2)) two_mem
  · have : V = β * ((U / α + V / β) - (U / α - V / β)) / 2 := by field_simp; ring
    rw [this]; exact L.div_mem (L.mul_mem hβ (L.sub_mem h1 h2)) two_mem

/-- Two blockers of one axis: the two linear equations. -/
theorem solve_two {U U' V W : ℝ} (h1 : U * V ∈ L) (h2 : U' * V ∈ L) (h3 : (1 - U) * W ∈ L) (h4 : (1 - U') * W ∈ L) (hV : V ≠ 0) (hW : W ≠ 0)
    (hU : U' ≠ 0) (hU' : 1 - U' ≠ 0) (ne : U ≠ U') : U' ∈ L := by
  have r1 : U / U' ∈ L := by rw [← mul_div_mul_right U U' hV]; exact L.div_mem h1 h2
  have r2 : (1 - U) / (1 - U') ∈ L := by rw [← mul_div_mul_right _ _ hW]; exact L.div_mem h3 h4
  have d : (1 - U) / (1 - U') - U / U' ≠ 0 := by
    intro h
    rw [sub_eq_zero, div_eq_div_iff hU' hU] at h
    exact ne (by linarith)
  have : U' = ((1 - U) / (1 - U') - 1) / ((1 - U) / (1 - U') - U / U') := by
    rw [eq_div_iff d]; field_simp; ring
  rw [this]; exact L.div_mem (L.sub_mem r2 L.one_mem) (L.sub_mem r2 r1)

/-- The product of two slopes from the squared inner product of two unit vectors in one plane. -/
theorem slopes_mem {p q p' q' : ℝ} (h1 : q ^ 2 ∈ L) (h1' : q' ^ 2 ∈ L) (n : p ^ 2 + q ^ 2 = 1) (n' : p' ^ 2 + q' ^ 2 = 1) (h : (p * p' + q * q') ^ 2 ∈ L) (q0 : q ≠ 0)
    (q0' : q' ≠ 0) : (p / q) * (p' / q') ∈ L ∧ (p / q) ^ 2 ∈ L := by
  have hp : p ^ 2 ∈ L := by rw [show p ^ 2 = 1 - q ^ 2 by linarith]; exact L.sub_mem L.one_mem h1
  have hp' : p' ^ 2 ∈ L := by rw [show p' ^ 2 = 1 - q' ^ 2 by linarith]; exact L.sub_mem L.one_mem h1'
  constructor
  · have : (p / q) * (p' / q') = ((p * p' + q * q') ^ 2 - p ^ 2 * p' ^ 2 - q ^ 2 * q' ^ 2) / 2 / (q ^ 2 * q' ^ 2) := by field_simp; ring
    rw [this]
    exact L.div_mem (L.div_mem (L.sub_mem (L.sub_mem h (L.mul_mem hp hp')) (L.mul_mem h1 h1')) two_mem) (L.mul_mem h1 h1')
  · rw [div_pow]; exact L.div_mem hp h1

/-- `z² - a a' y²` from the overlaps with two rays of one plane. -/
theorem diff_mem {a a' y z : ℝ} (h1 : (a * y + z) ^ 2 ∈ L) (h2 : (a' * y + z) ^ 2 ∈ L) (h3 : a * a' ∈ L) (h4 : a ^ 2 ∈ L) (a0 : a ≠ 0) (ne : a ≠ a') :
    z ^ 2 - a * a' * y ^ 2 ∈ L := by
  have d : a * a' - a ^ 2 ≠ 0 := by
    rw [show a * a' - a ^ 2 = a * (a' - a) by ring]; exact mul_ne_zero a0 (sub_ne_zero.2 ne.symm)
  have : z ^ 2 - a * a' * y ^ 2 = (a * a' * (a * y + z) ^ 2 - a ^ 2 * (a' * y + z) ^ 2) / (a * a' - a ^ 2) := by rw [eq_div_iff d]; ring
  rw [this]
  exact L.div_mem (L.sub_mem (L.mul_mem h3 h1) (L.mul_mem h4 h2)) (L.sub_mem h3 h4)

/-- The three squares. -/
theorem squares_mem {x y z k l : ℝ} (hk : k ∈ L) (hl : l ∈ L) (k0 : 0 < k) (l0 : 0 < l) (h1 : z ^ 2 - k * y ^ 2 ∈ L) (h2 : z ^ 2 - l * x ^ 2 ∈ L)
    (n : x ^ 2 + y ^ 2 + z ^ 2 = 1) : x ^ 2 ∈ L ∧ y ^ 2 ∈ L ∧ z ^ 2 ∈ L := by
  have d : (1 + 1 / k + 1 / l : ℝ) ≠ 0 := by positivity
  have hz : z ^ 2 ∈ L := by
    have : z ^ 2 = (1 + (z ^ 2 - k * y ^ 2) / k + (z ^ 2 - l * x ^ 2) / l) / (1 + 1 / k + 1 / l) := by
      have e1 : (z ^ 2 - k * y ^ 2) / k = z ^ 2 / k - y ^ 2 := by field_simp
      have e2 : (z ^ 2 - l * x ^ 2) / l = z ^ 2 / l - x ^ 2 := by field_simp
      rw [eq_div_iff d, e1, e2, show z ^ 2 * (1 + 1 / k + 1 / l) = z ^ 2 + z ^ 2 / k + z ^ 2 / l by ring]; linarith
    rw [this]
    exact L.div_mem (L.add_mem (L.add_mem L.one_mem (L.div_mem h1 hk)) (L.div_mem h2 hl))
      (L.add_mem (L.add_mem L.one_mem (L.div_mem L.one_mem hk)) (L.div_mem L.one_mem hl))
  refine ⟨?_, ?_, hz⟩
  · rw [show x ^ 2 = (z ^ 2 - (z ^ 2 - l * x ^ 2)) / l by field_simp; ring]; exact L.div_mem (L.sub_mem hz h2) hl
  · rw [show y ^ 2 = (z ^ 2 - (z ^ 2 - k * y ^ 2)) / k by field_simp; ring]; exact L.div_mem (L.sub_mem hz h1) hk

/-- `U = u₃²` is a root: with `p = U V`, `q = (1-U) W`, `r = (1-V)(1-W)`. -/
theorem root (U V W : ℝ) : (1 - (1 - V) * (1 - W)) * U ^ 2 - (1 + U * V - (1 - U) * W - (1 - V) * (1 - W)) * U + U * V * (1 - (1 - U) * W) = 0 := by ring

/-- **`D` is the discriminant** of `(1-r) U² - (1+p-q-r) U + p (1-q)`, for all numbers. -/
theorem disc_eq (p q r : ℝ) : disc p q r = (1 + p - q - r) ^ 2 - 4 * (1 - r) * (p * (1 - q)) := by unfold disc; ring

/-- **`D` in the coordinates**: a square of a difference of two products. -/
theorem disc_square (U V W : ℝ) : disc (U * V) ((1 - U) * W) ((1 - V) * (1 - W)) = (U * (1 - V) * W - (1 - U) * V * (1 - W)) ^ 2 := by unfold disc; ring

/-- `L(√D)` contains `U`, and lies in every field that contains `L` and `U`. -/
theorem root_field {U V W : ℝ} (hp : U * V ∈ L) (hq : (1 - U) * W ∈ L) (hr : (1 - V) * (1 - W) ∈ L) (r1 : (1 - V) * (1 - W) ≠ 1) :
    U ∈ LinearRelations.rootsField L {disc (U * V) ((1 - U) * W) ((1 - V) * (1 - W))} ∧
    ∀ K : Subfield ℝ, L ≤ K → U ∈ K → LinearRelations.rootsField L {disc (U * V) ((1 - U) * W) ((1 - V) * (1 - W))} ≤ K := by
  set p := U * V with hp'
  set q := (1 - U) * W with hq'
  set r := (1 - V) * (1 - W) with hr'
  have e : disc p q r = (2 * (1 - r) * U - (1 + p - q - r)) ^ 2 := by
    rw [disc_eq]; have := root U V W; rw [← hp', ← hq', ← hr'] at this; linear_combination (-4 * (1 - r)) * this
  have s : √(disc p q r) = |2 * (1 - r) * U - (1 + p - q - r)| := by rw [e, Real.sqrt_sq_eq_abs]
  have hc : 1 + p - q - r ∈ L := L.sub_mem (L.sub_mem (L.add_mem L.one_mem hp) hq) hr
  have ha : 2 * (1 - r) ∈ L := L.mul_mem two_mem (L.sub_mem L.one_mem hr)
  have a0 : 2 * (1 - r) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.2 r1.symm)
  have le : L ≤ LinearRelations.rootsField L {disc p q r} := fun z hz => Subfield.subset_closure (Or.inl hz)
  constructor
  · have hs : √(disc p q r) ∈ LinearRelations.rootsField L {disc p q r} := Subfield.subset_closure (Or.inr ⟨_, rfl, rfl⟩)
    have hd : 2 * (1 - r) * U - (1 + p - q - r) ∈ LinearRelations.rootsField L {disc p q r} := by
      rw [s] at hs
      rcases abs_choice (2 * (1 - r) * U - (1 + p - q - r)) with h | h <;> rw [h] at hs
      · exact hs
      · simpa using Subfield.neg_mem _ hs
    have : U = ((2 * (1 - r) * U - (1 + p - q - r)) + (1 + p - q - r)) / (2 * (1 - r)) := by rw [eq_div_iff a0]; ring
    rw [this]; exact Subfield.div_mem _ (Subfield.add_mem _ hd (le hc)) (le ha)
  · intro K hK hU
    refine Subfield.closure_le.2 ?_
    rintro z (hz | ⟨_, rfl, rfl⟩)
    · exact hK hz
    · have : 2 * (1 - r) * U - (1 + p - q - r) ∈ K := K.sub_mem (K.mul_mem (hK ha) hU) (hK hc)
      rw [s]
      show |2 * (1 - r) * U - (1 + p - q - r)| ∈ K
      rcases abs_choice (2 * (1 - r) * U - (1 + p - q - r)) with h | h <;> rw [h]
      · exact this
      · exact K.neg_mem this

/-- `[L(√D) : L]` is 1 or 2 (so it is finite: a value 0 would mean infinite). -/
theorem degree_roots {D : ℝ} (hD : D ∈ L) (h0 : 0 ≤ D) :
    (LinearRelations.rootsField L {D} = L ∧ L.relfinrank (LinearRelations.rootsField L {D}) = 1) ∨ L.relfinrank (LinearRelations.rootsField L {D}) = 2 := by
  by_cases h : √D ∈ L
  · left
    have : LinearRelations.rootsField L {D} = L := by
      refine le_antisymm (Subfield.closure_le.2 ?_) fun r hr => Subfield.subset_closure (Or.inl hr)
      rintro r (hr | ⟨_, rfl, rfl⟩)
      exacts [hr, h]
    exact ⟨this, by rw [this, Subfield.relfinrank_self]⟩
  · right
    rcases h0.eq_or_lt with e | h1
    · exact absurd (by rw [← e, Real.sqrt_zero]; exact L.zero_mem) h
    · exact LinearRelations.degree_rootsField hD h1 h

end IslandField
