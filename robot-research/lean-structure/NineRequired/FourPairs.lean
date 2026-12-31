import NineRequired.SignSound
import CapCircles.Cover
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Four pairs that span `u` are not all in contact (027b, "Four pair contexts cannot all be in contact")

Every ray is given by a point of the plane at height 1.  A contact between two pairs makes their two lines neighbours; four lines
through a point cannot all be neighbours.  The last step is a product of six signs, so no order of the lines is needed.
-/

open scoped InnerProductSpace
open TriangleRules

namespace NineRequired

/-- The case of positive coordinates: `z = α q + β (-μ p)` lies on the line of `p`. -/
theorem cross_pos {p₁ p₂ q₁ q₂ μ : ℝ} (hp : μ * (p₁ ^ 2 + p₂ ^ 2) = 1) (hpq : p₁ * q₁ + p₂ * q₂ = -1) {z₁ z₂ l α β : ℝ}
    (hl : 0 < l) (hz : l * (z₁ ^ 2 + z₂ ^ 2) = 1) (a1 : -1 ≤ p₁ * z₁ + p₂ * z₂) (b2 : -1 ≤ -l * (q₁ * z₁ + q₂ * z₂))
    (c2 : -1 ≤ -μ * (-l * (p₁ * z₁ + p₂ * z₂))) (hα : 0 < α) (hβ : 0 < β) (e1 : z₁ = α * q₁ + β * (-μ * p₁))
    (e2 : z₂ = α * q₂ + β * (-μ * p₂)) : z₁ * p₂ - z₂ * p₁ = 0 := by
  have n1 : p₁ * z₁ + p₂ * z₂ = -α - β := by rw [e1, e2]; linear_combination α * hpq - β * hp
  have e3 : z₁ ^ 2 + z₂ ^ 2 = α * (q₁ * z₁ + q₂ * z₂) + β * (-μ * (p₁ * z₁ + p₂ * z₂)) := by
    linear_combination z₁ * e1 + z₂ * e2
  have hsq : (z₁ + μ * p₁) ^ 2 + (z₂ + μ * p₂) ^ 2 = (z₁ ^ 2 + z₂ ^ 2) + 2 * μ * (p₁ * z₁ + p₂ * z₂) + μ * (μ * (p₁ ^ 2 + p₂ ^ 2)) := by ring
  rw [hp] at hsq
  clear e1 e2 hpq
  generalize z₁ ^ 2 + z₂ ^ 2 = Z at *
  generalize p₁ * z₁ + p₂ * z₂ = a at *
  generalize q₁ * z₁ + q₂ * z₂ = q at *
  have Zp : 0 < Z := (mul_pos_iff_of_pos_left hl).1 (by rw [hz]; exact one_pos)
  have q1 : q ≤ Z := le_of_mul_le_mul_left (by linarith : l * q ≤ l * Z) hl
  have q2 : -μ * a ≤ Z := le_of_mul_le_mul_left (by linarith : l * (-μ * a) ≤ l * Z) hl
  have r1 := mul_le_mul_of_nonneg_left q1 hα.le
  have r2 := mul_le_mul_of_nonneg_left q2 hβ.le
  have s2 : 1 ≤ α + β := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_right h Zp
    linarith
  have s3 : α + β = 1 := by linarith
  have n2 : a = -1 := by linarith
  subst n2
  have h4 : β * Z ≤ β * μ := by
    have : (α + β) * Z = Z := by rw [s3, one_mul]
    linarith
  have q3 : Z = μ := le_antisymm (le_of_mul_le_mul_left h4 hβ) (by linarith)
  have k : (z₁ + μ * p₁) ^ 2 + (z₂ + μ * p₂) ^ 2 = 0 := by rw [hsq, q3]; ring
  have k1 : z₁ + μ * p₁ = 0 := by
    refine pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm ?_ (sq_nonneg _))
    linarith [sq_nonneg (z₂ + μ * p₂)]
  have k2 : z₂ + μ * p₂ = 0 := by
    refine pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm ?_ (sq_nonneg _))
    linarith [sq_nonneg (z₁ + μ * p₁)]
  linear_combination p₂ * k1 - p₁ * k2

/-- **One contact**: `p` and `q` are in contact, `-μ p` is the partner of `p`; `z` and `-λ z` are partners.  Then `z` is not
strictly inside the angle between `q` and `-μ p`, nor opposite to it.  (027b: a point inside a face has only one supporting line.) -/
theorem cross {p₁ p₂ q₁ q₂ z₁ z₂ μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) (hp : μ * (p₁ ^ 2 + p₂ ^ 2) = 1) (hz : l * (z₁ ^ 2 + z₂ ^ 2) = 1)
    (hpq : p₁ * q₁ + p₂ * q₂ = -1) (a1 : -1 ≤ p₁ * z₁ + p₂ * z₂) (a2 : -1 ≤ -l * (p₁ * z₁ + p₂ * z₂))
    (b1 : -1 ≤ q₁ * z₁ + q₂ * z₂) (b2 : -1 ≤ -l * (q₁ * z₁ + q₂ * z₂)) (c1 : -1 ≤ -μ * (p₁ * z₁ + p₂ * z₂))
    (c2 : -1 ≤ -μ * (-l * (p₁ * z₁ + p₂ * z₂))) :
    (z₁ * (-μ * p₂) - z₂ * (-μ * p₁)) * (q₁ * z₂ - q₂ * z₁) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  set A := z₁ * (-μ * p₂) - z₂ * (-μ * p₁) with hA
  set B := q₁ * z₂ - q₂ * z₁ with hB
  set Δ := q₁ * (-μ * p₂) - q₂ * (-μ * p₁) with hΔ
  have hA' : A = -μ * (z₁ * p₂ - z₂ * p₁) := by rw [hA]; ring
  have A0 : A ≠ 0 := fun h => by rw [h, zero_mul] at hcon; exact lt_irrefl _ hcon
  have D0 : Δ ≠ 0 := by
    intro h
    -- then `q` is the partner of `p`
    have h' : q₁ * p₂ - q₂ * p₁ = 0 := by
      have : -μ * (q₁ * p₂ - q₂ * p₁) = 0 := by rw [← h, hΔ]; ring
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have k1 : q₁ = -μ * p₁ := by linear_combination (-q₁) * hp + μ * p₁ * hpq + μ * p₂ * h'
    have k2 : q₂ = -μ * p₂ := by linear_combination (-q₂) * hp + μ * p₂ * hpq - μ * p₁ * h'
    have : A * B = -(A ^ 2) := by rw [hA, hB, k1, k2]; ring
    nlinarith [sq_nonneg A]
  have e1 : z₁ = A / Δ * q₁ + B / Δ * (-μ * p₁) := by field_simp; rw [hA, hB, hΔ]; ring
  have e2 : z₂ = A / Δ * q₂ + B / Δ * (-μ * p₂) := by field_simp; rw [hA, hB, hΔ]; ring
  have hs : 0 < A / Δ * (B / Δ) := by
    rw [div_mul_div_comm]; exact div_pos hcon (mul_self_pos.2 D0)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact A0 (by rw [hA', cross_pos hp hpq hl hz a1 b2 c2 h1 h2 e1 e2, mul_zero])
  · have hl' : 0 < l⁻¹ := inv_pos.2 hl
    have hll : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
    have := cross_pos hp hpq (z₁ := -l * z₁) (z₂ := -l * z₂) (l := l⁻¹) (α := -l * (A / Δ)) (β := -l * (B / Δ)) hl'
      (by linear_combination hz + l * (z₁ ^ 2 + z₂ ^ 2) * hll) (by linarith)
      (by rw [show -l⁻¹ * (q₁ * (-l * z₁) + q₂ * (-l * z₂)) = (l⁻¹ * l) * (q₁ * z₁ + q₂ * z₂) by ring, hll, one_mul]; exact b1)
      (by rw [show -μ * (-l⁻¹ * (p₁ * (-l * z₁) + p₂ * (-l * z₂))) = (l⁻¹ * l) * (-μ * (p₁ * z₁ + p₂ * z₂)) by ring, hll, one_mul]
          exact c1)
      (by nlinarith) (by nlinarith) (by linear_combination (-l) * e1) (by linear_combination (-l) * e2)
    have h3 : -l * (z₁ * p₂ - z₂ * p₁) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact A0 (by rw [hA', h, mul_zero])

variable {V : Type} {y : V → E} {u : E} {b f : ℕ} {p : ℕ → ℕ → V} {g : Fin f → ℕ → V} {C : ℕ → ℕ → Prop}

/-- In contact, no scalar product between two pairs is negative. -/
theorem SignModel.pair_nonneg (M : SignModel y u b f p g C) {i j : ℕ} (hi : i < b) (hj : j < b) (hij : i ≠ j) (hC : C i j) {s t : ℕ}
    (hs : s < 2) (ht : t < 2) : 0 ≤ ⟪y (p i s), y (p j t)⟫_ℝ := by
  obtain ⟨c, -, h1, -, h2⟩ := M.pair_code hi hj hij
  have hc := h1 hC
  have h3 := h2 s hs t ht
  by_contra hneg
  push Not at hneg
  have h4 : ds y (p i s) (p j t) = 2 := sg_two.2 hneg
  rw [h4] at h3
  have : ∀ c < 4, ∀ s < 2, ∀ t < 2, dig c s t ≠ 2 := by decide
  exact this c hc s hs t ht h3

/-- **Four pairs cannot all be in contact.** -/
theorem no_four (M : SignModel y u 4 f p g C) (hC : ∀ i < 4, ∀ j < 4, i ≠ j → C i j) : False := by
  have hu : u ≠ 0 := by
    rintro rfl
    have := M.p_pos 0 (by norm_num) 0 (by norm_num)
    rw [inner_zero_left] at this; exact lt_irrefl _ this
  obtain ⟨e, he⟩ := CapCircles.exists_frame hu
  have hn := norm_pos_iff.2 hu
  have hue : u = ‖u‖ • e 0 := by rw [he, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have ho : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := orthonormal_iff_ite.1 e.orthonormal
  let H : V → ℝ := fun a => ⟪e 0, y a⟫_ℝ
  let P : V → ℝ := fun a => ⟪e 1, y a⟫_ℝ / H a
  let Q : V → ℝ := fun a => ⟪e 2, y a⟫_ℝ / H a
  have hH : ∀ i < 4, ∀ s < 2, 0 < H (p i s) := by
    intro i hi s hs
    have := M.p_pos i hi s hs
    rw [hue, real_inner_smul_left] at this
    exact pos_of_mul_pos_right this hn.le
  have hin : ∀ i < 4, ∀ s < 2, ∀ j < 4, ∀ t < 2, ⟪y (p i s), y (p j t)⟫_ℝ =
      H (p i s) * H (p j t) * (1 + (P (p i s) * P (p j t) + Q (p i s) * Q (p j t))) := by
    intro i hi s hs j hj t ht
    have h1 := hH i hi s hs; have h2 := hH j hj t ht
    have := e.sum_inner_mul_inner (y (p i s)) (y (p j t))
    rw [Fin.sum_univ_three] at this
    simp only [real_inner_comm (e _) (y (p i s))] at this
    rw [← this]
    simp only [P, Q]
    have h1' : ⟪e 0, y (p i s)⟫_ℝ ≠ 0 := h1.ne'
    have h2' : ⟪e 0, y (p j t)⟫_ℝ ≠ 0 := h2.ne'
    simp only [H]
    field_simp
    ring
  have hz : ∀ i < 4, ∀ s < 2, ∀ j < 4, ∀ t < 2, ⟪y (p i s), y (p j t)⟫_ℝ = 0 → P (p i s) * P (p j t) + Q (p i s) * Q (p j t) = -1 := by
    intro i hi s hs j hj t ht h
    rw [hin i hi s hs j hj t ht] at h
    have h1 := mul_pos (hH i hi s hs) (hH j hj t ht)
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h h1.ne'
    · linarith
  have hnn : ∀ i < 4, ∀ s < 2, ∀ j < 4, ∀ t < 2, i ≠ j → -1 ≤ P (p i s) * P (p j t) + Q (p i s) * Q (p j t) := by
    intro i hi s hs j hj t ht hij
    have h := M.pair_nonneg hi hj hij (hC i hi j hj hij) hs ht
    rw [hin i hi s hs j hj t ht] at h
    have h1 := mul_pos (hH i hi s hs) (hH j hj t ht)
    have := nonneg_of_mul_nonneg_right h h1
    linarith
  -- the partner
  have hmate : ∀ i < 4, ∀ s < 2, ∃ s' < 2, ∃ μ : ℝ, 0 < μ ∧ P (p i s') = -μ * P (p i s) ∧ Q (p i s') = -μ * Q (p i s) ∧
      μ * (P (p i s) ^ 2 + Q (p i s) ^ 2) = 1 ∧ s' ≠ s := by
    intro i hi
    have key : ∀ s < 2, ∀ s' < 2, s ≠ s' → ⟪y (p i s), y (p i s')⟫_ℝ = 0 →
        u = ⟪u, y (p i s)⟫_ℝ • y (p i s) + ⟪u, y (p i s')⟫_ℝ • y (p i s') →
        ∃ μ : ℝ, 0 < μ ∧ P (p i s') = -μ * P (p i s) ∧ Q (p i s') = -μ * Q (p i s) ∧ μ * (P (p i s) ^ 2 + Q (p i s) ^ 2) = 1 := by
      intro s hs s' hs' _ h0 hsp
      have a1 := M.p_pos i hi s hs; have a2 := M.p_pos i hi s' hs'
      have h1 := hH i hi s hs; have h2 := hH i hi s' hs'
      have c : ∀ k : Fin 3, k ≠ 0 → ⟪u, y (p i s)⟫_ℝ * ⟪e k, y (p i s)⟫_ℝ + ⟪u, y (p i s')⟫_ℝ * ⟪e k, y (p i s')⟫_ℝ = 0 := by
        intro k hk
        have h3 : ⟪e k, u⟫_ℝ = 0 := by rw [hue, real_inner_smul_right, ho, ite_eq_right hk, mul_zero]
        rw [hsp, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h3
        exact h3
      have c1 := c 1 (by decide)
      have c2 := c 2 (by decide)
      generalize ⟪u, y (p i s)⟫_ℝ = α at *
      generalize ⟪u, y (p i s')⟫_ℝ = β at *
      have h1' : ⟪e 0, y (p i s)⟫_ℝ ≠ 0 := h1.ne'
      have h2' : ⟪e 0, y (p i s')⟫_ℝ ≠ 0 := h2.ne'
      have e1 : P (p i s') = -(α * H (p i s) / (β * H (p i s'))) * P (p i s) := by
        simp only [P, H]; field_simp; linarith
      have e2 : Q (p i s') = -(α * H (p i s) / (β * H (p i s'))) * Q (p i s) := by
        simp only [Q, H]; field_simp; linarith
      refine ⟨_, div_pos (mul_pos a1 h1) (mul_pos a2 h2), e1, e2, ?_⟩
      have := hz i hi s hs i hi s' hs' h0
      rw [e1, e2] at this
      linear_combination -this
    intro s hs
    have h0 := M.p_orth i hi
    have hsp := M.p_span i hi
    interval_cases s
    · obtain ⟨μ, h1, h2, h3, h4⟩ := key 0 (by norm_num) 1 (by norm_num) (by norm_num) h0 hsp
      exact ⟨1, by norm_num, μ, h1, h2, h3, h4, by norm_num⟩
    · obtain ⟨μ, h1, h2, h3, h4⟩ := key 1 (by norm_num) 0 (by norm_num) (by norm_num) (by rw [real_inner_comm]; exact h0)
        (by rw [add_comm]; exact hsp)
      exact ⟨0, by norm_num, μ, h1, h2, h3, h4, by norm_num⟩
  -- every ray of a pair is a multiple of ray 0
  have hmul : ∀ i < 4, ∀ s < 2, ∃ c : ℝ, c ≠ 0 ∧ P (p i s) = c * P (p i 0) ∧ Q (p i s) = c * Q (p i 0) := by
    intro i hi s hs
    obtain ⟨s', hs', μ, h1, h2, h3, -, h4⟩ := hmate i hi 0 (by norm_num)
    by_cases h : s = 0
    · subst h; exact ⟨1, one_ne_zero, by ring, by ring⟩
    · have : s' = s := by omega
      subst this; exact ⟨-μ, by linarith, h2, h3⟩
  let W : ℕ → ℕ → ℝ := fun i j => P (p i 0) * Q (p j 0) - Q (p i 0) * P (p j 0)
  have W0 : ∀ i < 4, ∀ j < 4, i ≠ j → W i j ≠ 0 := by
    intro i hi j hj hij hW
    obtain ⟨s, hs, t, ht, h⟩ := M.pp_con i hi j hj hij (hC i hi j hj hij)
    have h1 := hz i hi s hs j hj t ht h
    obtain ⟨s', hs', μ, m0, m1, m2, m3, m4⟩ := hmate i hi s hs
    obtain ⟨c, c0, c1, c2⟩ := hmul i hi s hs
    obtain ⟨d, d0, d1, d2⟩ := hmul j hj t ht
    have h2 : P (p i s) * Q (p j t) - Q (p i s) * P (p j t) = 0 := by
      have : P (p i s) * Q (p j t) - Q (p i s) * P (p j t) = c * d * W i j := by rw [c1, c2, d1, d2]; simp only [W]; ring
      rw [this, hW, mul_zero]
    have k1 : P (p j t) = P (p i s') := by
      rw [m1]; linear_combination (-P (p j t)) * m3 + μ * P (p i s) * h1 - μ * Q (p i s) * h2
    have k2 : Q (p j t) = Q (p i s') := by
      rw [m2]; linear_combination (-Q (p j t)) * m3 + μ * Q (p i s) * h1 + μ * P (p i s) * h2
    -- so the two rays are parallel
    have a1 := hH j hj t ht; have a2 := hH i hi s' hs'
    refine M.rays.not_parallel (p i s') (p j t) (fun h => hij (M.p_ne i hi s' hs' j hj t ht h).1) (H (p j t) / H (p i s')) ?_
    refine InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) e.toBasis fun k => ?_
    rw [OrthonormalBasis.coe_toBasis, real_inner_smul_right]
    have a1' : ⟪e 0, y (p j t)⟫_ℝ ≠ 0 := a1.ne'
    have a2' : ⟪e 0, y (p i s')⟫_ℝ ≠ 0 := a2.ne'
    simp only [P, Q, H] at k1 k2 ⊢
    fin_cases k
    · change ⟪e 0, _⟫_ℝ = _ * ⟪e 0, _⟫_ℝ; field_simp
    · change ⟪e 1, _⟫_ℝ = _ * ⟪e 1, _⟫_ℝ; field_simp at k1 ⊢; linarith
    · change ⟪e 2, _⟫_ℝ = _ * ⟪e 2, _⟫_ℝ; field_simp at k2 ⊢; linarith
  -- neighbours
  have adj : ∀ i < 4, ∀ j < 4, ∀ k < 4, ∀ m < 4, i ≠ j → k ≠ i → k ≠ j → m ≠ i → m ≠ j → 0 < (W k i * W j k) * (W m i * W j m) := by
    intro i hi j hj k hk m hm hij hki hkj hmi hmj
    obtain ⟨s, hs, t, ht, h⟩ := M.pp_con i hi j hj hij (hC i hi j hj hij)
    have h1 := hz i hi s hs j hj t ht h
    obtain ⟨s', hs', μ, m0, m1, m2, m3, m4⟩ := hmate i hi s hs
    obtain ⟨c, c0, c1, c2⟩ := hmul i hi s' hs'
    obtain ⟨d, d0, d1, d2⟩ := hmul j hj t ht
    have one : ∀ k < 4, k ≠ i → k ≠ j → c * d * (W k i * W j k) < 0 := by
      intro k hk hki hkj
      obtain ⟨r, hr, l, l0, l1, l2, l3, l4⟩ := hmate k hk 0 (by norm_num)
      have n := fun (i' : ℕ) (hi' : i' < 4) (s : ℕ) (hs : s < 2) (hne : i' ≠ k) => hnn i' hi' s hs k hk 0 (by norm_num) hne
      have n' := fun (i' : ℕ) (hi' : i' < 4) (s : ℕ) (hs : s < 2) (hne : i' ≠ k) => hnn i' hi' s hs k hk r hr hne
      have x1 := n' i hi s hs hki.symm
      have x2 := n' j hj t ht hkj.symm
      have x3 := n i hi s' hs' hki.symm
      have x4 := n' i hi s' hs' hki.symm
      rw [l1, l2] at x1 x2 x4
      rw [m1, m2] at x3 x4
      have := cross m0 l0 m3 l3 h1 (n i hi s hs hki.symm) (by linarith) (n j hj t ht hkj.symm) (by linarith) (by linarith) (by linarith)
      rw [← m1, ← m2, c1, c2, d1, d2] at this
      have e' : c * d * (W k i * W j k) = (P (p k 0) * (c * Q (p i 0)) - Q (p k 0) * (c * P (p i 0))) *
          (d * P (p j 0) * Q (p k 0) - d * Q (p j 0) * P (p k 0)) := by simp only [W]; ring
      refine lt_of_le_of_ne (by rw [e']; exact this) ?_
      exact mul_ne_zero (mul_ne_zero c0 d0) (mul_ne_zero (W0 k hk i hi hki) (W0 j hj k hk hkj.symm))
    have := mul_pos_of_neg_of_neg (one k hk hki hkj) (one m hm hmi hmj)
    have e' : c * d * (W k i * W j k) * (c * d * (W m i * W j m)) = (c * d) ^ 2 * ((W k i * W j k) * (W m i * W j m)) := by ring
    rw [e'] at this
    exact pos_of_mul_pos_right this (sq_nonneg _)
  have t1 := adj 0 (by norm_num) 1 (by norm_num) 2 (by norm_num) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := adj 0 (by norm_num) 2 (by norm_num) 1 (by norm_num) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := adj 0 (by norm_num) 3 (by norm_num) 1 (by norm_num) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have anti : ∀ i j, W j i = -W i j := fun i j => by simp only [W]; ring
  have h := mul_pos (mul_pos t1 t2) t3
  have e' : W 2 0 * W 1 2 * (W 3 0 * W 1 3) * (W 1 0 * W 2 1 * (W 3 0 * W 2 3)) * (W 1 0 * W 3 1 * (W 2 0 * W 3 2)) =
      -(W 2 0 * W 3 0 * W 1 0 * W 1 2 * W 1 3 * W 2 3) ^ 2 := by rw [anti 1 2, anti 1 3, anti 2 3]; ring
  rw [e'] at h
  linarith [sq_nonneg (W 2 0 * W 3 0 * W 1 0 * W 1 2 * W 1 3 * W 2 3)]

end NineRequired
