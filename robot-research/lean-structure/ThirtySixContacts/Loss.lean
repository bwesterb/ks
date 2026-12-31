import ThirtySixContacts.Statement
import ThirtySixContacts.Cone
import TwoWinners.Angular

/-! # The triangle subtraction of 044 for one end of a contact -/

open MeasureTheory Set Real
open scoped InnerProductSpace
open TriangleRules (E)

namespace ThirtySixContacts

open Polygon (Frame sg)
open StarBases (sh sh_mono sh_nonneg)
open TwoWinners (Lost Win WA cf)
open PatternRule (dir dir_real)

/-! ### Half angles -/

lemma half_facts {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    0 < tan (θ / 2) ∧ tan (θ / 2) < 1 ∧ cos θ + tan (θ / 2) * sin θ = 1 ∧ sin θ - tan (θ / 2) * cos θ = tan (θ / 2) := by
  have hπ := pi_pos
  have c0 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by rw [← cos_two_mul_eq_one_sub]; ring_nf
  have e2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; ring_nf
  have sq := sin_sq_add_cos_sq (θ / 2)
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_, ?_, ?_⟩
  · rw [← tan_pi_div_four]
    exact tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  · rw [tan_eq_sin_div_cos, e1, e2]; field_simp; ring
  · rw [tan_eq_sin_div_cos, e1, e2]; field_simp; linear_combination (2 * sin (θ / 2)) * sq

/-- The height of the triangle: positive, and the corner `(F + h cot φ, h)` satisfies the two inequalities of the mates of `a`. -/
lemma triH_facts {θ φ : ℝ} (p0 : 0 < φ) (h : φ < θ) (h1 : θ < π / 2) :
    0 < triH θ φ ∧ triH θ φ ≤ (tan (θ / 2) - (tan (φ / 2) + triH θ φ * cot φ)) * sin θ ∧
      triH θ φ ≤ 1 - sin θ + (tan (φ / 2) + triH θ φ * cot φ) * cos θ := by
  have hπ := pi_pos
  obtain ⟨F0, F1, -, -⟩ := half_facts p0 (h.trans h1)
  obtain ⟨A0, A1, -, -⟩ := half_facts (p0.trans h) h1
  have AF : tan (φ / 2) < tan (θ / 2) := tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have st : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ct : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have sp : 0 < sin φ := sin_pos_of_pos_of_lt_pi p0 (by linarith)
  have cp : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s1 : sin θ ≤ 1 := sin_le_one θ
  have k0 : 0 < cot φ := by rw [cot_eq_cos_div_sin]; positivity
  set F := tan (φ / 2)
  set A := tan (θ / 2)
  set k := cot φ
  have ek : cos φ = k * sin φ := by simp only [k]; rw [cot_eq_cos_div_sin]; field_simp
  set u := (A - F) * sin θ * sin φ / (sin φ + sin θ * cos φ) with hu
  have eu : u * (1 + sin θ * k) = (A - F) * sin θ := by
    rw [hu, ek]; field_simp
  have u0 : 0 < u := by have : 0 < A - F := by linarith
                        positivity
  have n0 : 0 < 1 - sin θ + F * cos θ := by have := mul_pos F0 ct; linarith
  have key : ∀ x, 0 < x → x ≤ u → x ≤ (A - (F + x * k)) * sin θ := by
    intro x _ hx
    have := mul_le_mul_of_nonneg_right hx (show 0 ≤ 1 + sin θ * k by positivity)
    rw [eu] at this; nlinarith
  by_cases hd : 0 < 1 - cos θ * k
  · set v := (1 - sin θ + F * cos θ) / (1 - cos θ * k) with hv
    have ev : v * (1 - cos θ * k) = 1 - sin θ + F * cos θ := div_mul_cancel₀ _ hd.ne'
    have e : triH θ φ = min u v := by unfold triH; exact ite_eq_left hd
    have m0 : 0 < min u v := lt_min u0 (div_pos n0 hd)
    rw [e]
    refine ⟨m0, key _ m0 (min_le_left _ _), ?_⟩
    have := mul_le_mul_of_nonneg_right (min_le_right u v) hd.le
    rw [ev] at this; nlinarith
  · have e : triH θ φ = u := by unfold triH; exact ite_eq_right hd
    rw [e]
    refine ⟨u0, key _ u0 le_rfl, ?_⟩
    have := mul_nonneg u0.le (show 0 ≤ cos θ * k - 1 by linarith)
    nlinarith

/-- **One octant**: half of the summand. -/
theorem lost_tri {a b c : E} (Fr : Frame a b c) {θ φ : ℝ} (t0 : 0 < θ) (h1 : θ < π / 2) (p0 : 0 < φ) :
    tri θ φ / 2 ≤ sh (Lost a b c θ φ) := by
  by_cases h : φ < θ
  swap
  · unfold tri; rw [ite_eq_right h, zero_div]; exact sh_nonneg _
  have hπ := pi_pos
  obtain ⟨F0, F1, f1, f2⟩ := half_facts p0 (h.trans h1)
  obtain ⟨A0, A1, a1, a2⟩ := half_facts (p0.trans h) h1
  have AF : tan (φ / 2) < tan (θ / 2) := tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  obtain ⟨h0, g1, g2⟩ := triH_facts p0 h h1
  have st : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ct : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have sp : 0 < sin φ := sin_pos_of_pos_of_lt_pi p0 (by linarith)
  have cp : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s1 : sin θ ≤ 1 := sin_le_one θ
  have c1 : cos θ ≤ 1 := cos_le_one θ
  have k0 : 0 < cot φ := by rw [cot_eq_cos_div_sin]; positivity
  have ek : cos φ = cot φ * sin φ := by rw [cot_eq_cos_div_sin]; field_simp
  have eT : tri θ φ = (tan (θ / 2) - tan (φ / 2)) * triH θ φ / (4 * π * √(triM θ φ) ^ 3) := by unfold tri; exact ite_eq_left h
  rw [eT]
  set z := tan (φ / 2) + triH θ φ * cot φ with hz
  have eM : triM θ φ = 2 + (triH θ φ ^ 2 - 4 * triH θ φ + tan (θ / 2) ^ 2 + tan (φ / 2) ^ 2 + z ^ 2 +
    tan (θ / 2) * tan (φ / 2) + tan (θ / 2) * z + tan (φ / 2) * z) / 6 := rfl
  rw [eM]
  set t := triH θ φ
  set F := tan (φ / 2)
  set A := tan (θ / 2)
  have z0 : 0 < z := by positivity
  have zA : 0 < A - z := by
    by_contra hn
    have := mul_nonneg (show 0 ≤ z - A by linarith) st.le
    nlinarith
  have t1 : t ≤ A - z := g1.trans (mul_le_of_le_one_right zA.le s1)
  let V : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 1, F], ![1, 1, A], ![1 - t, 1, z]]
  have dV : |V.det| = (A - F) * t := by
    have e : V.det = -((A - F) * t) := by
      have e : V.det = 1 * 1 * z - 1 * A * 1 - 1 * 1 * z + 1 * A * (1 - t) + F * 1 * 1 - F * 1 * (1 - t) := Matrix.det_fin_three V
      rw [e]; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) h0.le)]
  have mV : mean V = 2 + (t ^ 2 - 4 * t + A ^ 2 + F ^ 2 + z ^ 2 + A * F + A * z + F * z) / 6 := by
    unfold mean; rw [Fin.sum_univ_three]
    change ((1:ℝ) ^ 2 + 1 ^ 2 + (1 - t) ^ 2 + 1 * 1 + 1 * (1 - t) + 1 * (1 - t) + ((1:ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 * 1 + 1 * 1 + 1 * 1) +
      (F ^ 2 + A ^ 2 + z ^ 2 + F * A + F * z + A * z)) / 6 = _
    ring
  have key := cone_mean Fr V
  rw [dV, mV] at key
  refine le_trans (le_of_eq ?_) (key.trans (sh_mono ?_))
  · rw [div_div]; congr 1; ring
  rintro p ⟨l, l0, hl⟩
  have e0 := hl 0; have e1 := hl 1; have e2 := hl 2
  rw [Fin.sum_univ_three] at e0 e1 e2
  change ⟪p, a⟫_ℝ = l 0 * 1 + l 1 * 1 + l 2 * (1 - t) at e0
  change ⟪p, b⟫_ℝ = l 0 * 1 + l 1 * 1 + l 2 * 1 at e1
  change ⟪p, c⟫_ℝ = l 0 * F + l 1 * A + l 2 * z at e2
  have k0' := l0 0; have k1 := l0 1; have k2 := l0 2
  generalize l 0 = l₀ at *
  generalize l 1 = l₁ at *
  generalize l 2 = l₂ at *
  have x2 : 0 < 1 - t := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]; positivity
  · rw [e1]; positivity
  · rw [e2]; positivity
  · rw [e0, e1]; have := mul_pos k2 h0; linarith
  · rw [e0, e1, e2]
    have i1 := mul_pos k0' (mul_pos (sub_pos.2 AF) st)
    have i2 := mul_nonneg k2.le (sub_nonneg.2 g1)
    linear_combination i1 + i2 + (l₀ + l₁ + l₂) * a1
  · rw [e0, e1, e2]
    have i1 := mul_pos k0' (show 0 < 1 - sin θ + F * cos θ by have := mul_pos F0 ct; linarith)
    have i3 := mul_pos k1 (show 0 < 1 - A by linarith)
    have i2 := mul_nonneg k2.le (sub_nonneg.2 g2)
    linear_combination i1 + i2 + i3 + l₁ * a2
  · rw [e0, e1, e2]
    have i1 := mul_pos k0' (show 0 < 1 + sin θ - F * cos θ by have := mul_le_mul F1.le c1 ct.le zero_le_one; linarith)
    have i3 := mul_pos k1 (show 0 < 1 + A by linarith)
    have w1 : z * cos θ ≤ A - t := (mul_le_of_le_one_right z0.le c1).trans (by linarith)
    have i2 := mul_nonneg k2.le (show 0 ≤ 1 - t + sin θ - z * cos θ by linarith)
    linear_combination i1 + i2 + i3 - l₁ * a2
  · rw [e0, e1, e2]
    have i1 := mul_pos k1 (mul_pos (sub_pos.2 AF) sp)
    have w : l₂ * ((1 - t) * cos φ + z * sin φ - 1) = 0 := by
      rw [show (1 - t) * cos φ + z * sin φ - 1 = (cos φ + F * sin φ - 1) + t * (cot φ * sin φ - cos φ) by rw [hz]; ring, f1, ← ek]; ring
    linear_combination i1 - w - (l₀ + l₁) * f1

/-! ### The eight octants -/

/-- `a` beats its mates, `b` beats `a`, `b` does not beat its mates. -/
def L1 (a b c : E) (θ φ : ℝ) : Set E := {p | ⟪p, a⟫_ℝ ^ 2 < ⟪p, b⟫_ℝ ^ 2 ∧ p ∈ WA a b c θ ∧ p ∉ WA b a c φ}

lemma L1_sign (a b c : E) (d e : ℝ) (i j k : Bool) :
    L1 (sg i • a) (sg j • b) (sg k • c) (π / 4 + sg j * sg k * d) (π / 4 + sg i * sg k * e) = L1 a b c (π / 4 + d) (π / 4 + e) := by
  have si : ∀ (i : Bool) (x : ℝ), (sg i * x) ^ 2 = x ^ 2 := by intro i x; cases i <;> simp [sg]
  unfold L1
  rw [TwoWinners.WA_sign, TwoWinners.WA_sign]
  simp only [inner_smul_right, si]

/-- The four kinds of octants together. -/
theorem L1_ge {a b c : E} (F : Frame a b c) {d e : ℝ} (hd : |d| < π / 4) (he : |e| < π / 4) :
    tri (π / 4 + d) (π / 4 + e) + tri (π / 4 - d) (π / 4 + e) + tri (π / 4 + d) (π / 4 - e) + tri (π / 4 - d) (π / 4 - e) ≤
      dir.real (L1 a b c (π / 4 + d) (π / 4 + e)) := by
  let D : Bool × Bool × Bool → ℝ := fun q => sg q.2.1 * sg q.2.2 * d
  let G : Bool × Bool × Bool → ℝ := fun q => sg q.1 * sg q.2.2 * e
  have ab : ∀ (i j : Bool) (d : ℝ), |sg i * sg j * d| = |d| := by
    intro i j d; cases i <;> cases j <;> simp [sg]
  have hD : ∀ q, |D q| < π / 4 := fun q => by simp only [D, ab]; exact hd
  have hG : ∀ q, |G q| < π / 4 := fun q => by simp only [G, ab]; exact he
  let Q : Bool × Bool × Bool → Set E := fun q => Lost (sg q.1 • a) (sg q.2.1 • b) (sg q.2.2 • c) (π / 4 + D q) (π / 4 + G q)
  have pos : ∀ q, ∀ p ∈ Q q, 0 < sg q.1 * ⟪p, a⟫_ℝ ∧ 0 < sg q.2.1 * ⟪p, b⟫_ℝ ∧ 0 < sg q.2.2 * ⟪p, c⟫_ℝ := by
    intro q p h
    have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2.1
    rw [inner_smul_right] at h1 h2 h3; exact ⟨h1, h2, h3⟩
  have uniq : ∀ (i j : Bool) (x : ℝ), 0 < sg i * x → 0 < sg j * x → i = j := by
    intro i j x h1 h2; cases i <;> cases j <;> simp [sg] at h1 h2 ⊢ <;> linarith
  have dis : (↑(Finset.univ : Finset (Bool × Bool × Bool)) : Set (Bool × Bool × Bool)).PairwiseDisjoint Q := by
    intro q _ q' _ hne
    refine disjoint_left.2 fun p h h' => hne ?_
    obtain ⟨h1, h2, h3⟩ := pos q p h
    obtain ⟨k1, k2, k3⟩ := pos q' p h'
    exact Prod.ext (uniq _ _ _ h1 k1) (Prod.ext (uniq _ _ _ h2 k2) (uniq _ _ _ h3 k3))
  have sub : (⋃ q ∈ (Finset.univ : Finset (Bool × Bool × Bool)), Q q) ⊆ L1 a b c (π / 4 + d) (π / 4 + e) := by
    refine iUnion₂_subset fun q _ p hp => ?_
    rw [← L1_sign a b c d e q.1 q.2.1 q.2.2]
    have := abs_lt.1 (hD q)
    exact TwoWinners.lost_sub (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hp
  refine le_trans ?_ (measureReal_mono sub)
  rw [measureReal_biUnion_finset dis fun q _ => TwoWinners.measurable_Lost _ _ _ _ _]
  refine le_trans ?_ (Finset.sum_le_sum fun q _ => (dir_real (Q q)).symm ▸
    lost_tri (TwoWinners.frame_sign F _ _ _) (by linarith [(abs_lt.1 (hD q)).1]) (by linarith [(abs_lt.1 (hD q)).2])
      (by linarith [(abs_lt.1 (hG q)).1]))
  simp only [D, G, Fintype.sum_prod_type, Fintype.sum_bool, sg, ite_true, ite_false, Bool.false_eq_true,
    one_mul, mul_one, neg_mul, mul_neg, neg_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  linarith

/-- `cos² 2α = sin² 2d` means `{α, π/2 - α} = {π/4 + d, π/4 - d}`. -/
lemma fold_angle {α d : ℝ} (h0 : 0 < α) (h1 : α ≤ π / 4) (hd : |d| ≤ π / 4) (h : cos (2 * α) ^ 2 = sin (2 * d) ^ 2) :
    (α = π / 4 - d ∨ α = π / 4 + d) ∧ |d| < π / 4 := by
  have hπ := pi_pos
  have key : α = π / 4 - |d| := by
    have e : sin (2 * d) ^ 2 = cos (2 * (π / 4 - |d|)) ^ 2 := by
      rw [show 2 * (π / 4 - |d|) = π / 2 - 2 * |d| by ring, cos_pi_div_two_sub]
      rcases abs_choice d with h | h <;> rw [h]
      rw [mul_neg, sin_neg, neg_sq]
    rw [e] at h
    have := abs_nonneg d
    have c0 := cos_nonneg_of_mem_Icc (x := 2 * α) ⟨by linarith, by linarith⟩
    have c1 := cos_nonneg_of_mem_Icc (x := 2 * (π / 4 - |d|)) ⟨by linarith, by linarith⟩
    have := injOn_cos (⟨by linarith, by linarith⟩ : 2 * α ∈ Icc 0 π) (⟨by linarith, by linarith⟩ : 2 * (π / 4 - |d|) ∈ Icc 0 π)
      ((pow_left_inj₀ c0 c1 two_ne_zero).1 h)
    linarith
  refine ⟨?_, by linarith⟩
  rcases abs_choice d with h | h <;> rw [h] at key
  · exact Or.inl key
  · right; linarith

/-- **The subtraction of 044 for one end.** -/
theorem triangleLoss : TriangleLoss := by
  intro a m n b m' n' h h' ab α β a0 a1 b0 b1 ha hb
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  obtain ⟨c, F0⟩ := Polygon.exists_third h.na h'.na ab
  have F : Frame a b c := ⟨F0.nb, F0.nc, F0.na, ab, by rw [real_inner_comm]; exact F0.ab,
    by rw [real_inner_comm]; exact F0.ac⟩
  have F' : Frame b a c := ⟨F.nb, F.na, F.nc, ba, F.bc, F.ac⟩
  obtain ⟨d, d1, d2, d3, -⟩ := TwoWinners.normal h F
  obtain ⟨e, e1, e2, e3, -⟩ := TwoWinners.normal h' F'
  rw [d3] at ha; rw [e3] at hb
  obtain ⟨ea, dl⟩ := fold_angle a0 a1 d1 ha
  obtain ⟨eb, el⟩ := fold_angle b0 b1 e1 hb
  refine le_trans (le_trans (le_of_eq ?_) (L1_ge F dl el)) (measureReal_mono ?_)
  · unfold loss
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · rw [show π / 2 - (π / 4 - d) = π / 4 + d by ring, show π / 2 - (π / 4 - e) = π / 4 + e by ring]; ring
    · rw [show π / 2 - (π / 4 - d) = π / 4 + d by ring, show π / 2 - (π / 4 + e) = π / 4 - e by ring]; ring
    · rw [show π / 2 - (π / 4 + d) = π / 4 - d by ring, show π / 2 - (π / 4 - e) = π / 4 + e by ring]; ring
    · rw [show π / 2 - (π / 4 + d) = π / 4 - d by ring, show π / 2 - (π / 4 + e) = π / 4 - e by ring]; ring
  · rintro p ⟨h1, h2, h3⟩
    exact ⟨by rw [d2]; exact h2, h1, by rw [e2]; exact h3⟩

end ThirtySixContacts
