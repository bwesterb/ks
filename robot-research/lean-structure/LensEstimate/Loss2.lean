import ThirtySixContacts.Loss

/-!
# 057x, section 3: the lost triangles of a mark with one other mark in the same quarter

`ThirtySixContacts.Loss` has the subtraction for a lone mark.  Here a second mark is at the angle `δ` from the first one: on its side the triangle
is cut at the second mark (`γ = δ`), on the other side its height is at most `1 - cos δ`.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace
open TriangleRules (E)

namespace LensEstimate

open ThirtySixContacts (half_facts cone_mean mean L1 L1_sign)
open Polygon (Frame sg)
open StarBases (sh sh_mono sh_nonneg)
open TwoWinners (Lost Win WA)
open PatternRule (dir dir_real)

/-- `h = min(h₁, h₂, H)`; `h₂` is left out if its denominator is not positive. -/
noncomputable def triHG (γ θ φ H : ℝ) : ℝ :=
  let h₁ := (tan (γ / 2) - tan (φ / 2)) * sin γ * sin φ / (sin φ + sin γ * cos φ)
  let h₂ := (1 - sin θ + tan (φ / 2) * cos θ) / (1 - cos θ * cot φ)
  min H (if 0 < 1 - cos θ * cot φ then min h₁ h₂ else h₁)

/-- `M₀`. -/
noncomputable def triMG (γ θ φ H : ℝ) : ℝ :=
  let A := tan (γ / 2)
  let F := tan (φ / 2)
  let h := triHG γ θ φ H
  let z := F + h * cot φ
  2 + (h ^ 2 - 4 * h + A ^ 2 + F ^ 2 + z ^ 2 + A * F + A * z + F * z) / 6

/-- One triangle, `Δ h/(4π M₀^(3/2))`, zero for `γ ≤ φ`. -/
noncomputable def triG (γ θ φ H : ℝ) : ℝ :=
  if φ < γ then (tan (γ / 2) - tan (φ / 2)) * triHG γ θ φ H / (4 * π * √(triMG γ θ φ H) ^ 3) else 0

/-- **The loss at a mark with another mark in the quarter**: `θ` the angle to the mate on the side of the other mark, `δ` the angle to the
other mark, `π/2 - θ` the angle to the other mate, `β` the opposite angle. -/
noncomputable def loss2 (θ δ β : ℝ) : ℝ :=
  triG δ θ β 1 + triG δ θ (π / 2 - β) 1 + triG (π / 2 - θ) (π / 2 - θ) β (1 - cos δ) + triG (π / 2 - θ) (π / 2 - θ) (π / 2 - β) (1 - cos δ)

lemma triHG_facts {γ θ φ H : ℝ} (p0 : 0 < φ) (h : φ < γ) (gt : γ ≤ θ) (h1 : θ < π / 2) (H0 : 0 < H) :
    0 < triHG γ θ φ H ∧ triHG γ θ φ H ≤ H ∧ triHG γ θ φ H ≤ (tan (γ / 2) - (tan (φ / 2) + triHG γ θ φ H * cot φ)) * sin γ ∧
      triHG γ θ φ H ≤ 1 - sin θ + (tan (φ / 2) + triHG γ θ φ H * cot φ) * cos θ := by
  have hπ := pi_pos
  obtain ⟨F0, F1, -, -⟩ := half_facts p0 (by linarith)
  obtain ⟨A0, A1, -, -⟩ := half_facts (p0.trans h) (by linarith)
  have AF : tan (φ / 2) < tan (γ / 2) := tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have sg0 : 0 < sin γ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ct : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have sp : 0 < sin φ := sin_pos_of_pos_of_lt_pi p0 (by linarith)
  have cp : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s1 : sin θ ≤ 1 := sin_le_one θ
  have k0 : 0 < cot φ := by rw [cot_eq_cos_div_sin]; positivity
  set F := tan (φ / 2)
  set A := tan (γ / 2)
  set k := cot φ
  have ek : cos φ = k * sin φ := by simp only [k]; rw [cot_eq_cos_div_sin]; field_simp
  set u := (A - F) * sin γ * sin φ / (sin φ + sin γ * cos φ) with hu
  have eu : u * (1 + sin γ * k) = (A - F) * sin γ := by rw [hu, ek]; field_simp
  have u0 : 0 < u := by have : 0 < A - F := by linarith
                        positivity
  have n0 : 0 < 1 - sin θ + F * cos θ := by have := mul_pos F0 ct; linarith
  have key : ∀ x, 0 < x → x ≤ u → x ≤ (A - (F + x * k)) * sin γ := by
    intro x _ hx
    have := mul_le_mul_of_nonneg_right hx (show 0 ≤ 1 + sin γ * k by positivity)
    rw [eu] at this; nlinarith
  by_cases hd : 0 < 1 - cos θ * k
  · set v := (1 - sin θ + F * cos θ) / (1 - cos θ * k) with hv
    have ev : v * (1 - cos θ * k) = 1 - sin θ + F * cos θ := div_mul_cancel₀ _ hd.ne'
    have e : triHG γ θ φ H = min H (min u v) := by unfold triHG; exact congrArg (min H) (ite_eq_left hd)
    have m0 : 0 < min H (min u v) := lt_min H0 (lt_min u0 (div_pos n0 hd))
    rw [e]
    refine ⟨m0, min_le_left _ _, key _ m0 ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    have := mul_le_mul_of_nonneg_right ((min_le_right H (min u v)).trans (min_le_right u v)) hd.le
    rw [ev] at this; nlinarith
  · have e : triHG γ θ φ H = min H u := by unfold triHG; exact congrArg (min H) (ite_eq_right hd)
    have m0 : 0 < min H u := lt_min H0 u0
    rw [e]
    refine ⟨m0, min_le_left _ _, key _ m0 (min_le_right _ _), ?_⟩
    have := mul_nonneg m0.le (show 0 ≤ cos θ * k - 1 by linarith)
    nlinarith

/-- What holds in the cone over the triangle. -/
def LostG (a b c : E) (γ θ φ H : ℝ) : Set E :=
  {p | 0 < ⟪p, a⟫_ℝ ∧ 0 < ⟪p, b⟫_ℝ ∧ 0 < ⟪p, c⟫_ℝ ∧ ⟪p, a⟫_ℝ < ⟪p, b⟫_ℝ ∧ ⟪p, b⟫_ℝ * cos γ + ⟪p, c⟫_ℝ * sin γ < ⟪p, a⟫_ℝ ∧
    ⟪p, b⟫_ℝ * sin θ - ⟪p, c⟫_ℝ * cos θ < ⟪p, a⟫_ℝ ∧ -(⟪p, b⟫_ℝ * sin θ - ⟪p, c⟫_ℝ * cos θ) < ⟪p, a⟫_ℝ ∧
    ⟪p, b⟫_ℝ < ⟪p, a⟫_ℝ * cos φ + ⟪p, c⟫_ℝ * sin φ ∧ (1 - H) * ⟪p, b⟫_ℝ < ⟪p, a⟫_ℝ ∧ ⟪p, c⟫_ℝ < tan (γ / 2) * ⟪p, b⟫_ℝ}

theorem lost_triG {a b c : E} (Fr : Frame a b c) {γ θ φ H : ℝ} (gt : γ ≤ θ) (h1 : θ < π / 2) (p0 : 0 < φ) (H0 : 0 < H) :
    triG γ θ φ H / 2 ≤ sh (LostG a b c γ θ φ H) := by
  by_cases h : φ < γ
  swap
  · unfold triG; rw [ite_eq_right h, zero_div]; exact sh_nonneg _
  have hπ := pi_pos
  have g1' : γ < π / 2 := by linarith
  obtain ⟨F0, F1, f1, f2⟩ := half_facts p0 (h.trans g1')
  obtain ⟨A0, A1, a1, a2⟩ := half_facts (p0.trans h) g1'
  have AF : tan (φ / 2) < tan (γ / 2) := tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  obtain ⟨h0, hH, g1, g2⟩ := triHG_facts p0 h gt h1 H0
  have st : 0 < sin γ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have stt : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ct : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have sp : 0 < sin φ := sin_pos_of_pos_of_lt_pi p0 (by linarith)
  have cp : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s1 : sin γ ≤ 1 := sin_le_one γ
  have s1' : sin θ ≤ 1 := sin_le_one θ
  have c1 : cos θ ≤ 1 := cos_le_one θ
  have k0 : 0 < cot φ := by rw [cot_eq_cos_div_sin]; positivity
  have ek : cos φ = cot φ * sin φ := by rw [cot_eq_cos_div_sin]; field_simp
  have eT : triG γ θ φ H = (tan (γ / 2) - tan (φ / 2)) * triHG γ θ φ H / (4 * π * √(triMG γ θ φ H) ^ 3) := by unfold triG; exact ite_eq_left h
  rw [eT]
  set z := tan (φ / 2) + triHG γ θ φ H * cot φ with hz
  have eM : triMG γ θ φ H = 2 + (triHG γ θ φ H ^ 2 - 4 * triHG γ θ φ H + tan (γ / 2) ^ 2 + tan (φ / 2) ^ 2 + z ^ 2 +
    tan (γ / 2) * tan (φ / 2) + tan (γ / 2) * z + tan (φ / 2) * z) / 6 := rfl
  rw [eM]
  -- the side `γ` of the triangle lies below the mate at `θ`: `sin θ - A cos θ ≤ 1` and more
  have a3 : 0 ≤ 1 - sin θ + tan (γ / 2) * cos θ := by have := mul_pos A0 ct; linarith
  set t := triHG γ θ φ H
  set F := tan (φ / 2)
  set A := tan (γ / 2)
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have i3 := mul_nonneg k1.le a3
    have i2 := mul_nonneg k2.le (sub_nonneg.2 g2)
    linear_combination i1 + i2 + i3
  · rw [e0, e1, e2]
    have i1 := mul_pos k0' (show 0 < 1 + sin θ - F * cos θ by have := mul_le_mul F1.le c1 ct.le zero_le_one; linarith)
    have i3 := mul_pos k1 (show 0 < 1 + sin θ - A * cos θ by have := mul_le_mul A1.le c1 ct.le zero_le_one; linarith)
    have w1 : z * cos θ ≤ A - t := (mul_le_of_le_one_right z0.le c1).trans (by linarith)
    have i2 := mul_nonneg k2.le (show 0 ≤ 1 - t + sin θ - z * cos θ by linarith)
    linear_combination i1 + i2 + i3
  · rw [e0, e1, e2]
    have i1 := mul_pos k1 (mul_pos (sub_pos.2 AF) sp)
    have w : l₂ * ((1 - t) * cos φ + z * sin φ - 1) = 0 := by
      rw [show (1 - t) * cos φ + z * sin φ - 1 = (cos φ + F * sin φ - 1) + t * (cot φ * sin φ - cos φ) by rw [hz]; ring, f1, ← ek]; ring
    linear_combination i1 - w - (l₀ + l₁) * f1
  · rw [e0, e1]
    have i1 := mul_pos k0' H0; have i2 := mul_pos k1 H0; have i3 := mul_nonneg k2.le (sub_nonneg.2 hH)
    linear_combination i1 + i2 + i3
  · rw [e1, e2]
    have i1 := mul_pos k0' (sub_pos.2 AF); have i2 := mul_pos k2 zA
    linear_combination i1 + i2

/-- `a` beats its mates and the second mark (at the angle `δ` from `b`), `b` beats `a` and does not win its base. -/
def Two (a b c : E) (θ φ δ : ℝ) : Set E := L1 a b c θ φ ∩ {p | (⟪p, b⟫_ℝ * cos δ + ⟪p, c⟫_ℝ * sin δ) ^ 2 < ⟪p, a⟫_ℝ ^ 2}

lemma sgn_sq (i : Bool) (x : ℝ) : (sg i * x) ^ 2 = x ^ 2 := by cases i <;> simp [sg]

/-- **The eight octants.** -/
theorem two_ge {a b c : E} (F : Frame a b c) {d e δ : ℝ} (hd : |d| < π / 4) (he : |e| < π / 4) (d0 : 0 < δ) (d1 : δ ≤ π / 4 + d) :
    triG δ (π / 4 + d) (π / 4 + e) 1 + triG δ (π / 4 + d) (π / 4 - e) 1 + triG (π / 4 - d) (π / 4 - d) (π / 4 + e) (1 - cos δ) +
      triG (π / 4 - d) (π / 4 - d) (π / 4 - e) (1 - cos δ) ≤ dir.real (Two a b c (π / 4 + d) (π / 4 + e) δ) := by
  have hπ := pi_pos
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  obtain ⟨he1, he2⟩ := abs_lt.1 he
  have cδ : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sδ : 0 < sin δ := sin_pos_of_pos_of_lt_pi d0 (by linarith)
  have cδ1 : cos δ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : δ ≤ π) d0
    rwa [cos_zero] at this
  let D : Bool × Bool × Bool → ℝ := fun q => sg q.2.1 * sg q.2.2 * d
  let G : Bool × Bool × Bool → ℝ := fun q => sg q.1 * sg q.2.2 * e
  let Γ : Bool × Bool × Bool → ℝ := fun q => if q.2.1 = q.2.2 then δ else π / 4 + D q
  let H : Bool × Bool × Bool → ℝ := fun q => if q.2.1 = q.2.2 then 1 else 1 - cos δ
  have ab : ∀ (i j : Bool) (d : ℝ), |sg i * sg j * d| = |d| := by
    intro i j d; cases i <;> cases j <;> simp [sg]
  have hD : ∀ q, |D q| < π / 4 := fun q => by simp only [D, ab]; exact hd
  have hG : ∀ q, |G q| < π / 4 := fun q => by simp only [G, ab]; exact he
  have hDs : ∀ q, q.2.1 = q.2.2 → D q = d := fun q h => by
    simp only [D, h]; cases q.2.2 <;> simp [sg]
  have hDo : ∀ q, q.2.1 ≠ q.2.2 → D q = -d := fun q h => by
    simp only [D]; revert h; cases q.2.1 <;> cases q.2.2 <;> simp [sg]
  have hΓ : ∀ q, Γ q ≤ π / 4 + D q := fun q => by
    simp only [Γ]; split_ifs with h
    · rw [hDs q h]; exact d1
    · exact le_rfl
  have hH : ∀ q, 0 < H q := fun q => by simp only [H]; split_ifs <;> linarith
  have hΓ0 : ∀ q, 0 < Γ q := fun q => by simp only [Γ]; split_ifs <;> linarith [(abs_lt.1 (hD q)).1]
  let Q : Bool × Bool × Bool → Set E := fun q => LostG (sg q.1 • a) (sg q.2.1 • b) (sg q.2.2 • c) (Γ q) (π / 4 + D q) (π / 4 + G q) (H q)
  have mQ : ∀ q, MeasurableSet (Q q) := fun q => by
    simp only [Q, LostG]
    simp only [ofPred_and]
    repeat' refine MeasurableSet.inter ?_ ?_
    all_goals exact measurableSet_lt (by fun_prop) (by fun_prop)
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
  have sub : (⋃ q ∈ (Finset.univ : Finset (Bool × Bool × Bool)), Q q) ⊆ Two a b c (π / 4 + d) (π / 4 + e) δ := by
    refine iUnion₂_subset fun q _ p hp => ?_
    have hq := abs_lt.1 (hD q)
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hp
    -- the first mate
    have first : ⟪p, sg q.2.1 • b⟫_ℝ * cos (π / 4 + D q) + ⟪p, sg q.2.2 • c⟫_ℝ * sin (π / 4 + D q) < ⟪p, sg q.1 • a⟫_ℝ := by
      have g0 := hΓ0 q; have g1 := hΓ q
      generalize Γ q = γ at *
      have θ1 : π / 4 + D q < π / 2 := by linarith
      generalize π / 4 + D q = θ at *
      obtain ⟨A0, A1, a1, -⟩ := half_facts g0 (by linarith)
      have cg : 0 < cos (γ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have le1 : cos θ + tan (γ / 2) * sin θ ≤ 1 := by
        have : cos θ + tan (γ / 2) * sin θ = cos (θ - γ / 2) / cos (γ / 2) := by rw [tan_eq_sin_div_cos, cos_sub]; field_simp
        rw [this, div_le_one cg]
        exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      have ss : sin γ ≤ sin θ := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) g1
      have i1 := mul_nonneg (sub_nonneg.2 p10.le) (sub_nonneg.2 ss)
      have i2 := mul_nonneg p2.le (sub_nonneg.2 (le1.trans_eq a1.symm))
      linear_combination p5 + i1 + i2
    have lost : p ∈ Lost (sg q.1 • a) (sg q.2.1 • b) (sg q.2.2 • c) (π / 4 + D q) (π / 4 + G q) := ⟨p1, p2, p3, p4, first, p6, by linarith [p7], p8⟩
    constructor
    · rw [← L1_sign a b c d e q.1 q.2.1 q.2.2]
      exact TwoWinners.lost_sub (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
        (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) lost
    · show (⟪p, b⟫_ℝ * cos δ + ⟪p, c⟫_ℝ * sin δ) ^ 2 < ⟪p, a⟫_ℝ ^ 2
      rw [← sgn_sq q.1 ⟪p, a⟫_ℝ, ← sgn_sq q.2.1 (⟪p, b⟫_ℝ * cos δ + ⟪p, c⟫_ℝ * sin δ)]
      simp only [inner_smul_right] at p1 p2 p3 p5 p9 p10
      by_cases h : q.2.1 = q.2.2
      · have e1 : Γ q = δ := ite_eq_left h
        rw [e1, ← h] at p5; rw [← h] at p3
        refine pow_lt_pow_left₀ ?_ ?_ two_ne_zero
        · linear_combination p5
        · have := mul_pos p2 cδ; have := mul_pos p3 sδ; linarith
      · have e1 : H q = 1 - cos δ := ite_eq_right h
        have e2 : Γ q = π / 4 - d := by simp only [Γ]; rw [ite_eq_right h, hDo q h]; ring
        have e3 : sg q.2.1 * ⟪p, c⟫_ℝ = -(sg q.2.2 * ⟪p, c⟫_ℝ) := by
          revert h; cases q.2.1 <;> cases q.2.2 <;> simp [sg]
        rw [e1] at p9; rw [e2] at p10
        obtain ⟨A0, A1, -, a2⟩ := half_facts (θ := π / 4 - d) (by linarith) (by linarith)
        have c2 : 0 < cos (π / 4 - d) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have As : tan ((π / 4 - d) / 2) ≤ cos δ := by
          have : sin (π / 4 - d) ≤ cos δ := by
            rw [← sin_pi_div_two_sub]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
          have := mul_pos A0 c2; linarith
        have w1 : sg q.2.2 * ⟪p, c⟫_ℝ * sin δ ≤ cos δ * (sg q.2.1 * ⟪p, b⟫_ℝ) := by
          have i1 := mul_le_mul_of_nonneg_left (sin_le_one δ) p3.le
          have i2 := mul_le_mul_of_nonneg_right As p2.le
          linarith
        have w2 := mul_pos p3 sδ
        have w3 := mul_pos cδ p2
        have w4 : sg q.2.1 * (⟪p, b⟫_ℝ * cos δ + ⟪p, c⟫_ℝ * sin δ) = cos δ * (sg q.2.1 * ⟪p, b⟫_ℝ) - sg q.2.2 * ⟪p, c⟫_ℝ * sin δ := by
          linear_combination sin δ * e3
        rw [w4]
        refine sq_lt_sq' ?_ ?_ <;> linarith
  refine le_trans ?_ (measureReal_mono sub)
  rw [measureReal_biUnion_finset dis fun q _ => mQ q]
  refine le_trans ?_ (Finset.sum_le_sum fun q _ => (dir_real (Q q)).symm ▸
    lost_triG (TwoWinners.frame_sign F _ _ _) (hΓ q) (by linarith [(abs_lt.1 (hD q)).2]) (by linarith [(abs_lt.1 (hG q)).1]) (hH q))
  simp only [D, G, Γ, H, Fintype.sum_prod_type, Fintype.sum_bool, sg, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    one_mul, mul_one, neg_mul, mul_neg, neg_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  linarith

end LensEstimate
