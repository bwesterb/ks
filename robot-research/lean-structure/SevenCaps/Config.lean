import SevenCaps.Slots
import CapCircles.Main

/-!
# One base, seen from the pole

`Config X u loc z C`: a base whose three rays have squared heights `X 0 ≥ X 1 ≥ X 2` over the plane orthogonal to the
pole.  Coordinates on all circles of latitude: `u` unwraps the circle; the rays point to the places `z 0 = 0`, `z 1`, `z 2`,
and `z 3` is a full turn.
-/

open MeasureTheory Metric Set Real
open scoped InnerProductSpace
open TriangleRules Exchange ThreeSquares CapCircles

namespace SevenCaps

/-- Circumference of a circle (real number). -/
noncomputable abbrev Per : ℝ := 1048576

instance : Fact ((0 : ℝ) < Per) := ⟨by unfold Per; norm_num⟩

/-- Units of angle to radians. -/
noncomputable def rad (r : ℝ) : ℝ := 2 * π * r / Per

theorem rad_add_per (r : ℝ) : rad (r + Per) = rad r + 2 * π := by unfold rad Per; field_simp
theorem rad_sub (r r' : ℝ) : rad (r - r') = rad r - rad r' := by unfold rad; ring
theorem rad_add (r r' : ℝ) : rad (r + r') = rad r + rad r' := by unfold rad; ring
theorem rad_neg (r : ℝ) : rad (-r) = -rad r := by unfold rad; ring

/-- Scalar product of the place `r` on the circle `(C, S)` with the unit vector of a ray of squared height `x` that
points to the place `z`. -/
noncomputable def scal (C S x r z : ℝ) : ℝ := C * √x + S * (√(1 - x) * Real.cos (rad (r - z)))

/-- A base of three rays, in coordinates.  `gap C S` is the gap of the base on the circle `(C, S)`. -/
structure Config (X : ℕ → ℝ) (u : ℝ → AddCircle Per) (loc : AddCircle Per → ℝ) (z : ℕ → ℝ)
    (gap : ℝ → ℝ → Set (AddCircle Per)) : Prop where
  chart : Chart Per u loc
  z_zero : z 0 = 0
  z_three : z 3 = Per
  step : ∀ k < 3, Per / 4 ≤ z (k + 1) - z k ∧ z (k + 1) - z k ≤ Per / 2
  X_three : X 3 = X 0
  X_nonneg : ∀ k, 0 ≤ X k
  X_lt : ∀ k, X k < 1
  orth : ∀ k < 3, √(X k) * √(X (k + 1)) + √(1 - X k) * √(1 - X (k + 1)) * Real.cos (rad (z (k + 1) - z k)) = 0
  excl : ∀ C S r : ℝ, C ^ 2 + S ^ 2 = 1 → ∀ i j : ℕ, i < j → j ≤ 3 → j ≠ i + 3 → 1 < 2 * scal C S (X i) r (z i) ^ 2 →
    ¬1 < 2 * scal C S (X j) r (z j) ^ 2
  gap_sub : ∀ C S : ℝ, C ^ 2 + S ^ 2 = 1 → ∀ y ∈ gap C S, ∀ k ≤ 3, ¬1 < 2 * scal C S (X k) (loc y) (z k) ^ 2

/-- The place `y` of the circle `(C, S)`. -/
noncomputable def place (e : OrthonormalBasis (Fin 3) ℝ E) (C S : ℝ) (y : AddCircle Per) : E :=
  onCircle e C S (rad ((AddCircle.equivIoc Per 0 y : Ioc (0 : ℝ) (0 + Per)) : ℝ))

theorem place_coe (e : OrthonormalBasis (Fin 3) ℝ E) (C S r : ℝ) :
    place e C S (r : AddCircle Per) = onCircle e C S (rad r) := by
  have h : (((AddCircle.equivIoc Per 0 (r : AddCircle Per) : Ioc (0 : ℝ) (0 + Per)) : ℝ) : AddCircle Per) = r :=
    (AddCircle.equivIoc Per 0).symm_apply_apply _
  have h2 : ((((AddCircle.equivIoc Per 0 (r : AddCircle Per) : Ioc (0 : ℝ) (0 + Per)) : ℝ) - r : ℝ) : AddCircle Per) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff Per).1 h2
  unfold place
  have h3 : rad ((AddCircle.equivIoc Per 0 (r : AddCircle Per) : Ioc (0 : ℝ) (0 + Per)) : ℝ) = rad r + n * (2 * π) := by
    have : ((AddCircle.equivIoc Per 0 (r : AddCircle Per) : Ioc (0 : ℝ) (0 + Per)) : ℝ) = r + n * Per := by
      rw [zsmul_eq_mul] at hn; linarith
    rw [this]; unfold rad Per; field_simp
  rw [h3]
  unfold onCircle
  rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem place_norm (e : OrthonormalBasis (Fin 3) ℝ E) {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) (y : AddCircle Per) :
    ‖place e C S y‖ ^ 2 = 1 := onCircle_norm e h _

/-- A ray in cylindrical coordinates. -/
theorem polar (e : OrthonormalBasis (Fin 3) ℝ E) {b : E} (hb : b ≠ 0) : ∃ σ φ : ℝ, σ ^ 2 = 1 ∧
    ⟪e 0, b⟫_ℝ = σ * ‖b‖ * √(cosSq (e 0) b) ∧
    ⟪e 1, b⟫_ℝ = σ * ‖b‖ * (√(1 - cosSq (e 0) b) * Real.cos (rad φ)) ∧
    ⟪e 2, b⟫_ℝ = σ * ‖b‖ * (√(1 - cosSq (e 0) b) * Real.sin (rad φ)) := by
  have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hsum : ⟪e 0, b⟫_ℝ ^ 2 + (⟪e 1, b⟫_ℝ ^ 2 + ⟪e 2, b⟫_ℝ ^ 2) = ‖b‖ ^ 2 := by
    have := e.sum_sq_norm_inner_right b
    rw [Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs] at this
    linarith
  have e0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have hc2 : cosSq (e 0) b = (⟪e 0, b⟫_ℝ / ‖b‖) ^ 2 := by
    unfold cosSq; rw [e0, div_pow]; ring
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * |⟪e 0, b⟫_ℝ| = ⟪e 0, b⟫_ℝ := by
    rcases le_total 0 ⟪e 0, b⟫_ℝ with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  let w : ℂ := ⟨σ * ⟪e 1, b⟫_ℝ / ‖b‖, σ * ⟪e 2, b⟫_ℝ / ‖b‖⟩
  have hw : ‖w‖ = √(1 - cosSq (e 0) b) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    rw [hc2]
    field_simp
    linear_combination (⟪e 1, b⟫_ℝ ^ 2 + ⟪e 2, b⟫_ℝ ^ 2) * hσ + hsum
  have hr : rad (w.arg * Per / (2 * π)) = w.arg := by
    have := Real.pi_pos
    unfold rad Per; field_simp
  refine ⟨σ, w.arg * Per / (2 * π), hσ, ?_, ?_, ?_⟩
  · rw [hc2, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hn]
    field_simp
    exact hσ0.symm
  · rw [hr, ← hw, Complex.norm_mul_cos_arg]
    change _ = σ * ‖b‖ * (σ * ⟪e 1, b⟫_ℝ / ‖b‖)
    field_simp
    rw [hσ]; ring
  · rw [hr, ← hw, Complex.norm_mul_sin_arg]
    change _ = σ * ‖b‖ * (σ * ⟪e 2, b⟫_ℝ / ‖b‖)
    field_simp
    rw [hσ]; ring

/-- Where the cosine is not positive. -/
theorem quarter {D : ℝ} (h0 : 0 ≤ D) (h1 : D ≤ Per) (h : Real.cos (rad D) ≤ 0) : Per / 4 ≤ D ∧ D ≤ 3 * Per / 4 := by
  have hpi := Real.pi_pos
  constructor
  · by_contra hcon
    push Not at hcon
    have : 0 < Real.cos (rad D) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have : 0 ≤ rad D := by unfold rad Per; positivity
        linarith
      · unfold rad
        rw [div_lt_iff₀ (by unfold Per; norm_num)]
        nlinarith
    linarith
  · by_contra hcon
    push Not at hcon
    have : 0 < Real.cos (rad D - 2 * π) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have : 3 * π / 2 < rad D := by
          unfold rad
          rw [lt_div_iff₀ (by unfold Per; norm_num)]
          nlinarith
        linarith
      · have : rad D ≤ 2 * π := by
          unfold rad
          rw [div_le_iff₀ (by unfold Per; norm_num)]
          nlinarith
        linarith
    rw [Real.cos_sub_two_pi] at this
    linarith

/-- Reduce an angle to `[0, Per)`. -/
theorem reduce (r : ℝ) : ∃ (D : ℝ) (n : ℤ), 0 ≤ D ∧ D < Per ∧ rad r = rad D + n * (2 * π) := by
  have hP : (0 : ℝ) < Per := by unfold Per; norm_num
  refine ⟨Per * Int.fract (r / Per), ⌊r / Per⌋, mul_nonneg hP.le (Int.fract_nonneg _), ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left (Int.fract_lt_one (r / Per)) hP
    linarith
  · have : r = Per * Int.fract (r / Per) + ⌊r / Per⌋ * Per := by
      unfold Int.fract; field_simp; ring
    conv_lhs => rw [this]
    unfold rad Per; field_simp

/-- **Three orthogonal rays in coordinates.** -/
theorem exists_config (e : OrthonormalBasis (Fin 3) ℝ E) {b₀ b₁ b₂ : E} (h₀ : b₀ ≠ 0) (h₁ : b₁ ≠ 0) (h₂ : b₂ ≠ 0)
    (h01 : ⟪b₀, b₁⟫_ℝ = 0) (h12 : ⟪b₁, b₂⟫_ℝ = 0) (h02 : ⟪b₀, b₂⟫_ℝ = 0)
    (hX : ∀ b ∈ ({b₀, b₁, b₂} : Set E), cosSq (e 0) b < 1) {gap : ℝ → ℝ → Set (AddCircle Per)}
    (hgap : ∀ C S, ∀ y ∈ gap C S, ∀ b ∈ ({b₀, b₁, b₂} : Set E), ¬Near (place e C S y) b) :
    ∃ u loc z, Config (fun | 1 => cosSq (e 0) b₁ | 2 => cosSq (e 0) b₂ | _ => cosSq (e 0) b₀) u loc z gap := by
  have x0 := hX b₀ (by simp); have x1 := hX b₁ (by simp); have x2 := hX b₂ (by simp)
  have n0 := norm_pos_iff.2 h₀; have n1 := norm_pos_iff.2 h₁; have n2 := norm_pos_iff.2 h₂
  obtain ⟨σ₀, φ₀, s0, a0, b0, c0⟩ := polar e h₀
  obtain ⟨σ₁, φ₁, s1, a1, b1, c1⟩ := polar e h₁
  obtain ⟨σ₂, φ₂, s2, a2, b2, c2⟩ := polar e h₂
  have ho : ∀ v w : E, ⟪v, w⟫_ℝ = ⟪e 0, v⟫_ℝ * ⟪e 0, w⟫_ℝ + ⟪e 1, v⟫_ℝ * ⟪e 1, w⟫_ℝ + ⟪e 2, v⟫_ℝ * ⟪e 2, w⟫_ℝ := by
    intro v w
    rw [← e.sum_inner_mul_inner v w, Fin.sum_univ_three]
    simp only [real_inner_comm v]
  -- orthogonality in coordinates
  have key : ∀ (b b' : E) (σ σ' φ φ' : ℝ), 0 < ‖b‖ → 0 < ‖b'‖ → σ ^ 2 = 1 → σ' ^ 2 = 1 → ⟪b, b'⟫_ℝ = 0 →
      ⟪e 0, b⟫_ℝ = σ * ‖b‖ * √(cosSq (e 0) b) →
      ⟪e 1, b⟫_ℝ = σ * ‖b‖ * (√(1 - cosSq (e 0) b) * Real.cos (rad φ)) →
      ⟪e 2, b⟫_ℝ = σ * ‖b‖ * (√(1 - cosSq (e 0) b) * Real.sin (rad φ)) →
      ⟪e 0, b'⟫_ℝ = σ' * ‖b'‖ * √(cosSq (e 0) b') →
      ⟪e 1, b'⟫_ℝ = σ' * ‖b'‖ * (√(1 - cosSq (e 0) b') * Real.cos (rad φ')) →
      ⟪e 2, b'⟫_ℝ = σ' * ‖b'‖ * (√(1 - cosSq (e 0) b') * Real.sin (rad φ')) →
      √(cosSq (e 0) b) * √(cosSq (e 0) b') +
        √(1 - cosSq (e 0) b) * √(1 - cosSq (e 0) b') * Real.cos (rad φ' - rad φ) = 0 := by
    intro b b' σ σ' φ φ' hb hb' hs hs' h i1 i2 i3 i4 i5 i6
    rw [ho, i1, i2, i3, i4, i5, i6] at h
    have hne : σ * ‖b‖ * (σ' * ‖b'‖) ≠ 0 := by
      have : σ ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
      have : σ' ≠ 0 := fun h => by rw [h] at hs'; norm_num at hs'
      positivity
    refine mul_left_cancel₀ hne ?_
    rw [Real.cos_sub, mul_zero, ← h]; ring
  have k01 := key b₀ b₁ σ₀ σ₁ φ₀ φ₁ n0 n1 s0 s1 h01 a0 b0 c0 a1 b1 c1
  have k12 := key b₁ b₂ σ₁ σ₂ φ₁ φ₂ n1 n2 s1 s2 h12 a1 b1 c1 a2 b2 c2
  have k02 := key b₀ b₂ σ₀ σ₂ φ₀ φ₂ n0 n2 s0 s2 h02 a0 b0 c0 a2 b2 c2
  obtain ⟨D₁, m₁, d1, d1', e1⟩ := reduce (φ₁ - φ₀)
  obtain ⟨D₂, m₂, d2, d2', e2⟩ := reduce (φ₂ - φ₀)
  rw [rad_sub] at e1 e2
  have np : ∀ {x x' c : ℝ}, x < 1 → x' < 1 → √x * √x' * 1 + √(1 - x) * √(1 - x') * c = 0 → c ≤ 0 := by
    intro x x' c hx hx' h
    have p1 : 0 < √(1 - x) * √(1 - x') :=
      mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
    by_contra hcon
    push Not at hcon
    have := mul_pos p1 hcon
    have : 0 ≤ √x * √x' := by positivity
    linarith
  have cD1 : Real.cos (rad φ₁ - rad φ₀) = Real.cos (rad D₁) := by rw [e1, Real.cos_add_int_mul_two_pi]
  have cD2 : Real.cos (rad φ₂ - rad φ₀) = Real.cos (rad D₂) := by rw [e2, Real.cos_add_int_mul_two_pi]
  have cD12 : Real.cos (rad φ₂ - rad φ₁) = Real.cos (rad (D₂ - D₁)) := by
    rw [show rad φ₂ - rad φ₁ = rad (D₂ - D₁) + (m₂ - m₁ : ℤ) * (2 * π) by
      rw [rad_sub]; push_cast; linarith, Real.cos_add_int_mul_two_pi]
  rw [cD1] at k01; rw [cD2] at k02; rw [cD12] at k12
  have q1 := quarter d1 d1'.le (np x0 x1 (by rw [mul_one]; exact k01))
  have q2 := quarter d2 d2'.le (np x0 x2 (by rw [mul_one]; exact k02))
  have c12 := np x1 x2 (by rw [mul_one]; exact k12)
  -- the rest does not depend on the direction in which the circle is unwrapped
  have build : ∀ (ε : ℝ) (u loc) (z₁ z₂ : ℝ), Chart Per u loc → (∀ r, u r = ((φ₀ + ε * r : ℝ) : AddCircle Per)) →
      (∀ r, Real.cos (rad (φ₀ + ε * r) - rad φ₀) = Real.cos (rad (r - 0))) →
      (∀ r, Real.cos (rad (φ₀ + ε * r) - rad φ₁) = Real.cos (rad (r - z₁))) →
      (∀ r, Real.cos (rad (φ₀ + ε * r) - rad φ₂) = Real.cos (rad (r - z₂))) →
      Real.cos (rad D₁) = Real.cos (rad (z₁ - 0)) → Real.cos (rad (D₂ - D₁)) = Real.cos (rad (z₂ - z₁)) →
      Real.cos (rad D₂) = Real.cos (rad (Per - z₂)) →
      Per / 4 ≤ z₁ → Per / 4 ≤ z₂ - z₁ → Per / 4 ≤ Per - z₂ →
      ∃ u loc z, Config (fun | 1 => cosSq (e 0) b₁ | 2 => cosSq (e 0) b₂ | _ => cosSq (e 0) b₀) u loc z gap := by
    intro ε u loc z₁ z₂ hu hur f0 f1 f2 g1 g2 g3 p1 p2 p3
    let B : ℕ → E := fun | 1 => b₁ | 2 => b₂ | _ => b₀
    let z : ℕ → ℝ := fun | 0 => 0 | 1 => z₁ | 2 => z₂ | _ => Per
    have f3 : ∀ r, Real.cos (rad (r - 0)) = Real.cos (rad (r - Per)) := fun r => by
      rw [← Real.cos_add_two_pi (rad (r - Per)), ← rad_add_per]; congr 2; ring
    -- being near, in coordinates
    have nr : ∀ C S r : ℝ, C ^ 2 + S ^ 2 = 1 → ∀ (b : E) (σ φ ζ : ℝ), 0 < ‖b‖ → σ ^ 2 = 1 →
        ⟪e 0, b⟫_ℝ = σ * ‖b‖ * √(cosSq (e 0) b) →
        ⟪e 1, b⟫_ℝ = σ * ‖b‖ * (√(1 - cosSq (e 0) b) * Real.cos (rad φ)) →
        ⟪e 2, b⟫_ℝ = σ * ‖b‖ * (√(1 - cosSq (e 0) b) * Real.sin (rad φ)) →
        Real.cos (rad (φ₀ + ε * r) - rad φ) = Real.cos (rad (r - ζ)) →
        1 < 2 * scal C S (cosSq (e 0) b) r ζ ^ 2 → Near (place e C S (u r)) b := by
      intro C S r hCS b σ φ ζ hb hs i1 i2 i3 hc h
      unfold Near
      rw [place_norm e hCS, hur, place_coe, onCircle_inner, i1, i2, i3]
      have : C * (σ * ‖b‖ * √(cosSq (e 0) b)) + S * (σ * ‖b‖ * (√(1 - cosSq (e 0) b) * Real.cos (rad φ)) *
          Real.cos (rad (φ₀ + ε * r)) + σ * ‖b‖ * (√(1 - cosSq (e 0) b) * Real.sin (rad φ)) *
          Real.sin (rad (φ₀ + ε * r))) = σ * ‖b‖ * scal C S (cosSq (e 0) b) r ζ := by
        unfold scal; rw [← hc, Real.cos_sub]; ring
      rw [this, mul_pow, mul_pow, hs]
      have := mul_lt_mul_of_pos_left h (pow_pos hb 2)
      linarith
    let Xs : ℕ → ℝ := fun | 1 => cosSq (e 0) b₁ | 2 => cosSq (e 0) b₂ | _ => cosSq (e 0) b₀
    have nr' : ∀ C S r : ℝ, C ^ 2 + S ^ 2 = 1 → ∀ k ≤ 3,
        1 < 2 * scal C S (Xs k) r (z k) ^ 2 →
        Near (place e C S (u r)) (B k) := by
      intro C S r hCS k hk h
      interval_cases k
      · exact nr C S r hCS b₀ σ₀ φ₀ 0 n0 s0 a0 b0 c0 (f0 r) h
      · exact nr C S r hCS b₁ σ₁ φ₁ z₁ n1 s1 a1 b1 c1 (f1 r) h
      · exact nr C S r hCS b₂ σ₂ φ₂ z₂ n2 s2 a2 b2 c2 (f2 r) h
      · exact nr C S r hCS b₀ σ₀ φ₀ Per n0 s0 a0 b0 c0 ((f0 r).trans (f3 r)) h
    have hB : ∀ k, B k ∈ ({b₀, b₁, b₂} : Set E) := fun k => by
      match k with
      | 0 => simp [B]
      | 1 => simp [B]
      | 2 => simp [B]
      | k + 3 => simp [B]
    refine ⟨u, loc, z, hu, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      interval_cases k
      · change _ ≤ z₁ - 0 ∧ z₁ - 0 ≤ _; constructor <;> linarith
      · change _ ≤ z₂ - z₁ ∧ z₂ - z₁ ≤ _; constructor <;> linarith
      · change _ ≤ Per - z₂ ∧ Per - z₂ ≤ _; constructor <;> linarith
    · intro k
      split <;> exact cosSq_nonneg' _ _
    · intro k
      split
      exacts [x1, x2, x0]
    · intro k hk
      interval_cases k
      · change _ + _ * Real.cos (rad (z₁ - 0)) = 0
        rw [← g1]; exact k01
      · change _ + _ * Real.cos (rad (z₂ - z₁)) = 0
        rw [← g2]; exact k12
      · change _ + _ * Real.cos (rad (Per - z₂)) = 0
        rw [← g3]
        change √(cosSq (e 0) b₂) * √(cosSq (e 0) b₀) + √(1 - cosSq (e 0) b₂) * √(1 - cosSq (e 0) b₀) * _ = 0
        rw [← k02]; ring
    · intro C S r hCS i j hij hj hne hi hj'
      have q := near_not_orth (nr' C S r hCS i (by omega) hi) (nr' C S r hCS j hj hj')
      apply q
      have h10 : ⟪b₁, b₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
      have h20 : ⟪b₂, b₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact h02
      interval_cases j
      · omega
      · obtain rfl : i = 0 := by omega
        exact h01
      · interval_cases i
        exacts [h02, h12]
      · interval_cases i
        · omega
        · exact h10
        · exact h20
    · intro C S hCS y hy k hk hn
      have := nr' C S (loc y) hCS k hk hn
      rw [hu.left] at this
      exact hgap C S y hy _ (hB k) this
  rcases le_total D₁ D₂ with hD | hD
  · have q12 := quarter (by linarith) (by linarith) c12
    refine build 1 _ _ D₁ D₂ (chart_pos (φ₀ : AddCircle Per)) (fun r => ?_) (fun r => ?_) (fun r => ?_) (fun r => ?_)
      ?_ rfl ?_ q1.1 q12.1 (by linarith)
    · rw [one_mul, AddCircle.coe_add]
    · congr 1; rw [one_mul, rad_add, rad_sub]; unfold rad; simp
    · rw [show rad (φ₀ + 1 * r) - rad φ₁ = rad (r - D₁) + (-m₁ : ℤ) * (2 * π) by
        rw [one_mul, rad_add, rad_sub]; push_cast; linarith, Real.cos_add_int_mul_two_pi]
    · rw [show rad (φ₀ + 1 * r) - rad φ₂ = rad (r - D₂) + (-m₂ : ℤ) * (2 * π) by
        rw [one_mul, rad_add, rad_sub]; push_cast; linarith, Real.cos_add_int_mul_two_pi]
    · rw [sub_zero]
    · rw [show Per - D₂ = -D₂ + Per by ring, rad_add_per, Real.cos_add_two_pi, rad_neg, Real.cos_neg]
  · have q12 := quarter (D := D₁ - D₂) (by linarith) (by linarith)
      (by rw [show D₁ - D₂ = -(D₂ - D₁) by ring, rad_neg, Real.cos_neg]; exact c12)
    refine build (-1) _ _ (Per - D₁) (Per - D₂) (chart_neg (φ₀ : AddCircle Per)) (fun r => ?_) (fun r => ?_)
      (fun r => ?_) (fun r => ?_) ?_ ?_ ?_ (by linarith) (by linarith) (by linarith)
    · rw [neg_one_mul, ← sub_eq_add_neg, AddCircle.coe_sub]
    · rw [neg_one_mul, ← sub_eq_add_neg, rad_sub, sub_zero, ← Real.cos_neg]; congr 1; ring
    · rw [show rad (φ₀ + -1 * r) - rad φ₁ = -(rad (r - (Per - D₁)) + (m₁ + 1 : ℤ) * (2 * π)) by
        rw [neg_one_mul, ← sub_eq_add_neg, rad_sub, show r - (Per - D₁) = r + D₁ - Per by ring, rad_sub, rad_add]
        have : rad Per = 2 * π := by unfold rad Per; field_simp
        rw [this]; push_cast; linarith, Real.cos_neg, Real.cos_add_int_mul_two_pi]
    · rw [show rad (φ₀ + -1 * r) - rad φ₂ = -(rad (r - (Per - D₂)) + (m₂ + 1 : ℤ) * (2 * π)) by
        rw [neg_one_mul, ← sub_eq_add_neg, rad_sub, show r - (Per - D₂) = r + D₂ - Per by ring, rad_sub, rad_add]
        have : rad Per = 2 * π := by unfold rad Per; field_simp
        rw [this]; push_cast; linarith, Real.cos_neg, Real.cos_add_int_mul_two_pi]
    · rw [show Per - D₁ - 0 = -D₁ + Per by ring, rad_add_per, Real.cos_add_two_pi, rad_neg, Real.cos_neg]
    · rw [show Per - D₂ - (Per - D₁) = -(D₂ - D₁) by ring, rad_neg, Real.cos_neg]
    · rw [show Per - (Per - D₂) = D₂ by ring]

end SevenCaps
