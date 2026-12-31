import QuarticPencil.Statement
import QuarticPencil.Algebra
import FrameCubics.Families

/-!
# Three bases with sum zero through one ray give the whole pencil (P34, section 2)

`special_of_three` (frames) and `special_of_three_bases` (listed bases).  Tools: the sum over a base
through `x` in coordinates (`frameSum_coords`), and the three equations that say that `x` is special
(`Special.three`, `special_of_eqs`).
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics (IsFrame exp3 ip3 onb_self onb_ne Bases)
open QuarticMaximum

namespace QuarticPencil

variable {Q : E → E → E → E → ℝ}

/-! ### Words in two letters, the first letter three times -/

theorem v31a (h : IsQuartic Q) (p q : E) : Q p p q p = Q p p p q := h.swap34 _ _ _ _
theorem v31b (h : IsQuartic Q) (p q : E) : Q p q p p = Q p p p q := by rw [h.swap23, h.swap34]
theorem v31c (h : IsQuartic Q) (p q : E) : Q q p p p = Q p p p q := by rw [h.swap12, v31b h]

/-- The sum over the two turning members of a base, for a turn that is not normalised. -/
theorem pencil_hom (hQ : IsQuartic Q) (a b : E) (c s : ℝ) :
    Q (c • a + s • b) (c • a + s • b) (c • a + s • b) (c • a + s • b)
      + Q (c • b + (-s) • a) (c • b + (-s) • a) (c • b + (-s) • a) (c • b + (-s) • a) =
      3 / 4 * mid Q a b * (c * c + s * s) ^ 2 + 1 / 4 * (turnRe c s * re4 Q a b + turnIm c s * im4 Q a b) := by
  simp only [re4, im4, mid, turnRe, turnIm, hQ.add, hQ.add2, hQ.add3, hQ.add4, hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4,
    v31a hQ a b, v31b hQ a b, v31c hQ a b, hQ.w31a a b, hQ.w31b a b, hQ.w31c a b,
    hQ.w22a a b, hQ.w22b a b, hQ.w22c a b, hQ.w22d a b, hQ.w22e a b]
  ring

/-! ### Scaling -/

theorem term_smul (hQ : IsQuartic Q) {t : ℝ} (ht : t ≠ 0) (a : E) :
    Q (t • a) (t • a) (t • a) (t • a) / ⟪t • a, t • a⟫_ℝ ^ 2 = Q a a a a / ⟪a, a⟫_ℝ ^ 2 := by
  simp only [hQ.smul, hQ.smul2, hQ.smul3, hQ.smul4, inner_smul_left, inner_smul_right, conj_trivial]
  have : t * (t * (t * (t * Q a a a a))) / (t * (t * ⟪a, a⟫_ℝ)) ^ 2 = (t ^ 4 * Q a a a a) / (t ^ 4 * ⟪a, a⟫_ℝ ^ 2) := by
    ring
  rw [this, mul_div_mul_left _ _ (pow_ne_zero 4 ht)]

/-- The sum over a frame does not depend on the lengths of the vectors. -/
theorem frameSum_smul (hQ : IsQuartic Q) {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₃ : t₃ ≠ 0) (a b c : E) :
    frameSum Q (t₁ • a) (t₂ • b) (t₃ • c) = frameSum Q a b c := by
  unfold frameSum
  rw [term_smul hQ h₁, term_smul hQ h₂, term_smul hQ h₃]

theorem frame_smul {a b c : E} {t : ℝ} (ht : t ≠ 0) (h : IsFrame a b c) : IsFrame (t • a) b c :=
  ⟨smul_ne_zero ht h.ne_a, h.ne_b, h.ne_c, by rw [inner_smul_left, h.ab, mul_zero],
    by rw [inner_smul_left, h.ac, mul_zero], h.bc⟩

/-- Being special is a property of the ray. -/
theorem special_smul (hQ : IsQuartic Q) {t : ℝ} (ht : t ≠ 0) {x : E} : Special Q (t • x) ↔ Special Q x := by
  constructor
  · intro h b c f
    have := h b c (frame_smul ht f)
    unfold frameSum at this ⊢
    rwa [term_smul hQ ht] at this
  · intro h b c f
    have f' : IsFrame x b c := by
      have := frame_smul (inv_ne_zero ht) f
      rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
    have := h b c f'
    unfold frameSum at this ⊢
    rwa [term_smul hQ ht]

/-! ### The bases through one ray -/

theorem onb_triple (u : OrthonormalBasis (Fin 3) ℝ E) : IsTriple (u 0) (u 1) (u 2) :=
  ⟨onb_self u 0, onb_self u 1, onb_self u 2, onb_ne u (by decide), onb_ne u (by decide), onb_ne u (by decide)⟩

theorem frame_turn {y p r : E} (h : IsTriple y p r) {c s : ℝ} (n : c * c + s * s ≠ 0) :
    IsFrame y (c • p + s • r) (c • r + (-s) • p) ∧ ⟪c • p + s • r, c • p + s • r⟫_ℝ = c * c + s * s ∧
      ⟪c • r + (-s) • p, c • r + (-s) • p⟫_ℝ = c * c + s * s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h6' : ⟪r, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact h6
  have n1 : ⟪c • p + s • r, c • p + s • r⟫_ℝ = c * c + s * s := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h2, h3, h6, h6', conj_trivial]; ring
  have n2 : ⟪c • r + (-s) • p, c • r + (-s) • p⟫_ℝ = c * c + s * s := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h2, h3, h6, h6', conj_trivial]; ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, n1, n2⟩
  · intro e; rw [e, inner_zero_left] at h1; exact zero_ne_one h1
  · intro e; rw [e, inner_zero_left] at n1; exact n n1.symm
  · intro e; rw [e, inner_zero_left] at n2; exact n n2.symm
  · simp only [inner_add_right, inner_smul_right, h4, h5]; ring
  · simp only [inner_add_right, inner_smul_right, h4, h5]; ring
  · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h2, h3, h6, h6', conj_trivial]; ring

/-- **The sum over a base through `y`** (P34, section 1; P31, section 2): a constant plus the part that
turns four times. -/
theorem frameSum_turn (hQ : IsQuartic Q) {y p r : E} (h : IsTriple y p r) {c s : ℝ} (n : c * c + s * s ≠ 0) :
    frameSum Q y (c • p + s • r) (c • r + (-s) • p) =
      Q y y y y + 3 / 4 * mid Q p r + (turnRe c s * re4 Q p r + turnIm c s * im4 Q p r) / (4 * (c * c + s * s) ^ 2) := by
  obtain ⟨-, n1, n2⟩ := frame_turn h n
  unfold frameSum
  rw [n1, n2, h.1, add_assoc, ← add_div, pencil_hom hQ]
  generalize c * c + s * s = N at n
  field_simp
  ring

/-- **A special ray satisfies three equations**: `Q(m,m,m,m) = 0` and `q(y) + ¾ Q(m,m,m̄,m̄) = 0`. -/
theorem Special.three (hQ : IsQuartic Q) {y p r : E} (h : IsTriple y p r) (sp : Special Q y) :
    re4 Q p r = 0 ∧ im4 Q p r = 0 ∧ Q y y y y + 3 / 4 * mid Q p r = 0 := by
  have t : ∀ c s : ℝ, c * c + s * s ≠ 0 → Q y y y y + 3 / 4 * mid Q p r
      + (turnRe c s * re4 Q p r + turnIm c s * im4 Q p r) / (4 * (c * c + s * s) ^ 2) = 0 := fun c s n => by
    rw [← frameSum_turn hQ h n]; exact sp _ _ (frame_turn h n).1
  have a := t 1 0 (by norm_num)
  have b := t 1 1 (by norm_num)
  have d := t 2 1 (by norm_num)
  norm_num [turnRe, turnIm] at a b d
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Coordinates of a frame whose first member is on the axis `u 0`. -/
theorem coords (u : OrthonormalBasis (Fin 3) ℝ E) {t : ℝ} (ht : t ≠ 0) {y z : E} (f : IsFrame (t • u 0) y z) :
    ∃ c s l : ℝ, c * c + s * s ≠ 0 ∧ l ≠ 0 ∧ y = c • u 1 + s • u 2 ∧ z = l • (c • u 2 + (-s) • u 1) := by
  have y0 : ⟪u 0, y⟫_ℝ = 0 := by
    have := f.ab; rw [inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left (by simpa using ht)
  have z0 : ⟪u 0, z⟫_ℝ = 0 := by
    have := f.ac; rw [inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left (by simpa using ht)
  have ey := exp3 u y
  have ez := exp3 u z
  have o := ip3 u y z
  rw [f.bc, y0, z0] at o
  rw [y0, zero_smul, zero_add] at ey
  rw [z0, zero_smul, zero_add] at ez
  generalize ⟪u 1, y⟫_ℝ = c at ey o
  generalize ⟪u 2, y⟫_ℝ = s at ey o
  generalize ⟪u 1, z⟫_ℝ = c' at ez o
  generalize ⟪u 2, z⟫_ℝ = s' at ez o
  have n : c * c + s * s ≠ 0 := by
    intro e
    have hc : c = 0 := by nlinarith [mul_self_nonneg c, mul_self_nonneg s]
    have hs : s = 0 := by nlinarith [mul_self_nonneg c, mul_self_nonneg s]
    exact f.ne_b (by rw [ey, hc, hs]; simp)
  have o' : c * c' + s * s' = 0 := by linarith
  have hc' : c' = -((c * s' - s * c') / (c * c + s * s) * s) := by
    rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff n]; linear_combination c * o'
  have hs' : s' = (c * s' - s * c') / (c * c + s * s) * c := by
    rw [div_mul_eq_mul_div, eq_div_iff n]; linear_combination s * o'
  refine ⟨c, s, (c * s' - s * c') / (c * c + s * s), n, ?_, ey, ?_⟩
  · intro e
    rw [e] at hc' hs'
    exact f.ne_c (by rw [ez, hc', hs']; simp)
  · generalize (c * s' - s * c') / (c * c + s * s) = l at hc' hs'
    rw [ez, hc', hs']; module

/-- The sum over a base through `u 0`, in coordinates. -/
theorem frameSum_coords (hQ : IsQuartic Q) (u : OrthonormalBasis (Fin 3) ℝ E) {t c s l : ℝ} (ht : t ≠ 0)
    (n : c * c + s * s ≠ 0) (hl : l ≠ 0) :
    frameSum Q (t • u 0) (c • u 1 + s • u 2) (l • (c • u 2 + (-s) • u 1)) =
      Q (u 0) (u 0) (u 0) (u 0) + 3 / 4 * mid Q (u 1) (u 2)
        + (turnRe c s * re4 Q (u 1) (u 2) + turnIm c s * im4 Q (u 1) (u 2)) / (4 * (c * c + s * s) ^ 2) := by
  have := frameSum_smul hQ ht one_ne_zero hl (u 0) (c • u 1 + s • u 2) (c • u 2 + (-s) • u 1)
  rw [one_smul] at this
  rw [this, frameSum_turn hQ (onb_triple u) n]

/-- **The three equations are enough**: then every base through `u 0` has sum zero. -/
theorem special_of_eqs (hQ : IsQuartic Q) (u : OrthonormalBasis (Fin 3) ℝ E) {t : ℝ} (ht : t ≠ 0)
    (h1 : re4 Q (u 1) (u 2) = 0) (h2 : im4 Q (u 1) (u 2) = 0)
    (h3 : Q (u 0) (u 0) (u 0) (u 0) + 3 / 4 * mid Q (u 1) (u 2) = 0) : Special Q (t • u 0) := by
  intro y z f
  obtain ⟨c, s, l, n, hl, rfl, rfl⟩ := coords u ht f
  rw [frameSum_coords hQ u ht n hl, h1, h2, h3]
  simp

/-! ### Points of the circle -/

theorem circle_pt {c s : ℝ} (n : c * c + s * s ≠ 0) :
    (turnRe c s / (c * c + s * s) ^ 2) ^ 2 + (turnIm c s / (c * c + s * s) ^ 2) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ n))]
  simp only [turnRe, turnIm]
  ring

theorem conv {K R I a b N : ℝ} (z : K + (a * R + b * I) / (4 * N ^ 2) = 0) :
    K + R / 4 * (a / N ^ 2) + I / 4 * (b / N ^ 2) = 0 := by
  rw [← z]; ring

/-- Two bases through `x` with the same point `(c + i s)⁴ / |c + i s|⁴` are equal: a member of one is at
right angles to a member of the other. -/
theorem pts_eq {c s c' s' : ℝ} (n : c * c + s * s ≠ 0) (n' : c' * c' + s' * s' ≠ 0)
    (e : turnRe c s / (c * c + s * s) ^ 2 = turnRe c' s' / (c' * c' + s' * s') ^ 2 ∧
      turnIm c s / (c * c + s * s) ^ 2 = turnIm c' s' / (c' * c' + s' * s') ^ 2) :
    (c * c' + s * s') * (c * s' - s * c') = 0 := by
  have a := (div_eq_div_iff (pow_ne_zero 2 n) (pow_ne_zero 2 n')).1 e.1
  have b := (div_eq_div_iff (pow_ne_zero 2 n) (pow_ne_zero 2 n')).1 e.2
  have k : (turnRe c s * turnRe c' s' + turnIm c s * turnIm c' s' - (c * c + s * s) ^ 2 * (c' * c' + s' * s') ^ 2)
      * (c * c + s * s) ^ 2 = 0 := by
    simp only [turnRe, turnIm] at a b ⊢
    linear_combination (-(c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4)) * a + (-(4 * c ^ 3 * s - 4 * c * s ^ 3)) * b
  have k' := (mul_eq_zero.1 k).resolve_right (pow_ne_zero 2 n)
  have m : ((c * c' + s * s') * (c * s' - s * c')) ^ 2 = 0 := by
    simp only [turnRe, turnIm] at k'
    linear_combination (-1 / 8 : ℝ) * k'
  exact (pow_eq_zero_iff two_ne_zero).1 m

theorem inner_coords (u : OrthonormalBasis (Fin 3) ℝ E) (c s l c' s' : ℝ) :
    ⟪c • u 1 + s • u 2, c' • u 1 + s' • u 2⟫_ℝ = c * c' + s * s' ∧
      ⟪l • (c • u 2 + (-s) • u 1), c' • u 1 + s' • u 2⟫_ℝ = l * (c * s' - s * c') := by
  have n12 := onb_ne u (show (1 : Fin 3) ≠ 2 by decide)
  have n21 := onb_ne u (show (2 : Fin 3) ≠ 1 by decide)
  constructor <;>
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, onb_self, n12, n21, conj_trivial] <;>
    ring

/-! ### The theorem -/

/-- **Three bases through one ray** (P34, section 2; P31, section 2 (b)).  Let the quartic sum to zero on
three bases `{x, uᵢ, wᵢ}`, and let the bases be different: no right angle between `uⱼ` and `uᵢ` or `wᵢ`
for `i < j`.  Then the quartic sums to zero on every base through `x`. -/
theorem special_of_three (hQ : IsQuartic Q) {x u₁ w₁ u₂ w₂ u₃ w₃ : E}
    (f₁ : IsFrame x u₁ w₁) (f₂ : IsFrame x u₂ w₂) (f₃ : IsFrame x u₃ w₃)
    (z₁ : frameSum Q x u₁ w₁ = 0) (z₂ : frameSum Q x u₂ w₂ = 0) (z₃ : frameSum Q x u₃ w₃ = 0)
    (d₁₂ : ⟪u₁, u₂⟫_ℝ ≠ 0 ∧ ⟪w₁, u₂⟫_ℝ ≠ 0) (d₁₃ : ⟪u₁, u₃⟫_ℝ ≠ 0 ∧ ⟪w₁, u₃⟫_ℝ ≠ 0)
    (d₂₃ : ⟪u₂, u₃⟫_ℝ ≠ 0 ∧ ⟪w₂, u₃⟫_ℝ ≠ 0) : Special Q x := by
  obtain ⟨U, hx, -, -⟩ := f₁.onb
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, t ≠ 0 ∧ x = t • U 0 := ⟨‖x‖, norm_ne_zero_iff.2 f₁.ne_a, hx⟩
  obtain ⟨c₁, s₁, l₁, n₁, hl₁, rfl, rfl⟩ := coords U ht f₁
  obtain ⟨c₂, s₂, l₂, n₂, hl₂, rfl, rfl⟩ := coords U ht f₂
  obtain ⟨c₃, s₃, l₃, n₃, hl₃, rfl, rfl⟩ := coords U ht f₃
  rw [frameSum_coords hQ U ht n₁ hl₁] at z₁
  rw [frameSum_coords hQ U ht n₂ hl₂] at z₂
  rw [frameSum_coords hQ U ht n₃ hl₃] at z₃
  rw [(inner_coords U c₁ s₁ l₁ c₂ s₂).1, (inner_coords U c₁ s₁ l₁ c₂ s₂).2] at d₁₂
  rw [(inner_coords U c₁ s₁ l₁ c₃ s₃).1, (inner_coords U c₁ s₁ l₁ c₃ s₃).2] at d₁₃
  rw [(inner_coords U c₂ s₂ l₂ c₃ s₃).1, (inner_coords U c₂ s₂ l₂ c₃ s₃).2] at d₂₃
  have ne : ∀ {c s l c' s' : ℝ}, c * c + s * s ≠ 0 → c' * c' + s' * s' ≠ 0 →
      (c * c' + s * s' ≠ 0 ∧ l * (c * s' - s * c') ≠ 0) →
      ¬(turnRe c s / (c * c + s * s) ^ 2 = turnRe c' s' / (c' * c' + s' * s') ^ 2 ∧
        turnIm c s / (c * c + s * s) ^ 2 = turnIm c' s' / (c' * c' + s' * s') ^ 2) := by
    intro c s l c' s' n n' d e
    rcases mul_eq_zero.1 (pts_eq n n' e) with h | h
    · exact d.1 h
    · exact d.2 (by rw [h, mul_zero])
  obtain ⟨k0, k1, k2⟩ := three_points (k := Q (U 0) (U 0) (U 0) (U 0) + 3 / 4 * mid Q (U 1) (U 2))
    (ρ := re4 Q (U 1) (U 2) / 4) (j := im4 Q (U 1) (U 2) / 4) (circle_pt n₁) (circle_pt n₂) (circle_pt n₃)
    (conv z₁) (conv z₂) (conv z₃)
    (ne n₁ n₂ d₁₂) (ne n₁ n₃ d₁₃) (ne n₂ n₃ d₂₃)
  exact special_of_eqs hQ U ht (by linarith) (by linarith) k0

/-! ### Listed bases -/

variable {V : Type*} [DecidableEq V] {x : V → E} {T : Set (Finset V)}

theorem triple_ne {v a b : V} (h : ({v, a, b} : Finset V).card = 3) : v ≠ a ∧ v ≠ b ∧ a ≠ b := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have : ({v, v, b} : Finset V).card ≤ 2 := by rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
    omega
  · rintro rfl
    have : ({v, a, v} : Finset V).card ≤ 2 := by rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
    omega
  · rintro rfl
    have : ({v, a, a} : Finset V).card ≤ 2 := by rw [Finset.pair_eq_singleton]; exact Finset.card_le_two
    omega

/-- A listed base is a frame, and its sum is the sum over the frame. -/
theorem bases_frame (hB : Bases x T) {v a b : V} (h : {v, a, b} ∈ T) (Q : E → E → E → E → ℝ) :
    IsFrame (x v) (x a) (x b) ∧ baseSum Q x {v, a, b} = frameSum Q (x v) (x a) (x b) := by
  obtain ⟨h3, h0, ho⟩ := hB _ h
  obtain ⟨va, vb, ab⟩ := triple_ne h3
  refine ⟨⟨h0 v (by simp), h0 a (by simp), h0 b (by simp), ho v (by simp) a (by simp) va, ho v (by simp) b (by simp) vb,
    ho a (by simp) b (by simp) ab⟩, ?_⟩
  unfold baseSum frameSum
  rw [Finset.sum_insert (by simp [va, vb]), Finset.sum_insert (by simp [ab]), Finset.sum_singleton]
  ring

/-- **Three listed bases through one ray** (P34, section 2): if the quartic sums to zero on every listed
base and `v` lies in three listed bases that are different (no right angle between `aⱼ` and `aᵢ` or `bᵢ`
for `i < j`), then the quartic sums to zero on every base through `v`, listed or not. -/
theorem special_of_three_bases (hB : Bases x T) (hQ : IsQuartic Q) (hv : Vanishes Q x T) {v a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (h₁ : {v, a₁, b₁} ∈ T) (h₂ : {v, a₂, b₂} ∈ T) (h₃ : {v, a₃, b₃} ∈ T)
    (d₁₂ : ⟪x a₁, x a₂⟫_ℝ ≠ 0 ∧ ⟪x b₁, x a₂⟫_ℝ ≠ 0) (d₁₃ : ⟪x a₁, x a₃⟫_ℝ ≠ 0 ∧ ⟪x b₁, x a₃⟫_ℝ ≠ 0)
    (d₂₃ : ⟪x a₂, x a₃⟫_ℝ ≠ 0 ∧ ⟪x b₂, x a₃⟫_ℝ ≠ 0) : Special Q (x v) := by
  obtain ⟨f₁, e₁⟩ := bases_frame hB h₁ Q
  obtain ⟨f₂, e₂⟩ := bases_frame hB h₂ Q
  obtain ⟨f₃, e₃⟩ := bases_frame hB h₃ Q
  exact special_of_three hQ f₁ f₂ f₃ (e₁ ▸ hv _ h₁) (e₂ ▸ hv _ h₂) (e₃ ▸ hv _ h₃) d₁₂ d₁₃ d₂₃

end QuarticPencil
