import NegativeSixth.Moment

/-! # Inequality (3), first part: the six quarters of a base add up to a multiple of `U`

The text uses that the harmonics of degree six have only one invariant under the signed permutations of the axes.  Here this is one
polynomial identity (`average`): the mean of `P₆(gp·q)` over the group is `(U·Y(p)) (U·Y(q))`. -/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace NegativeSixth

open PatternRule (dir)
open Polygon (Frame)

/-- The point with the coordinates `x, y, z` in a frame. -/
noncomputable def pt (a b c : E) (x y z : ℝ) : E := x • a + y • b + z • c

variable {a b c : E}

theorem pt_inner (h : Frame a b c) (x y z x' y' z' : ℝ) : ⟪pt a b c x y z, pt a b c x' y' z'⟫_ℝ = x * x' + y * y' + z * z' := by
  have aa := Polygon.inner_self_one h.na
  have bb := Polygon.inner_self_one h.nb
  have cc := Polygon.inner_self_one h.nc
  have ba := (real_inner_comm a b).trans h.ab
  have ca := (real_inner_comm a c).trans h.ac
  have cb := (real_inner_comm b c).trans h.bc
  unfold pt
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, cc, ba, ca, cb, h.ab, h.ac, h.bc]
  ring

theorem pt_norm (h : Frame a b c) (x y z : ℝ) : ‖pt a b c x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pt_inner h]; ring

theorem pt_all (h : Frame a b c) (p : E) : ∃ x y z, p = pt a b c x y z := ⟨_, _, _, ThirtyFiveContacts.frame_expand h p⟩

/-- `P₆`, homogeneous: `d` the inner product, `n` the product of the squares of the lengths. -/
noncomputable def ho (d n : ℝ) : ℝ := (231 * d ^ 6 - 315 * d ^ 4 * n + 105 * d ^ 2 * n ^ 2 - 5 * n ^ 3) / 16

theorem YY_ho {p q : E} (hp : p ≠ 0) (hq : q ≠ 0) : ⟪YY p, YY q⟫_ℝ = ho ⟪p, q⟫_ℝ (‖p‖ ^ 2 * ‖q‖ ^ 2) / (‖p‖ ^ 2 * ‖q‖ ^ 2) ^ 3 := by
  have np := norm_ne_zero_iff.2 hp
  have nq := norm_ne_zero_iff.2 hq
  rw [YY_inner hp hq, leg_three, ho]; field_simp

theorem frame_ne (h : Frame a b c) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := h.na; simp at this
  · have := h.nb; simp at this
  · have := h.nc; simp at this

/-- `√(9/8) U·Y(p)`, homogeneous. -/
noncomputable def su (x y z : ℝ) : ℝ :=
  (231 * (x ^ 6 + y ^ 6 + z ^ 6) - 315 * (x ^ 4 + y ^ 4 + z ^ 4) * (x ^ 2 + y ^ 2 + z ^ 2) + 90 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 3) / 16

theorem UF_inner (h : Frame a b c) {x y z : ℝ} (h0 : pt a b c x y z ≠ 0) :
    ⟪UF a b c, YY (pt a b c x y z)⟫_ℝ = (√(9 / 8))⁻¹ * (su x y z / (x ^ 2 + y ^ 2 + z ^ 2) ^ 3) := by
  obtain ⟨ha, hb, hc⟩ := frame_ne h
  have ia : ⟪a, pt a b c x y z⟫_ℝ = x := by have := pt_inner h 1 0 0 x y z; simpa [pt] using this
  have ib : ⟪b, pt a b c x y z⟫_ℝ = y := by have := pt_inner h 0 1 0 x y z; simpa [pt] using this
  have ic : ⟪c, pt a b c x y z⟫_ℝ = z := by have := pt_inner h 0 0 1 x y z; simpa [pt] using this
  unfold UF
  rw [real_inner_smul_left, inner_add_left, inner_add_left, YY_ho ha h0, YY_ho hb h0, YY_ho hc h0, ia, ib, ic, h.na, h.nb, h.nc, pt_norm h]
  unfold ho su
  simp only [one_pow, one_mul]
  ring

/-- **The mean over the group.** -/
theorem average (x y z u v w : ℝ) :
    let n := (x ^ 2 + y ^ 2 + z ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2)
    ∑ s : Bool × Bool, (let y' := if s.1 then y else -y; let z' := if s.2 then z else -z
      ho (x * u + y' * v + z' * w) n + ho (x * u + z' * v + y' * w) n + ho (y' * u + z' * v + x * w) n
        + ho (y' * u + x * v + z' * w) n + ho (z' * u + x * v + y' * w) n + ho (z' * u + y' * v + x * w) n) =
      24 * (8 / 9 * (su x y z * su u v w)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ho, su]
  ring

/-! ### The events of the bisectors -/

/-- `W₀`: the bisector is the only mark. -/
def W0 (a b c : E) : Set E := QW a b c {bis b c}

theorem mW0 (a b c : E) : MeasurableSet (W0 a b c) := measurable_QW _ _ _ _

theorem W0_iff (a b c p : E) : p ∈ W0 a b c ↔ 0 < ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ ∧ ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
    ⟪p, a⟫_ℝ ^ 2 < (⟪p, b⟫_ℝ + ⟪p, c⟫_ℝ) ^ 2 / 2 := by
  have : ⟪p, bis b c⟫_ℝ ^ 2 = (⟪p, b⟫_ℝ + ⟪p, c⟫_ℝ) ^ 2 / 2 := by
    rw [bis, real_inner_smul_right, inner_add_right, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; ring
  unfold W0 QW; simp [this]

theorem W0_swap (a b c : E) : W0 a c b = W0 a b c := by
  ext p; rw [W0_iff, W0_iff, mul_comm, add_comm ⟪p, c⟫_ℝ]; tauto

theorem W0_neg (a b c : E) : W0 a (-b) (-c) = W0 a b c := by
  ext p; rw [W0_iff, W0_iff]; simp only [inner_neg_right, neg_mul_neg, neg_sq, ← neg_add]

theorem W0_neg_first (a b c : E) : W0 (-a) b c = W0 a b c := by
  ext p; rw [W0_iff, W0_iff]; simp only [inner_neg_right, neg_sq]

theorem exists_iso {a' b' c' : E} (h : Frame a b c) (h' : Frame a' b' c') : ∃ L : E ≃ₗᵢ[ℝ] E, L a = a' ∧ L b = b' ∧ L c = c' := by
  have on : ∀ {a b c : E}, Frame a b c → Orthonormal ℝ ![a, b, c] := by
    intro a b c h
    refine ⟨fun i => by fin_cases i; exacts [h.na, h.nb, h.nc], fun i j ne => ?_⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ne
      | exact h.ab
      | exact h.ac
      | exact h.bc
      | exact (real_inner_comm _ _).trans h.ab
      | exact (real_inner_comm _ _).trans h.ac
      | exact (real_inner_comm _ _).trans h.bc
  obtain ⟨-, L, -, hL⟩ := PatternRule.frame_iso (on h)
  obtain ⟨-, M, -, hM⟩ := PatternRule.frame_iso (on h')
  have e : ∀ i, (L.symm.trans M) (![a, b, c] i) = ![a', b', c'] i := by
    intro i; rw [← hL, ← hM]; simp
  exact ⟨L.symm.trans M, e 0, e 1, e 2⟩

theorem W0_iso (L : E ≃ₗᵢ[ℝ] E) (a b c : E) (q : E) : ⟪VV (W0 (L a) (L b) (L c)), YY (L q)⟫_ℝ = ⟪VV (W0 a b c), YY q⟫_ℝ := by
  rw [VV_inner, VV_inner, ← PatternRule.dir_integral L]
  have : L ⁻¹' W0 (L a) (L b) (L c) = W0 a b c := by
    ext p; rw [Set.mem_preimage, W0_iff, W0_iff]; simp only [L.inner_map_map]
  rw [this]; simp only [YY_iso]

/-- The product of `V(W₀)` with `Y(q)`, in the coordinates of `q`. -/
noncomputable def ph (a b c : E) (x y z : ℝ) : ℝ := ⟪VV (W0 a b c), YY (pt a b c x y z)⟫_ℝ

theorem ph_frame {a' b' c' : E} (h : Frame a b c) (h' : Frame a' b' c') (x y z : ℝ) : ph a' b' c' x y z = ph a b c x y z := by
  obtain ⟨L, rfl, rfl, rfl⟩ := exists_iso h h'
  have : pt (L a) (L b) (L c) x y z = L (pt a b c x y z) := by simp [pt]
  rw [ph, this, W0_iso]; rfl

theorem fr_cyc (h : Frame a b c) : Frame b c a :=
  ⟨h.nb, h.nc, h.na, h.bc, (real_inner_comm _ _).trans h.ab, (real_inner_comm _ _).trans h.ac⟩

theorem fr_swap (h : Frame a b c) : Frame a c b := ⟨h.na, h.nc, h.nb, h.ac, h.ab, (real_inner_comm _ _).trans h.bc⟩

theorem fr_first (h : Frame a b c) : Frame (-a) b c :=
  ⟨by rw [norm_neg]; exact h.na, h.nb, h.nc, by rw [inner_neg_left, h.ab, neg_zero], by rw [inner_neg_left, h.ac, neg_zero], h.bc⟩

theorem ph_swap (h : Frame a b c) (x y z : ℝ) : ph a b c x z y = ph a b c x y z := by
  rw [← ph_frame h (fr_swap h), ph, ph, W0_swap]
  congr 2; unfold pt; abel

theorem ph_neg (h : Frame a b c) (x y z : ℝ) : ph a b c x (-y) (-z) = ph a b c x y z := by
  have h' : Frame a (-b) (-c) := frame_neg (fr_swap (frame_neg (fr_swap h)))
  rw [← ph_frame h h', ph, ph, W0_neg]
  congr 2; unfold pt; simp

theorem ph_first (h : Frame a b c) (x y z : ℝ) : ph a b c (-x) y z = ph a b c x y z := by
  rw [← ph_frame h (fr_first h), ph, ph, W0_neg_first]
  congr 2; unfold pt; simp

/-- The sum over the six quarters. -/
noncomputable def SS (a b c : E) : H :=
  VV (W0 a b c) + VV (W0 a b (-c)) + VV (W0 b c a) + VV (W0 b c (-a)) + VV (W0 c a b) + VV (W0 c a (-b))

/-- … its product with `Y(q)`. -/
noncomputable def ff (a b c : E) (x y z : ℝ) : ℝ :=
  ph a b c x y z + ph a b c x y (-z) + ph a b c y z x + ph a b c y z (-x) + ph a b c z x y + ph a b c z x (-y)

theorem SS_ff (h : Frame a b c) (x y z : ℝ) : ⟪SS a b c, YY (pt a b c x y z)⟫_ℝ = ff a b c x y z := by
  have k1 := fr_cyc h
  have k2 := fr_cyc k1
  unfold SS ff
  simp only [inner_add_left]
  congr 1; congr 1; congr 1; congr 1; congr 1
  · rw [← ph_frame h (frame_neg h), ph]; congr 2; unfold pt; simp
  · rw [← ph_frame h k1, ph]; congr 2; unfold pt; abel
  · rw [← ph_frame h (frame_neg k1), ph]; congr 2; unfold pt; simp only [neg_smul, smul_neg, neg_neg]; abel
  · rw [← ph_frame h k2, ph]; congr 2; unfold pt; abel
  · rw [← ph_frame h (frame_neg k2), ph]; congr 2; unfold pt; simp only [neg_smul, smul_neg, neg_neg]; abel

theorem ff_cyc (x y z : ℝ) : ff a b c y z x = ff a b c x y z := by unfold ff; ring

theorem ff_neg (h : Frame a b c) (x y z : ℝ) : ff a b c x y (-z) = ff a b c x y z := by
  have e : ∀ x y z, ph a b c x (-y) z = ph a b c x y (-z) := fun x y z => by rw [← ph_neg h x y (-z), neg_neg]
  unfold ff
  rw [neg_neg, e y z x, e y z (-x), neg_neg, ph_first h z, ph_first h z]; ring

theorem ff_swap (h : Frame a b c) (x y z : ℝ) : ff a b c x z y = ff a b c x y z := by
  have e : ∀ x y z, ph a b c x (-y) z = ph a b c x y (-z) := fun x y z => by rw [← ph_neg h x y (-z), neg_neg]
  have f : ∀ x y z, ph a b c x z (-y) = ph a b c x y (-z) := fun x y z => (ph_swap h x (-y) z).trans (e x y z)
  unfold ff
  rw [ph_swap h x y z, f x y z, ph_swap h z x y, f z x y, ph_swap h y z x, f y z x]; ring

/-- The 24 images of `q` (up to sign). -/
noncomputable def GG (a b c : E) (x y z : ℝ) : H :=
  ∑ s : Bool × Bool, (let y' := if s.1 then y else -y; let z' := if s.2 then z else -z
    YY (pt a b c x y' z') + YY (pt a b c x z' y') + YY (pt a b c y' z' x) + YY (pt a b c y' x z') + YY (pt a b c z' x y') + YY (pt a b c z' y' x))

theorem SS_GG (h : Frame a b c) (x y z : ℝ) : ⟪SS a b c, GG a b c x y z⟫_ℝ = 24 * ff a b c x y z := by
  have n1 := ff_neg h
  have n2 : ∀ x y z, ff a b c x (-y) z = ff a b c x y z := fun x y z => by rw [← ff_swap h, n1, ff_swap h]
  have n3 : ∀ x y z, ff a b c (-x) y z = ff a b c x y z := fun x y z => by rw [← ff_cyc, n1, ff_cyc]
  have key : ∀ y' z', ff a b c x y' z' = ff a b c x y z → ff a b c x y' z' + ff a b c x z' y' + ff a b c y' z' x + ff a b c y' x z' + ff a b c z' x y'
      + ff a b c z' y' x = 6 * ff a b c x y z := by
    intro y' z' e
    have e1 : ff a b c x z' y' = ff a b c x y z := (ff_swap h _ _ _).trans e
    have e2 : ff a b c y' z' x = ff a b c x y z := (ff_cyc _ _ _).trans e
    have e3 : ff a b c y' x z' = ff a b c x y z := (ff_swap h _ _ _).trans e2
    have e4 : ff a b c z' x y' = ff a b c x y z := (ff_cyc _ _ _).trans e2
    have e5 : ff a b c z' y' x = ff a b c x y z := (ff_swap h _ _ _).trans e4
    rw [e, e1, e2, e3, e4, e5]; ring
  unfold GG
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, inner_add_right, SS_ff h]
  rw [key y z rfl, key y (-z) (n1 _ _ _), key (-y) z (n2 _ _ _), key (-y) (-z) (by rw [n1, n2])]; ring

theorem YY_pt (h : Frame a b c) {x y z u v w : ℝ} (h1 : pt a b c x y z ≠ 0) (h2 : pt a b c u v w ≠ 0) :
    ⟪YY (pt a b c u v w), YY (pt a b c x y z)⟫_ℝ = ho (x * u + y * v + z * w) ((x ^ 2 + y ^ 2 + z ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2)) /
      ((x ^ 2 + y ^ 2 + z ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2)) ^ 3 := by
  rw [YY_ho h2 h1, pt_inner h, pt_norm h, pt_norm h, mul_comm (u ^ 2 + v ^ 2 + w ^ 2)]
  congr 2; ring

/-- The mean over the group, as vectors tested against `Y`. -/
theorem GG_inner (h : Frame a b c) {x y z u v w : ℝ} (h1 : pt a b c x y z ≠ 0) (h2 : pt a b c u v w ≠ 0) :
    ⟪YY (pt a b c u v w), GG a b c x y z⟫_ℝ = 24 * (⟪UF a b c, YY (pt a b c x y z)⟫_ℝ * ⟪UF a b c, YY (pt a b c u v w)⟫_ℝ) := by
  have sq0 : ∀ {x y z : ℝ}, pt a b c x y z ≠ 0 → 0 < x ^ 2 + y ^ 2 + z ^ 2 := fun {x y z} h' => by
    rw [← pt_norm h]; exact pow_pos (norm_pos_iff.2 h') 2
  have nz : ∀ {x' y' z' : ℝ}, x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 → pt a b c x' y' z' ≠ 0 := fun {x' y' z'} e h' => by
    have := pt_norm h x' y' z'
    rw [h', e] at this
    have := sq0 h1
    simp at *; linarith
  have key : ∀ {x' y' z' : ℝ}, x' ^ 2 + y' ^ 2 + z' ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 →
      ⟪YY (pt a b c u v w), YY (pt a b c x' y' z')⟫_ℝ = ho (x' * u + y' * v + z' * w) ((x ^ 2 + y ^ 2 + z ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2)) /
      ((x ^ 2 + y ^ 2 + z ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2)) ^ 3 := fun {x' y' z'} e => by
    rw [YY_pt h (nz e) h2, e]
  have av := average x y z u v w
  have r := root_sq
  have n1 := (sq0 h1).ne'
  have n2 := (sq0 h2).ne'
  rw [UF_inner h h1, UF_inner h h2]
  have e : ⟪YY (pt a b c u v w), GG a b c x y z⟫_ℝ = 24 * (8 / 9 * (su x y z * su u v w)) /
      ((x ^ 2 + y ^ 2 + z ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2)) ^ 3 := by
    rw [← av]
    unfold GG
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, inner_add_right]
    simp only [key (show x ^ 2 + y ^ 2 + z ^ 2 = _ from rfl), key (show x ^ 2 + y ^ 2 + (-z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show x ^ 2 + (-y) ^ 2 + z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show x ^ 2 + (-y) ^ 2 + (-z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show x ^ 2 + z ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show x ^ 2 + (-z) ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show x ^ 2 + z ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show x ^ 2 + (-z) ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show y ^ 2 + z ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show y ^ 2 + (-z) ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show (-y) ^ 2 + z ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show (-y) ^ 2 + (-z) ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show y ^ 2 + x ^ 2 + z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show y ^ 2 + x ^ 2 + (-z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show (-y) ^ 2 + x ^ 2 + z ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show (-y) ^ 2 + x ^ 2 + (-z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show z ^ 2 + x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show (-z) ^ 2 + x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show z ^ 2 + x ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show (-z) ^ 2 + x ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show z ^ 2 + y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show (-z) ^ 2 + y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring),
      key (show z ^ 2 + (-y) ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring), key (show (-z) ^ 2 + (-y) ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 by ring)]
    simp only [← add_div]
  rw [e, ← r]; field_simp

theorem UF_norm (h : Frame a b c) : ⟪UF a b c, UF a b c⟫_ℝ = 1 := by
  obtain ⟨ha, hb, hc⟩ := frame_ne h
  have ia : a = pt a b c 1 0 0 := by simp [pt]
  have ib : b = pt a b c 0 1 0 := by simp [pt]
  have ic : c = pt a b c 0 0 1 := by simp [pt]
  have ua := UF_inner h (ia ▸ ha)
  have ub := UF_inner h (ib ▸ hb)
  have uc := UF_inner h (ic ▸ hc)
  rw [← ia] at ua; rw [← ib] at ub; rw [← ic] at uc
  have : ⟪UF a b c, UF a b c⟫_ℝ = (√(9 / 8))⁻¹ * (⟪UF a b c, YY a⟫_ℝ + ⟪UF a b c, YY b⟫_ℝ + ⟪UF a b c, YY c⟫_ℝ) := by
    conv_lhs => rhs; unfold UF
    rw [real_inner_smul_right, inner_add_right, inner_add_right]
  rw [this, ua, ub, uc]
  have r := root_sq
  have s1 : su 1 0 0 / (1 ^ 2 + 0 ^ 2 + 0 ^ 2) ^ 3 = 3 / 8 := by unfold su; norm_num
  have s2 : su 0 1 0 / (0 ^ 2 + 1 ^ 2 + 0 ^ 2) ^ 3 = 3 / 8 := by unfold su; norm_num
  have s3 : su 0 0 1 / (0 ^ 2 + 0 ^ 2 + 1 ^ 2) ^ 3 = 3 / 8 := by unfold su; norm_num
  rw [s1, s2, s3]
  linear_combination (9 / 8) * r

theorem SS_YY (h : Frame a b c) (q : E) : ⟪SS a b c, YY q⟫_ℝ = ⟪UF a b c, YY q⟫_ℝ * ⟪UF a b c, SS a b c⟫_ℝ := by
  by_cases hq : q = 0
  · rw [hq, YY_zero]; simp
  obtain ⟨x, y, z, rfl⟩ := pt_all h q
  have e : ∀ S : Set E, ⟪VV S, GG a b c x y z⟫_ℝ = 24 * (⟪UF a b c, YY (pt a b c x y z)⟫_ℝ * ⟪UF a b c, VV S⟫_ℝ) := by
    intro S
    rw [VV_inner, inner_VV, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    beta_reduce
    by_cases hp : p = 0
    · rw [hp, YY_zero]; simp
    obtain ⟨u, v, w, rfl⟩ := pt_all h p
    exact GG_inner h hq hp
  have k := SS_GG h x y z
  rw [← SS_ff h] at k
  have k2 : ⟪SS a b c, GG a b c x y z⟫_ℝ = 24 * (⟪UF a b c, YY (pt a b c x y z)⟫_ℝ * ⟪UF a b c, SS a b c⟫_ℝ) := by
    unfold SS; simp only [inner_add_left, inner_add_right, e]; ring
  linarith

/-- **(3), first part**: the sum is a multiple of `U`. -/
theorem SS_eq (h : Frame a b c) : SS a b c = ⟪UF a b c, SS a b c⟫_ℝ • UF a b c := by
  have e : ∀ S : Set E, ⟪SS a b c, VV S⟫_ℝ = ⟪UF a b c, VV S⟫_ℝ * ⟪UF a b c, SS a b c⟫_ℝ := by
    intro S
    rw [inner_VV, inner_VV, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => SS_YY h p)
  have n : ⟪SS a b c, SS a b c⟫_ℝ = ⟪UF a b c, SS a b c⟫_ℝ * ⟪UF a b c, SS a b c⟫_ℝ := by
    have : ∀ v : H, ⟪v, SS a b c⟫_ℝ = ⟪v, VV (W0 a b c)⟫_ℝ + ⟪v, VV (W0 a b (-c))⟫_ℝ + ⟪v, VV (W0 b c a)⟫_ℝ + ⟪v, VV (W0 b c (-a))⟫_ℝ
        + ⟪v, VV (W0 c a b)⟫_ℝ + ⟪v, VV (W0 c a (-b))⟫_ℝ := fun v => by unfold SS; simp only [inner_add_right]
    rw [this (SS a b c)]; simp only [e]; rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, ← this]
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, n, UF_norm h, real_inner_comm (UF a b c) (SS a b c)]
  ring

/-- All six quarters give the same product with `U`. -/
theorem UF_SS (h : Frame a b c) : ⟪UF a b c, SS a b c⟫_ℝ = 6 * ⟪UF a b c, VV (W0 a b c)⟫_ℝ := by
  have fr : ∀ {a' b' c' : E}, Frame a' b' c' → UF a' b' c' = UF a b c → ⟪UF a b c, VV (W0 a' b' c')⟫_ℝ = ⟪UF a b c, VV (W0 a b c)⟫_ℝ := by
    intro a' b' c' h' e
    obtain ⟨L, rfl, rfl, rfl⟩ := exists_iso h h'
    have k := fun q => W0_iso L a b c q
    have : ⟪VV (W0 (L a) (L b) (L c)), UF (L a) (L b) (L c)⟫_ℝ = ⟪VV (W0 a b c), UF a b c⟫_ℝ := by
      unfold UF; simp only [real_inner_smul_right, inner_add_right, k]
    rw [e, real_inner_comm, real_inner_comm _ (VV (W0 a b c))] at this
    exact this
  have ng : ∀ v : E, YY (-v) = YY v := fun v => by rw [← neg_one_smul ℝ]; exact YY_smul (by norm_num) v
  have k1 := fr_cyc h
  have k2 := fr_cyc k1
  have u1 : UF a b (-c) = UF a b c := by unfold UF; rw [ng]
  have u2 : UF b c a = UF a b c := by unfold UF; congr 1; abel
  have u3 : UF b c (-a) = UF a b c := by unfold UF; rw [ng]; congr 1; abel
  have u4 : UF c a b = UF a b c := by unfold UF; congr 1; abel
  have u5 : UF c a (-b) = UF a b c := by unfold UF; rw [ng]; congr 1; abel
  unfold SS
  simp only [inner_add_right]
  rw [fr (frame_neg h) u1, fr k1 u2, fr (frame_neg k1) u3, fr k2 u4, fr (frame_neg k2) u5]; ring

end NegativeSixth
