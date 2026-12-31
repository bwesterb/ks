import ExcludedRows.Section
import TwoAverages.Table

/-!
# The lower bound in ticks of `π/960`

The heights are cut at `t_i`, where the arc on which `x` is a candidate has half width `i` ticks: `3 t_i² = τ_i² = 3 - 1 / cos² (i π/960)`.  For `g` (the folded angle between the two bases
of `z`) between the ticks `g0`, `g1`, and `β ≤ B` ticks, `cell_up`: what the heights between `t_(i+1)` and `t_i` give.  `Row B i q`, `Row' B i q`: from `q` ticks on (up to `q` ticks) `y`
(also its mirror image) is a candidate at these heights.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace ExcludedRows

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner BlockedCandidates TwentyFiveExtra
open PatternRule (dir)

/-- The tick. -/
noncomputable def hE : ℝ := π / 960

noncomputable def Cc (k : ℕ) : ℝ := cos (k * hE)
noncomputable def tau (i : ℕ) : ℝ := √(3 - 1 / Cc i ^ 2)

lemma hE_pos' : 0 < hE := by unfold hE; positivity
lemma hE480 : 480 * hE = π / 2 := by unfold hE; ring

lemma Cc_ge {i : ℕ} (h : i ≤ 240) : 1 / 2 ≤ Cc i ^ 2 ∧ 0 < Cc i := by
  have h' : (i:ℝ) ≤ 240 := by exact_mod_cast h
  have p := hE_pos'
  have e : cos (240 * hE) = √2 / 2 := by rw [← cos_pi_div_four]; congr 1; unfold hE; ring
  have m : √2 / 2 ≤ Cc i := by
    rw [← e]; refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (by nlinarith)
    have := hE480; nlinarith [pi_pos]
  have s : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  exact ⟨by nlinarith, by linarith⟩

lemma tau_sq {i : ℕ} (h : i ≤ 240) : tau i ^ 2 = 3 - 1 / Cc i ^ 2 ∧ 1 ≤ tau i := by
  obtain ⟨a, b⟩ := Cc_ge h
  have k : 1 / Cc i ^ 2 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have e : tau i ^ 2 = 3 - 1 / Cc i ^ 2 := sq_sqrt (by linarith)
  refine ⟨e, ?_⟩
  unfold tau; rw [one_le_sqrt]; linarith

lemma Cc_anti {i j : ℕ} (h : i ≤ j) (hj : j ≤ 960) : Cc j ≤ Cc i := by
  have h' : (i:ℝ) ≤ j := by exact_mod_cast h
  have h2 : (j:ℝ) ≤ 960 := by exact_mod_cast hj
  have p := hE_pos'
  have := hE480
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

lemma tau_anti {i j : ℕ} (h : i ≤ j) (hj : j ≤ 240) : tau j ≤ tau i := by
  obtain ⟨a, b⟩ := Cc_ge (h.trans hj)
  obtain ⟨a', b'⟩ := Cc_ge hj
  have c := Cc_anti h (by omega)
  refine sqrt_le_sqrt (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ b'.le c 2)) _)

/-- `s` and `g` are the same angle up to the sign `ε` and quarter turns. -/
def Fold (s g ε : ℝ) : Prop := (ε = 1 ∨ ε = -1) ∧ ∀ θ, (cos (s - θ) ^ 2 = cos (g - ε * θ) ^ 2 ∧ sin (s - θ) ^ 2 = sin (g - ε * θ) ^ 2) ∨
  (cos (s - θ) ^ 2 = sin (g - ε * θ) ^ 2 ∧ sin (s - θ) ^ 2 = cos (g - ε * θ) ^ 2)

lemma cos_mono_abs {a b : ℝ} (h : |a| ≤ b) (hb : b ≤ π) : cos b ≤ cos a := by
  rw [← cos_abs a]; exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) hb h

/-- `z` between two heights. -/
lemma height {i : ℕ} (hi : i < 240) {z : ℝ} (hz : z ∈ Ioo (tau (i + 1) / √3) (tau i / √3)) :
    tau (i + 1) < √3 * z ∧ 0 < z ∧ 1 < 3 * z ^ 2 ∧ 1 / Cc i ^ 2 < 3 * (1 - z ^ 2) ∧ 3 * (1 - z ^ 2) ≤ 1 / Cc (i + 1) ^ 2 := by
  obtain ⟨a, a'⟩ := tau_sq (show i ≤ 240 by omega)
  obtain ⟨b, b'⟩ := tau_sq (show i + 1 ≤ 240 by omega)
  have s : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have s0 : 0 < √3 := by positivity
  obtain ⟨h1, h2⟩ := hz
  rw [div_lt_iff₀ s0] at h1; rw [lt_div_iff₀ s0] at h2
  have z0 : 0 < z := by nlinarith
  have k1 := pow_lt_pow_left₀ h1 (by linarith) two_ne_zero
  have k2 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
  rw [mul_pow, s] at k1 k2
  refine ⟨by linarith, z0, by nlinarith, by linarith, by linarith⟩

/-- **The mark**: at these heights and azimuths `x` is a candidate and `z` is marked. -/
lemma mark_ok {i : ℕ} (hi : i < 240) {g0 g1 : ℕ} {g s ε θ z : ℝ} (hf : Fold s g ε) (h0 : g0 * hE ≤ g) (h1 : g ≤ g1 * hE)
    (hz : z ∈ Ioo (tau (i + 1) / √3) (tau i / √3)) (a1 : -(i * hE) ≤ ε * θ) (a2 : ε * θ ≤ i * hE) (a3 : (g1 - 479 + i) * hE ≤ ε * θ) (a4 : ε * θ ≤ (g0 - i - 1) * hE) :
    1 < 3 * ((1 - z ^ 2) * cos θ ^ 2) ∧ 3 * ((1 - z ^ 2) * cos (s - θ) ^ 2) ≤ 1 ∧ 3 * ((1 - z ^ 2) * sin (s - θ) ^ 2) ≤ 1 := by
  obtain ⟨-, z0, -, r1, r2⟩ := height hi hz
  obtain ⟨c1, c1'⟩ := Cc_ge (show i ≤ 240 by omega)
  obtain ⟨c2, c2'⟩ := Cc_ge (show i + 1 ≤ 240 by omega)
  have p := hE_pos'
  have d := hE480
  have hi' : (i:ℝ) + 1 ≤ 240 := by exact_mod_cast hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have ih : (i + 1) * hE ≤ 240 * hE := mul_le_mul_of_nonneg_right hi' p.le
  have R : 0 < 3 * (1 - z ^ 2) := lt_trans (by positivity) r1
  have e : cos θ = cos (ε * θ) := by rcases hf.1 with e | e <;> rw [e] <;> simp
  refine ⟨?_, ?_⟩
  · have k : Cc i ≤ cos θ := by rw [e]; exact cos_mono_abs (abs_le.2 ⟨a1, a2⟩) (by nlinarith [pi_pos])
    have k2 := pow_le_pow_left₀ c1'.le k 2
    calc 1 = 1 / Cc i ^ 2 * Cc i ^ 2 := by field_simp
      _ < 3 * (1 - z ^ 2) * Cc i ^ 2 := mul_lt_mul_of_pos_right r1 (by positivity)
      _ ≤ 3 * (1 - z ^ 2) * cos θ ^ 2 := mul_le_mul_of_nonneg_left k2 R.le
      _ = _ := by ring
  · set φ := g - ε * θ with hφ
    have p1 : (i + 1) * hE ≤ φ := by linarith
    have p2 : φ ≤ π / 2 - (i + 1) * hE := by linarith
    have f1 : cos φ ≤ Cc (i + 1) := by
      unfold Cc; push_cast
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos, mul_nonneg i0 p.le]) p1
    have f2 : sin φ ≤ Cc (i + 1) := by
      unfold Cc; push_cast
      rw [← cos_pi_div_two_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos, mul_nonneg i0 p.le]) (by linarith)
    have g1 : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by nlinarith [mul_nonneg i0 p.le, pi_pos], by nlinarith [mul_nonneg i0 p.le]⟩
    have g2 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi (by nlinarith [mul_nonneg i0 p.le]) (by nlinarith [mul_nonneg i0 p.le, pi_pos])
    have key : ∀ X, 0 ≤ X → X ≤ Cc (i + 1) → 3 * ((1 - z ^ 2) * X ^ 2) ≤ 1 := fun X X0 hX => by
      have := pow_le_pow_left₀ X0 hX 2
      calc 3 * ((1 - z ^ 2) * X ^ 2) = 3 * (1 - z ^ 2) * X ^ 2 := by ring
        _ ≤ 1 / Cc (i + 1) ^ 2 * Cc (i + 1) ^ 2 := mul_le_mul r2 this (sq_nonneg _) (by positivity)
        _ = 1 := by field_simp
    rcases hf.2 θ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨key _ g1 f1, key _ g2 f2⟩
    · exact ⟨key _ g2 f2, key _ g1 f1⟩

/-! ### The ray `y` -/

/-- From a larger angle to a smaller one. -/
lemma down {X Y b c : ℝ} (hX : 1 < X) (b0 : 0 ≤ b) (bc : b ≤ c) (c1 : c ≤ π / 2) (h : 1 < cos c * X + sin c * Y) : 1 < cos b * X + sin b * Y := by
  have hπ := pi_pos
  rcases b0.eq_or_lt with e | b0
  · rw [← e]; simpa using hX
  have s1 : 0 < sin c := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < sin b := sin_pos_of_pos_of_lt_pi b0 (by linarith)
  have s3 : 0 ≤ sin (c - b) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e1 : sin c * (cos b * X + sin b * Y) = sin (c - b) * X + sin b * (cos c * X + sin c * Y) := by rw [sin_sub]; ring
  have e2 : sin c = sin (c - b) * cos b + cos (c - b) * sin b := by rw [← sin_add]; congr 1; ring
  have k1 := cos_le_one b; have k2 := cos_le_one (c - b)
  have : sin c * 1 < sin c * (cos b * X + sin b * Y) := by
    rw [e1]
    have a1 := mul_le_mul_of_nonneg_left hX.le s3
    have a2 := mul_lt_mul_of_pos_left h s2
    have a3 := mul_le_mul_of_nonneg_left k1 s3
    have a4 := mul_le_mul_of_nonneg_right k2 s2.le
    linarith
  exact lt_of_mul_lt_mul_left this s1.le

/-- From `q` ticks on, one of `y` and its mirror image is a candidate. -/
def Row (B i q : ℕ) : Prop := (1 - tau (i + 1) * Cc B) * Cc i ≤ sin (q * hE) * sin (B * hE)
/-- Up to `q` ticks both are candidates. -/
def Row' (B i q : ℕ) : Prop := sin (q * hE) * sin (B * hE) ≤ (tau (i + 1) * Cc B - 1) * Cc (i + 1)

section
variable {B i q : ℕ} {β θ z : ℝ} (hB : B < 480) (hi : i < 240) (b0 : 0 ≤ β) (b1 : β ≤ B * hE) (hz : z ∈ Ioo (tau (i + 1) / √3) (tau i / √3))
include hB hi b0 b1 hz

lemma up_one (hq : q ≤ 480) (h : Row B i q) (ht : q * hE < |θ|) (ht' : |θ| ≤ π / 2) : 1 < √3 * (cos β * z + 1 * (sin β * √((1 - z ^ 2) * sin θ ^ 2))) := by
  obtain ⟨z1, z0, z2, r1, r2⟩ := height hi hz
  obtain ⟨c1, c1'⟩ := Cc_ge (show i ≤ 240 by omega)
  have p := hE_pos'
  have d := hE480
  have hπ := pi_pos
  have B' : (B:ℝ) * hE < π / 2 := by have : (B:ℝ) < 480 := by exact_mod_cast hB
                                     rw [← d]; exact mul_lt_mul_of_pos_right this p
  have cB : 0 < Cc B := cos_pos_of_mem_Ioo ⟨by have : (0:ℝ) ≤ B * hE := by positivity
                                               linarith, B'⟩
  have sB : 0 ≤ sin (B * hE) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have s : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have s0 : 0 < √3 := by positivity
  have q0 : 0 ≤ (q:ℝ) * hE := by positivity
  have sq : 0 ≤ sin (q * hE) := sin_nonneg_of_nonneg_of_le_pi q0 (by linarith)
  have st : sin (q * hE) ≤ sin |θ| := sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht' ht.le
  have st2 : sin |θ| ^ 2 = sin θ ^ 2 := by rcases abs_choice θ with e | e <;> rw [e] <;> simp
  set Y := √3 * √((1 - z ^ 2) * sin θ ^ 2) with hY
  have X1 : 1 < √3 * z := by nlinarith [(tau_sq (show i + 1 ≤ 240 by omega)).2]
  have Y1 : sin (q * hE) / Cc i ≤ Y := by
    rw [hY, ← sqrt_mul (by norm_num)]
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, ← st2]
    have := pow_le_pow_left₀ sq st 2
    calc sin (q * hE) ^ 2 / Cc i ^ 2 = 1 / Cc i ^ 2 * sin (q * hE) ^ 2 := by ring
      _ ≤ 3 * (1 - z ^ 2) * sin |θ| ^ 2 := mul_le_mul r1.le this (sq_nonneg _) (le_trans (by positivity) r1.le)
      _ = _ := by ring
  have key : 1 < cos (B * hE) * (√3 * z) + sin (B * hE) * Y := by
    have a1 : tau (i + 1) * Cc B < cos (B * hE) * (√3 * z) := by rw [mul_comm]; exact mul_lt_mul_of_pos_left z1 cB
    have a2 := mul_le_mul_of_nonneg_left Y1 sB
    have a3 : 1 - tau (i + 1) * Cc B ≤ sin (B * hE) * (sin (q * hE) / Cc i) := by
      rw [← mul_div_assoc, le_div_iff₀ c1']; unfold Row at h; linarith
    linarith
  have := down X1 b0 b1 B'.le key
  rw [hY] at this
  linarith

lemma up_two (hq : q ≤ 480) (h : Row' B i q) (ht : |θ| < q * hE) : 1 < √3 * (cos β * z + -1 * (sin β * √((1 - z ^ 2) * sin θ ^ 2))) := by
  obtain ⟨z1, z0, z2, r1, r2⟩ := height hi hz
  obtain ⟨c1, c1'⟩ := Cc_ge (show i + 1 ≤ 240 by omega)
  have p := hE_pos'
  have d := hE480
  have hπ := pi_pos
  have B' : (B:ℝ) * hE < π / 2 := by have : (B:ℝ) < 480 := by exact_mod_cast hB
                                     rw [← d]; exact mul_lt_mul_of_pos_right this p
  have cB : 0 < Cc B := cos_pos_of_mem_Ioo ⟨by have : (0:ℝ) ≤ B * hE := by positivity
                                               linarith, B'⟩
  have sB : 0 ≤ sin (B * hE) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have s0 : 0 < √3 := by positivity
  have q1 : (q:ℝ) * hE ≤ π / 2 := by rw [← d]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) p.le
  have st0 : 0 ≤ sin |θ| := sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
  have st : sin |θ| ≤ sin (q * hE) := sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg θ]) q1 ht.le
  have st2 : sin |θ| ^ 2 = sin θ ^ 2 := by rcases abs_choice θ with e | e <;> rw [e] <;> simp
  set Y := √3 * √((1 - z ^ 2) * sin θ ^ 2) with hY
  have X1 : 1 < √3 * z := by nlinarith [(tau_sq (show i + 1 ≤ 240 by omega)).2]
  have Y1 : Y ≤ sin (q * hE) / Cc (i + 1) := by
    rw [hY, ← sqrt_mul (by norm_num)]
    refine sqrt_le_iff.2 ⟨div_nonneg (st0.trans st) c1'.le, ?_⟩
    rw [div_pow, ← st2]
    have := pow_le_pow_left₀ st0 st 2
    calc 3 * ((1 - z ^ 2) * sin |θ| ^ 2) = 3 * (1 - z ^ 2) * sin |θ| ^ 2 := by ring
      _ ≤ 1 / Cc (i + 1) ^ 2 * sin (q * hE) ^ 2 := mul_le_mul r2 this (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have key : 1 < cos (B * hE) * (√3 * z) + sin (B * hE) * -Y := by
    have a1 : tau (i + 1) * Cc B < cos (B * hE) * (√3 * z) := by rw [mul_comm]; exact mul_lt_mul_of_pos_left z1 cB
    have a2 := mul_le_mul_of_nonneg_left Y1 sB
    have a3 : sin (B * hE) * (sin (q * hE) / Cc (i + 1)) ≤ tau (i + 1) * Cc B - 1 := by
      rw [← mul_div_assoc, div_le_iff₀ c1']; unfold Row' at h; linarith
    linarith
  have := down X1 b0 b1 B'.le key
  rw [hY] at this
  linarith
end

/-! ### One interval of heights -/

/-- The ends of the marked arc, in ticks. -/
def endA (g1 i : ℕ) : ℤ := max (-i) (g1 - 479 + i)
def endZ (g0 i : ℕ) : ℤ := min i (g0 - i - 1)

/-- The part of the arc outside `[-q, q]`; inside. -/
def outer (A Z q : ℤ) : ℤ := Z - A - max 0 (min Z q - max A (-q))
def inner' (A Z q : ℤ) : ℤ := min Z q - max A (-q)

section
variable {B i g0 g1 : ℕ} {β g s ε : ℝ} (hB : B < 480) (hi : i < 240) (b0 : 0 ≤ β) (b1 : β ≤ B * hE) (hf : Fold s g ε) (h0 : g0 * hE ≤ g) (h1 : g ≤ g1 * hE) (hg : g0 ≤ 240)
include hB hi b0 b1 hf h0 h1 hg

/-- The cell of azimuths as the text has it, for either sign of the fold. -/
lemma cell_gen {σ : ℝ} (A Z q : ℤ) (hA : endA g1 i ≤ A) (hZ : Z ≤ endZ g0 i)
    (hy : ∀ z ∈ Ioo (tau (i + 1) / √3) (tau i / √3), ∀ θ : ℝ, A * hE < ε * θ → ε * θ < Z * hE → q * hE < |θ| → |θ| ≤ π / 2 →
      1 < √3 * (cos β * z + σ * (sin β * √((1 - z ^ 2) * sin θ ^ 2)))) :
    (tau i / √3 - tau (i + 1) / √3) * ((outer A Z q : ℤ) * hE) ≤ π * dir.real (Up σ β s ∩ {p | ht (ax 1) p ∈ Ioo (tau (i + 1) / √3) (tau i / √3)}) := by
  have p := hE_pos'
  have d := hE480
  have hπ := pi_pos
  have s0 : 0 < √3 := by positivity
  have t1 := tau_anti (show i ≤ i + 1 by omega) (by omega)
  have t2 := (tau_sq (show i + 1 ≤ 240 by omega)).2
  have ti : tau i / √3 ≤ 1 := by
    rw [div_le_one s0]; refine sqrt_le_sqrt ?_
    have := (Cc_ge (show i ≤ 240 by omega)).2
    have : 0 ≤ 1 / Cc i ^ 2 := by positivity
    linarith
  have A1 : (-(i:ℤ) : ℤ) ≤ A := (le_max_left _ _).trans hA
  have A2 : ((g1:ℤ) - 479 + i : ℤ) ≤ A := (le_max_right _ _).trans hA
  have Z1 : Z ≤ (i:ℤ) := hZ.trans (min_le_left _ _)
  have Z2 : Z ≤ (g0:ℤ) - i - 1 := hZ.trans (min_le_right _ _)
  have A1 : (-(i:ℝ)) ≤ A := by exact_mod_cast A1
  have A2 : (g1:ℝ) - 479 + i ≤ A := by exact_mod_cast A2
  have Z1 : (Z:ℝ) ≤ i := by exact_mod_cast Z1
  have Z2 : (Z:ℝ) ≤ g0 - i - 1 := by exact_mod_cast Z2
  have i1 : (i:ℝ) ≤ 480 := by exact_mod_cast (show i ≤ 480 by omega)
  have sc : ∀ {a b : ℝ}, a ≤ b → a * hE ≤ b * hE := fun h => mul_le_mul_of_nonneg_right h p.le
  have qu : ∀ z ∈ Ioo (tau (i + 1) / √3) (tau i / √3), ∀ θ : ℝ, A * hE < ε * θ → ε * θ < Z * hE → q * hE < |θ| → QU σ β s z (π / 2 + θ) := by
    intro z hz θ k1 k2 k3
    have a1 := sc A1; have a2 := sc A2; have a3 := sc Z1; have a4 := sc Z2; have a5 := sc i1
    obtain ⟨m1, m2, m3⟩ := mark_ok (θ := θ) hi hf h0 h1 hz (by linarith) (by linarith) (by linarith) (by linarith)
    have ab : |θ| ≤ π / 2 := by
      have : |θ| = |ε * θ| := by rcases hf.1 with e | e <;> rw [e] <;> simp
      rw [this, abs_le]; constructor <;> linarith
    have y := hy z hz θ k1 k2 k3 ab
    obtain ⟨-, -, z2, -, -⟩ := height hi hz
    refine ⟨z2, ?_, ?_, ?_, ?_⟩
    · rwa [show π / 2 + θ = θ + π / 2 by ring, sin_add_pi_div_two]
    · rwa [show s + π / 2 - (π / 2 + θ) = s - θ by ring]
    · rwa [show s + π / 2 - (π / 2 + θ) = s - θ by ring]
    · rwa [show π / 2 + θ = θ + π / 2 by ring, cos_add_pi_div_two, neg_sq]
  have out : ((outer A Z q : ℤ) : ℝ) * hE = Z * hE - A * hE - max 0 (min (Z * hE) (q * hE) - max (A * hE) (-(q * hE))) := by
    unfold outer; push_cast
    rw [← min_mul_of_nonneg _ _ p.le, ← neg_mul, ← max_mul_of_nonneg _ _ p.le, ← sub_mul, ← sub_mul, ← zero_mul hE, ← max_mul_of_nonneg _ _ p.le, ← sub_mul]
    simp
  have a1 := sc A1; have a3 := sc Z1; have a5 := sc i1
  rw [out]
  rcases hf.1 with e | e
  · exact cell_ge (div_nonneg (by linarith) s0.le) (div_le_div_of_nonneg_right t1 s0.le) ti (by linarith) (by linarith)
      fun z hz θ ht hq => qu z hz θ (by rw [e, one_mul]; exact ht.1) (by rw [e, one_mul]; exact ht.2) hq
  · have := cell_ge (σ := σ) (β := β) (s := s) (A := -(Z * hE)) (Z := -(A * hE)) (q := q * hE) (div_nonneg (by linarith) s0.le) (div_le_div_of_nonneg_right t1 s0.le) ti (by linarith) (by linarith)
      fun z hz θ ht hq => qu z hz θ (by rw [e]; linarith [ht.2]) (by rw [e]; linarith [ht.1]) hq
    have sw : min (-(A * hE)) (q * hE) - max (-(Z * hE)) (-(q * hE)) = min (Z * hE) (q * hE) - max (A * hE) (-(q * hE)) := by
      rw [max_neg_neg, ← neg_neg (q * hE), min_neg_neg, neg_neg]; ring
    rw [sw] at this
    refine le_trans (le_of_eq ?_) this
    ring

/-- **What the heights between `t_(i+1)` and `t_i` give.** -/
theorem cell_up {q q' : ℕ} (hq : 480 ≤ q ∨ Row B i q) (hq' : q' = 0 ∨ q' ≤ 480 ∧ Row' B i q') :
    (tau i / √3 - tau (i + 1) / √3) * (((max 0 (outer (endA g1 i) (endZ g0 i) q) + (if q' = 0 then 0 else max 0 (inner' (endA g1 i) (endZ g0 i) q')) : ℤ) : ℝ) * hE) ≤
      π * dir.real (Up 1 β s ∩ {p | ht (ax 1) p ∈ Ioo (tau (i + 1) / √3) (tau i / √3)}) +
      π * dir.real (Up (-1) β s ∩ {p | ht (ax 1) p ∈ Ioo (tau (i + 1) / √3) (tau i / √3)}) := by
  have p := hE_pos'
  have d := hE480
  have hπ := pi_pos
  have t1 := tau_anti (show i ≤ i + 1 by omega) (by omega)
  have w0 : 0 ≤ tau i / √3 - tau (i + 1) / √3 := sub_nonneg.2 (div_le_div_of_nonneg_right t1 (by positivity))
  have nn : ∀ σ, 0 ≤ π * dir.real (Up σ β s ∩ {p | ht (ax 1) p ∈ Ioo (tau (i + 1) / √3) (tau i / √3)}) := fun σ => mul_nonneg hπ.le measureReal_nonneg
  have mx : ∀ (n : ℤ) {R : ℝ}, 0 ≤ R → (tau i / √3 - tau (i + 1) / √3) * ((n : ℝ) * hE) ≤ R → (tau i / √3 - tau (i + 1) / √3) * (((max 0 n : ℤ) : ℝ) * hE) ≤ R := by
    intro n R R0 h
    rcases le_total 0 n with g | g
    · rwa [max_eq_right g]
    · rw [max_eq_left g]; simpa using R0
  have a1 := mx (outer (endA g1 i) (endZ g0 i) q) (nn 1) (cell_gen hB hi b0 b1 hf h0 h1 hg (σ := 1) _ _ q le_rfl le_rfl fun z hz θ _ _ k3 k4 => by
    rcases hq with hq | hq
    · exfalso
      have : (480:ℝ) * hE ≤ q * hE := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) p.le
      push_cast at k3; linarith
    · have q2 : q ≤ 480 := by
        by_contra n
        have : (480:ℝ) * hE ≤ q * hE := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 480 ≤ q)) p.le
        push_cast at k3; linarith
      exact up_one hB hi b0 b1 hz q2 hq (by exact_mod_cast k3) k4)
  have a2 : (tau i / √3 - tau (i + 1) / √3) * (((if q' = 0 then 0 else max 0 (inner' (endA g1 i) (endZ g0 i) q') : ℤ) : ℝ) * hE) ≤
      π * dir.real (Up (-1) β s ∩ {p | ht (ax 1) p ∈ Ioo (tau (i + 1) / √3) (tau i / √3)}) := by
    split_ifs with e
    · simpa using nn (-1)
    refine mx _ (nn (-1)) ?_
    obtain ⟨q1, q2⟩ := hq'.resolve_left e
    have := cell_gen hB hi b0 b1 hf h0 h1 hg (σ := -1) (max (endA g1 i) (-q')) (min (endZ g0 i) q') (-1) (le_max_left _ _) (min_le_left _ _) fun z hz θ k1 k2 _ _ => by
      refine up_two hB hi b0 b1 hz q1 q2 ?_
      have : |θ| = |ε * θ| := by rcases hf.1 with e | e <;> rw [e] <;> simp
      rw [this, abs_lt]
      push_cast at k1 k2
      constructor
      · refine lt_of_le_of_lt ?_ k1
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) p.le
      · exact lt_of_lt_of_le k2 (mul_le_mul_of_nonneg_right (min_le_right _ _) p.le)
    refine le_trans (le_of_eq ?_) this
    have : outer (max (endA g1 i) (-q')) (min (endZ g0 i) q') (-1) = inner' (endA g1 i) (endZ g0 i) q' := by
      unfold outer inner'
      rw [max_eq_left (a := (0:ℤ))]
      · ring
      · have : min (min (endZ g0 i) (q':ℤ)) (-1) ≤ -1 := min_le_right _ _
        have : - -1 ≤ max (max (endA g1 i) (-(q':ℤ))) (- -1) := le_max_right _ _
        omega
    rw [this]
  push_cast at a1 a2 ⊢
  rw [add_mul, mul_add]
  exact add_le_add a1 a2
end

end ExcludedRows
