import FourBlockers.FineData
import ThreeForced.Strips

/-!
# A finer table of cosines: the unit `π/768`

`fl k ≤ 10¹⁵ cos (k π/768) ≤ fh k` for `k ≤ 384`, from the table of `TurnsHarmonic` (unit `π/384`) and the half angle.
-/

namespace FourBlockers

open ThreeForced (cl ch cl_le ch_ge st)

/-- Entry `k` of a list cut into pieces of 20. -/
def at20 (L : List (List ℕ)) (k : ℕ) : ℕ := (L.getD (k / 20) []).getD (k % 20) 0

def fl (k : ℕ) : ℕ := at20 dFL k
def fh (k : ℕ) : ℕ := at20 dFH k

/-- The unit of angle. -/
noncomputable def fs : ℝ := Real.pi / 768

theorem fs_pos : 0 < fs := by unfold fs; have := Real.pi_pos; positivity
theorem fs_half : Real.pi / 2 = 384 * fs := by unfold fs; ring
theorem fs_two : st = 2 * fs := by unfold fs st; ring

def OkT (m : ℕ) : Prop :=
  fl (2 * m) ≤ cl m ∧ ch m ≤ fh (2 * m) ∧
  (m = 192 ∨ fl (2 * m + 1) * 10 ^ 15 + ch (192 - m) * 4090604026500 ≤ cl m * 999991633444350 ∧
    ch m * 999991633444351 ≤ fh (2 * m + 1) * 10 ^ 15 + cl (192 - m) * 4090604026000)

instance : DecidablePred OkT := fun _ => by unfold OkT; infer_instance

set_option maxRecDepth 100000 in
theorem okT : ∀ m < 193, OkT m := by decide +kernel

/-- The cosine and the sine of the half unit. -/
theorem half_unit : 999991633444350 ≤ 10 ^ 15 * Real.cos fs ∧ 10 ^ 15 * Real.cos fs ≤ 999991633444351 ∧
    4090604026000 ≤ 10 ^ 15 * Real.sin fs ∧ 10 ^ 15 * Real.sin fs ≤ 4090604026500 := by
  have h1 := cl_le (k := 1) (by norm_num)
  have h2 := ch_ge (k := 1) (by norm_num)
  have e1 : (cl 1 : ℝ) = 999966533917400 ∨ (cl 1 : ℝ) = 999966533917401 := by
    have : cl 1 = 999966533917400 ∨ cl 1 = 999966533917401 := by decide +kernel
    exact_mod_cast this
  have e2 : (ch 1 : ℝ) = 999966533917401 ∨ (ch 1 : ℝ) = 999966533917402 := by
    have : ch 1 = 999966533917401 ∨ ch 1 = 999966533917402 := by decide +kernel
    exact_mod_cast this
  rw [Nat.cast_one, one_mul, fs_two, Real.cos_two_mul] at h1 h2
  have h1' : (999966533917400 : ℝ) ≤ 10 ^ 15 * (2 * Real.cos fs ^ 2 - 1) := by rcases e1 with e | e <;> rw [e] at h1 <;> linarith
  have h2' : 10 ^ 15 * (2 * Real.cos fs ^ 2 - 1) ≤ (999966533917402 : ℝ) := by rcases e2 with e | e <;> rw [e] at h2 <;> linarith
  have hs := Real.sin_sq_add_cos_sq fs
  have f0 := fs_pos
  have f1 := fs_half
  have hπ := Real.pi_pos
  have c0 : 0 ≤ Real.cos fs := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have s0 : 0 ≤ Real.sin fs := Real.sin_nonneg_of_nonneg_of_le_pi f0.le (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity); rw [mul_pow]; linarith
  · refine le_of_sq_le_sq ?_ (by positivity); rw [mul_pow]; linarith
  · refine le_of_sq_le_sq ?_ (by positivity); rw [mul_pow]; linarith
  · refine le_of_sq_le_sq ?_ (by positivity); rw [mul_pow]; linarith

theorem fine {k : ℕ} (hk : k ≤ 384) : (fl k : ℝ) ≤ 10 ^ 15 * Real.cos (k * fs) ∧ 10 ^ 15 * Real.cos (k * fs) ≤ fh k := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  obtain ⟨t1, t2, t3⟩ := okT m (by omega)
  have a1 := cl_le (k := m) (by omega)
  have a2 := ch_ge (k := m) (by omega)
  have b1 := cl_le (k := 192 - m) (by omega)
  have b2 := ch_ge (k := 192 - m) (by omega)
  have e : (((192 - m : ℕ) : ℝ)) * st = Real.pi / 2 - m * st := by
    rw [Nat.cast_sub (by omega), fs_two, fs_half]; push_cast; ring
  rw [e, Real.cos_pi_div_two_sub] at b1 b2
  rcases hm with rfl | rfl
  · have : ((2 * m : ℕ) : ℝ) * fs = m * st := by rw [fs_two]; push_cast; ring
    rw [this]
    have t1' : (fl (2 * m) : ℝ) ≤ cl m := by exact_mod_cast t1
    have t2' : (ch m : ℝ) ≤ fh (2 * m) := by exact_mod_cast t2
    constructor <;> linarith
  · obtain ⟨t3, t4⟩ := t3.resolve_left (by omega)
    have : ((2 * m + 1 : ℕ) : ℝ) * fs = m * st + fs := by rw [fs_two]; push_cast; ring
    rw [this, Real.cos_add]
    obtain ⟨u1, u2, u3, u4⟩ := half_unit
    have t3' : (fl (2 * m + 1) : ℝ) * 10 ^ 15 + ch (192 - m) * 4090604026500 ≤ cl m * 999991633444350 := by exact_mod_cast t3
    have t4' : (ch m : ℝ) * 999991633444351 ≤ fh (2 * m + 1) * 10 ^ 15 + cl (192 - m) * 4090604026000 := by exact_mod_cast t4
    have n1 : (0 : ℝ) ≤ cl m := Nat.cast_nonneg _
    have n2 : (0 : ℝ) ≤ cl (192 - m) := Nat.cast_nonneg _
    have p1 := mul_le_mul a1 u1 (by norm_num) (n1.trans a1)
    have p2 := mul_le_mul a2 u2 (le_trans (by norm_num) u1) (Nat.cast_nonneg _)
    have p3 := mul_le_mul b1 u3 (by norm_num) (n2.trans b1)
    have p4 := mul_le_mul b2 u4 (le_trans (by norm_num) u3) (Nat.cast_nonneg _)
    constructor <;> nlinarith

/-- `cos² ω ≥ Y/X` gives `ω ≤ k π/768`. -/
theorem fine_le {k : ℕ} (hk : k ≤ 384) {ω X Y : ℝ} (h1 : ω ≤ Real.pi) (hc : 0 ≤ Real.cos ω) (X0 : 0 < X)
    (h : Y ≤ X * Real.cos ω ^ 2) (ht : (fh k : ℝ) ^ 2 * X ≤ Y * 10 ^ 30) : ω ≤ k * fs := by
  by_contra hn
  push Not at hn
  have s0 : 0 ≤ (k : ℝ) * fs := mul_nonneg (Nat.cast_nonneg _) fs_pos.le
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi s0 h1 hn
  have h3 := (fine hk).2
  have h4 : (fh k : ℝ) ≤ 10 ^ 15 * Real.cos ω := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : (fh k : ℝ) ^ 2 * X ≤ (10 ^ 15 * Real.cos ω) ^ 2 * X := by nlinarith
    exact le_of_mul_le_mul_right h5 X0
  linarith

/-- `cos² ω ≤ Y/X` gives `ω ≥ k π/768`. -/
theorem le_fine {k : ℕ} (hk : k ≤ 384) {ω X Y : ℝ} (h1 : 0 ≤ ω) (X0 : 0 < X)
    (h : X * Real.cos ω ^ 2 ≤ Y) (ht : Y * 10 ^ 30 ≤ (fl k : ℝ) ^ 2 * X) : k * fs ≤ ω := by
  by_contra hn
  push Not at hn
  have hk' : (k : ℝ) ≤ 384 := by exact_mod_cast hk
  have s1 : (k : ℝ) * fs ≤ Real.pi := by have := fs_half; have := fs_pos; nlinarith
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi h1 s1 hn
  have h3 := (fine hk).1
  have h4 : 10 ^ 15 * Real.cos ω ≤ (fl k : ℝ) := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    have h5 : (10 ^ 15 * Real.cos ω) ^ 2 * X ≤ (fl k : ℝ) ^ 2 * X := by nlinarith
    exact le_of_mul_le_mul_right h5 X0
  linarith

/-! ### The checks -/

/-- Entry `i` of the row `k` of a table in four parts. -/
def row4 (a b c d : List (List (List ℕ))) (k i : ℕ) : ℕ :=
  at20 ((if k / 32 = 0 then a else if k / 32 = 1 then b else if k / 32 = 2 then c else d).getD (k % 32) []) i

def cP (k i : ℕ) : ℕ := row4 dP0 dP1 dP2 dP3 k i
def cQ (k i : ℕ) : ℕ := row4 dQ0 dQ1 dQ2 dQ3 k i
def cU := at20 dU
def cV := at20 dV
def cM := at20 dM
def cA := at20 dA
def cB := at20 dB

def OkU (i : ℕ) : Prop := cU i ≤ 384 ∧ (cU i = 0 ∨ (577 + i + 1) ^ 2 * 10 ^ 30 ≤ fl (cU i) ^ 2 * (1000000 - (577 + i + 1) ^ 2))
def OkV (i : ℕ) : Prop := cV i ≤ 384 ∧ fh (cV i) ^ 2 * (3 * (1000000 - (577 + i) ^ 2)) ≤ 1000000 * 10 ^ 30
/-- For the threshold `c₀` of a coefficient: `b₀ ≥ √(1 - c₀²)`; `(β (j+1) - γ)/δ = (b₀ (j+1)/1000 - 0.57735)/c₀`. -/
def OkG (β γ δ : ℕ) (g : ℕ → ℕ) (i : ℕ) : Prop :=
  g i ≤ 384 ∧ (g i = 0 ∨ β * (577 + i + 1) < γ ∨
    (1000 * (β * (577 + i + 1) - γ)) ^ 2 * 10 ^ 30 ≤ fl (g i) ^ 2 * ((1000000 - (577 + i + 1) ^ 2) * δ ^ 2))
def OkAB (k : ℕ) : Prop :=
  cA k ≤ 384 ∧ 256 * 10 ^ 30 ≤ fl (cA k) ^ 2 * (256 + k) ∧ cB k ≤ 384 ∧ 256 * 10 ^ 30 ≤ fl (cB k) ^ 2 * (511 - k)
def OkPQ (k i P Q : ℕ) : Prop :=
  (P = 999 ∧ ((1000000 - (577 + i) ^ 2) * (257 + k) < (577 + i) ^ 2 * (255 - k) ∨ 2 * cV i ≤ cM i)) ∨
  (P ≤ 384 ∧ Q ≤ 384 ∧ fh P ^ 2 * ((1000000 - (577 + i) ^ 2) * (257 + k)) ≤ (577 + i) ^ 2 * (255 - k) * 10 ^ 30 ∧
    (Q = 384 ∨ fh Q ^ 2 * ((1000000 - (577 + i) ^ 2) * (512 - k)) ≤ (577 + i) ^ 2 * k * 10 ^ 30) ∧ P + Q ≤ cM i + cA k + cB k)

instance : DecidablePred OkU := fun _ => by unfold OkU; infer_instance
instance : DecidablePred OkV := fun _ => by unfold OkV; infer_instance
instance (β γ δ : ℕ) (g : ℕ → ℕ) : DecidablePred (OkG β γ δ g) := fun _ => by unfold OkG; infer_instance
instance : DecidablePred OkAB := fun _ => by unfold OkAB; infer_instance
instance (k i P Q : ℕ) : Decidable (OkPQ k i P Q) := by unfold OkPQ; infer_instance

set_option maxRecDepth 1000000
theorem okU : ∀ i < 240, OkU i := by decide +kernel
theorem okV : ∀ i < 240, OkV i := by decide +kernel
theorem okG20 : ∀ i < 240, OkG 9798 5773500 2000000 (at20 dG20) i := by decide +kernel
theorem okG17 : ∀ i < 240, OkG 98545 57735000 17000000 (at20 dG17) i := by decide +kernel
theorem okAB : ∀ k < 128, OkAB k := by decide +kernel
theorem okPQ0 : ∀ k < 8, ∀ i < 240, OkPQ (0 + k) i (cP (0 + k) i) (cQ (0 + k) i) := by decide +kernel
theorem okPQ1 : ∀ k < 8, ∀ i < 240, OkPQ (8 + k) i (cP (8 + k) i) (cQ (8 + k) i) := by decide +kernel
theorem okPQ2 : ∀ k < 8, ∀ i < 240, OkPQ (16 + k) i (cP (16 + k) i) (cQ (16 + k) i) := by decide +kernel
theorem okPQ3 : ∀ k < 8, ∀ i < 240, OkPQ (24 + k) i (cP (24 + k) i) (cQ (24 + k) i) := by decide +kernel
theorem okPQ4 : ∀ k < 8, ∀ i < 240, OkPQ (32 + k) i (cP (32 + k) i) (cQ (32 + k) i) := by decide +kernel
theorem okPQ5 : ∀ k < 8, ∀ i < 240, OkPQ (40 + k) i (cP (40 + k) i) (cQ (40 + k) i) := by decide +kernel
theorem okPQ6 : ∀ k < 8, ∀ i < 240, OkPQ (48 + k) i (cP (48 + k) i) (cQ (48 + k) i) := by decide +kernel
theorem okPQ7 : ∀ k < 8, ∀ i < 240, OkPQ (56 + k) i (cP (56 + k) i) (cQ (56 + k) i) := by decide +kernel
theorem okPQ8 : ∀ k < 8, ∀ i < 240, OkPQ (64 + k) i (cP (64 + k) i) (cQ (64 + k) i) := by decide +kernel
theorem okPQ9 : ∀ k < 8, ∀ i < 240, OkPQ (72 + k) i (cP (72 + k) i) (cQ (72 + k) i) := by decide +kernel
theorem okPQ10 : ∀ k < 8, ∀ i < 240, OkPQ (80 + k) i (cP (80 + k) i) (cQ (80 + k) i) := by decide +kernel
theorem okPQ11 : ∀ k < 8, ∀ i < 240, OkPQ (88 + k) i (cP (88 + k) i) (cQ (88 + k) i) := by decide +kernel
theorem okPQ12 : ∀ k < 8, ∀ i < 240, OkPQ (96 + k) i (cP (96 + k) i) (cQ (96 + k) i) := by decide +kernel
theorem okPQ13 : ∀ k < 8, ∀ i < 240, OkPQ (104 + k) i (cP (104 + k) i) (cQ (104 + k) i) := by decide +kernel
theorem okPQ14 : ∀ k < 8, ∀ i < 240, OkPQ (112 + k) i (cP (112 + k) i) (cQ (112 + k) i) := by decide +kernel
theorem okPQ15 : ∀ k < 8, ∀ i < 240, OkPQ (120 + k) i (cP (120 + k) i) (cQ (120 + k) i) := by decide +kernel
theorem okPQ : ∀ k < 128, ∀ i < 240, OkPQ k i (cP k i) (cQ k i) := by
  intro k hk i hi
  obtain ⟨b, hb, r, hr, rfl⟩ : ∃ b < 16, ∃ r < 8, k = 8 * b + r := ⟨k / 8, by omega, k % 8, by omega, by omega⟩
  interval_cases b
  exacts [okPQ0 r hr i hi, okPQ1 r hr i hi, okPQ2 r hr i hi, okPQ3 r hr i hi, okPQ4 r hr i hi, okPQ5 r hr i hi, okPQ6 r hr i hi, okPQ7 r hr i hi, okPQ8 r hr i hi, okPQ9 r hr i hi, okPQ10 r hr i hi, okPQ11 r hr i hi, okPQ12 r hr i hi, okPQ13 r hr i hi, okPQ14 r hr i hi, okPQ15 r hr i hi]

/-- The width of a strip, in units, by the conditions for `x₁`, `x₂`, in the four quadrants; `g₁`, `g₂`: the tables of the two thresholds. -/
def wX (g₁ g₂ : ℕ → ℕ) (i : ℕ) : ℕ :=
  (384 - 2 * cU i) + (384 - (cU i + max (cU i) (g₂ i))) + (384 - (cU i + max (cU i) (g₁ i))) + (384 - (max (cU i) (g₂ i) + max (cU i) (g₁ i)))

/-- The width of a strip by the wins of a ray with `r` bases, on both sides. -/
def wY (r i : ℕ) : ℕ := 2 * min (r * cM i) (2 * cV i)

def wT (g₁ g₂ : ℕ → ℕ) (r₁ r₂ i : ℕ) : ℕ := min (wX g₁ g₂ i) (wY r₁ i + wY r₂ i)

/-- The three sums for `r₁ + r₂ - 2 = 0, 1, 2`. -/
def OkSum (g₁ g₂ : ℕ → ℕ) (a b c : ℕ) : Prop :=
  ∑ i ∈ Finset.range 240, wT g₁ g₂ 1 1 i ≤ a ∧ ∑ i ∈ Finset.range 240, wT g₁ g₂ 1 2 i ≤ b ∧
    ∑ i ∈ Finset.range 240, wT g₁ g₂ 2 1 i ≤ b ∧ ∑ i ∈ Finset.range 240, wT g₁ g₂ 2 2 i ≤ c

instance (g₁ g₂ : ℕ → ℕ) (a b c : ℕ) : Decidable (OkSum g₁ g₂ a b c) := by unfold OkSum; infer_instance

theorem sum2020 : OkSum (at20 dG20) (at20 dG20) 69920 90140 108792 := by decide +kernel
theorem sum1720 : OkSum (at20 dG17) (at20 dG20) 73716 94460 114898 := by decide +kernel
theorem sum2017 : OkSum (at20 dG20) (at20 dG17) 73716 94460 114898 := by decide +kernel
theorem sum1717 : OkSum (at20 dG17) (at20 dG17) 77348 98504 119360 := by decide +kernel

end FourBlockers
