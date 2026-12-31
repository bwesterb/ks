import FourBlockers.Fine
import FourBlockers.Statement
import ThreeForced.Three

/-!
# 057m, section 3: the last sector, the arcs in one strip of heights

Heights in `[j/1000, (j+1)/1000]`, `ρ² = 1 - t²`; the azimuth in units `fs = π/768`.  `arcU`: the third axis wins; `arcG`: the condition for `x₁` or `x₂`
(formula (3) of the text); `arcV`: `W₂`; `arcPQ`: `W₃`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace FourBlockers

variable {t ρ η : ℝ} {j : ℕ}

/-- Height and radius. -/
structure Cy (t ρ : ℝ) : Prop where
  t0 : 0 < t
  ρ0 : 0 < ρ
  sq : ρ ^ 2 = 1 - t ^ 2

theorem strip_sq (C : Cy t ρ) (h1 : (j : ℝ) / 1000 ≤ t) (h2 : t ≤ (j : ℝ) / 1000 + 1 / 1000) :
    (j : ℝ) ^ 2 ≤ 1000000 * t ^ 2 ∧ 1000000 * t ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
  have t0 := C.t0
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have a1 : (j : ℝ) ≤ 1000 * t := by linarith
  have a2 : 1000 * t ≤ j + 1 := by linarith
  constructor <;> nlinarith

/-- `κ`: the third axis wins its base. -/
theorem arcU (C : Cy t ρ) (h1 : (j : ℝ) / 1000 ≤ t) (h2 : t ≤ (j : ℝ) / 1000 + 1 / 1000) (η0 : 0 ≤ η) (c0 : 0 ≤ Real.cos η) (hη : ρ * Real.cos η ≤ t)
    {u : ℕ} (hu : u ≤ 384) (hj : (j + 1) ^ 2 < 1000000) (hc : u = 0 ∨ (j + 1) ^ 2 * 10 ^ 30 ≤ fl u ^ 2 * (1000000 - (j + 1) ^ 2)) : u * fs ≤ η := by
  rcases hc with rfl | hc
  · simpa using η0
  obtain ⟨s1, s2⟩ := strip_sq C h1 h2
  have hj' : ((j : ℝ) + 1) ^ 2 < 1000000 := by exact_mod_cast hj
  have hc' : ((j : ℝ) + 1) ^ 2 * 10 ^ 30 ≤ (fl u : ℝ) ^ 2 * (1000000 - ((j : ℝ) + 1) ^ 2) := by
    have : (((j + 1) ^ 2 * 10 ^ 30 : ℕ) : ℝ) ≤ ((fl u ^ 2 * (1000000 - (j + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le] at this
    push_cast at this; linarith
  refine le_fine hu η0 (by linarith) ?_ hc'
  have e1 : (ρ * Real.cos η) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (mul_nonneg C.ρ0.le c0) hη 2
  rw [mul_pow, C.sq] at e1
  have e2 : (1000000 - ((j : ℝ) + 1) ^ 2) * Real.cos η ^ 2 ≤ (1000000 - 1000000 * t ^ 2) * Real.cos η ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- What (3) says about `Z = |horizontal projection|` when the coefficient is at least the threshold. -/
def Thr (b c : ℝ) (β γ δ : ℕ) : Prop :=
  ∀ (t Z : ℝ) (n : ℕ), 0 ≤ Z → t ≤ (n : ℝ) / 1000 → 57735 / 100000 ≤ b * t - c * Z → δ * Z ≤ β * n - γ

theorem thr_core {b c b₀ c₀ t Z α : ℝ} (n : b ^ 2 + c ^ 2 = 1) (b0 : 0 ≤ b) (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hb₀ : 1 ≤ b₀ ^ 2 + c₀ ^ 2) (h0 : 0 ≤ b₀) (h1 : b₀ ≤ 1)
    (hZ : 0 ≤ Z) (α1 : 0 < α) (h : α ≤ b * t - c * Z) : c₀ * Z ≤ b₀ * t - α := by
  have α0 := α1.le
  have c0 : 0 < c := hc₀.trans_le hc
  have b1 : b ≤ b₀ := by refine le_of_sq_le_sq ?_ h0; nlinarith
  -- `c (1 - b₀) ≤ c₀ (1 - b)`
  have k1 : c * (1 - b₀) ≤ c₀ * (1 - b) := by
    have h2 : (1 - b₀) * (1 + b) ≤ c₀ * c := by
      have : (1 - b₀) * (1 + b) ≤ (1 - b₀) * (1 + b₀) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have h3 : c * (1 - b₀) * (1 + b) ≤ c₀ * (1 - b) * (1 + b) := by
      have := mul_le_mul_of_nonneg_left h2 c0.le
      calc c * (1 - b₀) * (1 + b) = c * ((1 - b₀) * (1 + b)) := by ring
        _ ≤ c * (c₀ * c) := this
        _ = c₀ * (1 - b) * (1 + b) := by linear_combination c₀ * n
    exact le_of_mul_le_mul_right h3 (by linarith)
  have hbt : α ≤ b * t := by have := mul_nonneg c0.le hZ; linarith
  have t0 : α ≤ t := by
    have b2 : b ≤ 1 := b1.trans h1
    rcases le_total 0 t with h | h
    · nlinarith
    · linarith [mul_nonneg b0 (neg_nonneg.2 h)]
  -- multiply by `c`
  have k2 : c * (c₀ * Z) ≤ c * (b₀ * t - α) := by
    have h2 : c₀ * (c * Z) ≤ c₀ * (b * t - α) := mul_le_mul_of_nonneg_left (by linarith) hc₀.le
    have h3 : (c - c₀) * α ≤ (c - c₀) * t := mul_le_mul_of_nonneg_left t0 (by linarith)
    have h4 := mul_le_mul_of_nonneg_right k1 (α0.trans t0)
    nlinarith
  exact le_of_mul_le_mul_left k2 c0

theorem thr20 {b c : ℝ} (n : b ^ 2 + c ^ 2 = 1) (b0 : 0 ≤ b) (hc : 1 / 5 ≤ c) : Thr b c 9798 5773500 2000000 := by
  intro t Z m hZ ht h
  have := thr_core (b₀ := 9798 / 10000) (c₀ := 1 / 5) n b0 (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) hZ (by norm_num) h
  push_cast; linarith

theorem thr17 {b c : ℝ} (n : b ^ 2 + c ^ 2 = 1) (b0 : 0 ≤ b) (hc : 17 / 100 ≤ c) : Thr b c 98545 57735000 17000000 := by
  intro t Z m hZ ht h
  have := thr_core (b₀ := 98545 / 100000) (c₀ := 17 / 100) n b0 (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) hZ (by norm_num) h
  push_cast; linarith

/-- The condition for `x₁` or `x₂` on the side where its horizontal part points away. -/
theorem arcG (C : Cy t ρ) (h2 : t ≤ (j : ℝ) / 1000 + 1 / 1000) (h1 : (j : ℝ) / 1000 ≤ t) (η0 : 0 ≤ η) (c0 : 0 ≤ Real.cos η) {b c : ℝ} {β γ δ : ℕ} (T : Thr b c β γ δ)
    (hη : 57735 / 100000 ≤ b * t - c * (ρ * Real.cos η)) {g : ℕ} (hg : g ≤ 384) (hj : (j + 1) ^ 2 < 1000000) (hδ : 0 < δ)
    (hc : g = 0 ∨ β * (j + 1) < γ ∨ (1000 * (β * (j + 1) - γ)) ^ 2 * 10 ^ 30 ≤ fl g ^ 2 * ((1000000 - (j + 1) ^ 2) * δ ^ 2)) : g * fs ≤ η := by
  have Z0 : 0 ≤ ρ * Real.cos η := mul_nonneg C.ρ0.le c0
  have k := T t _ (j + 1) Z0 (by push_cast; linarith) hη
  have δ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  rcases hc with rfl | hc | hc
  · simpa using η0
  · exfalso
    have : ((β * (j + 1) : ℕ) : ℝ) < γ := by exact_mod_cast hc
    push_cast at this k
    have := mul_nonneg δ0.le Z0
    linarith
  obtain ⟨s1, s2⟩ := strip_sq C h1 h2
  have hj' : ((j : ℝ) + 1) ^ 2 < 1000000 := by exact_mod_cast hj
  have hγ : γ ≤ β * (j + 1) := by
    have h3 : (γ : ℝ) ≤ β * ((j + 1 : ℕ) : ℝ) := by have := mul_nonneg δ0.le Z0; linarith
    exact_mod_cast h3
  set q : ℝ := (β : ℝ) * ((j : ℝ) + 1) - γ with hq
  have hc' : (1000 * q) ^ 2 * 10 ^ 30 ≤ (fl g : ℝ) ^ 2 * ((1000000 - ((j : ℝ) + 1) ^ 2) * (δ : ℝ) ^ 2) := by
    have : (((1000 * (β * (j + 1) - γ)) ^ 2 * 10 ^ 30 : ℕ) : ℝ) ≤ ((fl g ^ 2 * ((1000000 - (j + 1) ^ 2) * δ ^ 2) : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hγ, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le] at this
    push_cast at this; rw [hq]; linarith
  refine le_fine hg η0 (X := (1000000 - ((j : ℝ) + 1) ^ 2) * (δ : ℝ) ^ 2) (mul_pos (by linarith) (by positivity)) ?_ hc'
  have k' : δ * (ρ * Real.cos η) ≤ q := by rw [hq]; push_cast at k; linarith
  have e1 : (δ * (ρ * Real.cos η)) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (mul_nonneg δ0.le Z0) k' 2
  have e2 : (1000000 - ((j : ℝ) + 1) ^ 2) * (δ ^ 2 * Real.cos η ^ 2) ≤ (1000000 * ρ ^ 2) * (δ ^ 2 * Real.cos η ^ 2) :=
    mul_le_mul_of_nonneg_right (by rw [C.sq]; linarith) (by positivity)
  calc _ = (1000000 - ((j : ℝ) + 1) ^ 2) * (δ ^ 2 * Real.cos η ^ 2) := by ring
    _ ≤ _ := e2
    _ = 1000000 * (δ * (ρ * Real.cos η)) ^ 2 := by ring
    _ ≤ 1000000 * q ^ 2 := by linarith
    _ = _ := by ring

/-- `W₂`: a winner at a right angle to the third axis. -/
theorem arcV (C : Cy t ρ) (h1 : (j : ℝ) / 1000 ≤ t) (h2 : t ≤ (j : ℝ) / 1000 + 1 / 1000) (hη : |η| ≤ Real.pi) (c0 : 0 ≤ Real.cos η)
    (hw : 1 ≤ 3 * (ρ * Real.cos η) ^ 2) {v : ℕ} (hv : v ≤ 384) (hj : j ^ 2 < 1000000) (hc : fh v ^ 2 * (3 * (1000000 - j ^ 2)) ≤ 1000000 * 10 ^ 30) : |η| ≤ v * fs := by
  obtain ⟨s1, s2⟩ := strip_sq C h1 h2
  have hj' : (j : ℝ) ^ 2 < 1000000 := by exact_mod_cast hj
  have hc' : (fh v : ℝ) ^ 2 * (3 * (1000000 - (j : ℝ) ^ 2)) ≤ 1000000 * 10 ^ 30 := by
    have : ((fh v ^ 2 * (3 * (1000000 - j ^ 2)) : ℕ) : ℝ) ≤ ((1000000 * 10 ^ 30 : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le] at this
    push_cast at this; linarith
  refine fine_le hv hη (by rw [Real.cos_abs]; exact c0) (X := 3 * (1000000 - (j : ℝ) ^ 2)) (by linarith) ?_ hc'
  rw [Real.cos_abs]
  rw [mul_pow, C.sq] at hw
  have : (1000000 - 1000000 * t ^ 2) * Real.cos η ^ 2 ≤ (1000000 - (j : ℝ) ^ 2) * Real.cos η ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

set_option maxHeartbeats 1600000 in
/-- `W₃`: with `θ` the azimuth from the winner towards the horizontal part of the mates. -/
theorem arcPQ (C : Cy t ρ) (h1 : (j : ℝ) / 1000 ≤ t) (h2 : t ≤ (j : ℝ) / 1000 + 1 / 1000) {e d θ : ℝ} (e0 : 0 ≤ e) (d0 : 0 ≤ d)
    (ed : e ^ 2 + d ^ 2 = 1) (th : |θ| ≤ Real.pi / 2) (w1 : e * t + d * (ρ * Real.sin θ) ≤ ρ * Real.cos θ)
    (w2 : d * t - e * (ρ * Real.sin θ) ≤ ρ * Real.cos θ) {k P Q A B : ℕ} (k1 : (k : ℝ) ≤ 256 * d ^ 2) (k2 : 256 * d ^ 2 ≤ k + 1) (hk : k < 128)
    (hj : j ^ 2 < 1000000) (hP : P ≤ 384) (hQ : Q ≤ 384) (hA : A ≤ 384) (hB : B ≤ 384)
    (cP : fh P ^ 2 * ((1000000 - j ^ 2) * (257 + k)) ≤ j ^ 2 * (255 - k) * 10 ^ 30)
    (cQ : Q = 384 ∨ fh Q ^ 2 * ((1000000 - j ^ 2) * (512 - k)) ≤ j ^ 2 * k * 10 ^ 30)
    (cA : 256 * 10 ^ 30 ≤ fl A ^ 2 * (256 + k)) (cB : 256 * 10 ^ 30 ≤ fl B ^ 2 * (511 - k)) :
    Real.arctan e - Q * fs ≤ θ ∧ θ ≤ P * fs - Real.arctan d ∧ A * fs ≤ Real.arctan d ∧ B * fs ≤ Real.arctan e := by
  have hπ := Real.pi_pos
  obtain ⟨s1, s2⟩ := strip_sq C h1 h2
  have t0 := C.t0
  have r0 := C.ρ0
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk' : (k : ℝ) + 1 ≤ 128 := by exact_mod_cast hk
  have hj' : (j : ℝ) ^ 2 < 1000000 := by exact_mod_cast hj
  obtain ⟨t1, t2⟩ := abs_le.1 th
  -- the sizes of the two arcs
  have ha0 : ∀ z : ℝ, 0 ≤ z → 0 ≤ Real.arctan z := fun z hz => Real.arctan_nonneg.2 hz
  have ha1 : ∀ z : ℝ, Real.arctan z < Real.pi / 2 := Real.arctan_lt_pi_div_two
  have ca : ∀ z : ℝ, 0 < Real.cos (Real.arctan z) := Real.cos_arctan_pos
  have sa : ∀ z : ℝ, Real.sin (Real.arctan z) = z * Real.cos (Real.arctan z) := fun z => by
    rw [Real.sin_arctan, Real.cos_arctan]; ring
  have qa : ∀ z : ℝ, (1 + z ^ 2) * Real.cos (Real.arctan z) ^ 2 = 1 := fun z => by
    rw [Real.cos_sq_arctan]; have : (0 : ℝ) < 1 + z ^ 2 := by positivity
    field_simp
  have ρt : 1000000 * ρ ^ 2 ≤ 1000000 - (j : ℝ) ^ 2 := by rw [C.sq]; linarith
  -- squares at the ends: `X cos² ≥ Y`
  have ends : ∀ f g ω : ℝ, 0 ≤ f → 0 < g → 0 ≤ Real.cos ω → f * t * g ≤ ρ * Real.cos ω →
      (j : ℝ) ^ 2 * (f ^ 2 * g ^ 2) ≤ (1000000 - (j : ℝ) ^ 2) * Real.cos ω ^ 2 := by
    intro f g ω hf hg hc hle
    have q1 := pow_le_pow_left₀ (by positivity) hle 2
    have q2 : (j : ℝ) ^ 2 * (f ^ 2 * g ^ 2) ≤ 1000000 * t ^ 2 * (f ^ 2 * g ^ 2) := mul_le_mul_of_nonneg_right s1 (by positivity)
    have q3 : 1000000 * ρ ^ 2 * Real.cos ω ^ 2 ≤ (1000000 - (j : ℝ) ^ 2) * Real.cos ω ^ 2 := mul_le_mul_of_nonneg_right ρt (sq_nonneg _)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the lower end
    have e1 : Real.cos (Real.arctan e - θ) = (Real.cos θ + e * Real.sin θ) * Real.cos (Real.arctan e) := by
      rw [Real.cos_sub, sa]; ring
    have g0 := ca e
    have e2 : d * t * Real.cos (Real.arctan e) ≤ ρ * Real.cos (Real.arctan e - θ) := by
      rw [e1]
      have : d * t ≤ ρ * (Real.cos θ + e * Real.sin θ) := by linarith
      nlinarith
    have c0 : 0 ≤ Real.cos (Real.arctan e - θ) := by
      have : 0 ≤ ρ * Real.cos (Real.arctan e - θ) := le_trans (by positivity) e2
      exact nonneg_of_mul_nonneg_right this r0
    have hω : Real.arctan e - θ ≤ Real.pi := by linarith [ha1 e]
    suffices Real.arctan e - θ ≤ Q * fs by linarith
    rcases cQ with rfl | cQ
    · push_cast
      rw [← fs_half]
      by_contra hn
      push Not at hn
      have := Real.cos_neg_of_pi_div_two_lt_of_lt hn (by linarith)
      linarith
    · have cQ' : (fh Q : ℝ) ^ 2 * ((1000000 - (j : ℝ) ^ 2) * (512 - k)) ≤ (j : ℝ) ^ 2 * k * 10 ^ 30 := by
        have : ((fh Q ^ 2 * ((1000000 - j ^ 2) * (512 - k)) : ℕ) : ℝ) ≤ ((j ^ 2 * k * 10 ^ 30 : ℕ) : ℝ) := by exact_mod_cast cQ
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_sub (by omega)] at this
        push_cast at this; linarith
      refine fine_le hQ hω c0 (X := (1000000 - (j : ℝ) ^ 2) * (512 - k)) (Y := (j : ℝ) ^ 2 * k) (mul_pos (by linarith) (by linarith)) ?_ cQ'
      have h5 := ends d _ _ d0 g0 c0 e2
      have h6 := qa e
      -- `k ≤ (512 - k) d² cos² (arctan e)`
      have h7 : (k : ℝ) ≤ (512 - k) * (d ^ 2 * Real.cos (Real.arctan e) ^ 2) := by
        have h8 : (k : ℝ) * (1 + e ^ 2) ≤ (512 - k) * d ^ 2 := by nlinarith
        have h9 : (k : ℝ) * ((1 + e ^ 2) * Real.cos (Real.arctan e) ^ 2) ≤ (512 - k) * d ^ 2 * Real.cos (Real.arctan e) ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
        rw [h6] at h9; linarith
      have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (j : ℝ))
      have h11 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 512 - k by linarith)
      exact h10.trans ((le_of_eq (by ring)).trans (h11.trans (le_of_eq (by ring))))
  · -- the upper end
    have e1 : Real.cos (θ + Real.arctan d) = (Real.cos θ - d * Real.sin θ) * Real.cos (Real.arctan d) := by
      rw [Real.cos_add, sa]; ring
    have g0 := ca d
    have e2 : e * t * Real.cos (Real.arctan d) ≤ ρ * Real.cos (θ + Real.arctan d) := by
      rw [e1]
      have : e * t ≤ ρ * (Real.cos θ - d * Real.sin θ) := by linarith
      nlinarith
    have c0 : 0 ≤ Real.cos (θ + Real.arctan d) := by
      have : 0 ≤ ρ * Real.cos (θ + Real.arctan d) := le_trans (by positivity) e2
      exact nonneg_of_mul_nonneg_right this r0
    suffices θ + Real.arctan d ≤ P * fs by linarith
    have cP' : (fh P : ℝ) ^ 2 * ((1000000 - (j : ℝ) ^ 2) * (257 + k)) ≤ (j : ℝ) ^ 2 * (255 - k) * 10 ^ 30 := by
      have : ((fh P ^ 2 * ((1000000 - j ^ 2) * (257 + k)) : ℕ) : ℝ) ≤ ((j ^ 2 * (255 - k) * 10 ^ 30 : ℕ) : ℝ) := by exact_mod_cast cP
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    refine fine_le hP (by linarith [ha1 d]) c0 (X := (1000000 - (j : ℝ) ^ 2) * (257 + k)) (Y := (j : ℝ) ^ 2 * (255 - k))
      (mul_pos (by linarith) (by linarith)) ?_ cP'
    have h5 := ends e _ _ e0 g0 c0 e2
    have h6 := qa d
    have h7 : (255 - k : ℝ) ≤ (257 + k) * (e ^ 2 * Real.cos (Real.arctan d) ^ 2) := by
      have h8 : (255 - k : ℝ) * (1 + d ^ 2) ≤ (257 + k) * e ^ 2 := by nlinarith
      have h9 : (255 - k : ℝ) * ((1 + d ^ 2) * Real.cos (Real.arctan d) ^ 2) ≤ (257 + k) * e ^ 2 * Real.cos (Real.arctan d) ^ 2 := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
      rw [h6] at h9; linarith
    have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (j : ℝ))
    have h11 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 257 + k by linarith)
    exact h10.trans ((le_of_eq (by ring)).trans (h11.trans (le_of_eq (by ring))))
  · have cA' : (256 : ℝ) * 10 ^ 30 ≤ (fl A : ℝ) ^ 2 * (256 + k) := by exact_mod_cast cA
    refine le_fine hA (ha0 d d0) (X := 256 + k) (Y := 256) (by linarith) ?_ cA'
    have h6 := qa d
    nlinarith [sq_nonneg (Real.cos (Real.arctan d))]
  · have cB' : (256 : ℝ) * 10 ^ 30 ≤ (fl B : ℝ) ^ 2 * (511 - k) := by
      have : ((256 * 10 ^ 30 : ℕ) : ℝ) ≤ ((fl B ^ 2 * (511 - k) : ℕ) : ℝ) := by exact_mod_cast cB
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
      push_cast at this; linarith
    refine le_fine hB (ha0 e e0) (X := 511 - k) (Y := 256) (by linarith) ?_ cB'
    have h6 := qa e
    nlinarith [sq_nonneg (Real.cos (Real.arctan e))]

/-- `W₃`, the case that no direction is left. -/
theorem arcPQ_empty (C : Cy t ρ) (h1 : (j : ℝ) / 1000 ≤ t) (h2 : t ≤ (j : ℝ) / 1000 + 1 / 1000) {e d θ : ℝ} (e0 : 0 ≤ e) (ed : e ^ 2 + d ^ 2 = 1)
    (w1 : e * t + d * (ρ * Real.sin θ) ≤ ρ * Real.cos θ) {k : ℕ} (k2 : 256 * d ^ 2 ≤ k + 1) (hk : k < 128)
    (hj : j ^ 2 < 1000000) (hc : (1000000 - j ^ 2) * (257 + k) < j ^ 2 * (255 - k)) : False := by
  obtain ⟨s1, s2⟩ := strip_sq C h1 h2
  have t0 := C.t0
  have hk' : (k : ℝ) + 1 ≤ 128 := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hj' : (j : ℝ) ^ 2 < 1000000 := by exact_mod_cast hj
  have hc' : (1000000 - (j : ℝ) ^ 2) * (257 + k) < (j : ℝ) ^ 2 * (255 - k) := by
    have : (((1000000 - j ^ 2) * (257 + k) : ℕ) : ℝ) < ((j ^ 2 * (255 - k) : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_sub (by omega)] at this
    push_cast at this; linarith
  have q1 : (e * t) ^ 2 ≤ (ρ * (Real.cos θ - d * Real.sin θ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have q2 : (Real.cos θ - d * Real.sin θ) ^ 2 ≤ 1 + d ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ + d * Real.cos θ)]
  have q3 : (e * t) ^ 2 ≤ ρ ^ 2 * (1 + d ^ 2) := by
    rw [mul_pow] at q1
    rw [mul_pow] at q1 ⊢
    exact q1.trans (mul_le_mul_of_nonneg_left q2 (sq_nonneg _))
  rw [mul_pow, C.sq] at q3
  have a1 : (255 - k : ℝ) ≤ 256 * e ^ 2 := by linarith
  have a2 : 256 * (1 + d ^ 2) ≤ 257 + k := by linarith
  have a3 : (j : ℝ) ^ 2 * (255 - k) ≤ 1000000 * t ^ 2 * (256 * e ^ 2) := mul_le_mul s1 a1 (by linarith) (by positivity)
  have a4 : (1000000 - 1000000 * t ^ 2) * (256 * (1 + d ^ 2)) ≤ (1000000 - (j : ℝ) ^ 2) * (257 + k) :=
    mul_le_mul (by linarith) a2 (by positivity) (by linarith)
  nlinarith

end FourBlockers
