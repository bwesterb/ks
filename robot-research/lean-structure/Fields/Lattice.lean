import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Integral frames of a rational ternary form

`Fr B a b c f g h`: three vectors with whole-number inner products
`u·u = a, v·v = b, w·w = c, u·v = f, v·w = g, u·w = h`; `dt` is the determinant.
Descent at a prime `p` dividing `dt`, then Hermite reduction at determinant 1.
-/

namespace Fields

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def Fr (B : LinearMap.BilinForm ℚ V) (a b c f g h : ℤ) : Prop :=
  ∃ u v w : V, B u u = a ∧ B v v = b ∧ B w w = c ∧ B u v = f ∧ B v w = g ∧ B u w = h

def dt (a b c f g h : ℤ) : ℤ := a * b * c + 2 * f * g * h - a * g ^ 2 - b * h ^ 2 - c * f ^ 2

variable {B : LinearMap.BilinForm ℚ V}

section ops
variable (hs : ∀ u v, B u v = B v u) {a b c f g h : ℤ}
include hs

theorem Fr.swap01 (H : Fr B a b c f g h) : Fr B b a c f h g := by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩ := H
  exact ⟨v, u, w, h2, h1, h3, by rw [hs]; exact h4, h6, h5⟩

theorem Fr.swap12 (H : Fr B a b c f g h) : Fr B a c b h g f := by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩ := H
  exact ⟨u, w, v, h1, h3, h2, h6, by rw [hs]; exact h5, h4⟩

theorem Fr.add (H : Fr B a b c f g h) (k l : ℤ) :
    Fr B (a + 2 * k * f + 2 * l * h + k ^ 2 * b + 2 * k * l * g + l ^ 2 * c) b c
      (f + k * b + l * g) g (h + k * g + l * c) := by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩ := H
  refine ⟨u + (k : ℚ) • v + (l : ℚ) • w, v, w, ?_, h2, h3, ?_, h5, ?_⟩ <;>
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs v u, hs w u, hs w v, h1, h2, h3, h4, h5, h6]
    push_cast; ring

omit hs in
theorem Fr.div {p : ℤ} (hp : p ≠ 0) (H : Fr B (p ^ 2 * a) b c (p * f) g (p * h)) :
    Fr B a b c f g h := by
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩ := H
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  refine ⟨(p : ℚ)⁻¹ • u, v, w, ?_, h2, h3, ?_, h5, ?_⟩ <;>
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h1, h4, h6]
    push_cast; field_simp

end ops

/-- A row that is 0 modulo `p`, first case. -/
theorem kernel_aux (hs : ∀ u v, B u v = B v u) {p : ℕ} [Fact p.Prime] {a b c f g h : ℤ}
    (H : Fr B a b c f g h) (x y z : ZMod p) (hx : x ≠ 0)
    (e1 : (a : ZMod p) * x + f * y + h * z = 0) (e2 : (f : ZMod p) * x + b * y + g * z = 0)
    (e3 : (h : ZMod p) * x + g * y + c * z = 0) :
    ∃ a' b' c' f' g' h', Fr B a' b' c' f' g' h' ∧ dt a' b' c' f' g' h' = dt a b c f g h ∧
      (p : ℤ) ∣ a' ∧ (p : ℤ) ∣ f' ∧ (p : ℤ) ∣ h' := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (y / x)
  obtain ⟨l, hl⟩ := ZMod.intCast_surjective (z / x)
  have hk' : (k : ZMod p) * x = y := by rw [hk]; field_simp
  have hl' : (l : ZMod p) * x = z := by rw [hl]; field_simp
  have E1 : (a : ZMod p) + k * f + l * h = 0 := by
    apply mul_right_cancel₀ hx; rw [zero_mul, ← e1, ← hk', ← hl']; ring
  have E2 : (f : ZMod p) + k * b + l * g = 0 := by
    apply mul_right_cancel₀ hx; rw [zero_mul, ← e2, ← hk', ← hl']; ring
  have E3 : (h : ZMod p) + k * g + l * c = 0 := by
    apply mul_right_cancel₀ hx; rw [zero_mul, ← e3, ← hk', ← hl']; ring
  refine ⟨_, _, _, _, _, _, H.add hs k l, by unfold dt; ring, ?_, ?_, ?_⟩ <;>
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] <;> push_cast
  · linear_combination E1 + (k : ZMod p) * E2 + (l : ZMod p) * E3
  · exact E2
  · exact E3

theorem kernel (hs : ∀ u v, B u v = B v u) {p : ℕ} [Fact p.Prime] {a b c f g h : ℤ}
    (H : Fr B a b c f g h) (hd : (p : ℤ) ∣ dt a b c f g h) :
    ∃ a' b' c' f' g' h', Fr B a' b' c' f' g' h' ∧ dt a' b' c' f' g' h' = dt a b c f g h ∧
      (p : ℤ) ∣ a' ∧ (p : ℤ) ∣ f' ∧ (p : ℤ) ∣ h' := by
  have h0 : (!![(a : ZMod p), f, h; f, b, g; h, g, c]).det = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    rw [Matrix.det_fin_three]; simp [dt] at this ⊢; linear_combination this
  obtain ⟨x, hx, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have e1 := congrFun h1 0
  have e2 := congrFun h1 1
  have e3 := congrFun h1 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e1 e2 e3
  by_cases x0 : x 0 = 0
  · by_cases x1 : x 1 = 0
    · have x2 : x 2 ≠ 0 := fun x2 => hx (by ext i; fin_cases i <;> simp [x0, x1, x2])
      obtain ⟨a', b', c', f', g', h', F, D, R⟩ := kernel_aux hs ((H.swap12 hs).swap01 hs)
        (x 2) (x 0) (x 1) x2 (by linear_combination e3) (by linear_combination e1)
        (by linear_combination e2)
      exact ⟨a', b', c', f', g', h', F, by rw [D]; unfold dt; ring, R⟩
    · obtain ⟨a', b', c', f', g', h', F, D, R⟩ := kernel_aux hs (H.swap01 hs)
        (x 1) (x 0) (x 2) x1 (by linear_combination e2) (by linear_combination e1)
        (by linear_combination e3)
      exact ⟨a', b', c', f', g', h', F, by rw [D]; unfold dt; ring, R⟩
  · exact kernel_aux hs H _ _ _ x0 e1 e2 e3

/-- The descent succeeded. -/
def Down (B : LinearMap.BilinForm ℚ V) (p : ℕ) (d : ℤ) : Prop :=
  ∃ a b c f g h, Fr B a b c f g h ∧ (p : ℤ) ^ 2 * dt a b c f g h = d

theorem down_of (p : ℕ) [hp : Fact p.Prime] {a b c f g h : ℤ}
    (H : Fr B a b c f g h) (ha : (p : ℤ) ^ 2 ∣ a) (hf : (p : ℤ) ∣ f) (hh : (p : ℤ) ∣ h) :
    Down B p (dt a b c f g h) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨h, rfl⟩ := hh
  exact ⟨a, b, c, f, g, h, H.div (by exact_mod_cast hp.out.ne_zero), by unfold dt; ring⟩

/-- All entries divisible by `p`, determinant divisible by `p ^ 4`. -/
theorem down_all (hs : ∀ u v, B u v = B v u) (p : ℕ) [hp : Fact p.Prime] {a b c f g h : ℤ}
    (H : Fr B (p * a) (p * b) (p * c) (p * f) (p * g) (p * h)) (hd : (p : ℤ) ∣ dt a b c f g h) :
    Down B p (dt (p * a) (p * b) (p * c) (p * f) (p * g) (p * h)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have H' : Fr ((p : ℚ)⁻¹ • B) a b c f g h := by
    obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩ := H
    refine ⟨u, v, w, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [LinearMap.smul_apply, smul_eq_mul, h1, h2, h3, h4, h5, h6] <;>
      push_cast <;> field_simp
  obtain ⟨a', b', c', f', g', h', F, D, ⟨a'', rfl⟩, -, -⟩ :=
    kernel (by intro u v; simp [hs u v]) H' hd
  have F' : Fr B (p * (p * a'')) (p * b') (p * c') (p * f') (p * g') (p * h') := by
    obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6⟩ := F
    simp only [LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hp0] at h1 h2 h3 h4 h5 h6
    exact ⟨u, v, w, by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring,
      by rw [h3]; push_cast; ring, by rw [h4]; push_cast; ring, by rw [h5]; push_cast; ring,
      by rw [h6]; push_cast; ring⟩
  have := down_of p F' ⟨a'', by ring⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
  convert this using 1
  have e1 : ∀ a b c f g h : ℤ, dt (p * a) (p * b) (p * c) (p * f) (p * g) (p * h)
      = p ^ 3 * dt a b c f g h := by intros; unfold dt; ring
  rw [e1, e1, D]

end Fields
