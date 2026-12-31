import SharedRaySix.Integer
import SharedRaySix.Core

/-! No seventh base; what the arrangement says about the original rays. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree

namespace SharedRaySix

variable {V : Type} {v : V → E}

theorem met_pos : ∀ k i, 0 < met k i := by decide

/-- Proportional vectors with integer coordinates. -/
theorem real_prop {k : Fin 4} {r s : Fin 3 → ℤ} {c : ℝ} (h : real k r = c • real k s) :
    r 0 * s 1 = r 1 * s 0 ∧ r 0 * s 2 = r 2 * s 0 ∧ r 1 * s 2 = r 2 * s 1 := by
  have m : ∀ i, √(met k i : ℝ) ≠ 0 := fun i => by
    have := met_pos k i
    positivity
  unfold real at h
  rw [smul_vec] at h
  have h0 := congrArg (fun w : E => w 0) h
  have h1 := congrArg (fun w : E => w 1) h
  have h2 := congrArg (fun w : E => w 2) h
  simp only [vec_0, vec_1, vec_2] at h0 h1 h2
  have e0 : (r 0 : ℝ) = c * s 0 := mul_left_cancel₀ (m 0) (by linarith)
  have e1 : (r 1 : ℝ) = c * s 1 := mul_left_cancel₀ (m 1) (by linarith)
  have e2 : (r 2 : ℝ) = c * s 2 := mul_left_cancel₀ (m 2) (by linarith)
  refine ⟨?_, ?_, ?_⟩ <;> have : (0 : ℝ) = 0 := rfl
  · have : (r 0 * s 1 : ℝ) = r 1 * s 0 := by rw [e0, e1]; ring
    exact_mod_cast this
  · have : (r 0 * s 2 : ℝ) = r 2 * s 0 := by rw [e0, e2]; ring
    exact_mod_cast this
  · have : (r 1 * s 2 : ℝ) = r 2 * s 1 := by rw [e1, e2]; ring
    exact_mod_cast this

theorem common_line : ∀ k : Fin 4, ∀ a b : Fin 3, iA a 0 * iB k b 1 = iA a 1 * iB k b 0 ∧
    iA a 0 * iB k b 2 = iA a 2 * iB k b 0 ∧ iA a 1 * iB k b 2 = iA a 2 * iB k b 1 → a = 2 ∧ b = 2 := by decide

/-- The arrangement in integer coordinates. -/
def IntSame (v : V → E) (A B : Fin 3 → V) (C : Fin 4 → Fin 3 → V) (k : Fin 4) : Prop :=
  Same (fun a => v (A a)) (fun a => v (B a)) (fun i a => v (C i a)) (fun a => real k (iA a))
    (fun a => real k (iB k a)) (fun j a => real k (iC k j a))

theorem int_model (k : Fin 4) : Same (fun a => real k (iA a)) (fun a => real k (iB k a))
    (fun j a => real k (iC k j a)) axes (second (slope k)) (further k) :=
  ⟨LinearIsometryEquiv.refl ℝ E, 1, Or.inl ⟨int_A k, int_B k⟩, fun j => int_C k j⟩

theorem Arrangement.int {A B : Fin 3 → V} {C : Fin 4 → Fin 3 → V} {k : Fin 4} (h : Arrangement v A B C k) :
    IntSame v A B C k := h.trans (int_model k).symm

/-- What the arrangement says, ray by ray, with the common ray at its place. -/
structure Matched (v : V → E) (A B : Fin 3 → V) (C : Fin 4 → Fin 3 → V) (k : Fin 4) (U : E ≃ₗᵢ[ℝ] E)
    (σ : Equiv.Perm (Fin 4)) : Prop where
  X : ∃ r : ℝ, r ≠ 0 ∧ v (A 2) = r • U (real k (iA 2))
  AB : (∃ τ τ' : Equiv.Perm (Fin 3), τ 2 = 2 ∧ τ' 2 = 2 ∧ (∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (A a) = r • U (real k (iA (τ a)))) ∧
      ∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (B a) = r • U (real k (iB k (τ' a)))) ∨
    ∃ τ τ' : Equiv.Perm (Fin 3), τ 2 = 2 ∧ τ' 2 = 2 ∧ (∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (B a) = r • U (real k (iA (τ a)))) ∧
      ∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (A a) = r • U (real k (iB k (τ' a)))
  C : ∀ i, ∃ τ : Equiv.Perm (Fin 3), ∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (C i a) = r • U (real k (iC k (σ i) (τ a)))

theorem two_two {k : Fin 4} {U : E ≃ₗᵢ[ℝ] E} {w w' : E} {a b : Fin 3} (e : w = w')
    (h : ∃ r : ℝ, r ≠ 0 ∧ w = r • U (real k (iA a))) (h' : ∃ r : ℝ, r ≠ 0 ∧ w' = r • U (real k (iB k b))) :
    a = 2 ∧ b = 2 := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  refine common_line k a b (real_prop (k := k) (c := r⁻¹ * r') (U.injective ?_))
  rw [map_smul, mul_smul, ← h', ← e, h, smul_smul, inv_mul_cancel₀ hr, one_smul]

theorem IntSame.matched {A B : Fin 3 → V} {C : Fin 4 → Fin 3 → V} {k : Fin 4} (hS : SharedPair v A B)
    (h : IntSame v A B C k) : ∃ U σ, Matched v A B C k U σ := by
  obtain ⟨U, σ, h, hC⟩ := h
  refine ⟨U, σ, ?_⟩
  have e : v (A 2) = v (B 2) := by rw [hS.common]
  rcases h with ⟨⟨τ, h1⟩, τ', h2⟩ | ⟨⟨τ', h2⟩, τ, h1⟩
  · obtain ⟨t, t'⟩ := two_two e (h1 2) (h2 2)
    exact ⟨by have := h1 2; rwa [t] at this, Or.inl ⟨τ, τ', t, t', h1, h2⟩, hC⟩
  · obtain ⟨t, t'⟩ := two_two e.symm (h1 2) (h2 2)
    exact ⟨by have := h1 2; rw [t] at this; rw [e]; exact this, Or.inr ⟨τ, τ', t, t', h1, h2⟩, hC⟩

/-- The rays of the model come from rays. -/
theorem from_perm {k : Fin 4} {U : E ≃ₗᵢ[ℝ] E} {f : Fin 3 → V} {g : Fin 3 → Fin 3 → ℤ} {τ : Equiv.Perm (Fin 3)}
    (h : ∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (f a) = r • U (real k (g (τ a)))) (b : Fin 3) :
    ∃ a, τ a = b ∧ ∃ r : ℝ, r ≠ 0 ∧ U (real k (g b)) = r • v (f a) := by
  obtain ⟨r, hr, e⟩ := h (τ.symm b)
  rw [τ.apply_symm_apply] at e
  exact ⟨τ.symm b, τ.apply_symm_apply b, r⁻¹, inv_ne_zero hr, by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul]⟩

/-! ### Reduction to the parameters `v, t₁, t₂` -/

theorem reduce {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {q : Fin 3 → Fin 3 → ℝ}
    (orth : ∀ a b, a ≠ b → m 0 * q a 0 * q b 0 + m 1 * q a 1 * q b 1 + m 2 * q a 2 * q b 2 = 0)
    (hH : ∃ a, q a 2 = 0) (n0 : ∀ a, ¬(q a 1 = 0 ∧ q a 2 = 0)) (n1 : ∀ a, ¬(q a 0 = 0 ∧ q a 2 = 0))
    (n2 : ∀ a, ¬(q a 0 = 0 ∧ q a 1 = 0)) :
    ∃ (τ : Equiv.Perm (Fin 3)) (p t₁ t₂ : ℝ), p ≠ 0 ∧ m 2 * (t₁ * t₂) = -(m 0 + m 1 * p ^ 2) ∧
      (∃ c : ℝ, c ≠ 0 ∧ q (τ 0) 0 = c * (-m 1 * p) ∧ q (τ 0) 1 = c * m 0 ∧ q (τ 0) 2 = 0) ∧
      (∃ c : ℝ, c ≠ 0 ∧ q (τ 1) 0 = c ∧ q (τ 1) 1 = c * p ∧ q (τ 1) 2 = c * t₁) ∧
      (∃ c : ℝ, c ≠ 0 ∧ q (τ 2) 0 = c ∧ q (τ 2) 1 = c * p ∧ q (τ 2) 2 = c * t₂) := by
  obtain ⟨i, hi⟩ := hH
  obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin 3), τ 0 = i := ⟨Equiv.swap 0 i, by simp⟩
  have m0 := (hm 0).ne'
  have m1 := (hm 1).ne'
  have m2 := (hm 2).ne'
  have a0 : q (τ 0) 0 ≠ 0 := fun h => n1 _ ⟨h, hi⟩
  have b0 : q (τ 0) 1 ≠ 0 := fun h => n0 _ ⟨h, hi⟩
  have key : ∀ j, τ j ≠ τ 0 → q (τ j) 0 ≠ 0 ∧ q (τ j) 1 = q (τ j) 0 * (-(m 0 * q (τ 0) 0) / (m 1 * q (τ 0) 1)) := by
    intro j hj
    have o := orth _ _ hj
    rw [hi] at o
    constructor
    · intro h
      rw [h] at o
      have : m 1 * q (τ 0) 1 * q (τ j) 1 = 0 := by linarith
      exact n2 _ ⟨h, (mul_eq_zero.1 this).resolve_left (mul_ne_zero m1 b0)⟩
    · field_simp; linarith
  obtain ⟨a1, e1⟩ := key 1 (τ.injective.ne (by decide))
  obtain ⟨a2, e2⟩ := key 2 (τ.injective.ne (by decide))
  have o := orth _ _ (τ.injective.ne (show (1 : Fin 3) ≠ 2 by decide))
  have hp : -(m 0 * q (τ 0) 0) / (m 1 * q (τ 0) 1) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (mul_ne_zero m0 a0)) (mul_ne_zero m1 b0)
  refine ⟨τ, _, q (τ 1) 2 / q (τ 1) 0, q (τ 2) 2 / q (τ 2) 0, hp, ?_,
    ⟨q (τ 0) 1 / m 0, div_ne_zero b0 m0, ?_, by field_simp, hi⟩, ⟨_, a1, rfl, e1, by field_simp⟩,
    ⟨_, a2, rfl, e2, by field_simp⟩⟩
  · generalize -(m 0 * q (τ 0) 0) / (m 1 * q (τ 0) 1) = p at *
    rw [e1, e2] at o
    have : q (τ 1) 0 * q (τ 2) 0 * (m 2 * (q (τ 1) 2 / q (τ 1) 0 * (q (τ 2) 2 / q (τ 2) 0)) + (m 0 + m 1 * p ^ 2)) = 0 := by
      field_simp; linarith
    linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero a1 a2)]
  · field_simp

set_option maxHeartbeats 2000000 in
/-- **The seventh base in coordinates.** -/
theorem seventh_coords (k : Fin 4) {q : Fin 3 → Fin 3 → ℝ}
    (orth : ∀ a b, a ≠ b → (met k 0 : ℝ) * q a 0 * q b 0 + met k 1 * q a 1 * q b 1 + met k 2 * q a 2 * q b 2 = 0)
    (hH : ∃ a, q a 2 = 0)
    (nA : ∀ a b (c : ℝ), ¬(q a 0 = c * iA b 0 ∧ q a 1 = c * iA b 1 ∧ q a 2 = c * iA b 2))
    (nB : ∀ a b (c : ℝ), ¬(q a 0 = c * iB k b 0 ∧ q a 1 = c * iB k b 1 ∧ q a 2 = c * iB k b 2))
    (nC : ∀ a j b (c : ℝ), ¬(q a 0 = c * iC k j b 0 ∧ q a 1 = c * iC k j b 1 ∧ q a 2 = c * iC k j b 2))
    (meet : ∀ j, ∃ b a, (met k 0 : ℝ) * iC k j b 0 * q a 0 + met k 1 * iC k j b 1 * q a 1 +
      met k 2 * iC k j b 2 * q a 2 = 0) : False := by
  have hm : ∀ i, 0 < (met k i : ℝ) := fun i => by
    have := met_pos k i
    exact_mod_cast this
  obtain ⟨τ, p, t₁, t₂, hp, hM, ⟨c, c0, u0, u1, u2⟩, ⟨d, d0, v0, v1, v2⟩, ⟨f, f0, w0, w1, w2⟩⟩ :=
    reduce (m := fun i => (met k i : ℝ)) hm orth hH
      (fun a h => nA a 0 (q a 0) (by simp [iA, h.1, h.2])) (fun a h => nA a 1 (q a 1) (by simp [iA, h.1, h.2]))
      (fun a h => nA a 2 (q a 2) (by simp [iA, h.1, h.2]))
  have H : ∀ j, ∃ b, (iC k j b 1 : ℝ) = p * iC k j b 0 ∨
      (met k 0 : ℝ) * iC k j b 0 + met k 1 * iC k j b 1 * p + met k 2 * iC k j b 2 * t₁ = 0 ∨
      (met k 0 : ℝ) * iC k j b 0 + met k 1 * iC k j b 1 * p + met k 2 * iC k j b 2 * t₂ = 0 := by
    intro j
    obtain ⟨b, a, h⟩ := meet j
    refine ⟨b, ?_⟩
    rcases forall_perm τ a with rfl | rfl | rfl
    · left
      rw [u0, u1, u2] at h
      have : c * met k 0 * met k 1 * ((iC k j b 1 : ℝ) - p * iC k j b 0) = 0 := by linear_combination h
      linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero c0 (hm 0).ne') (hm 1).ne')]
    · right; left
      rw [v0, v1, v2] at h
      exact (mul_eq_zero.1 (show d * _ = 0 by linear_combination h)).resolve_left d0
    · right; right
      rw [w0, w1, w2] at h
      exact (mul_eq_zero.1 (show f * _ = 0 by linear_combination h)).resolve_left f0
  have bB : ∀ b (l : ℝ), ¬(-(met k 1 : ℝ) * p = l * iB k b 0 ∧ (met k 0 : ℝ) = l * iB k b 1 ∧ (0 : ℝ) = l * iB k b 2) := by
    rintro b l ⟨h0, h1, h2⟩
    exact nB (τ 0) b (c * l) ⟨by rw [u0, h0]; ring, by rw [u1, h1]; ring, by rw [u2, mul_assoc, ← h2]; ring⟩
  have o1 : ∀ j b (l : ℝ), ¬(1 = l * iC k j b 0 ∧ p = l * iC k j b 1 ∧ t₁ = l * iC k j b 2) := by
    rintro j b l ⟨h0, h1, h2⟩
    exact nC (τ 1) j b (d * l) ⟨by rw [v0, mul_assoc, ← h0, mul_one], by rw [v1, mul_assoc, ← h1],
      by rw [v2, mul_assoc, ← h2]⟩
  have o2 : ∀ j b (l : ℝ), ¬(1 = l * iC k j b 0 ∧ p = l * iC k j b 1 ∧ t₂ = l * iC k j b 2) := by
    rintro j b l ⟨h0, h1, h2⟩
    exact nC (τ 2) j b (f * l) ⟨by rw [w0, mul_assoc, ← h0, mul_one], by rw [w1, mul_assoc, ← h1],
      by rw [w2, mul_assoc, ← h2]⟩
  clear nA nB nC meet orth hH
  fin_cases k
  · have b0 : p ≠ 3 := fun h => bB 1 (2) (by simp [met, iB, h] <;> norm_num)
    have b1 : p ≠ -1 / 3 := fun h => bB 0 (2 / 3) (by simp [met, iB, h] <;> norm_num)
    refine seven_0 (t₁ := t₁) (t₂ := t₂) hp b0 b1 (by simp [met] at hM; linarith) ?_ ?_ ?_ ?_ ?_
    rotate_right
    · rintro s (h | h) (h' | h') rfl
      · exact o1 2 2 (-1) (by simp [iC, h, h'])
      · exact o1 0 2 (-1) (by simp [iC, h, h'])
      · exact o1 1 2 1 (by simp [iC, h, h'])
      · exact o1 3 2 1 (by simp [iC, h, h'])
    · obtain ⟨b, h⟩ := H 0
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 1
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 2
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 3
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
  · have b0 : p ≠ 2 := fun h => bB 1 1 (by simp [met, iB, h] <;> norm_num)
    have b1 : p ≠ -1 / 2 := fun h => bB 0 (1 / 2) (by simp [met, iB, h] <;> norm_num)
    refine seven_1 (t₁ := t₁) (t₂ := t₂) hp b0 b1 (by simp [met] at hM; linarith) ?_ ?_ ?_ ?_
    · obtain ⟨b, h⟩ := H 0
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 1
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 2
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 3
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
  · have b0 : p ≠ 1 := fun h => bB 1 1 (by simp [met, iB, h] <;> norm_num)
    have b1 : p ≠ -1 := fun h => bB 0 1 (by simp [met, iB, h] <;> norm_num)
    refine seven_2 (t₁ := t₁) (t₂ := t₂) hp b0 b1 (by simp [met] at hM; linarith) ?_ ?_ ?_ ?_
    · obtain ⟨b, h⟩ := H 0
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 1
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 2
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 3
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
  · have b0 : p ≠ 1 := fun h => bB 1 1 (by simp [met, iB, h] <;> norm_num)
    have b1 : p ≠ -2 := fun h => bB 0 2 (by simp [met, iB, h] <;> norm_num)
    refine seven_3 (t₁ := t₁) (t₂ := t₂) hp b0 b1 (by simp [met] at hM; linarith) ?_ ?_ ?_ ?_ ?_
    rotate_right
    · intro h
      exact ⟨fun h' => o1 3 2 1 (by simp [iC, h, h']), fun h' => o2 3 2 1 (by simp [iC, h, h'])⟩
    · obtain ⟨b, h⟩ := H 0
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 1
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 2
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)
    · obtain ⟨b, h⟩ := H 3
      unfold Hit
      fin_cases b <;> rcases h with h | h | h <;> simp [met, iC] at h <;>
        first
          | exact absurd (by linarith) hp | exact absurd (by linarith) b0 | exact absurd (by linarith) b1
          | (left; linarith) | (right; left; left; linarith) | (right; left; right; left; linarith)
          | (right; left; right; right; linarith) | (right; right; left; linarith)
          | (right; right; right; left; linarith) | (right; right; right; right; linarith)

/-! ### Back to the rays -/

/-- Five bases avoiding `X` are too many, so a further base uses `X`. -/
theorem uses {A B : Fin 3 → V} (hS : SharedPair v A B) {C : Fin 4 → Fin 3 → V} (hC : Further v A B C)
    (hav : ∀ i, ¬UsesX v A (C i)) {D : Fin 3 → V} (hD : IsBase v D) (dA : Apart A D) (dB : Apart B D)
    (dC : ∀ i, Apart (C i) D) (mA : Meet v A D) (mB : Meet v B D) (mC : ∀ i, Meet v (C i) D) :
    UsesX v A D := by
  by_contra hn
  have F : Further v A B (Fin.cons D C : Fin 5 → Fin 3 → V) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Fin.cases hD hC.base
    · exact Fin.cases dA hC.apartA
    · exact Fin.cases dB hC.apartB
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _ a b h; exact dC j b a h.symm
      · intro _; exact dC i
      · intro h; exact hC.apart i j (fun e => h (by rw [e]))
    · exact Fin.cases mA hC.meetA
    · exact Fin.cases mB hC.meetB
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _
        obtain ⟨a, b, h⟩ := mC j
        exact ⟨b, a, (real_inner_comm _ _).trans h⟩
      · intro _; exact mC i
      · intro h; exact hC.meet i j (fun e => h (by rw [e]))
  have h := at_most_four v A B hS _ F
  have all : {i | ¬UsesX v A ((Fin.cons D C : Fin 5 → Fin 3 → V) i)} = Set.univ :=
    Set.eq_univ_of_forall (Fin.cases hn hav)
  rw [all, Set.ncard_univ] at h
  simp at h

theorem no_seventh : NoSeventh := by
  intro V v A B hS C hC hav D hD dA dB dC mA mB mC
  obtain ⟨k, ar⟩ := arrangement hS hC hav
  obtain ⟨U, σ, M⟩ := ar.int.matched hS
  have hx := hS.rays
  have m : ∀ i, √(met k i : ℝ) ≠ 0 := fun i => by
    have := met_pos k i
    positivity
  have mm : ∀ i, √((met k i : ℝ)) * √((met k i : ℝ)) = met k i := fun i => Real.mul_self_sqrt (Nat.cast_nonneg _)
  let q : Fin 3 → Fin 3 → ℝ := fun a i => U.symm (v (D a)) i / √(met k i : ℝ)
  have hq : ∀ a, U.symm (v (D a)) = vec (√(met k 0 : ℝ) * q a 0) (√(met k 1 : ℝ) * q a 1) (√(met k 2 : ℝ) * q a 2) :=
    fun a => ext3 (by simp only [vec_0, q]; field_simp [m 0]) (by simp only [vec_1, q]; field_simp [m 1])
      (by simp only [vec_2, q]; field_simp [m 2])
  have inn : ∀ a r, ⟪U (real k r), v (D a)⟫_ℝ =
      (met k 0 : ℝ) * r 0 * q a 0 + met k 1 * r 1 * q a 1 + met k 2 * r 2 * q a 2 := by
    intro a r
    rw [← U.symm.inner_map_map, U.symm_apply_apply, hq, real, inner_vec]
    linear_combination (r 0 * q a 0 : ℝ) * mm 0 + (r 1 * q a 1 : ℝ) * mm 1 + (r 2 * q a 2 : ℝ) * mm 2
  -- a ray of the model that belongs to a base apart from `D` is on no line of `D`
  have npar : ∀ {f : Fin 3 → V} {g : Fin 3 → Fin 3 → ℤ} {τ : Equiv.Perm (Fin 3)},
      (∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (f a) = r • U (real k (g (τ a)))) → Apart f D →
      ∀ a b (c : ℝ), ¬(q a 0 = c * g b 0 ∧ q a 1 = c * g b 1 ∧ q a 2 = c * g b 2) := by
    rintro f g τ h hap a b c ⟨h0, h1, h2⟩
    obtain ⟨a', -, r, hr, e⟩ := from_perm h b
    refine hx.2 (f a') (D a) (hap a' a) (c * r) ?_
    rw [mul_smul, ← e, ← map_smul]
    apply U.symm.injective
    rw [U.symm_apply_apply, hq, h0, h1, h2, real, smul_vec]
    apply vec_congr <;> ring
  have contact : ∀ {f : Fin 3 → V} {g : Fin 3 → Fin 3 → ℤ} {τ : Equiv.Perm (Fin 3)},
      (∀ a, ∃ r : ℝ, r ≠ 0 ∧ v (f a) = r • U (real k (g (τ a)))) → Meet v f D →
      ∃ b a, (met k 0 : ℝ) * g b 0 * q a 0 + met k 1 * g b 1 * q a 1 + met k 2 * g b 2 * q a 2 = 0 := by
    rintro f g τ h ⟨a, b, H⟩
    obtain ⟨r, hr, e⟩ := h a
    refine ⟨τ a, b, ?_⟩
    rw [e, inner_smul_left, conj_trivial] at H
    rw [← inn]
    exact (mul_eq_zero.1 H).resolve_left hr
  have both : (∀ a b (c : ℝ), ¬(q a 0 = c * iA b 0 ∧ q a 1 = c * iA b 1 ∧ q a 2 = c * iA b 2)) ∧
      ∀ a b (c : ℝ), ¬(q a 0 = c * iB k b 0 ∧ q a 1 = c * iB k b 1 ∧ q a 2 = c * iB k b 2) := by
    rcases M.AB with ⟨τ, τ', -, -, h1, h2⟩ | ⟨τ, τ', -, -, h1, h2⟩
    · exact ⟨npar h1 dA, npar h2 dB⟩
    · exact ⟨npar h1 dB, npar h2 dA⟩
  refine seventh_coords k (q := q) ?_ ?_ both.1 both.2 ?_ ?_
  · intro a b hab
    have := hD a b hab
    rw [← U.symm.inner_map_map, hq, hq, inner_vec] at this
    linear_combination this - (q a 0 * q b 0 : ℝ) * mm 0 - (q a 1 * q b 1 : ℝ) * mm 1 - (q a 2 * q b 2 : ℝ) * mm 2
  · obtain ⟨a, h⟩ := uses hS hC hav hD dA dB dC mA mB mC
    obtain ⟨r, hr, e⟩ := M.X
    refine ⟨a, ?_⟩
    rw [e, inner_smul_right, real_inner_comm] at h
    have h := (mul_eq_zero.1 h).resolve_left hr
    rw [inn] at h
    have : (met k 2 : ℝ) ≠ 0 := by have := met_pos k 2; positivity
    simp only [iA, Matrix.cons_val] at h
    have h : (met k 2 : ℝ) * q a 2 = 0 := by simpa using h
    exact (mul_eq_zero.1 h).resolve_left this
  · intro a j
    obtain ⟨τ, h⟩ := M.C (σ.symm j)
    rw [σ.apply_symm_apply] at h
    exact npar h (dC _) a
  · intro j
    obtain ⟨τ, h⟩ := M.C (σ.symm j)
    rw [σ.apply_symm_apply] at h
    exact contact h (mC _)

end SharedRaySix
