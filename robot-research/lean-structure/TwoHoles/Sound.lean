import TwoHoles.Runs
import Mathlib.Tactic

/-! # The integer check of 052d, section 4: soundness -/

set_option linter.deprecated false

namespace TwoHoles.Check

lemma seq_eq {β : Type} (n : ℕ) (f : ℕ → β) : seq n f = f n := by cases n <;> rfl

lemma tup_eq (g : Fin 5 → ℕ) : tup (g 0) (g 1) (g 2) (g 3) (g 4) = g := by funext i; fin_cases i <;> rfl

lemma force_eq {β : Type} (g : Fin 5 → ℕ) (k : (Fin 5 → ℕ) → β) : force g k = k g := by
  simp only [force, seq_eq, tup_eq]

lemma all5_iff (p : Fin 5 → Bool) : all5 p = true ↔ ∀ i, p i = true := by
  simp only [all5, Bool.and_eq_true]
  exact ⟨fun h i => by fin_cases i; exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2], fun h => ⟨h 0, h 1, h 2, h 3, h 4⟩⟩

lemma allB_spec : ∀ n lo (p : ℕ → Bool), allB n lo p = true → ∀ i, lo ≤ i → i < lo + n → p i = true
  | 0, lo, p, _, i, h1, h2 => by omega
  | n + 1, lo, p, h, i, h1, h2 => by
    rw [allB, seq_eq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · exact e ▸ h.1
    · exact allB_spec n (lo + 1) p h.2 i e (by omega)

/-- What geometry gives for a pentagon that meets every odd hole: `p i = rᵢ₊₁ - eᵢ`, `q i = rᵢ₋₁ - eᵢ₋₁`. -/
structure Sys (p q a f : Fin 5 → ℕ) (t : Fin 5 → ℝ) : Prop where
  t0 : ∀ i, 0 ≤ t i
  t1 : ∀ i, t i ≤ 1
  four : ∀ i, t i = (1 - t (i + 3)) * (1 - t (i + 2))
  three : ∃ K K' : Fin 5 → ℝ, (∀ i, 1 < K i ∧ 1 < K' i ∧ K i ≤ f i + a (i + 4) + a i * t i + p i * (1 - t i) ∧
    K' i ≤ f i + a i + a (i + 4) * t i + q i * (1 - t i)) ∧ ∀ i, t i ≤ (1 - 1 / K (i + 1)) * (1 - 1 / K' (i + 4))

lemma cS : (S : ℝ) = 1000 := by norm_num [S]

lemma aff_le {m a L H : ℕ} {t : ℝ} (h1 : (L : ℝ) ≤ 1000 * t) (h2 : 1000 * t ≤ H) (h3 : H ≤ S) : 1000 * (m * (1 - t) + a * t) ≤ aff m a L H := by
  have hL : L ≤ S := by
    have : (L : ℝ) ≤ S := h1.trans (h2.trans (by exact_mod_cast h3))
    exact_mod_cast this
  unfold aff
  split_ifs with h
  · have h : (a : ℝ) ≤ m := by exact_mod_cast h
    push_cast [hL]; rw [cS]; nlinarith
  · have h : (m : ℝ) ≤ a := by exact_mod_cast (not_le.1 h).le
    push_cast [h3]; rw [cS]; nlinarith

lemma sub_ge (m n : ℕ) : (m : ℝ) - n ≤ ((m - n : ℕ) : ℝ) := by
  have : m ≤ (m - n) + n := by omega
  have : (m : ℝ) ≤ ((m - n : ℕ) : ℝ) + n := by exact_mod_cast this
  linarith

lemma stepH {A B : ℕ} {K K' t : ℝ} (hK : 1 < K) (hK' : 1 < K') (hA : 1000 * K ≤ A) (hB : 1000 * K' ≤ B) (ht : t ≤ (1 - 1 / K) * (1 - 1 / K')) :
    1000 * t ≤ ((S - S * (S * A + S * B - S * S) / (A * B) : ℕ) : ℝ) := by
  have a0 : (1000 : ℝ) < A := by linarith
  have b0 : (1000 : ℝ) < B := by linarith
  have q1 : 1000 / (A : ℝ) ≤ 1 / K := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have q2 : 1000 / (B : ℝ) ≤ 1 / K' := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have l1 : 1 / K < 1 := by rw [div_lt_one (by linarith)]; exact hK
  have l2 : 1 / K' < 1 := by rw [div_lt_one (by linarith)]; exact hK'
  have m1 : (1 - 1 / K) * (1 - 1 / K') ≤ (1 - 1000 / A) * (1 - 1000 / B) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hs : S * S ≤ S * A + S * B := by
    have : S < A := by have : (S : ℝ) < A := by rw [cS]; exact a0
                       exact_mod_cast this
    nlinarith
  refine le_trans ?_ (sub_ge _ _)
  have d := Nat.cast_div_le (α := ℝ) (m := S * (S * A + S * B - S * S)) (n := A * B)
  have e : ((S * (S * A + S * B - S * S) : ℕ) : ℝ) / ((A * B : ℕ) : ℝ) = 1000 * (1 - (1 - 1000 / A) * (1 - 1000 / B)) := by
    push_cast [hs]; rw [cS]
    have : (A : ℝ) ≠ 0 := by linarith
    have : (B : ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [e] at d
  rw [cS]
  linarith

lemma stepL {H H' : ℕ} {t u v : ℝ} (h : t = (1 - u) * (1 - v)) (hu : 1000 * u ≤ H) (hv : 1000 * v ≤ H') (h1 : H ≤ S) (h2 : H' ≤ S) :
    (((S - H) * (S - H') / S : ℕ) : ℝ) ≤ 1000 * t := by
  refine Nat.cast_div_le.trans ?_
  push_cast [h1, h2]
  have c1 : (H : ℝ) ≤ 1000 := by rw [← cS]; exact_mod_cast h1
  have c2 : (H' : ℝ) ≤ 1000 := by rw [← cS]; exact_mod_cast h2
  rw [cS, div_le_iff₀ (by norm_num), h]
  have := mul_le_mul (show 1000 - (H : ℝ) ≤ 1000 * (1 - u) by linarith) (show 1000 - (H' : ℝ) ≤ 1000 * (1 - v) by linarith) (by linarith) (by linarith)
  linarith

lemma stepH' {L L' : ℕ} {t u v : ℝ} (h : t = (1 - u) * (1 - v)) (hu : (L : ℝ) ≤ 1000 * u) (hv : (L' : ℝ) ≤ 1000 * v) (u1 : u ≤ 1) (v1 : v ≤ 1) :
    1000 * t ≤ ((S - (S * S - (S - L) * (S - L')) / S : ℕ) : ℝ) := by
  have h1 : L ≤ S := by have : (L : ℝ) ≤ S := by rw [cS]; linarith
                        exact_mod_cast this
  have h2 : L' ≤ S := by have : (L' : ℝ) ≤ S := by rw [cS]; linarith
                         exact_mod_cast this
  refine le_trans ?_ (sub_ge _ _)
  have d := Nat.cast_div_le (α := ℝ) (m := S * S - (S - L) * (S - L')) (n := S)
  have hh : (S - L) * (S - L') ≤ S * S := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  push_cast [hh, h1, h2] at d ⊢
  rw [cS] at d ⊢
  have := mul_le_mul (show 1000 * (1 - u) ≤ 1000 - (L : ℝ) by linarith) (show 1000 * (1 - v) ≤ 1000 - (L' : ℝ) by linarith) (by linarith) (by linarith)
  rw [h]
  have e : (1000 * 1000 - (1000 - (L : ℝ)) * (1000 - L')) / 1000 = 1000 - (1000 - (L : ℝ)) * (1000 - L') / 1000 := by ring
  rw [e] at d
  linarith

theorem dead_sound {p q a f : Fin 5 → ℕ} {t : Fin 5 → ℝ} (h : Sys p q a f t) : ∀ n (L H : Fin 5 → ℕ), (∀ i, (L i : ℝ) ≤ 1000 * t i) →
    (∀ i, 1000 * t i ≤ H i) → (∀ i, H i ≤ S) → dead p q a f n L H = true → False
  | 0, _, _, _, _, _, hd => by simp [dead] at hd
  | n + 1, L, H, hL, hH, hS, hd => by
    obtain ⟨K, K', hK, h3⟩ := h.three
    rw [dead] at hd
    simp only [force_eq, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, all5_iff] at hd
    have hA : ∀ i, 1000 * K i ≤ ((S * (f i + a (i + 4)) + aff (p i) (a i) (L i) (H i) : ℕ) : ℝ) := fun i => by
      have := aff_le (m := p i) (a := a i) (hL i) (hH i) (hS i)
      push_cast; rw [cS]; have := (hK i).2.2.1; linarith
    have hB : ∀ i, 1000 * K' i ≤ ((S * (f i + a i) + aff (q i) (a (i + 4)) (L i) (H i) : ℕ) : ℝ) := fun i => by
      have := aff_le (m := q i) (a := a (i + 4)) (hL i) (hH i) (hS i)
      push_cast; rw [cS]; have := (hK i).2.2.2; linarith
    have h1 := fun i => stepH (hK (i + 1)).1 (hK (i + 4)).2.1 (hA (i + 1)) (hB (i + 4)) (h3 i)
    have h1' := fun i => (Nat.cast_min (α := ℝ) _ _).symm.subst (motive := fun z => 1000 * t i ≤ z) (le_min (hH i) (h1 i))
    have s1 := fun i => (min_le_left (H i) (S - S * (S * (S * (f (i + 1) + a (i + 1 + 4)) + aff (p (i + 1)) (a (i + 1)) (L (i + 1)) (H (i + 1))) +
      S * (S * (f (i + 4) + a (i + 4)) + aff (q (i + 4)) (a (i + 4 + 4)) (L (i + 4)) (H (i + 4))) - S * S) /
      ((S * (f (i + 1) + a (i + 1 + 4)) + aff (p (i + 1)) (a (i + 1)) (L (i + 1)) (H (i + 1))) *
        (S * (f (i + 4) + a (i + 4)) + aff (q (i + 4)) (a (i + 4 + 4)) (L (i + 4)) (H (i + 4)))))).trans (hS i)
    have h2 := fun i => stepL (h.four i) (h1' (i + 3)) (h1' (i + 2)) (s1 (i + 3)) (s1 (i + 2))
    have h2' := fun i => (Nat.cast_max (α := ℝ) _ _).symm.subst (motive := fun z => z ≤ 1000 * t i) (max_le (hL i) (h2 i))
    have h4 := fun i => stepH' (h.four i) (h2' (i + 3)) (h2' (i + 2)) (h.t1 _) (h.t1 _)
    have h4' := fun i => (Nat.cast_min (α := ℝ) _ _).symm.subst (motive := fun z => 1000 * t i ≤ z) (le_min (h1' i) (h4 i))
    rcases hd with hd | hd | hd
    · refine hd fun i => ?_
      have a1 := hA i
      have b1 := hB i
      have k1 := (hK i).1
      have k2 := (hK i).2.1
      rw [Bool.and_eq_true]
      constructor <;> rw [Nat.blt_eq] <;> [have : (S : ℝ) < _ := lt_of_lt_of_le (by rw [cS]; linarith) a1; have : (S : ℝ) < _ := lt_of_lt_of_le (by rw [cS]; linarith) b1] <;>
        exact_mod_cast this
    · refine hd fun i => ?_
      rw [Nat.ble_eq]
      have := (h2' i).trans (h4' i)
      exact_mod_cast this
    · exact dead_sound h n _ _ h2' h4' (fun i => (min_le_left _ _).trans (s1 i)) hd

end TwoHoles.Check
