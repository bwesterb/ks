import SevenCaps.Checker
import SevenCaps.Slots

/-!
# The arithmetic of one vertex

If the value computed by `comp`, `val₂`, `val₃` is not refused, the choice is a plan in the sense of `Slot`, and the value is
at least the cost of the plan.
-/

open Set

namespace SevenCaps

theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx
  rcases h : Nat.ble a b with _ | _
  · have : ¬a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact absurd h (by simp)
    simp only [Bool.cond_false]; omega
  · have := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true]; omega

theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn
  rcases h : Nat.ble a b with _ | _
  · have : ¬a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact absurd h (by simp)
    simp only [Bool.cond_false]; omega
  · have := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true]; omega

/-- A value below `LIM` contains no refused choice. -/
def LIM : ℕ := 1000000000000000000000000000000000000000

theorem big_gt : ¬BIG < 2 * LIM := by decide +kernel

attribute [local irreducible] BIG LIM OFF W

theorem cond_ok {b : Bool} {a : ℕ} (h : (cond b a BIG) < 2 * LIM) : b = true ∧ cond b a BIG = a := by
  cases b
  · rw [Bool.cond_false] at h; exact absurd h big_gt
  · exact ⟨rfl, Bool.cond_true⟩

theorem cast_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    simp; linarith

theorem gain_sound {t o M Δ : ℕ} {A m d : ℝ} (hA : 0 < A) (hM : (M : ℝ) = A * m) (hd : (Δ : ℝ) = A * d)
    (h : gain t o M Δ < 2 * LIM) : ∃ g : ℝ, Trim d t o m g ∧ (OFF : ℝ) - A * g ≤ gain t o M Δ := by
  match t, h with
  | 0, h => exact ⟨0, Or.inl ⟨rfl, rfl⟩, by simp [gain]⟩
  | 1, h =>
    obtain ⟨h1, h2⟩ := cond_ok (a := OFF - (M - 2 * Δ)) h
    have h1 := Nat.le_of_ble_eq_true h1
    have h1' : 2 * (Δ : ℝ) ≤ M := by exact_mod_cast h1
    refine ⟨m - 2 * d, Or.inr (Or.inl ⟨rfl, ?_, rfl⟩), ?_⟩
    · have : 0 ≤ A * (m - 2 * d) := by rw [mul_sub, ← hM]; linarith
      exact nonneg_of_mul_nonneg_right this hA
    · change _ ≤ ((cond _ _ _ : ℕ) : ℝ)
      rw [h2]
      refine le_trans (le_of_eq ?_) (cast_sub_ge _ _)
      rw [Nat.cast_sub h1]; push_cast; rw [hM, hd]; ring
  | 2, h =>
    obtain ⟨h1, h2⟩ := cond_ok (a := OFF - (M - Δ)) h
    rw [Bool.and_eq_true] at h1
    obtain ⟨h0, h1⟩ := h1
    have h1 := Nat.le_of_ble_eq_true h1
    have h0 := Nat.eq_of_beq_eq_true h0
    have h1' : (Δ : ℝ) ≤ M := by exact_mod_cast h1
    refine ⟨m - d, Or.inr (Or.inr ⟨rfl, by exact_mod_cast h0, ?_, rfl⟩), ?_⟩
    · have : 0 ≤ A * (m - d) := by rw [mul_sub, ← hM]; linarith
      exact nonneg_of_mul_nonneg_right this hA
    · change _ ≤ ((cond _ _ _ : ℕ) : ℝ)
      rw [h2]
      refine le_trans (le_of_eq ?_) (cast_sub_ge _ _)
      rw [Nat.cast_sub h1, hM, hd]; ring
  | t + 3, h => exact absurd (show BIG < 2 * LIM from h) big_gt

/-- Facts about the mapped length and its image. -/
theorem mapped_image {l w t : ℕ} (hl : 4 ≤ l) :
    4 * (mapped l w t : ℝ) = l * (image l w t : ℝ) ∧ (mapped l w t : ℝ) ≤ 4 * l * w ∧
      (image l w t : ℝ) ≤ 16 * w ∧ (image l w t : ℝ) ≤ 4 * l * t ∧ (image l w t : ℝ) ≤ mapped l w t := by
  have hl' : (4 : ℝ) ≤ l := by exact_mod_cast hl
  have e : 4 * (mapped l w t : ℝ) = l * (image l w t : ℝ) := by
    unfold mapped image
    rw [mn_eq, mn_eq]
    push_cast
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ l)]
    congr 1 <;> ring
  have h0 : (0 : ℝ) ≤ image l w t := Nat.cast_nonneg _
  refine ⟨e, ?_, ?_, ?_, by nlinarith⟩
  · have : mapped l w t ≤ 4 * l * w := by unfold mapped; rw [mn_eq]; exact min_le_left _ _
    exact_mod_cast this
  · have : image l w t ≤ 16 * w := by unfold image; rw [mn_eq]; exact min_le_left _ _
    exact_mod_cast this
  · have : image l w t ≤ 4 * l * t := by unfold image; rw [mn_eq]; exact min_le_right _ _
    exact_mod_cast this

/-- What `cost` guarantees. -/
def CostOK (d l f : ℕ) (free : Prop) (oi oj hi hj L bl br : ℕ) (v : ℝ) : Prop :=
  ∃ s e p q g g' c : ℝ, Slot (d : ℝ) (l / 4) free bl br oi oj hi hj L s e p q g g' c ∧
    4 * l * c + 2 * OFF ≤ v ∧ (free → f = 1)

section
variable {d l f oi oj hi hj L bl br : ℕ} (hl : 4 ≤ l) (ho : oi + oj ≤ L) (hh : hi + hj ≤ L)
include hl ho hh

/-- Assembling a plan from numbers scaled by `A = 4 l`. -/
theorem costOK_of {P Q X M : ℕ} {free : Prop} {v g g' : ℝ} (hf : free → f = 1)
    (h1 : 4 * l * hi ≤ X) (h2 : X + M ≤ 4 * l * (L - hj)) (h3 : 4 * l * oi ≤ P) (h4 : P ≤ Q)
    (h5 : Q ≤ 4 * l * (L - oj))
    (k1 : ¬free → X ≤ P + 4 * l * d) (k2 : ¬free → P ≤ X + 4 * l * d) (k3 : ¬free → X + M ≤ Q + 4 * l * d)
    (k4 : ¬free → Q ≤ X + M + 4 * l * d) (k5 : ¬free → 4 * M ≤ l * (Q - P)) (k6 : free → M = 0)
    (k7 : free → P = Q)
    (t1 : Trim d bl oi ((P : ℝ) / (4 * l) - oi) g) (t2 : Trim d br oj ((L : ℝ) - oj - (Q : ℝ) / (4 * l)) g')
    (hv : 4 * l * (((L - hj - hi : ℕ)) : ℝ) - M - 4 * l * g - 4 * l * g' + 2 * OFF ≤ v) :
    CostOK d l f free oi oj hi hj L bl br v := by
  have hl' : (4 : ℝ) ≤ l := by exact_mod_cast hl
  have hA : (0 : ℝ) < 4 * l := by linarith
  have ho' : (oi : ℝ) + oj ≤ L := by exact_mod_cast ho
  have hh' : (hi : ℝ) + hj ≤ L := by exact_mod_cast hh
  have e1 : ((L - hj : ℕ) : ℝ) = L - hj := Nat.cast_sub (by omega)
  have e2 : ((L - oj : ℕ) : ℝ) = L - oj := Nat.cast_sub (by omega)
  have e3 : ((L - hj - hi : ℕ) : ℝ) = L - hj - hi := by rw [Nat.cast_sub (by omega), e1]
  have g1 : 4 * (l : ℝ) * hi ≤ X := by exact_mod_cast h1
  have g2 : (X : ℝ) + M ≤ 4 * l * (L - hj) := by rw [← e1]; exact_mod_cast h2
  have g3 : 4 * (l : ℝ) * oi ≤ P := by exact_mod_cast h3
  have g4 : (P : ℝ) ≤ Q := by exact_mod_cast h4
  have g5 : (Q : ℝ) ≤ 4 * l * (L - oj) := by rw [← e2]; exact_mod_cast h5
  have dv : ∀ a b : ℝ, a ≤ 4 * l * b → a / (4 * l) ≤ b := fun a b h => by
    rw [div_le_iff₀ hA]; linarith
  have vd : ∀ a b : ℝ, 4 * l * b ≤ a → b ≤ a / (4 * l) := fun a b h => by
    rw [le_div_iff₀ hA]; linarith
  refine ⟨X / (4 * l), (X + M) / (4 * l), P / (4 * l), Q / (4 * l), g, g', _,
    ⟨ho', hh', vd _ _ g1, ?_, dv _ _ g2, vd _ _ g3, ?_, dv _ _ g5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, t1, t2, le_rfl⟩, ?_, hf⟩
  · gcongr; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  · gcongr
  · intro hn
    have : (X : ℝ) ≤ P + 4 * l * d := by exact_mod_cast k1 hn
    rw [← sub_div]; exact dv _ _ (by linarith)
  · intro hn
    have : (P : ℝ) ≤ X + 4 * l * d := by exact_mod_cast k2 hn
    rw [← sub_div]; exact dv _ _ (by linarith)
  · intro hn
    have : (X : ℝ) + M ≤ Q + 4 * l * d := by exact_mod_cast k3 hn
    rw [← sub_div]; exact dv _ _ (by linarith)
  · intro hn
    have : (Q : ℝ) ≤ X + M + 4 * l * d := by exact_mod_cast k4 hn
    rw [← sub_div]; exact dv _ _ (by linarith)
  · intro hn
    have h := k5 hn
    have : 4 * (M : ℝ) ≤ l * (Q - P) := by rw [← Nat.cast_sub h4]; exact_mod_cast h
    rw [← sub_div, ← sub_div, ← mul_div_assoc]
    gcongr
    linarith
  · intro hn; rw [k6 hn]; simp
  · intro hn; rw [k7 hn]
  · rw [e3] at hv
    have : 4 * (l : ℝ) * ((X + M) / (4 * l) - X / (4 * l)) = M := by field_simp; ring
    linarith

theorem costL_sound {x y : ℕ} (hx1 : oi ≤ x + d) (hx2 : hi ≤ x)
    (hy1 : y ≤ L - oj + d) (hy2 : y ≤ L - hj)
    (h : costL d l oi oj hi (L - oj) (L - hj) bl br x y < 2 * LIM) :
    CostOK d l f False oi oj hi hj L bl br (costL d l oi oj hi (L - oj) (L - hj) bl br x y : ℕ) := by
  have hl' : (4 : ℝ) ≤ l := by exact_mod_cast hl
  have hA : (0 : ℝ) < 4 * l := by linarith
  unfold costL at h ⊢
  obtain ⟨h1, h2⟩ := cond_ok h
  rw [h2] at h ⊢
  have hxy := Nat.le_of_ble_eq_true h1
  obtain ⟨m1, m2, m3, m4, m5⟩ := mapped_image (w := y - x) (t := L - oj - oi) hl
  set M := mapped l (y - x) (L - oj - oi) with hM
  set I := image l (y - x) (L - oj - oi) with hI
  set P := startL d l oi x with hP
  set Q := endL d l (L - oj) oi x y with hQ
  have m1' : 4 * M = l * I := by exact_mod_cast m1
  have m2' : M ≤ 4 * l * (y - x) := by exact_mod_cast m2
  have m3' : I ≤ 16 * (y - x) := by exact_mod_cast m3
  have m4' : I ≤ 4 * l * (L - oj - oi) := by exact_mod_cast m4
  have m5' : I ≤ M := by exact_mod_cast m5
  have p1 : P = max (4 * l * oi) (4 * l * (x - d)) := by rw [hP]; unfold startL; rw [mx_eq]
  have q1 : Q = max (P + I) (4 * l * x + M - 4 * l * d) := by rw [hQ]; unfold endL; rw [mx_eq]
  have a1 : 4 * l * (x - d) + 4 * l * d ≥ 4 * l * x := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : 4 * l * (x - d) ≤ 4 * l * x := Nat.mul_le_mul_left _ (by omega)
  have a3 : 4 * l * oi ≤ 4 * l * x + 4 * l * d := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have a4 : 4 * l * oi + 4 * l * (L - oj - oi) = 4 * l * (L - oj) := by rw [← mul_add]; congr 1; omega
  have a5 : 4 * l * x + 4 * l * (y - x) = 4 * l * y := by rw [← mul_add]; congr 1; omega
  have a6 : 4 * l * y ≤ 4 * l * (L - oj) + 4 * l * d := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have a7 : 4 * l * y ≤ 4 * l * (L - hj) := Nat.mul_le_mul_left _ (by omega)
  have a8 : 4 * l * hi ≤ 4 * l * x := Nat.mul_le_mul_left _ hx2
  have a9 : 16 * (y - x) ≤ 4 * l * (y - x) := Nat.mul_le_mul_right _ (by omega)
  have a10 : 4 * l * (x - d) = 0 ∨ 4 * l * (x - d) + 4 * l * d = 4 * l * x := by
    rcases le_total d x with h | h
    · right; rw [← mul_add]; congr 1; omega
    · left; rw [Nat.sub_eq_zero_of_le h, mul_zero]
  have hPo : 4 * l * oi ≤ P := by omega
  have hPQ : P + I ≤ Q := by omega
  have hQb : Q ≤ 4 * l * (L - oj) := by omega
  obtain ⟨g, t1, g1⟩ := gain_sound (t := bl) (o := oi) (M := P - 4 * l * oi) (Δ := 4 * l * d)
    (A := 4 * l) (m := (P : ℝ) / (4 * l) - oi) (d := d) hA (by
      rw [Nat.cast_sub hPo]; push_cast; field_simp) (by push_cast; ring) (by omega)
  obtain ⟨g', t2, g2⟩ := gain_sound (t := br) (o := oj) (M := 4 * l * (L - oj) - Q) (Δ := 4 * l * d)
    (A := 4 * l) (m := (L : ℝ) - oj - (Q : ℝ) / (4 * l)) (d := d) hA (by
      rw [Nat.cast_sub hQb]; push_cast; rw [Nat.cast_sub (by omega)]; field_simp) (by push_cast; ring) (by omega)
  refine costOK_of (X := 4 * l * x) (M := M) (P := P) (Q := Q) hl ho hh False.elim a8 (by omega) hPo (by omega) hQb
    (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
    (fun _ => by rw [m1']; exact Nat.mul_le_mul_left _ (by omega)) False.elim False.elim t1 t2 ?_
  have := cast_sub_ge (4 * l * (L - hj - hi)) M
  push_cast at this ⊢
  linarith

theorem costR_sound {x y : ℕ} (hx1 : oi ≤ x + d) (hx2 : hi ≤ x)
    (hy1 : y ≤ L - oj + d) (hy2 : y ≤ L - hj)
    (h : costR d l oi oj hi (L - oj) (L - hj) bl br x y < 2 * LIM) :
    CostOK d l f False oi oj hi hj L bl br (costR d l oi oj hi (L - oj) (L - hj) bl br x y : ℕ) := by
  have hl' : (4 : ℝ) ≤ l := by exact_mod_cast hl
  have hA : (0 : ℝ) < 4 * l := by linarith
  unfold costR at h ⊢
  obtain ⟨h1, h2⟩ := cond_ok h
  rw [h2] at h ⊢
  have hxy := Nat.le_of_ble_eq_true h1
  obtain ⟨m1, m2, m3, m4, m5⟩ := mapped_image (w := y - x) (t := L - oj - oi) hl
  set M := mapped l (y - x) (L - oj - oi) with hM
  set I := image l (y - x) (L - oj - oi) with hI
  set P := startR d l (L - oj) oi x y with hP
  set Q := endR d l (L - oj) y with hQ
  have m1' : 4 * M = l * I := by exact_mod_cast m1
  have m2' : M ≤ 4 * l * (y - x) := by exact_mod_cast m2
  have m3' : I ≤ 16 * (y - x) := by exact_mod_cast m3
  have m4' : I ≤ 4 * l * (L - oj - oi) := by exact_mod_cast m4
  have m5' : I ≤ M := by exact_mod_cast m5
  have q1 : Q = min (4 * l * (L - oj)) (4 * l * (y + d)) := by rw [hQ]; unfold endR; rw [mn_eq]
  have p1 : P = min (Q - I) (4 * l * (y + d) - M) := by rw [hP]; unfold startR; rw [mn_eq]
  have a3 : 4 * l * oi ≤ 4 * l * x + 4 * l * d := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have a4 : 4 * l * oi + 4 * l * (L - oj - oi) = 4 * l * (L - oj) := by rw [← mul_add]; congr 1; omega
  have a5 : 4 * l * x + 4 * l * (y - x) = 4 * l * y := by rw [← mul_add]; congr 1; omega
  have a6 : 4 * l * y ≤ 4 * l * (L - oj) + 4 * l * d := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have a7 : 4 * l * y ≤ 4 * l * (L - hj) := Nat.mul_le_mul_left _ (by omega)
  have a8 : 4 * l * hi ≤ 4 * l * x := Nat.mul_le_mul_left _ hx2
  have a9 : 16 * (y - x) ≤ 4 * l * (y - x) := Nat.mul_le_mul_right _ (by omega)
  have a10 : 4 * l * (y + d) = 4 * l * y + 4 * l * d := by ring
  have hPo : 4 * l * oi ≤ P := by omega
  have hPQ : P + I ≤ Q := by omega
  have hQb : Q ≤ 4 * l * (L - oj) := by omega
  obtain ⟨g, t1, g1⟩ := gain_sound (t := bl) (o := oi) (M := P - 4 * l * oi) (Δ := 4 * l * d)
    (A := 4 * l) (m := (P : ℝ) / (4 * l) - oi) (d := d) hA (by
      rw [Nat.cast_sub hPo]; push_cast; field_simp) (by push_cast; ring) (by omega)
  obtain ⟨g', t2, g2⟩ := gain_sound (t := br) (o := oj) (M := 4 * l * (L - oj) - Q) (Δ := 4 * l * d)
    (A := 4 * l) (m := (L : ℝ) - oj - (Q : ℝ) / (4 * l)) (d := d) hA (by
      rw [Nat.cast_sub hQb]; push_cast; rw [Nat.cast_sub (by omega)]; field_simp) (by push_cast; ring) (by omega)
  refine costOK_of (X := 4 * l * y - M) (M := M) (P := P) (Q := Q) hl ho hh False.elim (by omega) (by omega) hPo
    (by omega) hQb
    (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
    (fun _ => by rw [m1']; exact Nat.mul_le_mul_left _ (by omega)) False.elim False.elim t1 t2 ?_
  have := cast_sub_ge (4 * l * (L - hj - hi)) M
  push_cast at this ⊢
  linarith

theorem cost_sound {code : ℕ} (h : cost code d l f oi oj hi (L - oj) (L - hj) bl br < 2 * LIM) :
    CostOK d l f (code < 2) oi oj hi hj L bl br (cost code d l f oi oj hi (L - oj) (L - hj) bl br : ℕ) := by
  have hl' : (4 : ℝ) ≤ l := by exact_mod_cast hl
  have hA : (0 : ℝ) < 4 * l := by linarith
  have e2 : ((L - oj : ℕ) : ℝ) = L - oj := Nat.cast_sub (by omega)
  have e4 : ((L - oj - oi : ℕ) : ℝ) = L - oj - oi := by rw [Nat.cast_sub (by omega), e2]
  have a4 : 4 * l * hi + 0 ≤ 4 * l * (L - hj) := Nat.mul_le_mul_left _ (by omega)
  have a5 : 4 * l * oi ≤ 4 * l * (L - oj) := Nat.mul_le_mul_left _ (by omega)
  match code, h with
  | 0, h =>
    obtain ⟨h1, h2⟩ := cond_ok (a := 4 * l * (L - hj - hi) + (gain bl oi (4 * l * (L - oj - oi)) (4 * l * d) +
      gain br oj 0 (4 * l * d))) h
    have hf := Nat.eq_of_beq_eq_true h1
    change cond _ _ _ < _ at h
    rw [h2] at h
    obtain ⟨g, t1, g1⟩ := gain_sound (t := bl) (o := oi) (M := 4 * l * (L - oj - oi)) (Δ := 4 * l * d)
      (A := 4 * l) (m := ((4 * l * (L - oj) : ℕ) : ℝ) / (4 * l) - oi) (d := d) hA (by
        push_cast; rw [e2, e4]; field_simp) (by push_cast; ring) (by omega)
    obtain ⟨g', t2, g2⟩ := gain_sound (t := br) (o := oj) (M := 0) (Δ := 4 * l * d)
      (A := 4 * l) (m := (L : ℝ) - oj - ((4 * l * (L - oj) : ℕ) : ℝ) / (4 * l)) (d := d) hA (by
        push_cast; rw [e2]; field_simp; ring) (by push_cast; ring) (by omega)
    refine costOK_of (X := 4 * l * hi) (M := 0) (P := 4 * l * (L - oj)) (Q := 4 * l * (L - oj)) hl ho hh
      (fun _ => hf) le_rfl a4 a5 le_rfl le_rfl (fun h => absurd (by norm_num) h) (fun h => absurd (by norm_num) h)
      (fun h => absurd (by norm_num) h) (fun h => absurd (by norm_num) h) (fun h => absurd (by norm_num) h)
      (fun _ => rfl) (fun _ => rfl) t1 t2 ?_
    change _ ≤ ((cond _ _ _ : ℕ) : ℝ)
    rw [h2]; push_cast; linarith
  | 1, h =>
    obtain ⟨h1, h2⟩ := cond_ok (a := 4 * l * (L - hj - hi) + (gain bl oi 0 (4 * l * d) +
      gain br oj (4 * l * (L - oj - oi)) (4 * l * d))) h
    have hf := Nat.eq_of_beq_eq_true h1
    change cond _ _ _ < _ at h
    rw [h2] at h
    obtain ⟨g, t1, g1⟩ := gain_sound (t := bl) (o := oi) (M := 0) (Δ := 4 * l * d)
      (A := 4 * l) (m := ((4 * l * oi : ℕ) : ℝ) / (4 * l) - oi) (d := d) hA (by
        push_cast; field_simp; ring) (by push_cast; ring) (by omega)
    obtain ⟨g', t2, g2⟩ := gain_sound (t := br) (o := oj) (M := 4 * l * (L - oj - oi)) (Δ := 4 * l * d)
      (A := 4 * l) (m := (L : ℝ) - oj - ((4 * l * oi : ℕ) : ℝ) / (4 * l)) (d := d) hA (by
        push_cast; rw [e4]; field_simp) (by push_cast; ring) (by omega)
    refine costOK_of (X := 4 * l * hi) (M := 0) (P := 4 * l * oi) (Q := 4 * l * oi) hl ho hh
      (fun _ => hf) le_rfl a4 le_rfl le_rfl a5 (fun h => absurd (by norm_num) h) (fun h => absurd (by norm_num) h)
      (fun h => absurd (by norm_num) h) (fun h => absurd (by norm_num) h) (fun h => absurd (by norm_num) h)
      (fun _ => rfl) (fun _ => rfl) t1 t2 ?_
    change _ ≤ ((cond _ _ _ : ℕ) : ℝ)
    rw [h2]; push_cast; linarith
  | 2, h =>
    have := costL_sound (f := f) hl ho hh (x := mx (oi - d) hi) (y := mn (L - oj + d) (L - hj))
      (by rw [mx_eq]; omega) (by rw [mx_eq]; omega) (by rw [mn_eq]; omega) (by rw [mn_eq]; omega) h
    have e : (2 < 2) = False := by simp
    rw [e]; exact this
  | c + 3, h =>
    have := costR_sound (f := f) hl ho hh (x := mx (oi - d) hi) (y := mn (L - oj + d) (L - hj))
      (by rw [mx_eq]; omega) (by rw [mx_eq]; omega) (by rw [mn_eq]; omega) (by rw [mn_eq]; omega) h
    have e : (c + 3 < 2) = False := by simp
    rw [e]; exact this

end

/-- **One interval at one vertex.** -/
theorem comp_sound {d l f oi oj hi hj Lc c : ℕ} (hl : 4 ≤ l) (h : comp d l f oi oj hi hj Lc c < 2 * LIM) :
    spacingOK (c % 3) oi oj hi hj = true ∧
    ∃ s e p q g g' cst : ℝ, Slot (d : ℝ) (l / 4) (c / 3 % 4 < 2) (c / 12 % 3) (c / 36) oi oj hi hj
      (spacing (c % 3) oi oj hi hj Lc : ℕ) s e p q g g' cst ∧
      4 * l * cst - 4 * l * (spacing (c % 3) oi oj hi hj Lc : ℕ) * f + 3 * OFF ≤ (comp d l f oi oj hi hj Lc c : ℕ) ∧
      (c / 3 % 4 < 2 → f = 1) := by
  unfold comp at h ⊢
  obtain ⟨h1, h2⟩ := cond_ok h
  rw [h2] at h ⊢
  refine ⟨h1, ?_⟩
  set L := spacing (c % 3) oi oj hi hj Lc
  unfold comp' at h ⊢
  obtain ⟨h3, h4⟩ := cond_ok h
  rw [h4] at h ⊢
  rw [Bool.and_eq_true] at h3
  obtain ⟨s, e, p, q, g, g', cst, h5, h6, h7⟩ := cost_sound (code := c / 3 % 4) (d := d) (f := f) (bl := c / 12 % 3)
    (br := c / 36) hl (Nat.le_of_ble_eq_true h3.1) (Nat.le_of_ble_eq_true h3.2) (by omega)
  refine ⟨s, e, p, q, g, g', cst, h5, ?_, h7⟩
  have := cast_sub_ge OFF (4 * l * L * f)
  push_cast at this ⊢
  linarith

end SevenCaps
