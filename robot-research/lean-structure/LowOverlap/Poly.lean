import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Polynomials in one variable with rational coefficients: a small checker

`ev p x`: the value of the polynomial with the coefficients `p` (lowest first).  `pos p a h n`: a program for "`p ≥ 0` on `[a, a + n h]`", by Horner's
scheme with intervals on `n` pieces, around the left end of each; `pos_sound`.
-/

namespace LowOverlap

/-- The value. -/
noncomputable def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c : ℝ) + x * ev p x

def add : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def smul (c : ℚ) (p : List ℚ) : List ℚ := p.map (c * ·)

def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- `p (q x)`. -/
def comp : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => add [a] (mul q (comp p q))

theorem ev_add : ∀ (p q : List ℚ) (x : ℝ), ev (add p q) x = ev p x + ev q x
  | [], q, x => by simp [add, ev]
  | a :: p, [], x => by simp [add, ev]
  | a :: p, b :: q, x => by simp only [add, ev, ev_add p q x]; push_cast; ring

theorem ev_smul (c : ℚ) : ∀ (p : List ℚ) (x : ℝ), ev (smul c p) x = c * ev p x
  | [], x => by simp [smul, ev]
  | a :: p, x => by
      have := ev_smul c p x
      unfold smul at this ⊢
      simp only [List.map_cons, ev, this]; push_cast; ring

theorem ev_mul : ∀ (p q : List ℚ) (x : ℝ), ev (mul p q) x = ev p x * ev q x
  | [], q, x => by simp [mul, ev]
  | a :: p, q, x => by simp only [mul, ev, ev_add, ev_smul, ev_mul p q x]; push_cast; ring

theorem ev_comp : ∀ (p q : List ℚ) (x : ℝ), ev (comp p q) x = ev p (ev q x)
  | [], q, x => by simp [comp, ev]
  | a :: p, q, x => by simp only [comp, ev, ev_add, ev_mul, ev_comp p q x]; ring

/-- Bounds for the values on `[0, h]`. -/
def iv (h : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0, 0)
  | c :: p => let r := iv h p; (c + min 0 (h * r.1), c + max 0 (h * r.2))

theorem iv_sound {h : ℚ} {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ h) : ∀ p : List ℚ, ((iv h p).1 : ℝ) ≤ ev p u ∧ ev p u ≤ (iv h p).2
  | [] => by simp [iv, ev]
  | c :: p => by
      obtain ⟨h1, h2⟩ := iv_sound u0 u1 p
      simp only [iv, ev]; push_cast
      constructor
      · have : min 0 ((h : ℝ) * (iv h p).1) ≤ u * ev p u := by
          rcases le_total 0 (((iv h p).1 : ℚ) : ℝ) with k | k
          · exact (min_le_left _ _).trans (mul_nonneg u0 (k.trans h1))
          · refine (min_le_right _ _).trans ?_
            calc (h : ℝ) * (iv h p).1 ≤ u * (iv h p).1 := mul_le_mul_of_nonpos_right u1 k
              _ ≤ _ := mul_le_mul_of_nonneg_left h1 u0
        linarith
      · have : u * ev p u ≤ max 0 ((h : ℝ) * (iv h p).2) := by
          rcases le_total 0 (((iv h p).2 : ℚ) : ℝ) with k | k
          · refine le_trans ?_ (le_max_right _ _)
            calc u * ev p u ≤ u * (iv h p).2 := mul_le_mul_of_nonneg_left h2 u0
              _ ≤ _ := mul_le_mul_of_nonneg_right u1 k
          · exact (mul_nonpos_of_nonneg_of_nonpos u0 (h2.trans k)).trans (le_max_left _ _)
        linarith

/-- The program: `p ≥ 0` on `[a, a + n h]`. -/
def pos (p : List ℚ) (a h : ℚ) (n : ℕ) : Bool :=
  decide (0 < h) && decide (0 < n) && (List.range n).all fun i => decide (0 ≤ (iv h (comp p [a + i * h, 1])).1)

theorem pos_sound {p : List ℚ} {a h : ℚ} {n : ℕ} (H : pos p a h n = true) {x : ℝ} (h1 : (a : ℝ) ≤ x) (h2 : x ≤ a + n * h) : 0 ≤ ev p x := by
  unfold pos at H
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, List.all_eq_true] at H
  obtain ⟨⟨h0, hn⟩, H⟩ := H
  have h0' : (0:ℝ) < h := by exact_mod_cast h0
  have key : ∀ i < n, (a : ℝ) + i * h ≤ x → x ≤ a + (i + 1) * h → 0 ≤ ev p x := fun i hi k1 k2 => by
    have := H i (List.mem_range.2 hi)
    rw [decide_eq_true_eq] at this
    have s := (iv_sound (h := h) (u := x - (a + i * h)) (by linarith) (by linarith) (comp p [a + i * h, 1])).1
    rw [ev_comp] at s
    have e : ev [a + i * h, 1] (x - (a + i * h)) = x := by simp only [ev]; push_cast; ring
    rw [e] at s
    exact le_trans (by exact_mod_cast this) s
  set i := ⌊(x - a) / h⌋₊
  have p0 : 0 ≤ (x - a) / h := div_nonneg (by linarith) h0'.le
  have f1 := Nat.floor_le p0
  have f2 := Nat.lt_floor_add_one ((x - a) / h)
  rw [le_div_iff₀ h0'] at f1
  rw [div_lt_iff₀ h0'] at f2
  by_cases hi : i < n
  · exact key i hi (by linarith) (by linarith)
  · refine key (n - 1) (by omega) ?_ ?_
    · have : ((n - 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast (by omega : n - 1 ≤ i)
      nlinarith
    · rw [Nat.cast_sub hn]; push_cast; linarith

end LowOverlap
