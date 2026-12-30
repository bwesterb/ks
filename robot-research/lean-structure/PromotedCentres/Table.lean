import PromotedCentres.Statement

/-!
# The projection table  (math-model 043, section 4)

The unit square of `(s, z)` is cut into boxes, finer where needed (at most 11 halvings).  In each box every term gets
an interval with integer ends, unit `2⁻³²`.  About 11000 boxes, checked by the kernel.
-/

namespace PromotedCentres.Table

/-- The unit of the sides, and its square, the unit of the values. -/
def D : ℕ := 65536
def M : ℕ := 4294967296

/-- A lower bound for `(M (t - 1000 v))²`, `v` between `lo / M` and `hi / M`. -/
def sq (t lo hi : ℕ) : ℕ :=
  if 1000 * hi < t * M then (t * M - 1000 * hi) ^ 2 else if t * M < 1000 * lo then (1000 * lo - t * M) ^ 2 else 0

/-- The ends of a quotient `≤ 1`. -/
def ql (n0 d1 : ℕ) : ℕ := M * n0 / d1
def qh (n1 d0 : ℕ) : ℕ := if d0 = 0 then M else M * n1 / d0 + 1

/-- Boxes: `t s0 s1 z0 z1` is the test. -/
def go (t : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => t a (a + 1) b (b + 1)
  | k + 1, a, b => t a (a + 2 ^ (k + 1)) b (b + 2 ^ (k + 1)) ||
      (go t k a b && go t k (a + 2 ^ k) b && go t k a (b + 2 ^ k) && go t k (a + 2 ^ k) (b + 2 ^ k))

def test1 (s0 s1 z0 z1 : ℕ) : Bool :=
  Nat.ble (5500 * M ^ 2) (sq 413 ((D - s1) * (D - z1)) ((D - s0) * (D - z0)) + sq 438 (s0 * D) (s1 * D) + sq 438 (z0 * D) (z1 * D))

def fin2 (c q0 q1 q2 q3 : ℕ) : Bool :=
  Nat.ble (32400 * M ^ 2) (c + q0 + q1 + q2 + q3) && Nat.ble (10100 * M ^ 2) (c + q1 + q2 + q3) &&
    Nat.ble (10100 * M ^ 2) (c + q0 + q2 + q3) && Nat.ble (10100 * M ^ 2) (c + q0 + q1 + q3) &&
    Nat.ble (10100 * M ^ 2) (c + q0 + q1 + q2)

def test2 (s0 s1 z0 z1 : ℕ) : Bool :=
  Nat.blt D (s0 + z0) || fin2 (sq 413 ((D - (s1 + z1)) * D) ((D - (s0 + z0)) * D)) (sq 438 (s0 * D) (s1 * D))
    (sq 438 (ql z0 (D - s0)) (qh z1 (D - s1))) (sq 438 (z0 * D) (z1 * D)) (sq 438 (ql s0 (D - z0)) (qh s1 (D - z1)))

def fin3 (a b c d e f : ℕ) : Bool :=
  Nat.ble (95000 * M ^ 2) (a + b + c + d + e + f) &&
  (Nat.ble (42000 * M ^ 2) (b + c + d + e + f) && Nat.ble (42000 * M ^ 2) (a + c + d + e + f) &&
   Nat.ble (42000 * M ^ 2) (a + b + d + e + f) && Nat.ble (42000 * M ^ 2) (a + b + c + e + f) &&
   Nat.ble (42000 * M ^ 2) (a + b + c + d + f) && Nat.ble (42000 * M ^ 2) (a + b + c + d + e)) &&
  (Nat.ble (13000 * M ^ 2) (c + d + e + f) && Nat.ble (13000 * M ^ 2) (b + d + e + f) &&
   Nat.ble (13000 * M ^ 2) (b + c + e + f) && Nat.ble (13000 * M ^ 2) (b + c + d + f) &&
   Nat.ble (13000 * M ^ 2) (b + c + d + e) && Nat.ble (13000 * M ^ 2) (a + d + e + f) &&
   Nat.ble (13000 * M ^ 2) (a + c + e + f) && Nat.ble (13000 * M ^ 2) (a + c + d + f) &&
   Nat.ble (13000 * M ^ 2) (a + c + d + e) && Nat.ble (13000 * M ^ 2) (a + b + e + f) &&
   Nat.ble (13000 * M ^ 2) (a + b + d + f) && Nat.ble (13000 * M ^ 2) (a + b + d + e) &&
   Nat.ble (13000 * M ^ 2) (a + b + c + f) && Nat.ble (13000 * M ^ 2) (a + b + c + e) &&
   Nat.ble (13000 * M ^ 2) (a + b + c + d))

def test3 (s0 s1 z0 z1 : ℕ) : Bool :=
  fin3 (sq 438 (s0 * D) (s1 * D)) (sq 438 (z0 * D) (z1 * D)) (sq 438 ((D - s1) * z0) ((D - s0) * z1))
    (sq 438 (ql (s0 * D) (M - (D - s1) * z0)) (qh (s1 * D) (M - (D - s0) * z1)))
    (sq 438 ((D - z1) * s0) ((D - z0) * s1))
    (sq 438 (ql (z0 * D) (M - (D - z1) * s0)) (qh (z1 * D) (M - (D - z0) * s1)))

theorem run1 : go test1 16 0 0 = true := by decide +kernel
theorem run2 : go test2 16 0 0 = true := by decide +kernel
theorem run3 : go test3 16 0 0 = true := by decide +kernel

/-! ### Soundness -/

lemma M_eq : (M : ℝ) = (D : ℝ) * D := by norm_num [M, D]
lemma M_pos : (0 : ℝ) < M := by norm_num [M]
lemma D_pos : (0 : ℝ) < D := by norm_num [D]

lemma sq_le {t lo hi : ℕ} {v : ℝ} (h0 : (lo : ℝ) ≤ M * v) (h1 : M * v ≤ hi) :
    (sq t lo hi : ℝ) ≤ (M : ℝ) ^ 2 * (10 ^ 6 * (v - t / 1000) ^ 2) := by
  have e : (M : ℝ) ^ 2 * (10 ^ 6 * (v - t / 1000) ^ 2) = (t * M - 1000 * (M * v)) ^ 2 := by ring
  rw [e]; unfold sq
  split_ifs with h h'
  · have hr : (1000 : ℝ) * hi < t * M := by exact_mod_cast h
    rw [Nat.cast_pow, Nat.cast_sub h.le]; push_cast
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · have hr : (t * M : ℝ) < 1000 * lo := by exact_mod_cast h'
    rw [Nat.cast_pow, Nat.cast_sub h'.le]; push_cast
    rw [← neg_sq (t * M - 1000 * (M * v))]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · push_cast; positivity

lemma ql_le {n0 d1 : ℕ} {U n d x : ℝ} (x0 : 0 ≤ x) (e : x * d = n) (hn : (n0 : ℝ) ≤ U * n) (hd : U * d ≤ d1) :
    (ql n0 d1 : ℝ) ≤ M * x := by
  unfold ql
  rcases Nat.eq_zero_or_pos d1 with rfl | hp
  · simp only [Nat.div_zero, Nat.cast_zero]; exact mul_nonneg M_pos.le x0
  have hp' : (0 : ℝ) < d1 := by exact_mod_cast hp
  have h1 : ((M * n0 / d1 : ℕ) : ℝ) * d1 ≤ M * n0 := by exact_mod_cast Nat.div_mul_le_self _ _
  have h2 : (M : ℝ) * n0 ≤ (M * x) * d1 := by
    calc (M : ℝ) * n0 ≤ M * (U * n) := mul_le_mul_of_nonneg_left hn M_pos.le
      _ = (M * x) * (U * d) := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (mul_nonneg M_pos.le x0)
  exact le_of_mul_le_mul_right (h1.trans h2) hp'

lemma le_qh {n1 d0 : ℕ} {U n d x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (e : x * d = n) (hn : U * n ≤ n1) (hd : (d0 : ℝ) ≤ U * d) :
    M * x ≤ (qh n1 d0 : ℝ) := by
  unfold qh
  split_ifs with h
  · have := mul_le_mul_of_nonneg_left x1 M_pos.le; linarith
  have hp : (0 : ℝ) < d0 := by exact_mod_cast Nat.pos_of_ne_zero h
  have h1 : (M : ℝ) * n1 ≤ ((M * n1 / d0 + 1 : ℕ) : ℝ) * d0 := by
    have := (Nat.lt_mul_div_succ (M * n1) (Nat.pos_of_ne_zero h)).le
    have t : M * n1 ≤ (M * n1 / d0 + 1) * d0 := by rw [Nat.mul_comm (_ + 1) d0]; exact this
    exact_mod_cast t
  have h2 : (M * x) * d0 ≤ (M : ℝ) * n1 := by
    calc (M * x) * d0 ≤ (M * x) * (U * d) := mul_le_mul_of_nonneg_left hd (mul_nonneg M_pos.le x0)
      _ = M * (U * n) := by rw [← e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn M_pos.le
  exact le_of_mul_le_mul_right (h2.trans h1) hp

lemma go_sound {t : ℕ → ℕ → ℕ → ℕ → Bool} {Q : Prop} {s z : ℝ}
    (ht : ∀ s0 s1 z0 z1 : ℕ, t s0 s1 z0 z1 = true → (s0 : ℝ) ≤ D * s → D * s ≤ s1 → (z0 : ℝ) ≤ D * z → D * z ≤ z1 → Q) :
    ∀ k a b, go t k a b = true → (a : ℝ) ≤ D * s → D * s ≤ (a + 2 ^ k : ℕ) → (b : ℝ) ≤ D * z → D * z ≤ (b + 2 ^ k : ℕ) → Q
  | 0, a, b, h, h1, h2, h3, h4 => ht _ _ _ _ h h1 h2 h3 h4
  | k + 1, a, b, h, h1, h2, h3, h4 => by
      rw [go, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ht _ _ _ _ h h1 h2 h3 h4
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h
      have e : ∀ c : ℕ, c + 2 ^ (k + 1) = c + 2 ^ k + 2 ^ k := fun c => by rw [pow_succ]; ring
      rw [e] at h2 h4
      rcases le_total (D * s) ((a + 2 ^ k : ℕ) : ℝ) with hs | hs <;> rcases le_total (D * z) ((b + 2 ^ k : ℕ) : ℝ) with hz | hz
      · exact go_sound ht k _ _ a1 h1 hs h3 hz
      · exact go_sound ht k _ _ a3 h1 hs hz h4
      · exact go_sound ht k _ _ a2 hs h2 h3 hz
      · exact go_sound ht k _ _ a4 hs h2 hz h4

lemma whole {t : ℕ → ℕ → ℕ → ℕ → Bool} {Q : Prop} {s z : ℝ} (h : go t 16 0 0 = true) (s0 : 0 ≤ s) (s1 : s ≤ 1) (z0 : 0 ≤ z)
    (z1 : z ≤ 1)
    (ht : ∀ s0 s1 z0 z1 : ℕ, t s0 s1 z0 z1 = true → (s0 : ℝ) ≤ D * s → D * s ≤ s1 → (z0 : ℝ) ≤ D * z → D * z ≤ z1 → Q) : Q := by
  have e : ((0 + 2 ^ 16 : ℕ) : ℝ) = D := by norm_num [D]
  have := D_pos
  refine go_sound ht 16 0 0 h ?_ ?_ ?_ ?_
  · push_cast; positivity
  · rw [e]; nlinarith
  · push_cast; positivity
  · rw [e]; nlinarith

/-- Subtraction of natural numbers against real numbers. -/
lemma sub_ge {n : ℕ} {a : ℕ} {r : ℝ} (h : r ≤ a) (h' : r ≤ n) : ((n - a : ℕ) : ℝ) ≤ n - r := by
  rcases le_total a n with h1 | h1
  · rw [Nat.cast_sub h1]; linarith
  · rw [Nat.sub_eq_zero_of_le h1]; push_cast; linarith

lemma le_sub {n : ℕ} {a : ℕ} {r : ℝ} (h : (a : ℝ) ≤ r) : (n : ℝ) - r ≤ ((n - a : ℕ) : ℝ) := by
  have : (n : ℝ) ≤ ((n - a : ℕ) : ℝ) + a := by exact_mod_cast (by omega : n ≤ n - a + a)
  linarith

section
variable {s z : ℝ} {s0 s1 z0 z1 : ℕ}

lemma lin (h0 : (s0 : ℝ) ≤ D * s) (h1 : D * s ≤ s1) : ((s0 * D : ℕ) : ℝ) ≤ M * s ∧ M * s ≤ ((s1 * D : ℕ) : ℝ) := by
  have := D_pos
  rw [M_eq]; push_cast
  constructor <;> nlinarith

/-- `(1 - s) z`. -/
lemma prod (hs : s ≤ 1) (hz : 0 ≤ z) (h0 : (s0 : ℝ) ≤ D * s) (h1 : D * s ≤ s1) (h2 : (z0 : ℝ) ≤ D * z) (h3 : D * z ≤ z1) :
    (((D - s1) * z0 : ℕ) : ℝ) ≤ M * ((1 - s) * z) ∧ M * ((1 - s) * z) ≤ (((D - s0) * z1 : ℕ) : ℝ) := by
  have dp := D_pos
  have hd : D * s ≤ (D : ℝ) := by nlinarith
  have a1 := sub_ge h1 hd
  have a2 := le_sub (n := D) h0
  have e : (M : ℝ) * ((1 - s) * z) = (D - D * s) * (D * z) := by rw [M_eq]; ring
  rw [e, Nat.cast_mul, Nat.cast_mul]
  exact ⟨mul_le_mul a1 h2 (Nat.cast_nonneg _) (by linarith), mul_le_mul a2 h3 (by positivity) (Nat.cast_nonneg _)⟩

/-- `(1 - s) (1 - z)`. -/
lemma prod' (hs : s ≤ 1) (hz : z ≤ 1) (h0 : (s0 : ℝ) ≤ D * s) (h1 : D * s ≤ s1) (h2 : (z0 : ℝ) ≤ D * z) (h3 : D * z ≤ z1) :
    (((D - s1) * (D - z1) : ℕ) : ℝ) ≤ M * ((1 - s) * (1 - z)) ∧ M * ((1 - s) * (1 - z)) ≤ (((D - s0) * (D - z0) : ℕ) : ℝ) := by
  have dp := D_pos
  refine prod hs (by linarith) h0 h1 ?_ ?_
  · have := sub_ge h3 (n := D) (by nlinarith); linarith
  · have := le_sub (n := D) h2; linarith

end

lemma frac {T : ℕ} {S : ℕ} {r : ℝ} {c : ℕ} (h : Nat.ble (c * M ^ 2) S = true) (h' : (S : ℝ) ≤ (M : ℝ) ^ 2 * r) (hT : (c : ℝ) = T) :
    (T : ℝ) ≤ r := by
  have h : ((c * M ^ 2 : ℕ) : ℝ) ≤ S := by exact_mod_cast Nat.le_of_ble_eq_true h
  push_cast at h
  have p : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos M_pos 2
  rw [← hT]
  exact le_of_mul_le_mul_left (by linarith) p

section
variable {T c a₁ a₂ a₃ a₄ a₅ a₆ : ℕ} {r₁ r₂ r₃ r₄ r₅ r₆ : ℝ} (hT : (c : ℝ) = T) (h1 : (a₁ : ℝ) ≤ (M : ℝ) ^ 2 * r₁)
  (h2 : (a₂ : ℝ) ≤ (M : ℝ) ^ 2 * r₂) (h3 : (a₃ : ℝ) ≤ (M : ℝ) ^ 2 * r₃) (h4 : (a₄ : ℝ) ≤ (M : ℝ) ^ 2 * r₄)
include hT h1 h2 h3 h4

lemma frac4 (h : Nat.ble (c * M ^ 2) (a₁ + a₂ + a₃ + a₄) = true) : (T : ℝ) ≤ r₁ + r₂ + r₃ + r₄ :=
  frac h (by push_cast; linarith) hT
variable (h5 : (a₅ : ℝ) ≤ (M : ℝ) ^ 2 * r₅)
include h5
lemma frac5 (h : Nat.ble (c * M ^ 2) (a₁ + a₂ + a₃ + a₄ + a₅) = true) : (T : ℝ) ≤ r₁ + r₂ + r₃ + r₄ + r₅ :=
  frac h (by push_cast; linarith) hT
variable (h6 : (a₆ : ℝ) ≤ (M : ℝ) ^ 2 * r₆)
include h6
lemma frac6 (h : Nat.ble (c * M ^ 2) (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) = true) : (T : ℝ) ≤ r₁ + r₂ + r₃ + r₄ + r₅ + r₆ :=
  frac h (by push_cast; linarith) hT
end

/-- From sums to sums without some terms. -/
lemma leave {q0 q1 q2 q3 q4 q5 : ℝ} (G : 95000 ≤ q0 + q1 + q2 + q3 + q4 + q5)
    (g : ∀ i : Fin 6, 42000 ≤ q0 + q1 + q2 + q3 + q4 + q5 - ![q0, q1, q2, q3, q4, q5] i)
    (h : ∀ i j : Fin 6, i < j → 13000 ≤ q0 + q1 + q2 + q3 + q4 + q5 - ![q0, q1, q2, q3, q4, q5] i - ![q0, q1, q2, q3, q4, q5] j) :
    95000 ≤ ∑ i, ![q0, q1, q2, q3, q4, q5] i ∧
    (∀ i, 42000 ≤ ∑ i, ![q0, q1, q2, q3, q4, q5] i - ![q0, q1, q2, q3, q4, q5] i) ∧
    ∀ i j, i ≠ j → 13000 ≤ ∑ i, ![q0, q1, q2, q3, q4, q5] i - ![q0, q1, q2, q3, q4, q5] i - ![q0, q1, q2, q3, q4, q5] j := by
  have e : ∑ i, ![q0, q1, q2, q3, q4, q5] i = q0 + q1 + q2 + q3 + q4 + q5 := by rw [Fin.sum_univ_six]; rfl
  rw [e]
  refine ⟨G, g, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hh | hh
  · exact h i j hh
  · have := h j i hh; linarith

end PromotedCentres.Table

namespace PromotedCentres

open Table

lemma wq {v : ℝ} {lo hi : ℕ} (h0 : (lo : ℝ) ≤ M * v) (h1 : M * v ≤ hi) : (sq 438 lo hi : ℝ) ≤ (M : ℝ) ^ 2 * qW v := by
  have := sq_le (t := 438) h0 h1; unfold qW; exact_mod_cast this

lemma cq {v : ℝ} {lo hi : ℕ} (h0 : (lo : ℝ) ≤ M * v) (h1 : M * v ≤ hi) : (sq 413 lo hi : ℝ) ≤ (M : ℝ) ^ 2 * qC v := by
  have := sq_le (t := 413) h0 h1; unfold qC; exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- **The projection table.** -/
theorem projection : Projection where
  one := by
    intro s z s0 s1 z0 z1
    refine whole run1 s0 s1 z0 z1 fun a b c d h h1 h2 h3 h4 => ?_
    have p := prod' s1 z1 h1 h2 h3 h4
    have l := lin h1 h2; have l' := lin h3 h4
    have a1 := cq p.1 p.2; have a2 := wq l.1 l.2; have a3 := wq l'.1 l'.2
    exact_mod_cast frac (T := 5500) h (by push_cast; linarith) rfl
  two := by
    intro s z x y s0 z0 sz x0 x1 y0 y1 ex ey f hf
    subst hf
    refine whole run2 s0 (by linarith) z0 (by linarith) fun a b c d h h1 h2 h3 h4 => ?_
    have dp := D_pos
    rw [test2, Bool.or_eq_true] at h
    have h := h.resolve_left fun hn => by
      have : ((D : ℕ) : ℝ) < ((a + c : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true (show Nat.ble (D + 1) (a + c) = true from hn)
      push_cast at this; nlinarith
    have l := lin h1 h2; have l' := lin h3 h4
    have a2 := wq l.1 l.2; have a3 := wq l'.1 l'.2
    have c1 : (((D - (b + d)) * D : ℕ) : ℝ) ≤ M * (1 - s - z) := by
      have := sub_ge (n := D) (a := b + d) (r := D * s + D * z) (by push_cast; linarith) (by nlinarith)
      rw [M_eq, Nat.cast_mul]; nlinarith
    have c2 : M * (1 - s - z) ≤ (((D - (a + c)) * D : ℕ) : ℝ) := by
      have := le_sub (n := D) (a := a + c) (r := D * s + D * z) (by push_cast; linarith)
      rw [M_eq, Nat.cast_mul]; nlinarith
    have a1 := cq c1 c2
    have a4 := wq (ql_le (d1 := D - a) x0 ex h3 (by have := le_sub (n := D) h1; linarith))
      (le_qh (d0 := D - b) x0 x1 ex h4 (by have := sub_ge (n := D) h2 (by nlinarith); linarith))
    have a5 := wq (ql_le (d1 := D - c) y0 ey h1 (by have := le_sub (n := D) h3; linarith))
      (le_qh (d0 := D - d) y0 y1 ey h2 (by have := sub_ge (n := D) h4 (by nlinarith); linarith))
    simp only [fin2, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨g, g0⟩, g1⟩, g2⟩, g3⟩ := h
    simp only [Fin.sum_univ_four, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    generalize qC (1 - s - z) = q at *; generalize qW s = q0 at *; generalize qW x = q1 at *
    generalize qW z = q2 at *; generalize qW y = q3 at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := frac (T := 32400) (r := q + q0 + q1 + q2 + q3) g (by push_cast; linarith) rfl
      push_cast at this; simp; linarith
    · have := frac (T := 10100) (r := q + q1 + q2 + q3) g0 (by push_cast; linarith) rfl
      push_cast at this; simp; linarith
    · have := frac (T := 10100) (r := q + q0 + q2 + q3) g1 (by push_cast; linarith) rfl
      push_cast at this; simp; linarith
    · have := frac (T := 10100) (r := q + q0 + q1 + q3) g2 (by push_cast; linarith) rfl
      push_cast at this; simp; linarith
    · have := frac (T := 10100) (r := q + q0 + q1 + q2) g3 (by push_cast; linarith) rfl
      push_cast at this; simp; linarith
  three := by
    intro s z x y s0 s1 z0 z1 x0 x1 y0 y1 ex ey f hf
    subst hf
    refine whole run3 s0 s1 z0 z1 fun a b c d h h1 h2 h3 h4 => ?_
    have mp := M_pos
    have l := lin h1 h2; have l' := lin h3 h4
    have a1 := wq l.1 l.2; have a2 := wq l'.1 l'.2
    have p := prod s1 z0 h1 h2 h3 h4; have p' := prod z1 s0 h3 h4 h1 h2
    have a3 := wq p.1 p.2; have a5 := wq p'.1 p'.2
    have e1 : (1 - s) * z ≤ 1 := by nlinarith
    have e2 : (1 - z) * s ≤ 1 := by nlinarith
    have a4 := wq (ql_le (d1 := M - (D - b) * c) x0 ex l.1 (by have := le_sub (n := M) p.1; linarith))
      (le_qh (d0 := M - (D - a) * d) x0 x1 ex l.2 (by have := sub_ge (n := M) p.2 (by nlinarith); linarith))
    have a6 := wq (ql_le (d1 := M - (D - d) * a) y0 ey l'.1 (by have := le_sub (n := M) p'.1; linarith))
      (le_qh (d0 := M - (D - c) * b) y0 y1 ey l'.2 (by have := sub_ge (n := M) p'.2 (by nlinarith); linarith))
    simp only [test3, fin3, Bool.and_eq_true] at h
    obtain ⟨⟨g, ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩, h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩ := h
    generalize qW s = q0 at *; generalize qW z = q1 at *; generalize qW ((1 - s) * z) = q2 at *
    generalize qW x = q3 at *; generalize qW ((1 - z) * s) = q4 at *; generalize qW y = q5 at *
    have G := frac6 (T := 95000) rfl a1 a2 a3 a4 a5 a6 g
    have G0 := frac5 (T := 42000) rfl a2 a3 a4 a5 a6 g0
    have G1 := frac5 (T := 42000) rfl a1 a3 a4 a5 a6 g1
    have G2 := frac5 (T := 42000) rfl a1 a2 a4 a5 a6 g2
    have G3 := frac5 (T := 42000) rfl a1 a2 a3 a5 a6 g3
    have G4 := frac5 (T := 42000) rfl a1 a2 a3 a4 a6 g4
    have G5 := frac5 (T := 42000) rfl a1 a2 a3 a4 a5 g5
    have H01 := frac4 (T := 13000) rfl a3 a4 a5 a6 h01
    have H02 := frac4 (T := 13000) rfl a2 a4 a5 a6 h02
    have H03 := frac4 (T := 13000) rfl a2 a3 a5 a6 h03
    have H04 := frac4 (T := 13000) rfl a2 a3 a4 a6 h04
    have H05 := frac4 (T := 13000) rfl a2 a3 a4 a5 h05
    have H12 := frac4 (T := 13000) rfl a1 a4 a5 a6 h12
    have H13 := frac4 (T := 13000) rfl a1 a3 a5 a6 h13
    have H14 := frac4 (T := 13000) rfl a1 a3 a4 a6 h14
    have H15 := frac4 (T := 13000) rfl a1 a3 a4 a5 h15
    have H23 := frac4 (T := 13000) rfl a1 a2 a5 a6 h23
    have H24 := frac4 (T := 13000) rfl a1 a2 a4 a6 h24
    have H25 := frac4 (T := 13000) rfl a1 a2 a4 a5 h25
    have H34 := frac4 (T := 13000) rfl a1 a2 a3 a6 h34
    have H35 := frac4 (T := 13000) rfl a1 a2 a3 a5 h35
    have H45 := frac4 (T := 13000) rfl a1 a2 a3 a4 h45
    clear a1 a2 a3 a4 a5 a6 g g0 g1 g2 g3 g4 g5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    push_cast at G G0 G1 G2 G3 G4 G5 H01 H02 H03 H04 H05 H12 H13 H14 H15 H23 H24 H25 H34 H35 H45
    refine leave G (fun i => ?_) fun i j hij => ?_
    · fin_cases i
      · change _ ≤ _ - q0; linarith only [G0]
      · change _ ≤ _ - q1; linarith only [G1]
      · change _ ≤ _ - q2; linarith only [G2]
      · change _ ≤ _ - q3; linarith only [G3]
      · change _ ≤ _ - q4; linarith only [G4]
      · change _ ≤ _ - q5; linarith only [G5]
    · fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · change _ ≤ _ - q0 - q1; linarith only [H01]
      · change _ ≤ _ - q0 - q2; linarith only [H02]
      · change _ ≤ _ - q0 - q3; linarith only [H03]
      · change _ ≤ _ - q0 - q4; linarith only [H04]
      · change _ ≤ _ - q0 - q5; linarith only [H05]
      · change _ ≤ _ - q1 - q2; linarith only [H12]
      · change _ ≤ _ - q1 - q3; linarith only [H13]
      · change _ ≤ _ - q1 - q4; linarith only [H14]
      · change _ ≤ _ - q1 - q5; linarith only [H15]
      · change _ ≤ _ - q2 - q3; linarith only [H23]
      · change _ ≤ _ - q2 - q4; linarith only [H24]
      · change _ ≤ _ - q2 - q5; linarith only [H25]
      · change _ ≤ _ - q3 - q4; linarith only [H34]
      · change _ ≤ _ - q3 - q5; linarith only [H35]
      · change _ ≤ _ - q4 - q5; linarith only [H45]

end PromotedCentres
