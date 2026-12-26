import Mathlib.Tactic

/-! The plane seen from a ray: a fan of `4K` directions and the `8K` positions it defines
(even = on a line of the fan, odd = strictly between two consecutive lines).
Everything here is in coordinates `ℝ × ℝ`; no angles are used. -/

namespace Ring

/-- The plane, in coordinates. -/
abbrev P2 := ℝ × ℝ

/-- Inner product of the plane. -/
def pd (x y : P2) : ℝ := x.1 * y.1 + x.2 * y.2

/-- Quarter turn. -/
def J (x : P2) : P2 := (-x.2, x.1)

theorem pd_comm (x y : P2) : pd x y = pd y x := by simp [pd]; ring
theorem pd_J_J (x y : P2) : pd (J x) (J y) = pd x y := by simp [pd, J]; ring
theorem pd_J_self (x : P2) : pd x (J x) = 0 := by simp [pd, J]; ring
theorem pd_self_J (x : P2) : pd (J x) x = 0 := by simp [pd, J]; ring
theorem J_J (x : P2) : J (J x) = -x := by ext <;> simp [J]
theorem J_smul (t : ℝ) (x : P2) : J (t • x) = t • J x := by simp [J]
theorem J_add (x y : P2) : J (x + y) = J x + J y := by simp [J]; ring
theorem pd_neg_right (x y : P2) : pd x (-y) = - pd x y := by simp [pd]; ring
theorem pd_smul_smul (s t : ℝ) (x y : P2) : pd (s • x) (t • y) = s * t * pd x y := by
  simp [pd]; ring
theorem pd_add_left (x y z : P2) : pd (x + y) z = pd x z + pd y z := by simp [pd]; ring
theorem pd_add_right (x y z : P2) : pd x (y + z) = pd x y + pd x z := by simp [pd]; ring
theorem pd_self_nonneg (x : P2) : 0 ≤ pd x x := by simp only [pd]; nlinarith [sq_nonneg x.1, sq_nonneg x.2]

/-- `x` is at position `p` of the fan `u`: for even `p` on the half-line of `u (p/2)`, for
odd `p` strictly between the half-lines of `u (p/2)` and `u (p/2 + 1)`. -/
def At (u : ℤ → P2) (p : ℤ) (x : P2) : Prop :=
  (p % 2 = 0 ∧ ∃ t : ℝ, 0 < t ∧ x = t • u (p / 2)) ∨
  (p % 2 = 1 ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • u (p / 2) + t • u (p / 2 + 1))

/-- A fan of `4K` half-lines `u 0, u 1, …` in cyclic order: `K` steps are a quarter turn,
fewer than `K` steps an acute angle, and every nonzero vector has one of the `8K` positions. -/
structure Fan (K : ℤ) where
  u : ℤ → P2
  hK : 0 < K
  rot : ∀ k, u (k + K) = J (u k)
  pos : ∀ i d, 0 ≤ d → d < K → 0 < pd (u i) (u (i + d))
  cover : ∀ x : P2, x ≠ 0 → ∃ p, 0 ≤ p ∧ p < 8 * K ∧ At u p x

namespace Fan
variable {K : ℤ} (F : Fan K)

theorem u2 (k : ℤ) : F.u (k + 2 * K) = - F.u k := by
  have : k + 2 * K = k + K + K := by ring
  rw [this, F.rot, F.rot, J_J]

theorem u4 (k : ℤ) : F.u (k + 4 * K) = F.u k := by
  have : k + 4 * K = k + 2 * K + 2 * K := by ring
  rw [this, F.u2, F.u2, neg_neg]

theorem u4' (k : ℤ) : F.u (k - 4 * K) = F.u k := by
  have := F.u4 (k - 4 * K); rw [sub_add_cancel] at this; exact this.symm

theorem Gpos (i j : ℤ) (h : -K < j - i ∧ j - i < K) : 0 < pd (F.u i) (F.u j) := by
  rcases le_total i j with hij | hij
  · have := F.pos i (j - i) (by omega) (by omega)
    rwa [add_sub_cancel] at this
  · have := F.pos j (i - j) (by omega) (by omega)
    rw [add_sub_cancel] at this
    rwa [pd_comm]

theorem Gzero (i j : ℤ) (h : j - i = K ∨ j - i = -K) : pd (F.u i) (F.u j) = 0 := by
  rcases h with h | h
  · have : j = i + K := by omega
    rw [this, F.rot, pd_J_self]
  · have : i = j + K := by omega
    rw [this, F.rot, pd_self_J]

theorem Gnn (i j : ℤ) (h : -K ≤ j - i ∧ j - i ≤ K) : 0 ≤ pd (F.u i) (F.u j) := by
  by_cases h1 : j - i = K ∨ j - i = -K
  · exact (F.Gzero i j h1).ge
  · exact (F.Gpos i j (by omega)).le

theorem Gzero3 (i j : ℤ) (h : j - i = 3 * K ∨ j - i = - (3 * K)) :
    pd (F.u i) (F.u j) = 0 := by
  rcases h with h | h
  · rw [← F.u4' j]; exact F.Gzero _ _ (by omega)
  · rw [← F.u4 j]; exact F.Gzero _ _ (by omega)

/-! ### Signs of inner products from positions -/

theorem at_shift {p : ℤ} {x : P2} (h : At F.u p x) : At F.u (p + 8 * K) x := by
  have h1 : (p + 8 * K) % 2 = p % 2 := by omega
  have h2 : (p + 8 * K) / 2 = p / 2 + 4 * K := by omega
  have h3 : p / 2 + 4 * K + 1 = p / 2 + 1 + 4 * K := by ring
  unfold At; rw [h1, h2, h3, F.u4, F.u4]; exact h

theorem at_shift' {p : ℤ} {x : P2} (h : At F.u p x) : At F.u (p - 8 * K) x := by
  have h1 : (p - 8 * K) % 2 = p % 2 := by omega
  have h2 : (p - 8 * K) / 2 = p / 2 - 4 * K := by omega
  have h3 : p / 2 - 4 * K + 1 = p / 2 + 1 - 4 * K := by ring
  unfold At; rw [h1, h2, h3, F.u4', F.u4']; exact h

theorem at_neg {p : ℤ} {x : P2} (h : At F.u p x) : At F.u (p + 4 * K) (-x) := by
  have h1 : (p + 4 * K) % 2 = p % 2 := by omega
  have h2 : (p + 4 * K) / 2 = p / 2 + 2 * K := by omega
  have h3 : p / 2 + 2 * K + 1 = p / 2 + 1 + 2 * K := by ring
  unfold At; rw [h1, h2, h3, F.u2, F.u2]
  rcases h with ⟨hp, t, ht, rfl⟩ | ⟨hp, s, t, hs, ht, rfl⟩
  · exact Or.inl ⟨hp, t, ht, by simp⟩
  · exact Or.inr ⟨hp, s, t, hs, ht, by simp; ring⟩

theorem at_neg' {p : ℤ} {x : P2} (h : At F.u p x) : At F.u (p - 4 * K) (-x) := by
  have := F.at_shift' (F.at_neg h)
  have e : p + 4 * K - 8 * K = p - 4 * K := by ring
  rwa [e] at this

theorem at_J {p : ℤ} {x : P2} (h : At F.u p x) : At F.u (p + 2 * K) (J x) := by
  have h1 : (p + 2 * K) % 2 = p % 2 := by omega
  have h2 : (p + 2 * K) / 2 = p / 2 + K := by omega
  have h3 : p / 2 + K + 1 = p / 2 + 1 + K := by ring
  unfold At; rw [h1, h2, h3, F.rot, F.rot]
  rcases h with ⟨hp, t, ht, rfl⟩ | ⟨hp, s, t, hs, ht, rfl⟩
  · exact Or.inl ⟨hp, t, ht, by rw [J_smul]⟩
  · exact Or.inr ⟨hp, s, t, hs, ht, by rw [J_add, J_smul, J_smul]⟩

/-- Positions less than a quarter turn apart: the inner product is positive. -/
theorem pos_close0 {p q : ℤ} {x y : P2} (hx : At F.u p x) (hy : At F.u q y)
    (h : -(2 * K) < q - p ∧ q - p < 2 * K) : 0 < pd x y := by
  have hK := F.hK
  rcases hx with ⟨hp, t, ht, rfl⟩ | ⟨hp, s, t, hs, ht, rfl⟩ <;>
  rcases hy with ⟨hq, t', ht', rfl⟩ | ⟨hq, s', t', hs', ht', rfl⟩
  · rw [pd_smul_smul]
    have := F.Gpos (p / 2) (q / 2) (by omega)
    positivity
  · rw [pd_add_right, pd_smul_smul, pd_smul_smul]
    have h1 := F.Gnn (p / 2) (q / 2) (by omega)
    have h2 := F.Gnn (p / 2) (q / 2 + 1) (by omega)
    by_cases hc : -K < q / 2 - p / 2
    · have h3 := F.Gpos (p / 2) (q / 2) (by omega)
      have : 0 < t * s' * pd (F.u (p / 2)) (F.u (q / 2)) := by positivity
      have : 0 ≤ t * t' * pd (F.u (p / 2)) (F.u (q / 2 + 1)) := by positivity
      linarith
    · have h3 := F.Gpos (p / 2) (q / 2 + 1) (by omega)
      have : 0 ≤ t * s' * pd (F.u (p / 2)) (F.u (q / 2)) := by positivity
      have : 0 < t * t' * pd (F.u (p / 2)) (F.u (q / 2 + 1)) := by positivity
      linarith
  · rw [pd_add_left, pd_smul_smul, pd_smul_smul]
    have h1 := F.Gnn (p / 2) (q / 2) (by omega)
    have h2 := F.Gnn (p / 2 + 1) (q / 2) (by omega)
    by_cases hc : q / 2 - p / 2 < K
    · have h3 := F.Gpos (p / 2) (q / 2) (by omega)
      have : 0 < s * t' * pd (F.u (p / 2)) (F.u (q / 2)) := by positivity
      have : 0 ≤ t * t' * pd (F.u (p / 2 + 1)) (F.u (q / 2)) := by positivity
      linarith
    · have h3 := F.Gpos (p / 2 + 1) (q / 2) (by omega)
      have : 0 ≤ s * t' * pd (F.u (p / 2)) (F.u (q / 2)) := by positivity
      have : 0 < t * t' * pd (F.u (p / 2 + 1)) (F.u (q / 2)) := by positivity
      linarith
  · rw [pd_add_left, pd_add_right, pd_add_right, pd_smul_smul, pd_smul_smul, pd_smul_smul,
      pd_smul_smul]
    have h1 := F.Gpos (p / 2) (q / 2) (by omega)
    have h2 := F.Gnn (p / 2) (q / 2 + 1) (by omega)
    have h3 := F.Gnn (p / 2 + 1) (q / 2) (by omega)
    have h4 := F.Gpos (p / 2 + 1) (q / 2 + 1) (by omega)
    have : 0 < s * s' * pd (F.u (p / 2)) (F.u (q / 2)) := by positivity
    have : 0 ≤ s * t' * pd (F.u (p / 2)) (F.u (q / 2 + 1)) := by positivity
    have : 0 ≤ t * s' * pd (F.u (p / 2 + 1)) (F.u (q / 2)) := by positivity
    have : 0 < t * t' * pd (F.u (p / 2 + 1)) (F.u (q / 2 + 1)) := by positivity
    linarith

/-- `q - p` is less than a quarter turn, modulo a full turn (for `|q - p| < 10K`). -/
def Close (K p q : ℤ) : Prop :=
  (-(2 * K) < q - p ∧ q - p < 2 * K) ∨ (6 * K < q - p ∧ q - p < 10 * K) ∨
    (-(10 * K) < q - p ∧ q - p < -(6 * K))

/-- `q - p` is more than a quarter turn, modulo a full turn (for `|q - p| < 10K`). -/
def Far (K p q : ℤ) : Prop :=
  (2 * K < q - p ∧ q - p < 6 * K) ∨ (-(6 * K) < q - p ∧ q - p < -(2 * K))

theorem pos_close {p q : ℤ} {x y : P2} (hx : At F.u p x) (hy : At F.u q y)
    (h : Close K p q) : 0 < pd x y := by
  rcases h with h | h | h
  · exact F.pos_close0 hx hy h
  · exact F.pos_close0 hx (F.at_shift' hy) (by omega)
  · exact F.pos_close0 hx (F.at_shift hy) (by omega)

theorem neg_far {p q : ℤ} {x y : P2} (hx : At F.u p x) (hy : At F.u q y)
    (h : Far K p q) : pd x y < 0 := by
  have hK := F.hK
  rcases h with h | h
  · have := F.pos_close0 hx (F.at_neg' hy) (by omega)
    rw [pd_neg_right] at this; linarith
  · have := F.pos_close0 hx (F.at_neg hy) (by omega)
    rw [pd_neg_right] at this; linarith

/-- Two points of the fan exactly a quarter turn apart are orthogonal. -/
theorem zero_quarter {p q : ℤ} {x y : P2} (hx : At F.u p x) (hy : At F.u q y)
    (hp : p % 2 = 0) (hq : q % 2 = 0)
    (h : q - p = 2 * K ∨ q - p = -(2 * K) ∨ q - p = 6 * K ∨ q - p = -(6 * K)) :
    pd x y = 0 := by
  rcases hx with ⟨_, t, ht, rfl⟩ | ⟨hp', _⟩
  · rcases hy with ⟨_, t', ht', rfl⟩ | ⟨hq', _⟩
    · rw [pd_smul_smul]
      have : pd (F.u (p / 2)) (F.u (q / 2)) = 0 := by
        by_cases h1 : q - p = 2 * K ∨ q - p = -(2 * K)
        · exact F.Gzero _ _ (by omega)
        · exact F.Gzero3 _ _ (by omega)
      rw [this, mul_zero]
    · omega
  · omega

/-- Orthogonal vectors are a quarter turn apart. -/
theorem orth_quarter {p q : ℤ} {x y : P2} (hx : At F.u p x) (hy : At F.u q y)
    (h0 : pd x y = 0) (hr : -(10 * K) < q - p ∧ q - p < 10 * K) :
    q - p = 2 * K ∨ q - p = -(2 * K) ∨ q - p = 6 * K ∨ q - p = -(6 * K) := by
  by_contra hc
  have : Close K p q ∨ Far K p q := by unfold Close Far; omega
  rcases this with h | h
  · have := F.pos_close hx hy h; linarith
  · have := F.neg_far hx hy h; linarith

/-- The position of a vector is unique. -/
theorem at_unique {p q : ℤ} {x : P2} (hp : At F.u p x) (hq : At F.u q x)
    (h1 : 0 ≤ p ∧ p < 8 * K) (h2 : 0 ≤ q ∧ q < 8 * K) : p = q := by
  have hK := F.hK
  have h := F.orth_quarter (F.at_J hp) hq (pd_self_J x) (by omega)
  by_contra hne
  have : Far K p q := by unfold Far; omega
  have := F.neg_far hp hq this
  have := pd_self_nonneg x
  linarith

/-- Two vectors on the same line of the fan are parallel. -/
theorem parallel_of_even {p q : ℤ} {x y : P2} (hx : At F.u p x) (hy : At F.u q y)
    (hp : p % 2 = 0) (h : q = p ∨ q = p + 4 * K ∨ q = p - 4 * K) :
    ∃ c : ℝ, y = c • x := by
  have key : ∀ y, At F.u p y → ∃ c : ℝ, y = c • x := by
    intro y hy
    rcases hx with ⟨_, t, ht, rfl⟩ | ⟨hp', _⟩
    · rcases hy with ⟨_, t', ht', rfl⟩ | ⟨hq', _⟩
      · exact ⟨t' / t, by rw [smul_smul, div_mul_cancel₀ _ ht.ne']⟩
      · omega
    · omega
  rcases h with rfl | rfl | rfl
  · exact key y hy
  · have := F.at_neg' hy
    rw [add_sub_cancel_right] at this
    obtain ⟨c, hc⟩ := key _ this
    exact ⟨-c, by rw [neg_smul, ← hc, neg_neg]⟩
  · have := F.at_neg hy
    rw [sub_add_cancel] at this
    obtain ⟨c, hc⟩ := key _ this
    exact ⟨-c, by rw [neg_smul, ← hc, neg_neg]⟩

end Fan
end Ring
