import MissingSignPaths.Numbers

/-! # Repeated slots on an alternating path (math-model 107q, section 2) -/

namespace MissingSignPaths

section
variable {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
include hp hq

/-- If a later number at distance at least four is not greater than the first, then the first is greater than the constant `c = (1 + p² + q²) / (p q)` of the recurrence. -/
theorem U_back {k : ℕ} (k4 : 4 ≤ k) (h : U p q k ≤ U p q 0) : 1 + p ^ 2 + q ^ 2 < p * (p * q) := by
  obtain ⟨c, c2, lin⟩ := U_lin hp hq
  have pos := fun n => (U_pos hp hq n).1
  have conv : ∀ n, 2 * U p q (n + 1) < U p q n + U p q (n + 2) := fun n => by rw [lin]; exact mul_lt_mul_of_pos_right c2 (pos _)
  have down : ∀ n, U p q (n + 1) ≤ U p q n → ∀ i ≤ n + 1, U p q (n + 1) ≤ U p q i := fun n => by
    induction n with
    | zero => intro h i hi; interval_cases i; exacts [h, le_rfl]
    | succ n ih =>
      intro h i hi
      have := conv n
      rcases Nat.lt_or_ge i (n + 2) with l | l
      · exact h.trans (ih (by linarith) i (by omega))
      · rw [show i = n + 1 + 1 by omega]
  have up : ∀ n, U p q n ≤ U p q (n + 1) → ∀ j, U p q n ≤ U p q (n + j) ∧ U p q (n + j) ≤ U p q (n + j + 1) := fun n h j => by
    induction j with
    | zero => exact ⟨le_rfl, h⟩
    | succ j ih =>
      have := conv (n + j)
      rw [show n + (j + 1) = n + j + 1 from rfl]
      exact ⟨ih.1.trans ih.2, by rw [show n + j + 1 + 1 = n + j + 2 from rfl]; linarith [ih.2]⟩
  have h4 : U p q 4 ≤ U p q 0 := by
    rcases le_total (U p q 4) (U p q 3) with l | l
    · exact down 3 l 0 (by omega)
    · have := (up 3 l (k - 3)).1
      have h' := (up 3 l 1).1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le k4
      have m : U p q 4 ≤ U p q (4 + j) := by
        have l' := (up 3 l 1).2
        exact (up 4 l' j).1
      exact m.trans h
  have l0 := lin 0; have l1 := lin 1; have l2 := lin 2; have r1 := U_rec hp hq 1
  simp only [Nat.zero_add, show 1 + 2 = 3 from rfl, show 1 + 1 = 2 from rfl, show 2 + 2 = 4 from rfl, show 2 + 1 = 3 from rfl] at l0 l1 l2 r1
  have p0 := pos 0; have p1 := pos 1; have p2 := pos 2; have p3 := pos 3
  have e0 : U p q 0 = p := rfl
  have e1 : U p q 1 = q := rfl
  have r0 := U_rec hp hq 0
  simp only [Nat.zero_add] at r0
  generalize U p q 0 = u0 at *; generalize U p q 1 = u1 at *; generalize U p q 2 = u2 at *; generalize U p q 3 = u3 at *; generalize U p q 4 = u4 at *
  subst e0 e1
  have s : u0 + u4 = (c ^ 2 - 2) * u2 := by linear_combination l0 + l2 + c * l1
  have big : (c ^ 2 - 2) * u2 ≤ 2 * u0 := by linarith
  have inv : 4 ≤ (c ^ 2 - 4) * u2 ^ 2 := by
    have : (u1 - u3) ^ 2 = (c ^ 2 - 4) * u2 ^ 2 - 4 := by linear_combination (u1 + u3 + c * u2) * l1 - 4 * r1
    nlinarith [sq_nonneg (u1 - u3)]
  have cu : c < u0 := by
    by_contra k
    push Not at k
    have h1 : 0 < c ^ 2 - 2 := by nlinarith
    have h2 : ((c ^ 2 - 2) * u2) ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : 0 < c ^ 2 - 4 := by nlinarith
    have h4 : 4 * (c ^ 2 - 2) ^ 2 ≤ (c ^ 2 - 4) * (2 * c) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left inv (sq_nonneg (c ^ 2 - 2)), mul_le_mul_of_nonneg_left h2 h3.le]
    nlinarith
  have : 1 + u0 ^ 2 + u1 ^ 2 = c * (u0 * u1) := by linear_combination u0 * l0 - r0
  rw [this]
  exact mul_lt_mul_of_pos_right cu (mul_pos p0 p1)

/-- **A repetition at a distance divisible by four** is symmetric about a number of the same parity, and all numbers of the other parity are greater than one. -/
theorem U_rep {s D n : ℕ} (D0 : 0 < D) (D2 : D % 2 = 0) (e : U p q s = U p q (s + 2 * D)) (ns : n % 2 ≠ s % 2) : 1 < U p q n := by
  obtain ⟨c, c2, lin⟩ := U_lin hp hq
  have pos := fun n => (U_pos hp hq n).1
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ d, f d = U p q (s + D + d) - U p q (s + D - d) := ⟨_, fun _ => rfl⟩
  have f0 : f 0 = 0 := by rw [hf]; simp
  have fr : ∀ d, d + 2 ≤ s + D → f d + f (d + 2) = c * f (d + 1) := fun d h => by
    have h1 := lin (s + D + d); have h2 := lin (s + D - (d + 2))
    rw [show s + D - (d + 2) + 2 = s + D - d by omega, show s + D - (d + 2) + 1 = s + D - (d + 1) by omega] at h2
    rw [hf, hf, hf, show s + D + (d + 2) = s + D + d + 2 from rfl, show s + D + (d + 1) = s + D + d + 1 from rfl]
    linear_combination h1 - h2
  have fD : f D = 0 := by rw [hf, show s + D + D = s + 2 * D by ring, show s + D - D = s by omega, e, sub_self]
  have gr : ∀ t : ℝ, 0 < t * f 1 → ∀ d, d + 1 ≤ s + D → 0 ≤ t * f d ∧ t * f d < t * f (d + 1) := fun t h d => by
    induction d with
    | zero => intro _; rw [f0]; simpa using h
    | succ d ih =>
      intro hd
      obtain ⟨i1, i2⟩ := ih (by omega)
      have := fr d (by omega)
      refine ⟨by linarith, ?_⟩
      have e' : t * f (d + 1 + 1) = c * (t * f (d + 1)) - t * f d := by rw [show d + 1 + 1 = d + 2 from rfl]; linear_combination t * this
      rw [e']; nlinarith
  have f1 : f 1 = 0 := by
    by_contra k
    have : 0 < f 1 * f 1 := mul_self_pos.2 k
    have g := gr _ this (D - 1) (by omega)
    rw [show D - 1 + 1 = D by omega, fD, mul_zero] at g
    linarith
  have all : ∀ d, d + 1 ≤ s + D → f d = 0 ∧ f (d + 1) = 0 := fun d => by
    induction d with
    | zero => intro _; exact ⟨f0, f1⟩
    | succ d ih =>
      intro hd
      obtain ⟨i1, i2⟩ := ih (by omega)
      have := fr d (by omega)
      rw [i1, i2] at this
      exact ⟨i2, by rw [show d + 1 + 1 = d + 2 from rfl]; linarith⟩
  -- the centre
  have r := U_rec hp hq (s + D - 1)
  rw [show s + D - 1 + 2 = s + D + 1 by omega, show s + D - 1 + 1 = s + D by omega] at r
  have e1 : U p q (s + D - 1) = U p q (s + D + 1) := by have := hf 1; rw [f1] at this; linarith
  rw [e1] at r
  have q1 := pos (s + D + 1); have q0 := pos (s + D)
  have one : 1 < U p q (s + D + 1) := by nlinarith
  have inc : U p q (s + D) < U p q (s + D + 1) := by nlinarith
  have up : ∀ j, U p q (s + D + j) < U p q (s + D + j + 1) := fun j => by
    induction j with
    | zero => exact inc
    | succ j ih =>
      have := lin (s + D + j); have := pos (s + D + j + 1)
      rw [show s + D + (j + 1) = s + D + j + 1 from rfl, show s + D + j + 1 + 1 = s + D + j + 2 from rfl]; nlinarith
  have up1 : ∀ j, 1 < U p q (s + D + (j + 1)) := fun j => by
    induction j with
    | zero => exact one
    | succ j ih => exact ih.trans (up (j + 1))
  rcases Nat.lt_trichotomy n (s + D) with l | l | l
  · have := (all (s + D - n - 1) (by omega)).2
    rw [hf, show s + D - n - 1 + 1 = s + D - n by omega, show s + D - (s + D - n) = n by omega] at this
    have h := up1 (s + D - n - 1)
    rw [show s + D - n - 1 + 1 = s + D - n by omega] at h
    linarith
  · omega
  · have h := up1 (n - (s + D) - 1)
    rwa [show s + D + (n - (s + D) - 1 + 1) = n by omega] at h

/-- The ratios at distance two do not decrease. -/
theorem U_log (n : ℕ) : U p q (n + 2) ^ 2 < U p q n * U p q (n + 4) := by
  have := (U_dif hp hq n 3).1; have r := U_rec hp hq (n + 1)
  rw [show n + 3 + 1 = n + 4 from rfl] at this
  rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at r
  linarith

/-- The squares `u_(n+2) / u_n` of the text's `D`, against the first of them. -/
theorem U_ratio (i : ℕ) (n : ℕ) : U p q (i + 2) * U p q (i + 2 * n) ≤ U p q i * U p q (i + 2 * n + 2) := by
  have pos := fun n => (U_pos hp hq n).1
  induction n with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact (mul_comm _ _).le
  | succ n ih =>
    have l := U_log hp hq (i + 2 * n)
    rw [show i + 2 * (n + 1) = i + 2 * n + 2 from rfl, show i + 2 * n + 2 + 2 = i + 2 * n + 4 from rfl]
    have h1 := pos (i + 2 * n); have h2 := pos (i + 2 * n + 2); have h3 := pos i
    refine le_of_mul_le_mul_left ?_ h1
    nlinarith [mul_le_mul_of_nonneg_right ih h2.le, mul_lt_mul_of_pos_left l h3]

end

section
variable {X Y : ℕ → ℝ} {L : ℕ} (A : Alt X Y L)
include A

/-- The sign at a slot of `X`. -/
theorem Alt.sgnX : ∀ i ≤ L, (xs i % 4 = 0 → 0 < X 0 * X i) ∧ (xs i % 4 = 2 → X 0 * X i < 0) := by
  intro i
  induction i with
  | zero => intro h; exact ⟨fun _ => mul_self_pos.2 (A.x0 0 h), fun h => by simp [xs] at h⟩
  | succ i ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · obtain ⟨-, x⟩ := A.even i (by omega) e
      have e' : (i + 1) % 2 = 1 := by omega
      simp only [xs, e, e', if_true, one_ne_zero, if_false] at h1 h2 ⊢
      have neg : X i * X (i + 1) < 0 := by rw [x]; nlinarith [sq_nonneg (Y i)]
      have sq := sq_pos_of_ne_zero (A.x0 i (by omega))
      have t : X 0 * X i * (X i * X (i + 1)) = X i ^ 2 * (X 0 * X (i + 1)) := by ring
      constructor
      · intro m
        have := mul_pos_of_neg_of_neg (h2 (by omega)) neg
        rw [t] at this; exact (mul_pos_iff_of_pos_left sq).1 this
      · intro m
        have := mul_neg_of_pos_of_neg (h1 (by omega)) neg
        rw [t] at this; by_contra k; push Not at k; exact absurd this (not_lt.2 (mul_nonneg sq.le k))
    · obtain ⟨x, -⟩ := A.odd i (by omega) e
      have e' : (i + 1) % 2 = 0 := by omega
      simp only [xs, e, e', if_true, one_ne_zero, if_false] at h1 h2 ⊢
      rw [x]; exact ⟨h1, h2⟩

/-- The sign at a slot of `Y`. -/
theorem Alt.sgnY : ∀ i ≤ L, (ys i % 4 = 1 → 0 < Y 0 * Y i) ∧ (ys i % 4 = 3 → Y 0 * Y i < 0) := by
  intro i
  induction i with
  | zero => intro h; exact ⟨fun _ => mul_self_pos.2 (A.y0 0 h), fun h => by simp [ys] at h⟩
  | succ i ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · obtain ⟨y, -⟩ := A.even i (by omega) e
      have e' : (i + 1) % 2 = 1 := by omega
      simp only [ys, e, e', if_true, one_ne_zero, if_false] at h1 h2 ⊢
      rw [y]; exact ⟨h1, h2⟩
    · obtain ⟨-, x⟩ := A.odd i (by omega) e
      have e' : (i + 1) % 2 = 0 := by omega
      simp only [ys, e, e', if_true, one_ne_zero, if_false] at h1 h2 ⊢
      have neg : Y i * Y (i + 1) < 0 := by rw [x]; nlinarith [sq_nonneg (X i)]
      have sq := sq_pos_of_ne_zero (A.y0 i (by omega))
      have t : Y 0 * Y i * (Y i * Y (i + 1)) = Y i ^ 2 * (Y 0 * Y (i + 1)) := by ring
      constructor
      · intro m
        have := mul_pos_of_neg_of_neg (h2 (by omega)) neg
        rw [t] at this; exact (mul_pos_iff_of_pos_left sq).1 this
      · intro m
        have := mul_neg_of_pos_of_neg (h1 (by omega)) neg
        rw [t] at this; by_contra k; push Not at k; exact absurd this (not_lt.2 (mul_nonneg sq.le k))

/-- **A repeated slot makes the other coordinate greater than one** everywhere. -/
theorem Alt.rep {i i' : ℕ} (hi : i ≤ L) (hi' : i' ≤ L) : (X i = X i' → xs i ≠ xs i' → ∀ n ≤ L, 1 < |Y n|) ∧ (Y i = Y i' → ys i ≠ ys i' → ∀ n ≤ L, 1 < |X n|) := by
  have mx : ∀ i, xs i % 2 = 0 := fun i => by unfold xs; split_ifs <;> omega
  have my : ∀ i, ys i % 2 = 1 := fun i => by unfold ys; split_ifs <;> omega
  have key : ∀ s t n : ℕ, s ≠ t → s % 4 = t % 4 → U |X 0| |Y 0| s = U |X 0| |Y 0| t → n % 2 ≠ s % 2 → 1 < U |X 0| |Y 0| n := by
    have : ∀ s t n : ℕ, s < t → s % 4 = t % 4 → U |X 0| |Y 0| s = U |X 0| |Y 0| t → n % 2 ≠ s % 2 → 1 < U |X 0| |Y 0| n := fun s t n st m e ns =>
      U_rep A.pos.1 A.pos.2 (D := (t - s) / 2) (by omega) (by omega) (by rw [show s + 2 * ((t - s) / 2) = t by omega]; exact e) ns
    intro s t n st m e ns
    rcases Nat.lt_or_gt_of_ne st with h | h
    exacts [this s t n h m e ns, this t s n h m.symm e.symm (by omega)]
  constructor
  · intro e n' n hn
    rw [(A.abs n hn).2]
    refine key (xs i) (xs i') _ n' ?_ (by rw [← (A.abs i hi).1, ← (A.abs i' hi').1, e]) (by rw [mx, my]; decide)
    have a := Alt.sgnX A i hi; have b := Alt.sgnX A i' hi'; rw [← e] at b
    have := mx i; have := mx i'
    rcases (by omega : xs i % 4 = 0 ∨ xs i % 4 = 2) with h | h <;> rcases (by omega : xs i' % 4 = 0 ∨ xs i' % 4 = 2) with h' | h'
    · omega
    · exact absurd (a.1 h) (b.2 h').not_gt
    · exact absurd (b.1 h') (a.2 h).not_gt
    · omega
  · intro e n' n hn
    rw [(A.abs n hn).1]
    refine key (ys i) (ys i') _ n' ?_ (by rw [← (A.abs i hi).2, ← (A.abs i' hi').2, e]) (by rw [mx, my]; decide)
    have a := Alt.sgnY A i hi; have b := Alt.sgnY A i' hi'; rw [← e] at b
    have := my i; have := my i'
    rcases (by omega : ys i % 4 = 1 ∨ ys i % 4 = 3) with h | h <;> rcases (by omega : ys i' % 4 = 1 ∨ ys i' % 4 = 3) with h' | h'
    · omega
    · exact absurd (a.1 h) (b.2 h').not_gt
    · exact absurd (b.1 h') (a.2 h).not_gt
    · omega

/-- **The case `a ≤ exp t`**: if the first number is not greater than `c`, no vertex at odd distance has an `X` of the same sign and at most the same size. -/
theorem Alt.low (o : L % 2 = 1) (s : 0 < X 0 * X L) (le : |X L| ≤ |X 0|) : 1 + X 0 ^ 2 + Y 0 ^ 2 < |X 0| * |X 0 * Y 0| := by
  have e : xs L = L + 1 := by unfold xs; rw [if_neg (by omega)]
  have h := A.abs L le_rfl
  have sg := (Alt.sgnX A L le_rfl).2
  have : 4 ≤ L + 1 := by
    by_contra k
    have : L = 1 := by omega
    subst this
    exact absurd s (sg (by rw [e])).not_gt
  rw [← e] at this
  have := U_back A.pos.1 A.pos.2 this (by rw [← h.1]; exact le)
  rwa [sq_abs, sq_abs, ← abs_mul] at this

/-- **The outward alternation**: at odd distance, if the first side changes `X`, and at even distance at least two, if the first side changes `Y`, `D ≥ 1 / |X 0|`. -/
theorem Alt.out (L0 : 0 < L) : (L % 2 = 1 → 1 + Y L ^ 2 < X 0 ^ 2 * X L ^ 2) := by
  intro o
  have h := A.abs L le_rfl
  have e1 : xs L = L + 1 := by unfold xs; rw [if_neg (by omega)]
  have e2 : ys L = L := by unfold ys; rw [if_neg (by omega)]
  rw [e1, e2] at h
  have P := fun n => (U_pos A.pos.1 A.pos.2 n).1
  have r := U_rec A.pos.1 A.pos.2 (L - 1)
  rw [show L - 1 + 2 = L + 1 by omega, show L - 1 + 1 = L by omega] at r
  have q := U_ratio A.pos.1 A.pos.2 0 ((L - 1) / 2)
  rw [show 0 + 2 * ((L - 1) / 2) = L - 1 by omega, show L - 1 + 2 = L + 1 by omega, Nat.zero_add] at q
  have r0 := U_rec A.pos.1 A.pos.2 0
  rw [Nat.zero_add] at r0
  rw [← sq_abs (Y L), ← sq_abs (X 0), ← sq_abs (X L), h.1, h.2, ← r]
  have p0 := P 0; have p1 := P (L + 1); have p2 := P 1; have p3 := P (L - 1); have p4 := P 2
  simp only [Nat.zero_add] at r0
  have g : U |X 0| |Y 0| (L - 1) < U |X 0| |Y 0| 0 ^ 2 * U |X 0| |Y 0| (L + 1) := by
    have h1 := mul_le_mul_of_nonneg_left q p0.le
    nlinarith [mul_pos p3 (pow_pos p2 2)]
  have k := mul_lt_mul_of_pos_right g p1
  rw [show U |X 0| |Y 0| 0 = |X 0| from rfl] at k
  linarith

/-- The other arm. -/
theorem Alt.out' (L0 : 0 < L) (o : L % 2 = 0) : 1 + X L ^ 2 < Y 0 ^ 2 * Y L ^ 2 := by
  have h := A.abs L le_rfl
  have e1 : xs L = L := by unfold xs; rw [if_pos o]
  have e2 : ys L = L + 1 := by unfold ys; rw [if_pos o]
  rw [e1, e2] at h
  have P := fun n => (U_pos A.pos.1 A.pos.2 n).1
  have r := U_rec A.pos.1 A.pos.2 (L - 1)
  rw [show L - 1 + 2 = L + 1 by omega, show L - 1 + 1 = L by omega] at r
  have q := U_ratio A.pos.1 A.pos.2 1 ((L - 2) / 2)
  rw [show 1 + 2 * ((L - 2) / 2) = L - 1 by omega, show L - 1 + 2 = L + 1 by omega] at q
  have r0 := U_rec A.pos.1 A.pos.2 1
  rw [← sq_abs (X L), ← sq_abs (Y 0), ← sq_abs (Y L), h.1, h.2, ← r]
  have p0 := P 1; have p1 := P (L + 1); have p2 := P (1 + 1); have p3 := P (L - 1); have p4 := P (1 + 2)
  have g : U |X 0| |Y 0| (L - 1) < U |X 0| |Y 0| 1 ^ 2 * U |X 0| |Y 0| (L + 1) := by
    have h1 := mul_le_mul_of_nonneg_left q p0.le
    nlinarith [mul_pos p3 (pow_pos p2 2)]
  have k := mul_lt_mul_of_pos_right g p1
  rw [show U |X 0| |Y 0| 1 = |Y 0| from rfl] at k
  linarith

end

end MissingSignPaths
