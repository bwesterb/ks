import ThreeChains.Slopes

/-! # Sections 2 to 4: the possible ends of a chain -/

open TriangleRules OneFailure AnyDeletion FieldRecovered

namespace ThreeChains

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ} {c : Fin 3 → Bool → V} {p : Fin 3 → Bool → ℝ}

theorem bool_or (m m' : Bool) : m' = m ∨ m' = !m := by revert m m'; decide

section
variable (X : Sit G F S a b c p)
include X

theorem Sit.cenA : Cen G a (c 0 true) (c 0 false) (p 0) :=
  ⟨X.two.A.adj, fun s => by rw [← X.cen]; exact X.zero 0 s, fun s => by rw [← X.cen]; exact X.ne1 0 s, fun s => by rw [← X.cen]; exact X.slope 0 s⟩

theorem Sit.cenB : Cen G b (c 0 true) (c 0 false) (p 0) :=
  ⟨X.two.B.adj, fun s => by rw [← X.cen]; exact (X.two.zero (X.mem 0 s) 0).2 (X.zero 0 s), fun s => by rw [← X.cen]; exact fun k => X.ne1 0 s ((X.two.zero (X.mem 0 s) 1).1 k),
    fun s => by rw [← X.cen]; exact (X.slopeb s).1⟩

/-- A member of `S` off the plane of the chain. -/
theorem Sit.kinds {u : V} (hu : u ∈ S) (u0 : a u 0 ≠ 0) : (∀ i, a u i ≠ 0) ∨ (∃ m, u = c 1 m) ∨ ∃ m, u = c 2 m := by
  by_cases h1 : a u 1 = 0
  · exact Or.inr (Or.inl (X.all 1 u hu h1))
  by_cases h2 : a u 2 = 0
  · exact Or.inr (Or.inr (X.all 2 u hu h2))
  exact Or.inl fun i => by fin_cases i; exacts [u0, h1, h2]

theorem Sit.tr1 (q : ℝ) (m : Bool) : p 1 m * tr q (a (c 1 m)) = a (c 1 m) 0 ∧ p 1 m * tr q (b (c 1 m)) = b (c 1 m) 0 := by
  have z : a (c 1 m) 1 = 0 := X.zero 1 m
  have z' : b (c 1 m) 1 = 0 := (X.two.zero (X.mem 1 m) 1).2 z
  have h : a (c 1 m) 0 = p 1 m * a (c 1 m) 2 := X.slope 1 m
  constructor
  · rw [tr, z, h]; ring
  · rw [tr, z', (X.slopeb m).2.1]; ring

theorem Sit.tr2 (q : ℝ) (m : Bool) : tr q (a (c 2 m)) = -(q * p 2 m) * a (c 2 m) 0 ∧ tr q (b (c 2 m)) = q * p 2 m * b (c 2 m) 0 := by
  have z : a (c 2 m) 2 = 0 := X.zero 2 m
  have z' : b (c 2 m) 2 = 0 := (X.two.zero (X.mem 2 m) 2).2 z
  have h : a (c 2 m) 1 = p 2 m * a (c 2 m) 0 := X.slope 2 m
  constructor
  · rw [tr, z, h]; ring
  · rw [tr, z', (X.slopeb m).2.2]; ring

theorem Sit.sq_ne {t : V} (ht : t ∈ S) (int : ∀ i, a t i ≠ 0) : b t 0 ^ 2 - a t 0 ^ 2 ≠ 0 := fun h => by
  obtain ⟨un, wn⟩ := (X.nor.mv X.two ht).ne X.two int (X.nor.moves X.two ht int)
  exact mul_ne_zero (un 0) (wn 0) (by linear_combination -h)

/-- **The ratio of an interior changes in absolute value.** -/
theorem Sit.int_changes {t : V} (ht : t ∈ S) (int : ∀ i, a t i ≠ 0) (s : Bool) : (tr (p 0 s) (a t) * b t 0) ^ 2 ≠ (tr (p 0 s) (b t) * a t 0) ^ 2 := fun h => by
  have q := X.two.sq _ (X.mem 0 s) t ht
  have k := X.nor.kept _ (X.mem 0 s) 0 (X.zero 0 s) 1
  have z : a (c 0 s) 0 = 0 := X.zero 0 s
  have z' : b (c 0 s) 0 = 0 := (X.two.zero (X.mem 0 s) 0).2 z
  have e : a (c 0 s) 2 = p 0 s * a (c 0 s) 1 := X.slope 0 s
  have ua := X.two.A.unit t; have ub := X.two.B.unit t
  unfold dt at q ua ub
  rw [z, z', e, (X.slopeb s).1] at q
  have L : (b t 1 + p 0 s * b t 2) ^ 2 = (a t 1 + p 0 s * a t 2) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 (X.ne1 0 s)) (by
    show a (c 0 s) 1 ^ 2 * _ = a (c 0 s) 1 ^ 2 * _
    linear_combination q - (b t 1 + p 0 s * b t 2) ^ 2 * k)
  have f : ((1 + p 0 s ^ 2) - (a t 1 + p 0 s * a t 2) ^ 2) * (b t 0 ^ 2 - a t 0 ^ 2) = 0 := by
    unfold tr at h
    linear_combination h - (b t 0 ^ 2 * (1 + p 0 s ^ 2)) * ua + (a t 0 ^ 2 * (1 + p 0 s ^ 2)) * ub - a t 0 ^ 2 * L
  have pos : 0 < a t 0 ^ 2 := by have := int 0; positivity
  have l : (a t 1 + p 0 s * a t 2) ^ 2 < 1 + p 0 s ^ 2 := by
    have : (a t 1 + p 0 s * a t 2) ^ 2 + tr (p 0 s) (a t) ^ 2 = (1 + p 0 s ^ 2) * (1 - a t 0 ^ 2) := by unfold tr; linear_combination (1 + p 0 s ^ 2) * ua
    nlinarith [sq_nonneg (tr (p 0 s) (a t)), sq_nonneg (p 0 s)]
  exact mul_ne_zero (sub_ne_zero.2 l.ne') (X.sq_ne ht int) f

end

/-- What the chain equation says about its ends, for the chain at the axis 0. -/
structure Ends (S : Set V) (a : V → Fin 3 → ℝ) (c : Fin 3 → Bool → V) (p : Fin 3 → Bool → ℝ) (N : ℕ) (s0 sN : Bool) (u w : V) : Prop where
  out : ((∀ i, a u i ≠ 0) ∧ ∀ i, a w i ≠ 0) ∨ (∃ m m', u = c 1 m ∧ w = c 1 m') ∨ ∃ m m', u = c 2 m ∧ w = c 2 m'
  plane1 : ∀ m m', u = c 1 m → w = c 1 m' → ∃ j, (N = 2 * j ∧ sN = s0 ∧ p 1 m * p 1 m' * ((1 + p 0 s0 ^ 2) * ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) ^ j) + (1 + pr p 0) ^ (2 * j) = 0) ∨
    (N = 2 * j + 1 ∧ p 1 m * p 1 m' * ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) ^ (j + 1) + (1 + pr p 0) ^ (2 * j + 1) = 0)
  plane2 : ∀ m m', u = c 2 m → w = c 2 m' → ∃ j, (N = 2 * j ∧ sN = s0 ∧ (1 + p 0 s0 ^ 2) * ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) ^ j + p 0 s0 ^ 2 * (p 2 m * p 2 m') * (1 + pr p 0) ^ (2 * j) = 0) ∨
    (N = 2 * j + 1 ∧ ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) ^ (j + 1) + pr p 0 * (p 2 m * p 2 m') * (1 + pr p 0) ^ (2 * j + 1) = 0)
  one : N = 1 → ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) * (a u 0 * a w 0) + tr (p 0 s0) (a u) * tr (p 0 (!s0)) (a w) * (1 + pr p 0) = 0

/-- The chain of the axis 0 in the situation of 107k. -/
theorem ends_of (X : Sit G F S a b c p) {N : ℕ} {s : ℕ → Bool} {x y : ℕ → V} {u w : V} (H : Full G S (F 0) (c 0 true) (c 0 false) N s x y u w)
    (lf : ∀ k ≤ N, ¬G.Adj (F 0) (x k) ∧ ¬G.Adj (F 0) (y k)) : Ends S a c p N (s 0) (s N) u w ∧ (N = 1 → ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) * (b u 0 * b w 0) +
      tr (p 0 (s 0)) (b u) * tr (p 0 (!(s 0))) (b w) * (1 + pr p 0) = 0) := by
  obtain ⟨hu, nu, -⟩ := H.start
  obtain ⟨hw, nw, -⟩ := H.stop
  have u0 : a u 0 ≠ 0 := fun h => nu ((X.two.A.adjF (X.two.out hu 0)).2 h)
  have w0 : a w 0 ≠ 0 := fun h => nw ((X.two.A.adjF (X.two.out hw 0)).2 h)
  have u0' : b u 0 ≠ 0 := fun h => u0 ((X.two.zero hu 0).1 h)
  have w0' : b w 0 ≠ 0 := fun h => w0 ((X.two.zero hw 0).1 h)
  have ea := X.cenA.chain H u0 w0 fun k hk => ⟨fun h => (lf k hk).1 ((X.two.A.adjF (H.base k hk).2.1.symm).2 h), fun h => (lf k hk).2 ((X.two.A.adjF (H.base k hk).2.2.symm).2 h)⟩
  have eb := X.cenB.chain H u0' w0' fun k hk => ⟨fun h => (lf k hk).1 ((X.two.B.adjF (H.base k hk).2.1.symm).2 h), fun h => (lf k hk).2 ((X.two.B.adjF (H.base k hk).2.2.symm).2 h)⟩
  have D0 := den_pos (p 0) s N
  have De := den_eq (q := p 0) (s := s) (N := N) fun k hk => (H.next k hk).1
  have K0 : (1 + p 0 true * p 0 false) ^ N ≠ 0 := pow_ne_zero _ (X.pr1 0)
  have ta : tr (p 0 (s 0)) (a u) * tr (p 0 (s N)) (a w) ≠ 0 := fun h => by rw [h, zero_mul, add_zero] at ea; exact mul_ne_zero D0.ne' (mul_ne_zero u0 w0) ea
  have cr : tr (p 0 (s 0)) (a u) * tr (p 0 (s N)) (a w) * (b u 0 * b w 0) = tr (p 0 (s 0)) (b u) * tr (p 0 (s N)) (b w) * (a u 0 * a w 0) :=
    mul_right_cancel₀ K0 (by linear_combination (b u 0 * b w 0) * ea - (a u 0 * a w 0) * eb)
  have tu := left_ne_zero_of_mul ta; have tw := right_ne_zero_of_mul ta
  -- at a plane blocker the square does not change
  have pl : ∀ {t : V} (q : ℝ), ((∃ m, t = c 1 m) ∨ ∃ m, t = c 2 m) → (tr q (a t) * b t 0) ^ 2 = (tr q (b t) * a t 0) ^ 2 := by
    rintro t q (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · obtain ⟨h1, h2⟩ := X.tr1 q m; rw [← h1, ← h2]; ring
    · obtain ⟨h1, h2⟩ := X.tr2 q m; rw [h1, h2]; ring
  have mix : ∀ {t t' : V} {q q' : ℝ}, tr q' (a t') ≠ 0 → b t' 0 ≠ 0 → tr q (a t) * tr q' (a t') * (b t 0 * b t' 0) = tr q (b t) * tr q' (b t') * (a t 0 * a t' 0) → ((∃ m, t' = c 1 m) ∨ ∃ m, t' = c 2 m) →
      (tr q (a t) * b t 0) ^ 2 = (tr q (b t) * a t 0) ^ 2 := fun {t t' q q'} h1 h2 e h => by
    refine mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero h1 h2)) ?_
    have : (tr q (a t) * tr q' (a t') * (b t 0 * b t' 0)) ^ 2 = (tr q (b t) * tr q' (b t') * (a t 0 * a t' 0)) ^ 2 := by rw [e]
    linear_combination this - (tr q (b t) * a t 0) ^ 2 * pl q' h
  have both : ((∀ i, a u i ≠ 0) ∧ ∀ i, a w i ≠ 0) ∨ (∃ m m', u = c 1 m ∧ w = c 1 m') ∨ ∃ m m', u = c 2 m ∧ w = c 2 m' := by
    rcases X.kinds hu u0 with iu | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases X.kinds hw w0 with iw | ⟨m', rfl⟩ | ⟨m', rfl⟩
    · exact Or.inl ⟨iu, iw⟩
    · exact absurd (mix tw w0' cr (Or.inl ⟨m', rfl⟩)) (X.int_changes hu iu _)
    · exact absurd (mix tw w0' cr (Or.inr ⟨m', rfl⟩)) (X.int_changes hu iu _)
    · exact absurd (mix tu u0' (by linear_combination cr) (Or.inl ⟨m, rfl⟩)) (X.int_changes hw iw _)
    · exact Or.inr (Or.inl ⟨m, m', rfl, rfl⟩)
    · exfalso
      obtain ⟨h1, h2⟩ := X.tr1 (p 0 (s 0)) m; obtain ⟨h3, h4⟩ := X.tr2 (p 0 (s N)) m'
      rw [h3, h4, ← h1, ← h2] at cr
      have n1 : tr (p 0 (s 0)) (b (c 1 m)) ≠ 0 := fun h => u0' (by rw [← h2, h, mul_zero])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero tu n1) (mul_ne_zero (mul_ne_zero (X.pne 1 m) (X.pne 0 (s N))) (X.pne 2 m'))) (mul_ne_zero w0 w0') (by linear_combination (-1 / 2) * cr)
    · exact absurd (mix tu u0' (by linear_combination cr) (Or.inr ⟨m, rfl⟩)) (X.int_changes hw iw _)
    · exfalso
      obtain ⟨h1, h2⟩ := X.tr1 (p 0 (s N)) m'; obtain ⟨h3, h4⟩ := X.tr2 (p 0 (s 0)) m
      rw [h3, h4, ← h1, ← h2] at cr
      have n1 : tr (p 0 (s N)) (b (c 1 m')) ≠ 0 := fun h => w0' (by rw [← h2, h, mul_zero])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero tw n1) (mul_ne_zero (mul_ne_zero (X.pne 1 m') (X.pne 0 (s 0))) (X.pne 2 m))) (mul_ne_zero u0 u0') (by linear_combination (-1 / 2) * cr)
    · exact Or.inr (Or.inr ⟨m, m', rfl, rfl⟩)
  have one : ∀ {a' : V → Fin 3 → ℝ}, den (p 0) s N * (a' u 0 * a' w 0) + tr (p 0 (s 0)) (a' u) * tr (p 0 (s N)) (a' w) * (1 + p 0 true * p 0 false) ^ N = 0 → N = 1 →
      ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) * (a' u 0 * a' w 0) + tr (p 0 (s 0)) (a' u) * tr (p 0 (!(s 0))) (a' w) * (1 + pr p 0) = 0 := fun {a'} e n => by
    obtain ⟨j, ⟨h1, -, -⟩ | ⟨h1, h2, h3⟩⟩ := De
    · omega
    · obtain rfl : j = 0 := by omega
      rw [h3, h2, n] at e; unfold pr; linear_combination e
  refine ⟨⟨both, fun m m' e e' => ?_, fun m m' e e' => ?_, one ea⟩, one eb⟩
  · have g : p 1 m * p 1 m' * den (p 0) s N + (1 + pr p 0) ^ N = 0 := by
      refine mul_left_cancel₀ ta ?_
      have h1 := (X.tr1 (p 0 (s 0)) m).1; have h2 := (X.tr1 (p 0 (s N)) m').1
      rw [← e] at h1; rw [← e'] at h2
      rw [← h1, ← h2] at ea; unfold pr; linear_combination ea
    obtain ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := De
    · exact ⟨j, Or.inl ⟨h1, h2, by rw [h3, h1] at g; exact g⟩⟩
    · exact ⟨j, Or.inr ⟨h1, by rw [h3, h1] at g; exact g⟩⟩
  · have g : den (p 0) s N + p 0 (s 0) * p 0 (s N) * (p 2 m * p 2 m') * (1 + pr p 0) ^ N = 0 := by
      refine mul_left_cancel₀ (mul_ne_zero u0 w0) ?_
      have h1 := (X.tr2 (p 0 (s 0)) m).1; have h2 := (X.tr2 (p 0 (s N)) m').1
      rw [← e] at h1; rw [← e'] at h2
      rw [h1, h2] at ea; unfold pr; linear_combination ea
    obtain ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := De
    · exact ⟨j, Or.inl ⟨h1, h2, by rw [h3, h2, h1] at g; linear_combination g⟩⟩
    · exact ⟨j, Or.inr ⟨h1, by rw [h3, h2, h1, pr_eq] at g; exact g⟩⟩

section
variable {N : ℕ} {s0 sN : Bool} {u w : V} (X : Sit G F S a b c p) (E : Ends S a c p N s0 sN u w)
include X E

omit E in
theorem Sit.R0 : (1 + pr p 0) ^ 2 < (1 + p 0 true ^ 2) * (1 + p 0 false ^ 2) := X.big 0 true

omit E in
theorem Sit.same_or (i : Fin 3) (m m' : Bool) : p i m * p i m' = pr p i ∨ (m' = m ∧ 0 < p i m * p i m') := by
  rcases bool_or m m' with rfl | rfl
  · exact Or.inr ⟨rfl, mul_self_pos.2 (X.pne i m')⟩
  · exact Or.inl (pr_eq p i m)

/-- **Plane ends of the chain at the plane with positive slopes**: ends in the next plane need the smaller slope at both end sides, ends in the other plane the larger; the number of
steps is even. -/
theorem endsA (pos : ∀ s, 0 < p 0 s) : (∀ m m', u = c 1 m → w = c 1 m' → sN = s0 ∧ p 0 s0 < p 0 (!s0) ∧ Even N) ∧ ∀ m m', u = c 2 m → w = c 2 m' → sN = s0 ∧ p 0 (!s0) < p 0 s0 ∧ Even N := by
  have P0 : 0 < pr p 0 := mul_pos (pos true) (pos false)
  have hQ := X.rel 0; have hW := X.rel' 0; have hR := X.R0
  have Q0 : pr p 1 < 0 := by by_contra k; push Not at k; have : 0 ≤ (1 + pr p 0) * pr p (0 + 1) := mul_nonneg (by linarith) k
                             linarith
  refine ⟨fun m m' e e' => ?_, fun m m' e e' => ?_⟩
  · obtain ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h3⟩⟩ := E.plane1 m m' e e'
    · refine ⟨h2, ?_, ⟨j, by omega⟩⟩
      rcases X.same_or 1 m m' with h | ⟨-, h⟩
      · rw [h] at h3
        have l := even1_le hQ hR (by linarith) h3
        rw [← pr_eq p 0 s0, pow_two] at l
        exact lt_of_le_of_ne (le_of_mul_le_mul_left l (pos s0)) (X.dif 0 s0)
      · have := rpos hR j; have : 0 < (1 + pr p 0) ^ (2 * j) := by rw [pow_mul]; positivity
        exact absurd h3 (by positivity)
    · exfalso
      rcases X.same_or 1 m m' with h | ⟨-, h⟩
      · rw [h] at h3; exact odd1 hQ hR h3
      · exact absurd h3 (by positivity)
  · obtain ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h3⟩⟩ := E.plane2 m m' e e'
    · refine ⟨h2, ?_, ⟨j, by omega⟩⟩
      rcases X.same_or 2 m m' with h | ⟨-, h⟩
      · rw [h] at h3
        have l := even2_le hW hR P0 h3
        rw [← pr_eq p 0 s0, pow_two] at l
        exact lt_of_le_of_ne (le_of_mul_le_mul_left l (pos s0)) (X.dif 0 s0).symm
      · exact absurd h3 (by positivity)
    · exfalso
      rcases X.same_or 2 m m' with h | ⟨-, h⟩
      · rw [h] at h3; exact odd2 hW hR h3
      · exact absurd h3 (by positivity)

/-- **The chain of the plane after which the positive plane comes second** (the B chain): no ends in the next plane; ends in the positive plane have both the larger slope. -/
theorem endsB (pos : ∀ s, 0 < p 2 s) : (∀ m m', u = c 1 m → w = c 1 m' → False) ∧ ∀ m m', u = c 2 m → w = c 2 m' → m' = m ∧ p 2 (!m) < p 2 m := by
  have W0 : 0 < pr p 2 := mul_pos (pos true) (pos false)
  have hQ := X.rel 0; have hW : pr p 0 * pr p 2 = _ := X.rel' 0; have hR := X.R0
  have P0 : pr p 0 < 0 := by by_contra k; push Not at k; nlinarith
  have P1 : 0 < 1 + pr p 0 := by nlinarith
  have R0 : ∀ n, 0 < ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) ^ n := rpos hR
  refine ⟨fun m m' e e' => ?_, fun m m' e e' => ?_⟩
  · obtain ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h3⟩⟩ := E.plane1 m m' e e'
    · rcases X.same_or 1 m m' with h | ⟨-, h⟩
      · rw [h] at h3
        have l := even1_le hQ hR P1 h3
        nlinarith [sq_nonneg (p 0 s0)]
      · exact absurd h3 (by positivity)
    · rcases X.same_or 1 m m' with h | ⟨-, h⟩
      · rw [h] at h3; exact odd1 hQ hR h3
      · exact absurd h3 (by positivity)
  · have r0 : 0 < p 2 m * p 2 m' := mul_pos (pos m) (pos m')
    obtain ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h3⟩⟩ := E.plane2 m m' e e'
    · exact absurd h3 (by positivity)
    · have l := odd2_gt hW hR P1 P0 h3 r0
      rcases X.same_or 2 m m' with h | ⟨h, -⟩
      · rw [h] at l; exact absurd l (lt_irrefl _)
      · subst h
        rw [← pr_eq p 2 m'] at l
        exact ⟨rfl, lt_of_mul_lt_mul_left l (pos m').le⟩

/-- **The chain of the plane before the positive one** (the C chain): no ends in the plane after the next; ends in the positive plane have both the smaller slope. -/
theorem endsC (pos : ∀ s, 0 < p 1 s) : (∀ m m', u = c 2 m → w = c 2 m' → False) ∧ ∀ m m', u = c 1 m → w = c 1 m' → m' = m ∧ p 1 m < p 1 (!m) := by
  have Q0 : 0 < pr p 1 := mul_pos (pos true) (pos false)
  have hQ : (1 + pr p 0) * pr p 1 = -1 := X.rel 0
  have hW := X.rel' 0; have hR := X.R0
  have P1 : 1 + pr p 0 < 0 := by by_contra k; push Not at k; nlinarith
  have P0 : pr p 0 < 0 := by linarith
  have R0 : ∀ n, 0 < ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) ^ n := rpos hR
  have ev : ∀ j, 0 < (1 + pr p 0) ^ (2 * j) := fun j => by rw [pow_mul]; have := P1.ne; positivity
  refine ⟨fun m m' e e' => ?_, fun m m' e e' => ?_⟩
  · obtain ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h3⟩⟩ := E.plane2 m m' e e'
    · rcases X.same_or 2 m m' with h | ⟨-, h⟩
      · rw [h] at h3; exact even2_neg hW hR P1 h3
      · have := R0 j; have := ev j; exact absurd h3 (by positivity)
    · rcases X.same_or 2 m m' with h | ⟨-, h⟩
      · rw [h] at h3; exact odd2 hW hR h3
      · have h4 : 0 < pr p 0 * (1 + pr p 0) := mul_pos_of_neg_of_neg P0 P1
        have h5 := mul_pos (mul_pos h4 h) (ev j)
        have := R0 (j + 1)
        have e : pr p 0 * (p 2 m * p 2 m') * (1 + pr p 0) ^ (2 * j + 1) = pr p 0 * (1 + pr p 0) * (p 2 m * p 2 m') * (1 + pr p 0) ^ (2 * j) := by ring
        linarith
  · have q0 : 0 < p 1 m * p 1 m' := mul_pos (pos m) (pos m')
    obtain ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h3⟩⟩ := E.plane1 m m' e e'
    · have := R0 j; have := ev j; exact absurd h3 (by positivity)
    · have l := odd1_neg hQ hR P1 h3
      rcases X.same_or 1 m m' with h | ⟨h, -⟩
      · rw [h] at l; exact absurd l (lt_irrefl _)
      · subst h
        rw [← pr_eq p 1 m'] at l
        exact ⟨rfl, lt_of_mul_lt_mul_left l (pos m').le⟩

end

/-- **The form (2) of an interior** in both placements, for a given blocker `c 0 s` of the axis 0. -/
theorem Sit.form (X : Sit G F S a b c p) {t : V} (ht : t ∈ S) (int : ∀ i, a t i ≠ 0) (s : Bool) : ∃ (l g m : ℝ) (k r : Bool), l ≠ 0 ∧ g ^ 2 = 1 ∧ m = -(p 0 s * p 1 k * p 2 r) ∧
    (a t 0 = l * (1 + m) ∧ a t 1 = l * (p 0 s * p 1 k + p 0 (!s) * p 1 (!k) * m) ∧ a t 2 = l * (-p 1 k - p 1 (!k) * m)) ∧
    (b t 0 = g * l * (m - 1) ∧ b t 1 = g * l * (p 0 (!s) * p 1 (!k) * m - p 0 s * p 1 k) ∧ b t 2 = g * l * (p 1 k - p 1 (!k) * m)) := by
  -- with `u` perpendicular to `c 0 s`
  have go : ∀ {u w : Fin 3 → ℝ} {g : ℝ}, Mv S a b (-1) t u w → (∀ i, u i ≠ 0) → (∀ i, w i ≠ 0) → g ^ 2 = 1 → (∀ i, 2 * b t i = g * (w i - u i)) → u 1 + p 0 s * u 2 = 0 →
      ∃ (l g m : ℝ) (k r : Bool), l ≠ 0 ∧ g ^ 2 = 1 ∧ m = -(p 0 s * p 1 k * p 2 r) ∧
      (a t 0 = l * (1 + m) ∧ a t 1 = l * (p 0 s * p 1 k + p 0 (!s) * p 1 (!k) * m) ∧ a t 2 = l * (-p 1 k - p 1 (!k) * m)) ∧
      (b t 0 = g * l * (m - 1) ∧ b t 1 = g * l * (p 0 (!s) * p 1 (!k) * m - p 0 s * p 1 k) ∧ b t 2 = g * l * (p 1 k - p 1 (!k) * m)) := by
    intro u w g M un wn g2 hb hu
    have f0 : ∀ s, (u 1 + p 0 s * u 2) * (w 1 + p 0 s * w 2) = 0 := fun s => by
      have h := M.p0 _ (X.mem 0 s) (X.zero 0 s)
      have e : a (c 0 s) 2 = p 0 s * a (c 0 s) 1 := X.slope 0 s
      rw [e] at h
      exact mul_left_cancel₀ (pow_ne_zero 2 (X.ne1 0 s)) (by show a (c 0 s) 1 ^ 2 * _ = _; linear_combination h)
    have f1 : ∀ s, (u 2 + p 1 s * u 0) * (w 2 + p 1 s * w 0) = 0 := fun s => by
      have h := M.p1 _ (X.mem 1 s) (X.zero 1 s)
      have e : a (c 1 s) 0 = p 1 s * a (c 1 s) 2 := X.slope 1 s
      rw [e] at h
      exact mul_left_cancel₀ (pow_ne_zero 2 (X.ne1 1 s)) (by show a (c 1 s) 2 ^ 2 * _ = _; linear_combination h)
    have f2 : ∀ s, (u 0 + p 2 s * w 1) * (w 0 + p 2 s * u 1) = 0 := fun s => by
      have h := M.p2' rfl _ (X.mem 2 s) (X.zero 2 s)
      have e : a (c 2 s) 1 = p 2 s * a (c 2 s) 0 := X.slope 2 s
      rw [e] at h
      exact mul_left_cancel₀ (pow_ne_zero 2 (X.ne1 2 s)) (by show a (c 2 s) 0 ^ 2 * _ = _; linear_combination h)
    have un' : ∀ {i m x y}, y ≠ 0 → x + p i m * y = 0 → x + p i (!m) * y = 0 → False := fun {i m x y} hy h h' =>
      X.dif i m (mul_right_cancel₀ hy (by linear_combination h - h'))
    have w1 : w 1 + p 0 (!s) * w 2 = 0 := (mul_eq_zero.1 (f0 (!s))).resolve_left fun h => un' (un 2) hu h
    obtain ⟨k, u2, w2⟩ : ∃ k, u 2 + p 1 k * u 0 = 0 ∧ w 2 + p 1 (!k) * w 0 = 0 := by
      rcases mul_eq_zero.1 (f1 true) with h | h
      · exact ⟨true, h, (mul_eq_zero.1 (f1 (!true))).resolve_left fun h' => un' (un 0) h h'⟩
      · exact ⟨false, (mul_eq_zero.1 (f1 false)).resolve_right fun h' => un' (i := 1) (m := true) (wn 0) h h', h⟩
    obtain ⟨r, w0⟩ : ∃ r, w 0 + p 2 r * u 1 = 0 := by
      rcases mul_eq_zero.1 (f2 true) with h | h
      · exact ⟨false, (mul_eq_zero.1 (f2 false)).resolve_left fun h' => un' (i := 2) (m := true) (wn 1) h h'⟩
      · exact ⟨true, h⟩
    have e2 : u 2 = -p 1 k * u 0 := by linear_combination u2
    have e1 : u 1 = p 0 s * p 1 k * u 0 := by rw [e2] at hu; linear_combination hu
    have e0 : w 0 = -(p 0 s * p 1 k * p 2 r) * u 0 := by rw [e1] at w0; linear_combination w0
    have e3 : w 2 = -p 1 (!k) * w 0 := by linear_combination w2
    have e4 : w 1 = p 0 (!s) * p 1 (!k) * w 0 := by rw [e3] at w1; linear_combination w1
    have s0 := M.sum 0; have s1 := M.sum 1; have s2 := M.sum 2
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
    rw [e1, e4] at s1 b1; rw [e2, e3] at s2 b2
    rw [e0] at s0 s1 s2 b0 b1 b2
    refine ⟨u 0 / 2, g, _, k, r, div_ne_zero (un 0) two_ne_zero, g2, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination (-1 / 2) * s0
    · linear_combination (-1 / 2) * s1
    · linear_combination (-1 / 2) * s2
    · linear_combination (1 / 2) * b0
    · linear_combination (1 / 2) * b1
    · linear_combination (1 / 2) * b2
  have M := X.nor.mv X.two ht
  obtain ⟨un, wn⟩ := M.ne X.two int (X.nor.moves X.two ht int)
  have h := M.p0 _ (X.mem 0 s) (X.zero 0 s)
  have e : a (c 0 s) 2 = p 0 s * a (c 0 s) 1 := X.slope 0 s
  rw [e] at h
  rcases mul_eq_zero.1 h with h | h
  · exact go M un wn (g := 1) (by norm_num) (fun i => by ring) (mul_left_cancel₀ (X.ne1 0 s) (by show a (c 0 s) 1 * _ = _; linear_combination h))
  · exact go M.swap wn un (g := -1) (by norm_num) (fun i => by ring) (mul_left_cancel₀ (X.ne1 0 s) (by show a (c 0 s) 1 * _ = _; linear_combination h))

/-- **Section 4**: at the plane with positive slopes one step is not enough. -/
theorem two_steps (X : Sit G F S a b c p) (pos : ∀ s, 0 < p 0 s) {N : ℕ} {s0 sN : Bool} {u w : V} (E : Ends S a c p N s0 sN u w) (hu : u ∈ S) (hw : w ∈ S)
    (Eb : N = 1 → ((1 + p 0 true ^ 2) * (1 + p 0 false ^ 2)) * (b u 0 * b w 0) + tr (p 0 s0) (b u) * tr (p 0 (!s0)) (b w) * (1 + pr p 0) = 0) (N1 : 1 ≤ N) : 2 ≤ N := by
  by_contra k
  obtain rfl : N = 1 := by omega
  rcases E.out with ⟨iu, iw⟩ | ⟨m, m', h, h'⟩ | ⟨m, m', h, h'⟩
  · obtain ⟨l, g, m, k, r, l0, g2, em, ⟨a0, a1, a2⟩, b0, b1, b2⟩ := X.form hu iu s0
    obtain ⟨l', g', n, k', r', l0', g2', en, ⟨a0', a1', a2'⟩, b0', b1', b2'⟩ := X.form hw iw s0
    have ea := E.one rfl; have eb := Eb rfl
    have R : (1 + p 0 true ^ 2) * (1 + p 0 false ^ 2) = (1 + p 0 s0 ^ 2) * (1 + p 0 (!s0) ^ 2) := by cases s0 <;> simp only [Bool.not_true, Bool.not_false]; ring
    unfold tr at ea eb
    rw [R, a0, a1, a2, a0', a1', a2', ← pr_eq p 0 s0] at ea
    rw [R, b0, b1, b2, b0', b1', b2', ← pr_eq p 0 s0] at eb
    have hQ := X.rel 0; have hW := X.rel' 0
    rw [← pr_eq p 0 s0] at hQ hW
    have ea' := mul_left_cancel₀ (mul_ne_zero l0 l0') (ea.trans (mul_zero _).symm |> fun h => (by linear_combination h :
      l * l' * ((1 + p 0 s0 ^ 2) * (1 + p 0 (!s0) ^ 2) * ((1 + m) * (1 + n)) + (1 + p 0 s0 * p 0 (!s0)) * ((p 1 k * (1 + p 0 s0 ^ 2) + p 1 (!k) * (1 + p 0 s0 * p 0 (!s0)) * m) *
        (p 1 k' * (1 + p 0 s0 * p 0 (!s0)) + p 1 (!k') * (1 + p 0 (!s0) ^ 2) * n))) = l * l' * 0))
    have gn : g * l * (g' * l') ≠ 0 := by
      have h1 : g ≠ 0 := fun h => by rw [h] at g2; norm_num at g2
      have h2 : g' ≠ 0 := fun h => by rw [h] at g2'; norm_num at g2'
      exact mul_ne_zero (mul_ne_zero h1 l0) (mul_ne_zero h2 l0')
    have eb' := mul_left_cancel₀ gn (eb.trans (mul_zero _).symm |> fun h => (by linear_combination h :
      g * l * (g' * l') * ((1 + p 0 s0 ^ 2) * (1 + p 0 (!s0) ^ 2) * ((m - 1) * (n - 1)) + (1 + p 0 s0 * p 0 (!s0)) * ((p 1 (!k) * (1 + p 0 s0 * p 0 (!s0)) * m - p 1 k * (1 + p 0 s0 ^ 2)) *
        (p 1 (!k') * (1 + p 0 (!s0) ^ 2) * n - p 1 k' * (1 + p 0 s0 * p 0 (!s0))))) = g * l * (g' * l') * 0))
    refine no_step (a := p 0 s0) (b := p 0 (!s0)) (q1 := p 1 k) (q2 := p 1 (!k)) (q := p 1 k') (q' := p 1 (!k')) (r := p 2 r) (r' := p 2 r') (W := pr p 2) (pos _) (pos _) (X.dif 0 s0)
      (by rw [pr_eq p 1 k]; exact hQ) hW (X.pne 2 r) ?_ ?_ ?_ ?_
    · rcases bool_or k k' with h | h <;> rw [h]
      exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, by rw [Bool.not_not]⟩]
    · rcases bool_or r r' with h | h <;> rw [h]
      exacts [Or.inl rfl, Or.inr (pr_eq p 2 r)]
    · subst em en; linear_combination (1 / 2) * ea' + (1 / 2) * eb'
    · subst em en; linear_combination (-1 / 2) * ea' + (1 / 2) * eb'
  · obtain ⟨j, h⟩ := ((endsA X E pos).1 m m' h h').2.2; omega
  · obtain ⟨j, h⟩ := ((endsA X E pos).2 m m' h h').2.2; omega

end ThreeChains
