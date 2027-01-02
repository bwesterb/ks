import FieldRecovered.Chain
import AnyDeletion.Main

/-! # Section 4: the count -/

open TriangleRules OneFailure AnyDeletion

namespace FieldRecovered

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ} {n m : ℝ}

/-- A leaf at a right angle to an interior: the three terms of the inner product are `x`, `-Mx`, `-Nx`, with `M = m/(n+m)`, `N = n/(n+m)`. -/
theorem Leaf.terms {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (A : Co G F a) (m0 : 0 < m) (mn : m < n) (u : n ^ 2 + m ^ 2 = 1) {w t : V} (L : Leaf G S a n m i j k w) (ht : ∀ l, a t l ^ 2 = 1 / 3)
    (wt : G.Adj w t) : (n + m) * (a w j * a t j) = -m * (a w i * a t i) ∧ (n + m) * (a w k * a t k) = -n * (a w i * a t i) := by
  obtain ⟨-, w0, e, h, e2, h1, h2, b1, b2⟩ := L
  have o := (A.adj _ _ wt.ne).1 wt
  rw [dt3 _ _ ij ik jk, h1, h2] at o
  have q : 0 < n + m := by linarith
  have t0 : a t i ≠ 0 := fun k => by have := ht i; rw [k] at this; norm_num at this
  -- the signs of the coordinates of `t`
  let x := 3 * (a t i * a t j); let y := 3 * (a t i * a t k)
  have x2 : x ^ 2 = 1 := by simp only [x]; rw [mul_pow, mul_pow, ht, ht]; norm_num
  have y2 : y ^ 2 = 1 := by simp only [y]; rw [mul_pow, mul_pow, ht, ht]; norm_num
  have ex : a t j = x * a t i := by simp only [x]; linear_combination (-3 * a t j) * ht i
  have ey : a t k = y * a t i := by simp only [y]; linear_combination (-3 * a t k) * ht i
  rw [ex, ey] at o
  have o' : 1 + h * (-(e * x) * m + n * y) = 0 := mul_left_cancel₀ (mul_ne_zero w0 t0) (by linear_combination o)
  have s : (e * x * y - 1) * (e * x * y + 1) = 0 := by linear_combination (x ^ 2 * y ^ 2) * e2 + y ^ 2 * x2 + y2
  have sy : e * x = -y := by
    rcases mul_eq_zero.1 s with k | k
    · exfalso
      have ee : e * x = y := by linear_combination y * k - (e * x) * y2
      rw [ee] at o'
      have h3 : (h * (n - m)) ^ 2 = 1 := by
        have : h * y * (n - m) = -1 := by linear_combination o'
        have := congrArg (· ^ 2) this; simp only [mul_pow, y2] at this; linear_combination this
      have d : 0 < n - m := by linarith
      have h4 : (h * (n - m)) ^ 2 ≤ ((n + m) * (n - m)) ^ 2 := by rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right b1 (by positivity)
      have h5 : (n + m) * (n - m) < 1 := by nlinarith [pow_pos m0 2]
      have h6 : ((n + m) * (n - m)) ^ 2 < 1 := pow_lt_one₀ (by positivity) h5 two_ne_zero
      linarith
    · linear_combination y * k - (e * x) * y2
  rw [sy] at o'
  have hy : h * y * (n + m) = -1 := by linear_combination o'
  constructor
  · rw [h1, ex]; linear_combination (-(n + m) * m * h * a w i * a t i) * sy + (m * a w i * a t i) * hy
  · rw [h2, ey]; linear_combination (n * a w i * a t i) * hy

/-- **Two leaves at right angles to one interior are not at a right angle.** -/
theorem leaves_free (A : Co G F a) (m0 : 0 < m) (mn : m < n) (u : n ^ 2 + m ^ 2 = 1) {w w' t : V} (L : Leaf G S a n m 0 1 2 w ∨ Leaf G S a n m 1 2 0 w ∨ Leaf G S a n m 2 0 1 w)
    (L' : Leaf G S a n m 0 1 2 w' ∨ Leaf G S a n m 1 2 0 w' ∨ Leaf G S a n m 2 0 1 w') (ht : ∀ l, a t l ^ 2 = 1 / 3) (wt : G.Adj w t) (wt' : G.Adj w' t) : ¬G.Adj w w' := fun h => by
  have o := (A.adj _ _ h.ne).1 h
  have q : 0 < n + m := by linarith
  have n0 : 0 < n := by linarith
  have e : (a w 0 * a t 0) * (a w' 0 * a t 0) + (a w 1 * a t 1) * (a w' 1 * a t 1) + (a w 2 * a t 2) * (a w' 2 * a t 2) = 0 := by
    unfold dt at o
    linear_combination (1 / 3) * o + (a w 0 * a w' 0) * ht 0 + (a w 1 * a w' 1) * ht 1 + (a w 2 * a w' 2) * ht 2
  have nz : ∀ {i j k : Fin 3} {w : V}, Leaf G S a n m i j k w → a w i * a t i ≠ 0 := fun {i j k w} L => mul_ne_zero L.2.1 fun k => by have := ht i; rw [k] at this; norm_num at this
  -- equal axes and different axes
  have eq : ∀ {x y z x' y' z' : ℝ}, x ≠ 0 → x' ≠ 0 → (n + m) * y = -m * x → (n + m) * z = -n * x → (n + m) * y' = -m * x' → (n + m) * z' = -n * x' → x * x' + y * y' + z * z' = 0 → False := by
    intro x y z x' y' z' hx hx' h1 h2 h3 h4 h
    have : x * x' * ((n + m) ^ 2 + m ^ 2 + n ^ 2) = 0 := by linear_combination (n + m) ^ 2 * h - ((n + m) * y') * h1 - ((n + m) * z') * h2 + (m * x) * h3 + (n * x) * h4
    exact mul_ne_zero (mul_ne_zero hx hx') (by positivity) this
  have df : ∀ {x y z x' y' z' : ℝ}, x ≠ 0 → y' ≠ 0 → (n + m) * y = -m * x → (n + m) * z = -n * x → (n + m) * z' = -m * y' → (n + m) * x' = -n * y' → x * x' + y * y' + z * z' = 0 → False := by
    intro x y z x' y' z' hx hx' h1 h2 h3 h4 h
    have : x * y' * (n ^ 2 + n * m + m ^ 2) = 0 := by
      linear_combination (-(n + m) ^ 2) * h + ((n + m) * y') * h1 + ((n + m) * z') * h2 - (n * x) * h3 + ((n + m) * x) * h4
    exact mul_ne_zero (mul_ne_zero hx hx') (by positivity) this
  have i01 : (0 : Fin 3) ≠ 1 := by decide
  have i02 : (0 : Fin 3) ≠ 2 := by decide
  have i12 : (1 : Fin 3) ≠ 2 := by decide
  rcases L with L | L | L <;> rcases L' with L' | L' | L'
  · obtain ⟨p, q⟩ := L.terms i01 i02 i12 A m0 mn u ht wt; obtain ⟨p', q'⟩ := L'.terms i01 i02 i12 A m0 mn u ht wt'
    exact eq (nz L) (nz L') p q p' q' e
  · obtain ⟨p, q⟩ := L.terms i01 i02 i12 A m0 mn u ht wt; obtain ⟨p', q'⟩ := L'.terms i12 i01.symm i02.symm A m0 mn u ht wt'
    exact df (nz L) (nz L') p q p' q' e
  · obtain ⟨p, q⟩ := L.terms i01 i02 i12 A m0 mn u ht wt; obtain ⟨p', q'⟩ := L'.terms i02.symm i12.symm i01 A m0 mn u ht wt'
    exact df (nz L') (nz L) p' q' p q (by linear_combination e)
  · obtain ⟨p, q⟩ := L.terms i12 i01.symm i02.symm A m0 mn u ht wt; obtain ⟨p', q'⟩ := L'.terms i01 i02 i12 A m0 mn u ht wt'
    exact df (nz L') (nz L) p' q' p q (by linear_combination e)
  · obtain ⟨p, q⟩ := L.terms i12 i01.symm i02.symm A m0 mn u ht wt; obtain ⟨p', q'⟩ := L'.terms i12 i01.symm i02.symm A m0 mn u ht wt'
    exact eq (nz L) (nz L') p q p' q' (by linear_combination e)
  · obtain ⟨p, q⟩ := L.terms i12 i01.symm i02.symm A m0 mn u ht wt; obtain ⟨p', q'⟩ := L'.terms i02.symm i12.symm i01 A m0 mn u ht wt'
    exact df (nz L) (nz L') p q p' q' (by linear_combination e)
  · obtain ⟨p, q⟩ := L.terms i02.symm i12.symm i01 A m0 mn u ht wt; obtain ⟨p', q'⟩ := L'.terms i01 i02 i12 A m0 mn u ht wt'
    exact df (nz L) (nz L') p q p' q' (by linear_combination e)
  · obtain ⟨p, q⟩ := L.terms i02.symm i12.symm i01 A m0 mn u ht wt; obtain ⟨p', q'⟩ := L'.terms i12 i01.symm i02.symm A m0 mn u ht wt'
    exact df (nz L') (nz L) p' q' p q (by linear_combination e)
  · obtain ⟨p, q⟩ := L.terms i02.symm i12.symm i01 A m0 mn u ht wt; obtain ⟨p', q'⟩ := L'.terms i02.symm i12.symm i01 A m0 mn u ht wt'
    exact eq (nz L) (nz L') p q p' q' (by linear_combination e)

/-- **The leaves of different axes are different.** -/
theorem Leaf.other (m0 : 0 < m) (mn : m < n) (u : n ^ 2 + m ^ 2 = 1) {i j k : Fin 3} {w : V} (L : Leaf G S a n m i j k w) (L' : Leaf G S a n m j k i w) : False := by
  obtain ⟨-, w0, e, h, e2, h1, h2, -, -⟩ := L
  obtain ⟨-, w0', e', h', e2', h1', h2', b, -⟩ := L'
  have s1 : a w j ^ 2 = m ^ 2 * h ^ 2 * a w i ^ 2 := by rw [h1]; linear_combination (m ^ 2 * h ^ 2 * a w i ^ 2) * e2
  have s2 : a w k ^ 2 = n ^ 2 * h ^ 2 * a w i ^ 2 := by rw [h2]; ring
  have s3 : a w k ^ 2 = m ^ 2 * h' ^ 2 * a w j ^ 2 := by rw [h1']; linear_combination (m ^ 2 * h' ^ 2 * a w j ^ 2) * e2'
  have h0 : h ≠ 0 := fun k => w0' (by rw [h1, k]; ring)
  have f : n ^ 2 = m ^ 2 * (m ^ 2 * h' ^ 2) := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 w0)) (by rw [s2, s1] at s3; linear_combination s3)
  have p : 0 < m ^ 2 := by positivity
  have q : (n + m) ^ 2 < 2 := by nlinarith [sq_pos_of_pos (sub_pos.2 mn)]
  have r : m ^ 2 < 1 / 2 := by nlinarith
  have : m ^ 2 * h' ^ 2 < 1 := by nlinarith [sq_nonneg h']
  nlinarith

/-- **Sections 3 and 4**: the squared coordinates of the blockers do not change. -/
theorem no_turn [Fintype V] (T : Two G F S a b) (card : Fintype.card V ≤ 31) (used : ∀ v, ∃ p q, Base G v p q) (m0 : 0 < m) (mn : m < n) (u : n ^ 2 + m ^ 2 = 1) (D : Turn S a b (m ^ 2))
    (ex : ∃ t ∈ S, ∀ i, a t i ≠ 0) : False := by
  classical
  have half : m ^ 2 ≠ 1 / 2 := fun h => by nlinarith
  -- directions of the axes so that one interior is the same in both placements
  obtain ⟨b, T, D, Sg, Si⟩ : ∃ b', Two G F S a b' ∧ Turn S a b' (m ^ 2) ∧ (∀ i, ∀ s ∈ S, a s i = 0 → b' s (i + 1) * b' s (i + 2) = a s (i + 1) * a s (i + 2)) ∧
      ∀ t ∈ S, (∀ i, a t i ≠ 0) → ∀ i, b' t i * b' t (i + 1) = a t i * a t (i + 1) := by
    obtain ⟨t, ht, int⟩ := ex
    obtain ⟨da, db, dc⟩ := diagonal T D half ht int
    let d : Fin 3 → ℝ := fun i => 3 * (a t i * b t i)
    have d2 : ∀ i, d i ^ 2 = 1 := fun i => by simp only [d]; rw [mul_pow, mul_pow, da, db]; norm_num
    have dt' : ∀ i, d i * b t i = a t i := fun i => by simp only [d]; linear_combination (3 * a t i) * db i
    have T' := T.flip d d2
    have D' : Turn S a (fun v i => d i * b v i) (m ^ 2) := fun i s hs h => by
      obtain ⟨g1, g2, g3, g4⟩ := D i s hs h
      exact ⟨g1, g2, by rw [mul_pow, d2, one_mul, g3], by rw [mul_pow, d2, one_mul, g4]⟩
    have pr : ∀ i, ∀ s ∈ S, a s i = 0 → (d (i + 1) * b s (i + 1)) * (d (i + 2) * b s (i + 2)) = a s (i + 1) * a s (i + 2) := fun i s hs h => by
      have := (diagonal T' D' half ht int).2.2 i s hs h
      simp only [dt'] at this
      exact mul_right_cancel₀ (mul_ne_zero (int _) (int _)) this
    refine ⟨fun v i => d i * b v i, T', D', pr, fun v hv iv i => ?_⟩
    obtain ⟨s, hs, -, -, -, z, -⟩ := T.pair (i + 2)
    have h1 := (diagonal T' D' half hv iv).2.2 (i + 2) s hs z
    have h2 := pr (i + 2) s hs z
    have e1 : i + 2 + 1 = i := (by decide : ∀ i : Fin 3, i + 2 + 1 = i) i
    have e2 : i + 2 + 2 = i + 1 := (by decide : ∀ i : Fin 3, i + 2 + 2 = i + 1) i
    simp only [e1, e2] at h1 h2
    have n1 : a s i ≠ 0 := T.side hs ((by decide : ∀ i : Fin 3, i + 2 ≠ i) i) z
    have n2 : a s (i + 1) ≠ 0 := T.side hs ((by decide : ∀ i : Fin 3, i + 2 ≠ i + 1) i) z
    rw [h2] at h1
    exact mul_left_cancel₀ (mul_ne_zero n1 n2) h1
  have X0 := found T m0 mn u D Sg Si
  have X1 := found T.cyc m0 mn u D.cyc (fun i s hs h => by
    have := Sg (i + 1) s hs h
    rwa [show i + 1 + 2 = i + 2 + 1 from (by decide : ∀ i : Fin 3, i + 1 + 2 = i + 2 + 1) i] at this) fun t ht it i => Si t ht (fun l => by have := it (l + 2); simp only [(by decide : ∀ i : Fin 3, i + 2 + 1 = i)] at this; exact this) (i + 1)
  have X2 := found T.cyc.cyc m0 mn u D.cyc.cyc (fun i s hs h => by
    have := Sg (i + 1 + 1) s hs h
    rwa [show i + 1 + 1 + 1 = i + 1 + 1 + 1 from rfl, show i + 1 + 1 + 2 = i + 2 + 1 + 1 from (by decide : ∀ i : Fin 3, i + 1 + 1 + 2 = i + 2 + 1 + 1) i] at this)
    fun t ht it i => Si t ht (fun l => by have := it (l + 1); simp only [(by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i)] at this; exact this) (i + 1 + 1)
  obtain ⟨L0, k0, l0⟩ := X0.leaves
  obtain ⟨L1, k1, l1⟩ := X1.leaves
  obtain ⟨L2, k2, l2⟩ := X2.leaves
  have l1 : ∀ w ∈ L1, Leaf G S a n m 1 2 0 w := l1
  have l2 : ∀ w ∈ L2, Leaf G S a n m 2 0 1 w := l2
  obtain ⟨c0, hc0, c0', hc0', i0, i0', p0, q0⟩ := X0.two
  obtain ⟨c1, hc1, c1', hc1', i1, i1', p1, q1⟩ := X1.two
  obtain ⟨c2, hc2, c2', hc2', i2, i2', p2, q2⟩ := X2.two
  have sh : ∀ {v : V}, (∀ l, a v (l + 1) ≠ 0) → ∀ l, a v l ≠ 0 := fun h l => by have := h (l + 2); simp only [(by decide : ∀ i : Fin 3, i + 2 + 1 = i)] at this; exact this
  have sh2 : ∀ {v : V}, (∀ l, a v (l + 1 + 1) ≠ 0) → ∀ l, a v l ≠ 0 := fun h l => by have := h (l + 1); simp only [(by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i)] at this; exact this
  have i1 := sh i1; have i1' := sh i1'; have i2 := sh2 i2; have i2' := sh2 i2'
  change a c1' 2 * a c1 1 = -(a c1 2 * a c1' 1) at p1; change a c1' 0 * a c1 1 = -(a c1 0 * a c1' 1) at q1
  change a c2' 0 * a c2 2 = -(a c2 0 * a c2' 2) at p2; change a c2' 1 * a c2 2 = -(a c2 1 * a c2' 2) at q2
  -- a ray at right angles to all interiors does not exist
  have span : ∀ r : V, ¬∀ t ∈ S, (∀ i, a t i ≠ 0) → G.Adj t r := fun r h => by
    have z : ∀ t ∈ S, (∀ i, a t i ≠ 0) → dt (a t) (a r) = 0 := fun t ht it => (T.A.adj _ _ (h t ht it).ne).1 (h t ht it)
    have a0 := z c0 hc0 i0; have a0' := z c0' hc0' i0'; have a1 := z c1 hc1 i1; have a1' := z c1' hc1' i1'; have a2 := z c2 hc2 i2; have a2' := z c2' hc2' i2'
    have un := T.A.unit r
    unfold dt at *
    have r0 : a r 0 = 0 := mul_left_cancel₀ (mul_ne_zero (i0 0) (i0' 0)) (by linear_combination (1 / 2) * (a c0' 0 * a0 + a c0 0 * a0' - a r 1 * p0 - a r 2 * q0))
    have r1 : a r 1 = 0 := mul_left_cancel₀ (mul_ne_zero (i1 1) (i1' 1)) (by linear_combination (1 / 2) * (a c1' 1 * a1 + a c1 1 * a1' - a r 2 * p1 - a r 0 * q1))
    have r2 : a r 2 = 0 := mul_left_cancel₀ (mul_ne_zero (i2 2) (i2' 2)) (by linear_combination (1 / 2) * (a c2' 2 * a2 + a c2 2 * a2' - a r 0 * p2 - a r 1 * q2))
    rw [r0, r1, r2] at un; norm_num at un
  -- three interiors
  have c00 : c0 ≠ c0' := fun h => by rw [← h] at p0; have := mul_ne_zero (i0 1) (i0 0); exact this (by linarith)
  obtain ⟨t3, ht3, i3, n3, n3'⟩ : ∃ t ∈ S, (∀ i, a t i ≠ 0) ∧ t ≠ c0 ∧ t ≠ c0' := by
    by_contra k
    push Not at k
    have al : ∀ t ∈ S, (∀ i, a t i ≠ 0) → t = c0 ∨ t = c0' := fun t ht it => by by_cases h : t = c0; exacts [Or.inl h, Or.inr (k t ht it h)]
    have c11 : c1 ≠ c1' := fun h => by rw [← h] at p1; have := mul_ne_zero (i1 2) (i1 1); exact this (by linarith)
    have two : a c0' 2 * a c0 1 = -(a c0 2 * a c0' 1) := by
      rcases al c1 hc1 i1 with h | h <;> rcases al c1' hc1' i1' with h' | h'
      exacts [absurd (h.trans h'.symm) c11, by rw [h, h'] at p1; exact p1, by rw [h, h'] at p1; linarith, absurd (h.trans h'.symm) c11]
    refine mul_ne_zero (mul_ne_zero (i0 2) (i0 1)) (i0' 0) ?_
    linear_combination (-1 / 2) * (a c0 0 * two) + (1 / 2) * (a c0 2) * p0 + (1 / 2) * (a c0 1) * q0
  -- the sets
  let I : Finset V := {c0, c0', t3}
  have cI : I.card = 3 := by simp only [I]; rw [Finset.card_eq_three]; exact ⟨_, _, _, c00, n3.symm, n3'.symm, rfl⟩
  have mI : ∀ t ∈ I, t ∈ S ∧ ∀ i, a t i ≠ 0 := fun t h => by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl; exacts [⟨hc0, i0⟩, ⟨hc0', i0'⟩, ⟨ht3, i3⟩]
  have BB : ∀ i, ∃ B : Finset V, B.card = 2 ∧ ∀ s ∈ B, s ∈ S ∧ a s i = 0 := fun i => by
    obtain ⟨s, hs, s', hs', n, z, z'⟩ := T.pair i
    exact ⟨{s, s'}, Finset.card_pair n, fun t h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl; exacts [⟨hs, z⟩, ⟨hs', z'⟩]⟩
  choose B cB mB using BB
  have dB : ∀ i j, i ≠ j → Disjoint (B i) (B j) := fun i j ij => Finset.disjoint_left.2 fun s h h' => T.side (mB i s h).1 ij (mB i s h).2 (mB j s h').2
  have dI : ∀ i, Disjoint (B i) I := fun i => Finset.disjoint_left.2 fun s h h' => (mI s h').2 i (mB i s h).2
  let R : Finset V := B 0 ∪ B 1 ∪ B 2 ∪ I
  have cR : R.card = 9 := by
    simp only [R]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (dB 0 1 (by decide)), cB, cB, cB, cI]
    · exact Finset.disjoint_union_left.2 ⟨dB 0 2 (by decide), dB 1 2 (by decide)⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨dI 0, dI 1⟩, dI 2⟩
  have mR : ∀ s ∈ R, s ∈ S := fun s h => by
    simp only [R, Finset.mem_union] at h
    rcases h with ((h | h) | h) | h; exacts [(mB _ s h).1, (mB _ s h).1, (mB _ s h).1, (mI s h).1]
  let L : Finset V := L0 ∪ L1 ∪ L2
  have cL : L.card = 18 := by
    simp only [L]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, k0, k1, k2]
    · exact Finset.disjoint_left.2 fun w h h' => (l0 w h).other m0 mn u (l1 w h')
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_left.2 fun w h h' => (l2 w h').other m0 mn u (l0 w h), Finset.disjoint_left.2 fun w h h' => (l1 w h).other m0 mn u (l2 w h')⟩
  have mL : ∀ w ∈ L, Leaf G S a n m 0 1 2 w ∨ Leaf G S a n m 1 2 0 w ∨ Leaf G S a n m 2 0 1 w := fun w h => by
    simp only [L, Finset.mem_union] at h
    rcases h with (h | h) | h; exacts [Or.inl (l0 w h), Or.inr (Or.inl (l1 w h)), Or.inr (Or.inr (l2 w h))]
  have nL : ∀ w ∈ L, w ∉ S ∧ ∀ i, w ≠ F i := fun w h => by
    have g : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → Leaf G S a n m i j k w → w ∉ S ∧ ∀ i, w ≠ F i := fun {i j k} ij ik jk ⟨⟨s, hs, sw⟩, w0, e, t, e2, h1, h2, _, b⟩ => by
      refine ⟨fun h => T.fail.indep s hs w h sw, fun l hl => ?_⟩
      have t0 : t ≠ 0 := fun k => by rw [k] at b; norm_num at b
      have n0 : n ≠ 0 := by linarith
      have e0 : e ≠ 0 := fun k => by rw [k] at e2; norm_num at e2
      have w1 : a w j ≠ 0 := by rw [h1]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero e0 m0.ne')) t0) w0
      have w2 : a w k ≠ 0 := by rw [h2]; exact mul_ne_zero (mul_ne_zero n0 t0) w0
      rw [hl] at w0 w1
      by_cases li : i = l
      · exact w1 (T.A.ax l j fun h => ij (li.trans h.symm))
      · exact w0 (T.A.ax l i li)
    rcases mL w h with h | h | h
    exacts [g (by decide) (by decide) (by decide) h, g (by decide) (by decide) (by decide) h, g (by decide) (by decide) (by decide) h]
  let P : Finset V := Finset.univ.image F
  have inj : Function.Injective F := fun i j h => by by_contra k; exact (T.fail.base i j k).ne h
  have cP : P.card = 3 := by simp only [P]; rw [Finset.card_image_of_injective _ inj]; rfl
  let U : Finset V := P ∪ R ∪ L
  have cU : U.card = 30 := by
    simp only [U]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, cP, cR, cL]
    · refine Finset.disjoint_left.2 fun w h h' => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact T.fail.out i (mR _ h')
    · refine Finset.disjoint_left.2 fun w h h' => ?_
      rcases Finset.mem_union.1 h with h | h
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact (nL _ h').2 i rfl
      · exact (nL _ h').1 (mR _ h)
  have co : Uᶜ.card ≤ 1 := by rw [Finset.card_compl, cU]; omega
  have out : ∀ t ∈ S, (∀ i, a t i ≠ 0) → ∃ r, r ∉ U ∧ G.Adj t r := fun t ht it => by
    obtain ⟨p, q, hb⟩ := used t
    have nt := (diagonal T D half ht it).1
    have cl : ∀ {p}, G.Adj t p → p ∈ U → p ∈ L := fun {p} tp h => by
      simp only [U, Finset.mem_union] at h
      rcases h with (h | h) | h
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact absurd (T.A.zero_of tp.symm) (it i)
      · exact absurd tp (T.fail.indep t ht p (mR p h))
      · exact h
    by_contra k
    push Not at k
    have hp : p ∈ L := cl hb.1 (by by_contra h; exact k p h hb.1)
    have hq : q ∈ L := cl hb.2.1 (by by_contra h; exact k q h hb.2.1)
    exact leaves_free T.A m0 mn u (mL p hp) (mL q hq) nt hb.1.symm hb.2.1.symm hb.2.2
  obtain ⟨r, hr, -⟩ := out c0 hc0 i0
  refine span r fun t ht it => ?_
  obtain ⟨r', hr', h⟩ := out t ht it
  rwa [Finset.card_le_one.1 co r (Finset.mem_compl.2 hr) r' (Finset.mem_compl.2 hr')]

end FieldRecovered
