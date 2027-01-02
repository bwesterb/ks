import FieldRecovered.Diag

/-! # Section 4: one chain, in both placements at once -/

open TriangleRules OneFailure AnyDeletion

namespace FieldRecovered

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- The sign of the slope of the two blockers of the axis 0. -/
def sg (s : Bool) : ℝ := cond s 1 (-1)

theorem sg_sq (s : Bool) : sg s ^ 2 = 1 := by cases s <;> norm_num [sg]
theorem sg_not (s : Bool) : sg (!s) = -sg s := by cases s <;> norm_num [sg]

/-- The ratio of the transverse to the axial component at the centre `(0, n, ±m)`. -/
noncomputable def hh (n m : ℝ) (s : Bool) (w : Fin 3 → ℝ) : ℝ := (-(sg s * m) * w 1 + n * w 2) / w 0

/-- The blockers `c1`, `c2` of the axis 0 are `(0, n, m)` and `(0, n, -m)` up to sign. -/
structure Ctr (a : V → Fin 3 → ℝ) (c1 c2 : V) (n m : ℝ) : Prop where
  unit : n ^ 2 + m ^ 2 = 1
  zero : ∀ s, a (cen c1 c2 s) 0 = 0
  ray : ∀ s, ∃ r : ℝ, r ≠ 0 ∧ a (cen c1 c2 s) 1 = r * n ∧ a (cen c1 c2 s) 2 = r * (sg s * m)

section
variable {c1 c2 : V} {n m : ℝ} (A : Co G F a) (C : Ctr a c1 c2 n m)
include A C

/-- A leaf at the centre `s` in terms of its ratio. -/
theorem Ctr.leaf {s : Bool} {y : V} (h : G.Adj (cen c1 c2 s) y) (y0 : a y 0 ≠ 0) : a y 1 = -(sg s * m) * hh n m s (a y) * a y 0 ∧ a y 2 = n * hh n m s (a y) * a y 0 := by
  obtain ⟨r, r0, h1, h2⟩ := C.ray s
  have e := (A.adj _ _ h.ne).1 h
  unfold dt at e
  rw [C.zero, h1, h2] at e
  have e' : n * a y 1 + sg s * m * a y 2 = 0 := mul_left_cancel₀ r0 (by linear_combination e)
  have k : hh n m s (a y) * a y 0 = -(sg s * m) * a y 1 + n * a y 2 := div_mul_cancel₀ _ y0
  constructor
  · linear_combination (sg s * m) * k + n * e' - (a y 1) * C.unit - m ^ 2 * a y 1 * sg_sq s
  · linear_combination (-n) * k + (sg s * m) * e' - (a y 2) * C.unit - m ^ 2 * a y 2 * sg_sq s

theorem Ctr.perp {s : Bool} {y c : V} (h : G.Adj (cen c1 c2 s) y) (y0 : a y 0 ≠ 0) (c0 : a c 0 ≠ 0) (yc : G.Adj y c) : 1 + hh n m s (a y) * hh n m s (a c) = 0 := by
  obtain ⟨e1, e2⟩ := C.leaf A h y0
  have e := (A.adj _ _ yc.ne).1 yc
  unfold dt at e
  have k : hh n m s (a c) * a c 0 = -(sg s * m) * a c 1 + n * a c 2 := div_mul_cancel₀ _ c0
  refine mul_left_cancel₀ (mul_ne_zero y0 c0) ?_
  rw [e1, e2] at e
  linear_combination e + (a y 0 * hh n m s (a y)) * k

theorem Ctr.turn {s : Bool} {y : V} (h : G.Adj (cen c1 c2 s) y) (y0 : a y 0 ≠ 0) : hh n m (!s) (a y) = (n ^ 2 - m ^ 2) * hh n m s (a y) := by
  obtain ⟨e1, e2⟩ := C.leaf A h y0
  rw [hh, sg_not, div_eq_iff y0]
  linear_combination (sg s * m) * e1 + n * e2 - (m ^ 2 * hh n m s (a y) * a y 0) * sg_sq s

end

theorem same_of {p q r : ℝ} (h : 1 + p * q = 0) (h' : 1 + r * p = 0) : r = q := by linear_combination r * h - q * h'

/-- Some base at a blocker has a leaf with ratio `t`. -/
def Rung (G : SimpleGraph V) (F : Fin 3 → V) (a : V → Fin 3 → ℝ) (c1 c2 : V) (n m t : ℝ) : Prop :=
  ∃ s y z, Base G (cen c1 c2 s) y z ∧ y ≠ F 0 ∧ z ≠ F 0 ∧ a y 0 ≠ 0 ∧ a z 0 ≠ 0 ∧ hh n m s (a y) = t

/-- What is known of a forced leaf `y` at the centre `s`. -/
structure Inv (G : SimpleGraph V) (F : Fin 3 → V) (S : Set V) (a b : V → Fin 3 → ℝ) (c1 c2 : V) (n m : ℝ) (s : Bool) (y c : V) (o : Bool) (i : ℕ) : Prop where
  mem : c ∈ S
  c0 : a c 0 ≠ 0
  fst : hh n m s (a y) = (n ^ 2 - m ^ 2) ^ i * hh n m o (a c)
  snd : hh m n s (b y) = (m ^ 2 - n ^ 2) ^ i * hh m n o (b c)
  par : s = o ↔ Even i
  rung : ∀ k ≤ i, Rung G F a c1 c2 n m ((n ^ 2 - m ^ 2) ^ k * hh n m o (a c))

/-- **Projections along the chain**, in both placements. -/
theorem exists_inv (T : Two G F S a b) {c1 c2 : V} {n m : ℝ} (A : Ctr a c1 c2 n m) (B : Ctr b c1 c2 m n) (hB : ∀ s, s ∈ blockers G S (F 0) ↔ s = c1 ∨ s = c2) {x : V → E} (hx : IsKS x)
    (eG : orthGraph x = G) {s : Bool} {y : V} (f : Forced x S (F 0) c1 c2 s y) : ∃ c o i, Inv G F S a b c1 c2 n m s y c o i := by
  subst eG
  have free : ∀ {s y z}, Star x (F 0) c1 c2 s y z → a y 0 ≠ 0 ∧ b y 0 ≠ 0 := fun {s y z} h => by
    have k := leaf_free hx hB h
    exact ⟨fun e => k ((T.A.adjF h.2.1.symm).2 e).symm, fun e => k ((T.B.adjF h.2.1.symm).2 e).symm⟩
  induction f with
  | start s y z c h hc nc zc =>
    have c0 : a c 0 ≠ 0 := fun e => nc ((T.A.adjF (T.out hc 0)).2 e)
    have c0' : b c 0 ≠ 0 := fun e => nc ((T.B.adjF (T.out hc 0)).2 e)
    have fy := free h; have fz := free h.swap
    have e1 := same_of (A.perp T.A h.1.2.1 fz.1 c0 zc) (A.perp T.A h.1.1 fy.1 fz.1 h.1.2.2)
    have e2 := same_of (B.perp T.B h.1.2.1 fz.2 c0' zc) (B.perp T.B h.1.1 fy.2 fz.2 h.1.2.2)
    refine ⟨c, s, 0, hc, c0, by rw [e1, pow_zero, one_mul], by rw [e2, pow_zero, one_mul], by simp, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    exact ⟨s, y, z, h.1, h.2.1, h.2.2, fy.1, fz.1, by rw [e1, pow_zero, one_mul]⟩
  | step s y y' z' f h yz ih =>
    obtain ⟨c, o, i, I⟩ := ih
    obtain ⟨z, hz⟩ := f.star
    have fy := free hz; have fy' := free h; have fz := free h.swap
    have e1 := same_of (A.perp T.A h.1.2.1 fz.1 fy.1 yz.symm) (A.perp T.A h.1.1 fy'.1 fz.1 h.1.2.2)
    have e2 := same_of (B.perp T.B h.1.2.1 fz.2 fy.2 yz.symm) (B.perp T.B h.1.1 fy'.2 fz.2 h.1.2.2)
    rw [A.turn T.A hz.1.1 fy.1, I.fst] at e1
    rw [B.turn T.B hz.1.1 fy.2, I.snd] at e2
    have f1 : hh n m (!s) (a y') = (n ^ 2 - m ^ 2) ^ (i + 1) * hh n m o (a c) := by rw [e1]; ring
    refine ⟨c, o, i + 1, I.mem, I.c0, f1, by rw [e2]; ring, ?_, fun k hk => ?_⟩
    · have := I.par
      rw [Nat.even_add_one, ← this]
      cases s <;> cases o <;> simp
    · rcases Nat.lt_or_ge i k with l | l
      · obtain rfl : k = i + 1 := by omega
        exact ⟨!s, y', z', h.1, h.2.1, h.2.2, fy'.1, fz.1, f1⟩
      · exact I.rung k l

/-- **The ends**: a blocker, an interior with the low value, or an interior with the high value. -/
theorem ends (T : Two G F S a b) {n m : ℝ} (n0 : 0 < n) (m0 : 0 < m) (u : n ^ 2 + m ^ 2 = 1) (D : Turn S a b (m ^ 2)) (half : m ^ 2 ≠ 1 / 2)
    (Si : ∀ t ∈ S, (∀ i, a t i ≠ 0) → ∀ i, b t i * b t (i + 1) = a t i * a t (i + 1))
    (o : Bool) {c : V} (hc : c ∈ S) (c0 : a c 0 ≠ 0) :
    (hh n m o (a c) * hh m n o (b c)) ^ 2 = (n * m) ^ 2 ∨ (hh n m o (a c) * hh m n o (b c)) ^ 2 = (1 - 2 * (n * m)) ^ 2 ∨
    (∀ i, a c i ≠ 0) ∧ ∃ t : ℝ, t ^ 2 = 1 ∧ hh n m o (a c) = t * (n + m) ∧ hh m n o (b c) = t * (n + m) ∧ a c 1 = -(sg o * t) * a c 0 ∧ a c 2 = t * a c 0 := by
  have b0 : b c 0 ≠ 0 := fun h => c0 ((T.zero hc 0).1 h)
  have nn : n ^ 2 ≠ 0 := by positivity
  have mm : m ^ 2 ≠ 0 := by positivity
  by_cases h1 : a c 1 = 0
  · left
    obtain ⟨g1, g2, g3, g4⟩ := D 1 c hc h1
    change a c 2 ^ 2 = _ at g1; change a c 0 ^ 2 = _ at g2; change b c 2 ^ 2 = _ at g3; change b c 0 ^ 2 = _ at g4
    rw [hh, hh, h1, (T.zero hc 1).2 h1, mul_zero, mul_zero, zero_add, zero_add, mul_pow, div_pow, div_pow, mul_pow, mul_pow, g1, g2, g3, g4, show 1 - m ^ 2 = n ^ 2 by linarith]
    field_simp
  by_cases h2 : a c 2 = 0
  · left
    obtain ⟨g1, g2, g3, g4⟩ := D 2 c hc h2
    change a c 0 ^ 2 = _ at g1; change a c 1 ^ 2 = _ at g2; change b c 0 ^ 2 = _ at g3; change b c 1 ^ 2 = _ at g4
    rw [hh, hh, h2, (T.zero hc 2).2 h2, mul_zero, mul_zero, add_zero, add_zero, mul_pow, div_pow, div_pow, mul_pow, mul_pow, neg_sq, neg_sq, mul_pow, mul_pow, sg_sq, g1, g2, g3, g4, show 1 - m ^ 2 = n ^ 2 by linarith]
    field_simp
  right
  have int : ∀ i, a c i ≠ 0 := fun i => by fin_cases i; exacts [c0, h1, h2]
  obtain ⟨da, db, -⟩ := diagonal T D half hc int
  have p1 := Si c hc int 0; have p2 := Si c hc int 2
  change b c 0 * b c 1 = a c 0 * a c 1 at p1; change b c 2 * b c 0 = a c 2 * a c 0 at p2
  let e1 := 3 * (a c 0 * a c 1)
  let e2 := 3 * (a c 2 * a c 0)
  have s1 : e1 ^ 2 = 1 := by simp only [e1]; rw [mul_pow, mul_pow, da, da]; norm_num
  have s2 : e2 ^ 2 = 1 := by simp only [e2]; rw [mul_pow, mul_pow, da, da]; norm_num
  have a1 : a c 1 = e1 * a c 0 := by simp only [e1]; linear_combination (-3 * a c 1) * da 0
  have a2 : a c 2 = e2 * a c 0 := by simp only [e2]; linear_combination (-3 * a c 2) * da 0
  have b1 : b c 1 = e1 * b c 0 := by simp only [e1]; rw [← p1]; linear_combination (-3 * b c 1) * db 0
  have b2 : b c 2 = e2 * b c 0 := by simp only [e2]; rw [← p2]; linear_combination (-3 * b c 2) * db 0
  have H1 : hh n m o (a c) = -(sg o * m) * e1 + n * e2 := by rw [hh, div_eq_iff c0, a1, a2]; ring
  have H2 : hh m n o (b c) = -(sg o * n) * e1 + m * e2 := by rw [hh, div_eq_iff b0, b1, b2]; ring
  have so := sg_sq o
  have sp : (sg o * e1 * e2 - 1) * (sg o * e1 * e2 + 1) = 0 := by linear_combination (e1 ^ 2 * e2 ^ 2) * so + e2 ^ 2 * s1 + s2
  rcases mul_eq_zero.1 sp with h | h
  · left
    have pr : hh n m o (a c) * hh m n o (b c) = 2 * (n * m) - 1 := by
      rw [H1, H2]; linear_combination (n * m) * (e1 ^ 2 * so + s1 + s2) - (n ^ 2 + m ^ 2) * h - u
    rw [pr]; ring
  · right
    have se : sg o * e1 = -e2 := by linear_combination e2 * h - (sg o * e1) * s2
    refine ⟨int, e2, s2, by rw [H1]; linear_combination (-m) * se, by rw [H2]; linear_combination (-n) * se, ?_, a2⟩
    rw [a1]; linear_combination (a c 0 * sg o) * se - (a c 0 * e1) * so

end FieldRecovered
