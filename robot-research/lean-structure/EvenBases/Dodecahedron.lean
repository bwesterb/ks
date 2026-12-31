import EvenBases.Statement

/-!
# Twenty bases on thirty rays (057zzal): the dodecahedron

READ THIS.  `exists_twenty`: there is an even family of 20 bases on 30 real rays, each ray in exactly two (one ray for each edge of an icosahedron, one base for each face), so the second case of
`Through31` occurs.  The rays are `a × b + s (b - a)` with `p = (1 - √5)/2`, `s = √(-p)`.  Coordinates are integer combinations of `1, p, s, ps`; `ev_zero`: such a number is 0 only if all four
coefficients are.  Not here: that there is no further right angle, and the uniqueness of 057zzal.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace EvenBases.Dodecahedron

/-- The number `a + b p + (c + d p) s`. -/
abbrev Quad := ℤ × ℤ × ℤ × ℤ

def ev (p s : ℝ) (z : Quad) : ℝ := z.1 + z.2.1 * p + (z.2.2.1 + z.2.2.2 * p) * s

def add (x y : Quad) : Quad := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
def sub (x y : Quad) : Quad := (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)
/-- The product, for `p² = p + 1` and `s² = -p`. -/
def mul : Quad → Quad → Quad := fun (a, b, c, d) (a', b', c', d') =>
  (a * a' + b * b' - (c * d' + d * c' + d * d'), a * b' + b * a' + b * b' - (c * c' + d * d' + (c * d' + d * c' + d * d')),
    a * c' + b * d' + c * a' + d * b', a * d' + b * c' + b * d' + c * b' + d * a' + d * b')

section
variable {p s : ℝ}
theorem ev_add (x y : Quad) : ev p s (add x y) = ev p s x + ev p s y := by simp only [ev, add]; push_cast; ring
theorem ev_sub (x y : Quad) : ev p s (sub x y) = ev p s x - ev p s y := by simp only [ev, sub]; push_cast; ring
theorem ev_mul (hp : p ^ 2 = p + 1) (hs : s ^ 2 = -p) (x y : Quad) : ev p s (mul x y) = ev p s x * ev p s y := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨a', b', c', d'⟩ := y
  simp only [ev, mul]; push_cast
  linear_combination (-(b * b' : ℝ) - (b * d' + d * b') * s + (c * d' + d * c' : ℝ) + d * d' * (p + 1)) * hp - ((c + d * p) * (c' + d' * p) : ℝ) * hs
end

theorem irr (a b : ℤ) (h : (a : ℝ) + b * √5 = 0) : a = 0 ∧ b = 0 := by
  have i : Irrational √5 := by simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  have b0 : b = 0 := by
    by_contra k
    have k' : (b : ℝ) ≠ 0 := by exact_mod_cast k
    refine i ⟨-a / b, ?_⟩
    push_cast; field_simp; linarith
  rw [b0] at h; exact ⟨by simpa using h, b0⟩

/-- The four numbers `1, p, s, ps` are independent over the integers. -/
theorem ev_zero {s : ℝ} (hs : s ^ 2 = -((1 - √5) / 2)) {z : Quad} (h : ev ((1 - √5) / 2) s z = 0) : z = 0 := by
  obtain ⟨a, b, c, d⟩ := z
  simp only [ev] at h
  have r : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have r0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have r2 : 2 < √5 := by nlinarith
  -- the norm down to the field of √5, and its conjugate
  have n : ((a : ℝ) + b * ((1 - √5) / 2)) ^ 2 + (1 - √5) / 2 * (c + d * ((1 - √5) / 2)) ^ 2 = 0 := by
    linear_combination ((a + b * ((1 - √5) / 2)) - (c + d * ((1 - √5) / 2)) * s) * h + (c + d * ((1 - √5) / 2)) ^ 2 * hs
  have k := irr (2 * ((2 * a + b) ^ 2 + 5 * b ^ 2) + ((2 * c + d) ^ 2 + 5 * d ^ 2) + 10 * d * (2 * c + d)) (-(4 * b * (2 * a + b)) - ((2 * c + d) ^ 2 + 5 * d ^ 2) - 2 * d * (2 * c + d)) (by
    push_cast; linear_combination 8 * n - (2 * b ^ 2 + 2 * d * (2 * c + d) + d ^ 2 * (1 - √5)) * r)
  have k1 : (2 * ((2 * a + b) ^ 2 + 5 * b ^ 2) + ((2 * c + d) ^ 2 + 5 * d ^ 2) + 10 * d * (2 * c + d) : ℝ) = 0 := by exact_mod_cast (by linarith [k.1] : 2 * ((2 * a + b) ^ 2 + 5 * b ^ 2) + ((2 * c + d) ^ 2 + 5 * d ^ 2) + 10 * d * (2 * c + d) = 0)
  have k2 : (-(4 * b * (2 * a + b)) - ((2 * c + d) ^ 2 + 5 * d ^ 2) - 2 * d * (2 * c + d) : ℝ) = 0 := by exact_mod_cast k.2
  have m : ((2 * a + b : ℝ) + b * √5) ^ 2 * 2 + (1 + √5) * (2 * c + d + d * √5) ^ 2 = 0 := by
    linear_combination k1 - √5 * k2 + (2 * b ^ 2 + 2 * d * (2 * c + d) + d ^ 2 * (1 + √5)) * r
  have m1 : ((2 * a + b : ℝ) + b * √5) ^ 2 = 0 := by nlinarith [sq_nonneg ((2 * a + b : ℝ) + b * √5), mul_nonneg (by linarith : 0 ≤ 1 + √5) (sq_nonneg (2 * c + d + d * √5 : ℝ))]
  have m2 : ((2 * c + d : ℝ) + d * √5) ^ 2 = 0 := by
    rw [m1] at m; exact (mul_eq_zero.1 (by linarith : (1 + √5) * (2 * c + d + d * √5) ^ 2 = 0)).resolve_left (by linarith)
  have e1 := irr (2 * a + b) b (by push_cast; exact pow_eq_zero_iff two_ne_zero |>.1 m1)
  have e2 := irr (2 * c + d) d (by push_cast; exact pow_eq_zero_iff two_ne_zero |>.1 m2)
  have : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := this; rfl

/-- The rays, one for each edge. -/
def ray : Fin 30 → Fin 3 → Quad :=
  ![![(0, 2, 0, 0), (0, 0, -2, 0), (0, 0, 0, 0)],
    ![(1, 0, 0, 1), (1, 1, -1, 0), (0, -1, 1, -1)],
    ![(1, 0, 0, -1), (-1, -1, -1, 0), (0, 1, 1, -1)],
    ![(-1, -1, 1, 0), (0, 1, -1, 1), (-1, 0, 0, -1)],
    ![(-1, -1, -1, 0), (0, -1, -1, 1), (1, 0, 0, -1)],
    ![(0, -2, 0, 0), (0, 0, -2, 0), (0, 0, 0, 0)],
    ![(-1, 0, 0, 1), (-1, -1, -1, 0), (0, -1, -1, 1)],
    ![(-1, 0, 0, -1), (1, 1, -1, 0), (0, 1, -1, 1)],
    ![(1, 1, 1, 0), (0, -1, -1, 1), (-1, 0, 0, 1)],
    ![(1, 1, -1, 0), (0, 1, -1, 1), (1, 0, 0, 1)],
    ![(-1, 0, 0, 1), (1, 1, 1, 0), (0, 1, 1, -1)],
    ![(-1, 0, 0, -1), (-1, -1, 1, 0), (0, -1, 1, -1)],
    ![(1, 1, 1, 0), (0, 1, 1, -1), (1, 0, 0, -1)],
    ![(1, 1, -1, 0), (0, -1, 1, -1), (-1, 0, 0, -1)],
    ![(1, 0, 0, 1), (-1, -1, 1, 0), (0, 1, -1, 1)],
    ![(1, 0, 0, -1), (1, 1, 1, 0), (0, -1, -1, 1)],
    ![(-1, -1, 1, 0), (0, -1, 1, -1), (1, 0, 0, 1)],
    ![(-1, -1, -1, 0), (0, 1, 1, -1), (-1, 0, 0, 1)],
    ![(0, 0, 0, 0), (0, 2, 0, 0), (0, 0, -2, 0)],
    ![(0, -1, 1, -1), (1, 0, 0, 1), (1, 1, -1, 0)],
    ![(0, 1, 1, -1), (1, 0, 0, -1), (-1, -1, -1, 0)],
    ![(0, 0, 0, 0), (0, -2, 0, 0), (0, 0, -2, 0)],
    ![(0, -1, -1, 1), (-1, 0, 0, 1), (-1, -1, -1, 0)],
    ![(0, 1, -1, 1), (-1, 0, 0, -1), (1, 1, -1, 0)],
    ![(0, 1, 1, -1), (-1, 0, 0, 1), (1, 1, 1, 0)],
    ![(0, -1, 1, -1), (-1, 0, 0, -1), (-1, -1, 1, 0)],
    ![(0, 1, -1, 1), (1, 0, 0, 1), (-1, -1, 1, 0)],
    ![(0, -1, -1, 1), (1, 0, 0, -1), (1, 1, 1, 0)],
    ![(0, 0, -2, 0), (0, 0, 0, 0), (0, 2, 0, 0)],
    ![(0, 0, -2, 0), (0, 0, 0, 0), (0, -2, 0, 0)]]

/-- The bases, one for each face. -/
def face : Fin 20 → Fin 3 → Fin 30 := ![![0, 1, 10], ![0, 2, 11], ![1, 3, 19], ![2, 4, 22], ![3, 4, 28], ![5, 6, 14], ![5, 7, 15], ![6, 8, 24], ![7, 9, 26], ![8, 9, 28], ![10, 12, 20], ![11, 13, 23], ![12, 13, 29], ![14, 16, 25], ![15, 17, 27], ![16, 17, 29], ![18, 19, 24], ![18, 20, 25], ![21, 22, 26], ![21, 23, 27]]

def dotQ (u v : Fin 3 → Quad) : Quad := add (add (mul (u 0) (v 0)) (mul (u 1) (v 1))) (mul (u 2) (v 2))
/-- The cross product. -/
def crossQ (u v : Fin 3 → Quad) : Fin 3 → Quad := fun i => sub (mul (u (i + 1)) (v (i + 2))) (mul (u (i + 2)) (v (i + 1)))

theorem faces : ∀ k : Fin 20, ∀ i j : Fin 3, i ≠ j → face k i ≠ face k j ∧ dotQ (ray (face k i)) (ray (face k j)) = 0 := by decide +kernel
theorem different : ∀ v w : Fin 30, v ≠ w → ∃ i, crossQ (ray v) (ray w) i ≠ 0 := by decide +kernel

def twenty : Finset (Finset (Fin 30)) := univ.image fun k => univ.image (face k)
theorem card_twenty : twenty.card = 20 := by decide +kernel
theorem mult_twenty : ∀ v, mult twenty v = 2 := by decide +kernel

/-- **An even family of 20 bases on 30 rays.** -/
theorem exists_twenty : ∃ (x : Fin 30 → E) (T : Finset (Finset (Fin 30))), RealRays x ∧ EvenFamily x T ∧ T.card = 20 ∧ (used T).card = 30 ∧ ∀ v, mult T v = 2 := by
  have r : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have r1 : 1 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  set p : ℝ := (1 - √5) / 2 with hp
  have p2 : p ^ 2 = p + 1 := by rw [hp]; linear_combination r / 4
  have s2 : √(-p) ^ 2 = -p := Real.sq_sqrt (by rw [hp]; linarith)
  let x : Fin 30 → E := fun v => !₂[ev p √(-p) (ray v 0), ev p √(-p) (ray v 1), ev p √(-p) (ray v 2)]
  have co : ∀ v i, x v i = ev p √(-p) (ray v i) := fun v i => by fin_cases i <;> rfl
  have dot : ∀ v w, ⟪x v, x w⟫_ℝ = ev p √(-p) (dotQ (ray v) (ray w)) := fun v w => by
    simp only [dotQ, ev_add, ev_mul p2 s2, ← co, PiLp.inner_apply, Fin.sum_univ_three]
    simp; ring
  have ne : ∀ v w, v ≠ w → ∀ c : ℝ, x w ≠ c • x v := fun v w vw c e => by
    obtain ⟨i, hi⟩ := different v w vw
    refine hi (ev_zero s2 ?_)
    rw [← hp, crossQ, ev_sub, ev_mul p2 s2, ev_mul p2 s2, ← co, ← co, ← co, ← co, e]
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨x, twenty, ⟨fun v e => ?_, ne⟩, ⟨⟨_, mem_image_of_mem _ (mem_univ 0)⟩, fun t ht => ?_, fun v => by rw [mult_twenty]; exact even_two⟩, card_twenty, ?_, mult_twenty⟩
  · exact ne (v + 1) v (by simp) 0 (by rw [zero_smul]; exact e)
  · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
    refine ⟨fun a ha b hb ab => ?_, ?_⟩
    · rw [mem_coe] at ha hb
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha; obtain ⟨j, -, rfl⟩ := mem_image.1 hb
      refine ⟨ab, ?_⟩
      rw [dot, (faces k i j fun e => ab (by rw [e])).2]; simp [ev]
    · rw [card_image_of_injective _ fun i j e => by_contra fun k' => (faces k i j k').1 e]; rfl
  · have : used twenty = univ := eq_univ_iff_forall.2 fun v => mult_pos' v
    rw [this]; rfl
where mult_pos' (v : Fin 30) : v ∈ used twenty := by
        have := mult_twenty v
        rw [mult] at this
        obtain ⟨t, ht⟩ := card_pos.1 (this ▸ two_pos)
        exact mem_biUnion.2 ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩

end EvenBases.Dodecahedron
