import ThreeChains.Chain
import ThreeChains.Real

/-! # Section 2: the exceptional form in the two placements, and the chain equation -/

open TriangleRules OneFailure AnyDeletion FieldRecovered

namespace ThreeChains

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ} {c : Fin 3 → Bool → V} {p : Fin 3 → Bool → ℝ}

/-- The product of the two slopes of a plane. -/
def pr (p : Fin 3 → Bool → ℝ) (i : Fin 3) : ℝ := p i true * p i false

theorem pr_eq (p : Fin 3 → Bool → ℝ) (i : Fin 3) (s : Bool) : p i s * p i (!s) = pr p i := by cases s <;> simp only [pr, Bool.not_true, Bool.not_false]; ring

/-- The situation of 107k: two placements, one plane changed, two blockers `c i s` of each axis with slopes `p i s` (coordinates counted cyclically), and the relations (1). -/
structure Sit (G : SimpleGraph V) (F : Fin 3 → V) (S : Set V) (a b : V → Fin 3 → ℝ) (c : Fin 3 → Bool → V) (p : Fin 3 → Bool → ℝ) : Prop where
  two : Two G F S a b
  nor : Nor S a b (-1)
  mem : ∀ i s, c i s ∈ S
  zero : ∀ i s, a (c i s) i = 0
  slope : ∀ i s, a (c i s) (i + 2) = p i s * a (c i s) (i + 1)
  all : ∀ i, ∀ v ∈ S, a v i = 0 → ∃ s, v = c i s
  dif : ∀ i s, p i s ≠ p i (!s)
  rel : ∀ i, (1 + pr p i) * pr p (i + 1) = -1
  rel' : ∀ i, pr p i * pr p (i + 2) = -(1 + pr p i)

theorem Sit.cyc (X : Sit G F S a b c p) : Sit G (fun i => F (i + 1)) S (fun v i => a v (i + 1)) (fun v i => (![-1, 1, 1] : Fin 3 → ℝ) i * b v (i + 1)) (fun i => c (i + 1)) fun i => p (i + 1) := by
  have d2 : ∀ i, (![-1, 1, 1] : Fin 3 → ℝ) i ^ 2 = 1 := fun i => by fin_cases i <;> norm_num
  have e : ∀ i : Fin 3, i + 1 + 2 = i + 2 + 1 := by decide
  refine ⟨X.two.cyc.flip _ d2, ⟨fun s hs i h j => by show (_ * _) ^ 2 = _; rw [mul_pow, d2, one_mul]; exact X.nor.kept s hs (i + 1) h (j + 1), fun s hs h => ?_, fun s hs h => ?_, fun s hs h => ?_⟩,
    fun i s => X.mem _ s, fun i s => X.zero _ s, fun i s => by have := X.slope (i + 1) s; rwa [e] at this, fun i v hv h => X.all _ v hv h, fun i s => X.dif _ s, fun i => X.rel (i + 1), fun i => by
      have := X.rel' (i + 1); rwa [e] at this⟩
  · have := X.nor.k1 s hs h
    show 1 * b s 2 * (1 * b s 0) = a s 2 * a s 0; linarith
  · have := X.nor.k2 s hs h
    show 1 * b s 0 * (-1 * b s 1) = a s 0 * a s 1; linarith
  · have := X.nor.k0 s hs h
    show -1 * b s 1 * (1 * b s 2) = -1 * (a s 1 * a s 2); linarith

section
variable (X : Sit G F S a b c p)
include X

theorem Sit.ne1 (i : Fin 3) (s : Bool) : a (c i s) (i + 1) ≠ 0 := X.two.side (X.mem i s) ((by decide : ∀ i : Fin 3, i ≠ i + 1) i) (X.zero i s)
theorem Sit.ne2 (i : Fin 3) (s : Bool) : a (c i s) (i + 2) ≠ 0 := X.two.side (X.mem i s) ((by decide : ∀ i : Fin 3, i ≠ i + 2) i) (X.zero i s)
theorem Sit.pne (i : Fin 3) (s : Bool) : p i s ≠ 0 := fun h => X.ne2 i s (by rw [X.slope, h, zero_mul])

theorem Sit.pr1 (i : Fin 3) : 1 + pr p i ≠ 0 := fun h => by have := X.rel i; rw [h, zero_mul] at this; norm_num at this

/-- Slopes in the second placement: the same for the planes 0 and 1, the opposite for 2. -/
theorem Sit.slopeb (s : Bool) : b (c 0 s) 2 = p 0 s * b (c 0 s) 1 ∧ b (c 1 s) 0 = p 1 s * b (c 1 s) 2 ∧ b (c 2 s) 1 = -(p 2 s) * b (c 2 s) 0 := by
  have z : ∀ i j, a (c i s) j ≠ 0 → b (c i s) j ≠ 0 := fun i j h k => h ((X.two.zero (X.mem i s) j).1 k)
  refine ⟨mul_left_cancel₀ (z 0 1 (X.ne1 0 s)) ?_, mul_left_cancel₀ (z 1 2 (X.ne1 1 s)) ?_, mul_left_cancel₀ (z 2 0 (X.ne1 2 s)) ?_⟩
  · have h1 := X.nor.k0 _ (X.mem 0 s) (X.zero 0 s); have h2 := X.nor.kept _ (X.mem 0 s) 0 (X.zero 0 s) 1; have h3 : a (c 0 s) 2 = p 0 s * a (c 0 s) 1 := X.slope 0 s
    rw [h3] at h1; linear_combination h1 - p 0 s * h2
  · have h1 := X.nor.k1 _ (X.mem 1 s) (X.zero 1 s); have h2 := X.nor.kept _ (X.mem 1 s) 1 (X.zero 1 s) 2; have h3 : a (c 1 s) 0 = p 1 s * a (c 1 s) 2 := X.slope 1 s
    rw [h3] at h1; linear_combination h1 - p 1 s * h2
  · have h1 := X.nor.k2 _ (X.mem 2 s) (X.zero 2 s); have h2 := X.nor.kept _ (X.mem 2 s) 2 (X.zero 2 s) 0; have h3 : a (c 2 s) 1 = p 2 s * a (c 2 s) 0 := X.slope 2 s
    rw [h3] at h1; linear_combination h1 + p 2 s * h2

/-- `R = (1+p²)(1+p'²) > (1+pp')²`. -/
theorem Sit.big (i : Fin 3) (s : Bool) : (1 + pr p i) ^ 2 < (1 + p i s ^ 2) * (1 + p i (!s) ^ 2) := by
  have h := sub_ne_zero.2 (X.dif i s)
  have : 0 < (p i s - p i (!s)) ^ 2 := by positivity
  rw [← pr_eq p i s]; nlinarith

theorem Sit.cen (i : Fin 3) (s : Bool) : c i s = cen (c i true) (c i false) s := by cases s <;> rfl

end

/-- The transverse part of `u` at the centre with slope `q`. -/
def tr (q : ℝ) (u : Fin 3 → ℝ) : ℝ := -q * u 1 + u 2

/-- Centres `(0, 1, q s)` of a chain in a placement `a`. -/
structure Cen (G : SimpleGraph V) (a : V → Fin 3 → ℝ) (c1 c2 : V) (q : Bool → ℝ) : Prop where
  adj : ∀ v w, v ≠ w → (G.Adj v w ↔ dt (a v) (a w) = 0)
  zero : ∀ s, a (cen c1 c2 s) 0 = 0
  ne : ∀ s, a (cen c1 c2 s) 1 ≠ 0
  slope : ∀ s, a (cen c1 c2 s) 2 = q s * a (cen c1 c2 s) 1

section
variable {c1 c2 : V} {q : Bool → ℝ} (C : Cen G a c1 c2 q)
include C

theorem Cen.leaf {s : Bool} {y : V} (h : G.Adj (cen c1 c2 s) y) : a y 1 = -q s * a y 2 := by
  have e := (C.adj _ _ h.ne).1 h
  unfold dt at e
  rw [C.zero, C.slope] at e
  exact mul_left_cancel₀ (C.ne s) (by linear_combination e)

theorem Cen.perp {s : Bool} {y d : V} (h : G.Adj (cen c1 c2 s) y) (yd : G.Adj y d) : a y 0 * a d 0 + a y 2 * tr (q s) (a d) = 0 := by
  have e := (C.adj _ _ yd.ne).1 yd
  unfold dt at e; rw [C.leaf h] at e; unfold tr; linear_combination e

/-- Two leaves at the centres `s`, `t`. -/
theorem Cen.leaves {s t : Bool} {y z : V} (h : G.Adj (cen c1 c2 s) y) (h' : G.Adj (cen c1 c2 t) z) (yz : G.Adj y z) : a y 0 * a z 0 + (1 + q s * q t) * (a y 2 * a z 2) = 0 := by
  have := C.perp h yz
  unfold tr at this; rw [C.leaf h'] at this; linear_combination this

/-- The product of the numbers `1 + q²` along the chain. -/
noncomputable def den (q : Bool → ℝ) (s : ℕ → Bool) (k : ℕ) : ℝ := ∏ l ∈ Finset.range (k + 1), (1 + q (s l) ^ 2)

/-- The ratio after `k` steps. -/
theorem Cen.ratio {S : Set V} {v : V} {N : ℕ} {s : ℕ → Bool} {x y : ℕ → V} {u : V} (H : Half G S v c1 c2 N s x y u) (u0 : a u 0 ≠ 0) (x0 : ∀ k ≤ N, a (x k) 0 ≠ 0 ∧ a (y k) 0 ≠ 0) :
    ∀ k ≤ N, a (y k) 2 * den q s k * a u 0 = a (y k) 0 * tr (q (s 0)) (a u) * (1 + q true * q false) ^ k := by
  have sgl : ∀ s, q s * q (!s) = q true * q false := fun s => by cases s <;> simp only [Bool.not_true, Bool.not_false]; ring
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨hb, -, -⟩ := H.base 0 hk
    have e1 := C.perp hb.1 H.start.2.2
    have e2 := C.leaves hb.1 hb.2.1 hb.2.2
    obtain ⟨n1, n2⟩ := x0 0 hk
    rw [den, Finset.prod_range_one]
    refine mul_left_cancel₀ (mul_ne_zero n1 (fun k : a (x 0) 2 = 0 => by rw [k] at e1; exact mul_ne_zero n1 u0 (by linear_combination e1))) ?_
    linear_combination (a (x 0) 0 * a u 0) * e2 - (a (x 0) 0 * a (y 0) 0) * e1
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    obtain ⟨hb, -, -⟩ := H.base k (by omega); obtain ⟨hb', -, -⟩ := H.base (k + 1) hk
    obtain ⟨es, yx⟩ := H.next k (by omega)
    have e1 := C.leaves hb.2.1 hb'.1 yx
    have e2 := C.leaves hb'.1 hb'.2.1 hb'.2.2
    rw [es, sgl] at e1
    obtain ⟨n1, n2⟩ := x0 k (by omega); obtain ⟨n1', n2'⟩ := x0 (k + 1) hk
    have nx : a (x (k + 1)) 2 ≠ 0 := fun h => by rw [h] at e1; exact mul_ne_zero n2 n1' (by linear_combination e1)
    have D : den q s (k + 1) = den q s k * (1 + q (s (k + 1)) ^ 2) := Finset.prod_range_succ _ _
    rw [D]
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero n1' nx) n2) ?_
    linear_combination (a (x (k + 1)) 0 * a (y k) 0 * den q s k * a u 0) * e2 - (a (x (k + 1)) 0 * a (y (k + 1)) 0 * den q s k * a u 0) * e1 +
      ((1 + q true * q false) * a (x (k + 1)) 0 * a (x (k + 1)) 2 * a (y (k + 1)) 0) * ih

/-- **(3) of the text, without square roots.** -/
theorem Cen.chain {S : Set V} {v : V} {N : ℕ} {s : ℕ → Bool} {x y : ℕ → V} {u w : V} (H : Full G S v c1 c2 N s x y u w) (u0 : a u 0 ≠ 0) (w0 : a w 0 ≠ 0)
    (x0 : ∀ k ≤ N, a (x k) 0 ≠ 0 ∧ a (y k) 0 ≠ 0) :
    den q s N * (a u 0 * a w 0) + tr (q (s 0)) (a u) * tr (q (s N)) (a w) * (1 + q true * q false) ^ N = 0 := by
  have e := C.ratio H.toHalf u0 x0 N le_rfl
  have e' := C.perp (H.base N le_rfl).1.2.1 H.stop.2.2
  refine mul_left_cancel₀ (x0 N le_rfl).2 ?_
  linear_combination (den q s N * a u 0) * e' - (tr (q (s N)) (a w)) * e

end

/-- The denominators for an even and an odd number of steps. -/
theorem den_eq {q : Bool → ℝ} {s : ℕ → Bool} {N : ℕ} (h : ∀ k < N, s (k + 1) = !s k) : ∃ j, (N = 2 * j ∧ s N = s 0 ∧ den q s N = (1 + q (s 0) ^ 2) * ((1 + q true ^ 2) * (1 + q false ^ 2)) ^ j) ∨
    (N = 2 * j + 1 ∧ s N = !s 0 ∧ den q s N = ((1 + q true ^ 2) * (1 + q false ^ 2)) ^ (j + 1)) := by
  induction N with
  | zero => exact ⟨0, Or.inl ⟨rfl, rfl, by simp [den]⟩⟩
  | succ N ih =>
    have D : den q s (N + 1) = den q s N * (1 + q (s (N + 1)) ^ 2) := Finset.prod_range_succ _ _
    have e := h N (Nat.lt_succ_self N)
    obtain ⟨j, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := ih fun k hk => h k (by omega)
    · refine ⟨j, Or.inr ⟨by omega, by rw [e, h2], ?_⟩⟩
      rw [D, h3, e, h2]; cases s 0 <;> simp only [Bool.not_true, Bool.not_false] <;> ring
    · refine ⟨j + 1, Or.inl ⟨by omega, by rw [e, h2, Bool.not_not], ?_⟩⟩
      rw [D, h3, e, h2, Bool.not_not]; ring

theorem den_pos (q : Bool → ℝ) (s : ℕ → Bool) (k : ℕ) : 0 < den q s k := Finset.prod_pos fun l _ => by positivity

end ThreeChains
