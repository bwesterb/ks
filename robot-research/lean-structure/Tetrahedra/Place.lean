import Tetrahedra.Data

/-!
# All placements with five terminals (057zzbk, section 2)

READ THIS.  `placements`, `exclusive`, `oneExtra`.  The coordinates are polynomials in `r` and `u`.  Each dot of two rays not in a common base is a whole number times powers of factors that are never zero for
positive `r ≠ u`, and for the four pairs once `D+1`, `D-1`, `S-D` or `S+D`: checked by the kernel.  `curve_of`: the ray 9 is `(1, s, 0)`, all others follow, and the last right angle gives `s = t`.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)
open ParityBlocks

namespace Tetrahedra

/-! ### Polynomials in two variables -/

/-- The value of a polynomial. -/
noncomputable def ev2 (r u : ℝ) (l : List (List ℤ)) : ℝ := l.foldr (fun p s => ev r p + u * s) 0
def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => addP a b :: add2 p q
def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: p, q => add2 (q.map (mulP a)) ([] :: mul2 p q)
def neg2 (p : List (List ℤ)) : List (List ℤ) := mul2 [[-1]] p
def pow2 (p : List (List ℤ)) : ℕ → List (List ℤ)
  | 0 => [[1]]
  | k + 1 => mul2 p (pow2 p k)
def zero2 (p : List (List ℤ)) : Bool := p.all fun a => a.all (· == 0)
def same2 (p q : List (List ℤ)) : Bool := zero2 (add2 p (neg2 q))
def prod2 : List (List (List ℤ)) → List ℕ → List (List ℤ)
  | f :: fs, k :: ks => mul2 (pow2 f k) (prod2 fs ks)
  | _, _ => [[1]]

section
variable (r u : ℝ)
theorem ev2_cons (a : List ℤ) (p : List (List ℤ)) : ev2 r u (a :: p) = ev r a + u * ev2 r u p := rfl
theorem ev2_nil : ev2 r u [] = 0 := rfl
theorem ev2_add : ∀ p q, ev2 r u (add2 p q) = ev2 r u p + ev2 r u q
  | [], q => by simp [add2, ev2_nil]
  | a :: p, [] => by simp [add2, ev2_nil]
  | a :: p, b :: q => by rw [add2, ev2_cons, ev2_cons, ev2_cons, ev2_add p q, ev_add]; ring
theorem ev2_map (a : List ℤ) : ∀ q, ev2 r u (q.map (mulP a)) = ev r a * ev2 r u q
  | [] => by simp [ev2_nil]
  | b :: q => by rw [List.map_cons, ev2_cons, ev2_cons, ev2_map a q, ev_mul]; ring
theorem ev2_mul : ∀ p q, ev2 r u (mul2 p q) = ev2 r u p * ev2 r u q
  | [], q => by simp [mul2, ev2_nil]
  | a :: p, q => by rw [mul2, ev2_add, ev2_map, ev2_cons, ev2_cons, ev2_mul p q, ev_nil]; ring
theorem ev2_neg (p) : ev2 r u (neg2 p) = -ev2 r u p := by rw [neg2, ev2_mul]; simp [ev2, ev]
theorem ev2_one : ev2 r u [[1]] = 1 := by simp [ev2, ev]
theorem ev2_pow (p) : ∀ k, ev2 r u (pow2 p k) = ev2 r u p ^ k
  | 0 => by simp [pow2, ev2_one]
  | k + 1 => by rw [pow2, ev2_mul, ev2_pow p k, pow_succ, mul_comm]
variable {r u}
theorem ev2_zero : ∀ {p : List (List ℤ)}, zero2 p = true → ev2 r u p = 0
  | [], _ => rfl
  | a :: p, h => by
    rw [zero2, List.all_cons, Bool.and_eq_true] at h
    rw [ev2_cons, ev_zero h.1, ev2_zero h.2]; simp
theorem ev2_same {p q} (h : same2 p q = true) : ev2 r u p = ev2 r u q := by
  have := ev2_zero (r := r) (u := u) h
  rw [ev2_add, ev2_neg] at this; linarith
theorem prod2_ne : ∀ (fs : List (List (List ℤ))) (ks : List ℕ), (∀ f ∈ fs, ev2 r u f ≠ 0) → ev2 r u (prod2 fs ks) ≠ 0
  | f :: fs, k :: ks, h => by
    rw [prod2, ev2_mul, ev2_pow]
    exact mul_ne_zero (pow_ne_zero _ (h f List.mem_cons_self)) (prod2_ne fs ks fun g hg => h g (List.mem_cons_of_mem _ hg))
  | [], _, _ => by simp [prod2, ev2_one]
  | _ :: _, [], _ => by simp [prod2, ev2_one]
end

/-! ### The model -/

/-- **The rays.** -/
noncomputable def model (r u : ℝ) (v : Fin 16) : E := !₂[ev2 r u (coord v 0), ev2 r u (coord v 1), ev2 r u (coord v 2)]
def dot2 (a b : Fin 3 → List (List ℤ)) : List (List ℤ) := add2 (mul2 (a 0) (b 0)) (add2 (mul2 (a 1) (b 1)) (mul2 (a 2) (b 2)))
def cross2 (a b : Fin 3 → List (List ℤ)) : Fin 3 → List (List ℤ) :=
  ![add2 (mul2 (a 1) (b 2)) (neg2 (mul2 (a 2) (b 1))), add2 (mul2 (a 2) (b 0)) (neg2 (mul2 (a 0) (b 2))), add2 (mul2 (a 0) (b 1)) (neg2 (mul2 (a 1) (b 0)))]
/-- The factors that are never zero, and the four others. -/
def good : List (List (List ℤ)) := factors.take 13
def four : List (List (List ℤ)) := factors.drop 13

variable {r u : ℝ}

theorem dot_val (v w : Fin 16) : ⟪model r u v, model r u w⟫_ℝ = ev2 r u (dot2 (coord v) (coord w)) := by
  rw [inner3]; simp only [dot2, ev2_add, ev2_mul]; simp [model]; ring

theorem Par2.D_ne (h : Par2 r u) : D r u ≠ 0 := fun k => h.ne (by
  have : (r - u) * (r + u) = 0 := by rw [D] at k; linear_combination k
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (add_pos h.r0 h.u0).ne'))
theorem Par2.S_gt (h : Par2 r u) : D r u ^ 2 < S r u := by
  have := h.r0; have := h.u0; have : 0 < r ^ 2 * u ^ 2 := by positivity
  rw [S]; linarith
theorem Par2.S_pos (h : Par2 r u) : 0 < S r u := lt_of_le_of_lt (sq_nonneg _) h.S_gt

theorem good_ne (h : Par2 r u) : ∀ f ∈ good, ev2 r u f ≠ 0 := by
  have r0 := h.r0; have u0 := h.u0; have d := h.D_ne; have s := h.S_pos
  intro f hf
  simp only [good, factors, List.take, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · convert r0.ne' using 1; simp [ev2, ev]
  · convert u0.ne' using 1; simp [ev2, ev]
  · convert d using 1; simp [ev2, ev, D]; ring
  · have : 0 < 1 + r ^ 2 := by positivity
    convert this.ne' using 1; simp [ev2, ev]; ring
  · have : 0 < 1 + u ^ 2 := by positivity
    convert this.ne' using 1; simp [ev2, ev]; ring
  · convert s.ne' using 1; simp [ev2, ev, D, S]; ring
  · have : 0 < S r u + r ^ 2 := by positivity
    convert this.ne' using 1; simp [ev2, ev, D, S]; ring
  · have : 0 < S r u + u ^ 2 := by positivity
    convert this.ne' using 1; simp [ev2, ev, D, S]; ring
  · have : 0 < S r u + r ^ 2 + u ^ 2 + 1 := by positivity
    convert this.ne' using 1; simp [ev2, ev, D, S]; ring
  · have : 0 < r ^ 2 * S r u + u ^ 4 := by positivity
    convert this.ne' using 1; simp [ev2, ev, D, S]; ring
  · have : 0 < u ^ 2 * S r u + r ^ 4 := by positivity
    convert this.ne' using 1; simp [ev2, ev, D, S]; ring
  · have : 0 < r ^ 4 + u ^ 2 := by positivity
    convert this.ne' using 1; simp [ev2, ev]; ring
  · have : 0 < u ^ 4 + r ^ 2 := by positivity
    convert this.ne' using 1; simp [ev2, ev]; ring

/-! ### The checks -/

set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem zeros : ∀ v w : Fin 16, near nine v w = true → zero2 (dot2 (coord v) (coord w)) = true := by decide +kernel
theorem certs_ok : ∀ e ∈ certs, same2 (dot2 (coord e.1) (coord e.2.1)) (mul2 [[e.2.2.2]] (mul2 (prod2 good (e.2.2.1.take 13)) (prod2 four (e.2.2.1.drop 13)))) = true ∧ e.2.2.2 ≠ 0 := by decide +kernel
/-- Every pair has its certificate; the last four powers are 0, or a single 1 for the four pairs. -/
theorem certs_all : ∀ v w : Fin 16, v < w → near nine v w = false → ∃ e ∈ certs, e.1 = v ∧ e.2.1 = w ∧
    (e.2.2.1.drop 13 = [0, 0, 0, 0] ∧ (v, w) ∉ pairs ∨ (v, w) = (1, 14) ∧ e.2.2.1.drop 13 = [1, 0, 0, 0] ∨ (v, w) = (3, 10) ∧ e.2.2.1.drop 13 = [0, 1, 0, 0] ∨
      (v, w) = (2, 11) ∧ e.2.2.1.drop 13 = [0, 0, 1, 0] ∨ (v, w) = (4, 7) ∧ e.2.2.1.drop 13 = [0, 0, 0, 1]) := by decide +kernel
theorem comp_ok : ∀ e ∈ comp, same2 (dot2 (cross2 (coord e.1) (coord e.2.1)) (coord e.2.2.1)) (mul2 [[e.2.2.2.2]] (prod2 good e.2.2.2.1)) = true ∧ e.2.2.2.2 ≠ 0 := by decide +kernel
theorem comp_all : ∀ p ∈ pairs, ∀ k : Fin 16, k ≠ p.1 → k ≠ p.2 → ∃ e ∈ comp, e.1 = p.1 ∧ e.2.1 = p.2 ∧ e.2.2.1 = k := by decide +kernel
theorem near_symm : ∀ v w : Fin 16, near nine v w = near nine w v := by decide +kernel

theorem cond_pairs {e : Fin 16 × Fin 16} (h : Cond r u e) : e ∈ pairs := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
theorem pairs_lt : ∀ e ∈ pairs, e.1 < e.2 ∧ near nine e.1 e.2 = false := by decide +kernel

theorem four_val : ev2 r u (prod2 four [1, 0, 0, 0]) = D r u + 1 ∧ ev2 r u (prod2 four [0, 1, 0, 0]) = D r u - 1 ∧ ev2 r u (prod2 four [0, 0, 1, 0]) = S r u - D r u ∧ ev2 r u (prod2 four [0, 0, 0, 1]) = S r u + D r u ∧
    ev2 r u (prod2 four [0, 0, 0, 0]) = 1 := by
  simp only [four, factors, List.drop, prod2, ev2_mul, ev2_pow, ev2_one, pow_zero, pow_one, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> simp [ev2, ev, D, S] <;> ring

theorem lt_iff (h : Par2 r u) {v w : Fin 16} (l : v < w) : ⟪model r u v, model r u w⟫_ℝ = 0 ↔ near nine v w = true ∨ Cond r u (v, w) := by
  cases n : near nine v w
  · obtain ⟨e, he, rfl, rfl, k⟩ := certs_all v w l n
    obtain ⟨c1, c2⟩ := certs_ok e he
    have c0 : ev2 r u [[e.2.2.2]] ≠ 0 := by simpa [ev2, ev] using c2
    have z : ⟪model r u e.1, model r u e.2.1⟫_ℝ = 0 ↔ ev2 r u (prod2 four (e.2.2.1.drop 13)) = 0 := by
      rw [dot_val, ev2_same c1, ev2_mul, ev2_mul]
      simp [c0, prod2_ne good (e.2.2.1.take 13) (good_ne h)]
    obtain ⟨f1, f2, f3, f4, f0⟩ := four_val (r := r) (u := u)
    rw [z]
    rcases k with ⟨k, np⟩ | ⟨ee, k⟩ | ⟨ee, k⟩ | ⟨ee, k⟩ | ⟨ee, k⟩ <;> rw [k]
    · rw [f0]; simpa using fun c => np (cond_pairs c)
    · rw [f1, ee]; simp [Cond, add_eq_zero_iff_eq_neg]
    · rw [f2, ee]; simp [Cond, sub_eq_zero]
    · rw [f3, ee]; simp [Cond, sub_eq_zero]
    · rw [f4, ee]; simp [Cond, add_eq_zero_iff_eq_neg]
  · simp [dot_val, ev2_zero (zeros v w n)]

/-- **Exactly the listed right angles** and those of `Cond`. -/
theorem model_iff (h : Par2 r u) (v w : Fin 16) (vw : v ≠ w) : ⟪model r u v, model r u w⟫_ℝ = 0 ↔ near nine v w = true ∨ Cond r u (v, w) ∨ Cond r u (w, v) := by
  have no : ∀ {v w : Fin 16}, v < w → ¬Cond r u (w, v) := fun {v w} l c => absurd (pairs_lt _ (cond_pairs c)).1 (not_lt.2 l.le)
  rcases lt_or_gt_of_ne vw with l | l
  · rw [lt_iff h l]; simp [no l]
  · rw [real_inner_comm, lt_iff h l, near_symm]; simp [no l]

/-- **The four conditions exclude each other.** -/
theorem cond_unique (h : Par2 r u) {e e' : Fin 16 × Fin 16} (a : Cond r u e) (b : Cond r u e') : e = e' := by
  have s := h.S_gt
  rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;> first | exact a.trans b.symm | (exfalso; nlinarith)

theorem exclusive : Exclusive := by
  refine ⟨fun r u h e e' a b => cond_unique h a b, fun e he => ?_⟩
  have s : ∀ a : ℝ, 0 ≤ a → √a ^ 2 = a := fun a h => Real.sq_sqrt h
  have mk : ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → Par2 √a √b := fun a b ha hb ab => ⟨Real.sqrt_pos.2 ha, Real.sqrt_pos.2 hb, fun k => ab ((Real.sqrt_inj ha.le hb.le).1 k)⟩
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨√1, √2, mk _ _ (by norm_num) (by norm_num) (by norm_num), Or.inl ⟨rfl, by rw [D, s _ (by norm_num), s _ (by norm_num)]; norm_num⟩⟩
  · exact ⟨√2, √1, mk _ _ (by norm_num) (by norm_num) (by norm_num), Or.inr (Or.inl ⟨rfl, by rw [D, s _ (by norm_num), s _ (by norm_num)]; norm_num⟩)⟩
  · exact ⟨√(2 / 3), √(1 / 3), mk _ _ (by norm_num) (by norm_num) (by norm_num), Or.inr (Or.inr (Or.inl ⟨rfl, by rw [S, D, s _ (by norm_num), s _ (by norm_num)]; norm_num⟩))⟩
  · exact ⟨√(1 / 3), √(2 / 3), mk _ _ (by norm_num) (by norm_num) (by norm_num), Or.inr (Or.inr (Or.inr ⟨rfl, by rw [S, D, s _ (by norm_num), s _ (by norm_num)]; norm_num⟩))⟩

/-- A ray at a right angle to the first but not to the second. -/
theorem apart_nine : ∀ v w : Fin 16, v ≠ w → near nine v w = true ∨ ∃ s, v ≠ s ∧ near nine v s = true ∧ w ≠ s ∧ near nine w s = false ∧ (w, s) ∉ pairs ∧ (s, w) ∉ pairs := by decide +kernel
theorem far_nine : ∀ v : Fin 16, ∃ w, v ≠ w ∧ near nine v w = false ∧ (v, w) ∉ pairs ∧ (w, v) ∉ pairs := by decide +kernel

theorem model_placed (h : Par2 r u) : Placed nine (model r u) where
  orth v w n := (model_iff h v w (near_ne n)).2 (Or.inl n)
  rays := by
    have no : ∀ {v w : Fin 16}, v ≠ w → near nine v w = false → (v, w) ∉ pairs → (w, v) ∉ pairs → ⟪model r u v, model r u w⟫_ℝ ≠ 0 := fun {v w} vw n a b k => by
      rcases (model_iff h v w vw).1 k with k | k | k
      · rw [n] at k; exact absurd k (by decide)
      · exact a (cond_pairs k)
      · exact b (cond_pairs k)
    have n0 : ∀ v, model r u v ≠ 0 := fun v e => by
      obtain ⟨w, w1, w2, w3, w4⟩ := far_nine v
      exact no w1 w2 w3 w4 (by rw [e, inner_zero_left])
    refine ⟨n0, fun v w vw c e => ?_⟩
    rcases apart_nine v w vw with n | ⟨s, h1, h2, h3, h4, h5, h6⟩
    · exact n0 w (inner_self_eq_zero (𝕜 := ℝ).1 (by nth_rw 1 [e]; rw [real_inner_smul_left, (model_iff h v w vw).2 (Or.inl n), mul_zero]))
    · exact no h3 h4 h5 h6 (by rw [e, real_inner_smul_left, (model_iff h v s h1).2 (Or.inl h2), mul_zero])

theorem model_seeded (h : Par2 r u) : Seeded r u (model r u) where
  toPlaced := model_placed h
  x8 := ext3 (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev])
  x12 := ext3 (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev])
  x15 := ext3 (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev])
  x7 := ext3 (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev])
  x11 := ext3 (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev]) (by simp [model, coord, ev2, ev])

/-! ### Every placement -/

/-- The rays 8, 12, 15, 7, 11 are on the lines of the text. -/
structure Lines (r u : ℝ) (x : Fin 16 → E) : Prop where
  x8 : On (x 8) 1 0 0
  x12 : On (x 12) 0 1 0
  x15 : On (x 15) 0 0 1
  x7 : On (x 7) 0 1 r
  x11 : On (x 11) 1 0 u

theorem Seeded.lines {x : Fin 16 → E} (h : Seeded r u x) : Lines r u x := by
  have o : ∀ a b c : ℝ, On !₂[a, b, c] a b c := fun a b c => on_iff.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  exact ⟨h.x8 ▸ o _ _ _, h.x12 ▸ o _ _ _, h.x15 ▸ o _ _ _, h.x7 ▸ o _ _ _, h.x11 ▸ o _ _ _⟩

/-- **The last right angle gives `t`**, and the forced rays. -/
theorem curve_of {x : Fin 16 → E} (hx : Placed nine x) (r0 : 0 < r) (u0 : 0 < u) (l : Lines r u x) :
    Par2 r u ∧ On (x 9) 1 (t r u) 0 ∧ On (x 13) (-t r u) 1 0 ∧ On (x 10) (-r * t r u) r (-1) ∧ On (x 14) u (u * t r u) (-1) := by
  have H := hx.rays
  obtain ⟨s, s0, h9⟩ : ∃ s : ℝ, s ≠ 0 ∧ On (x 9) 1 s 0 := by
    have z := hx.orth 9 15 (by decide +kernel)
    obtain ⟨a, a0, a1, a2, a3⟩ := l.x15; obtain ⟨b, b0, b1, b2, b3⟩ := l.x8; obtain ⟨c, c0, c1, c2, c3⟩ := l.x12
    rw [inner3, a1, a2, a3] at z
    have z2 : x 9 2 = 0 := by have : x 9 2 * a = 0 := by linear_combination z
                              exact (mul_eq_zero.1 this).resolve_right a0
    have p := cross_ne H (show (9 : Fin 16) ≠ 12 by decide); have q := cross_ne H (show (9 : Fin 16) ≠ 8 by decide)
    rw [c1, c2, c3, z2] at p; rw [b1, b2, b3, z2] at q
    have p0 : x 9 0 ≠ 0 := fun k => p ⟨by ring, by ring, by rw [k]; ring⟩
    have p1 : x 9 1 ≠ 0 := fun k => q ⟨by ring, by ring, by rw [k]; ring⟩
    exact ⟨x 9 1 / x 9 0, div_ne_zero p1 p0, x 9 0, p0, by ring, by field_simp, by rw [z2]; ring⟩
  obtain ⟨h13, -⟩ := step H (p := 13) (q := 9) (r := 15) h9 l.x15 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (-s) 1 0 (-1) (by ring) (by ring) (by ring)
  obtain ⟨h10, -⟩ := step H (p := 10) (q := 7) (r := 9) l.x7 h9 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (-r * s) r (-1) 1 (by ring) (by ring) (by ring)
  obtain ⟨h14, -⟩ := step H (p := 14) (q := 11) (r := 13) l.x11 h13 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) u (u * s) (-1) (-1) (by ring) (by ring) (by ring)
  obtain ⟨h5, -⟩ := step H (p := 5) (q := 7) (r := 10) l.x7 h10 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (-1 - r ^ 2) (-r ^ 2 * s) (r * s) 1 (by ring) (by ring) (by ring)
  obtain ⟨h6, -⟩ := step H (p := 6) (q := 11) (r := 14) l.x11 h14 (by decide) (hx.orth _ _ (by decide +kernel)) (hx.orth _ _ (by decide +kernel)) (-u ^ 2 * s) (u ^ 2 + 1) (u * s) 1 (by ring) (by ring) (by ring)
  have last := h5.zero h6 (hx.orth _ _ (by decide +kernel))
  have e : r ^ 2 - r * s * u - u ^ 2 = 0 := (mul_eq_zero.1 (by linear_combination -last : s * (r ^ 2 - r * s * u - u ^ 2) = 0)).resolve_left s0
  have et : s = t r u := by rw [t, eq_div_iff (mul_pos r0 u0).ne']; linear_combination -e
  have ne : r ≠ u := fun k => by
    rw [k] at e; exact mul_ne_zero (mul_ne_zero u0.ne' s0) u0.ne' (by linear_combination -e)
  subst et
  exact ⟨⟨r0, u0, ne⟩, h9, h13, h10, h14⟩

/-- **The five lines determine all.** -/
theorem follow {x y : Fin 16 → E} (hx : Placed nine x) (hy : Placed nine y) (r0 : 0 < r) (u0 : 0 < u) (l : Lines r u x) (m : Lines r u y) : ∀ v, Par (x v) (y v) := by
  obtain ⟨-, h9, h13, h10, h14⟩ := curve_of hx r0 u0 l; obtain ⟨-, k9, k13, k10, k14⟩ := curve_of hy r0 u0 m
  have S := fun {p q r : Fin 16} (hq : Par (x q) (y q)) (hr : Par (x r) (y r)) (c : q ≠ r ∧ near nine p q = true ∧ near nine p r = true) =>
    par_step hx.rays hy.rays hq hr c.1 (hx.orth _ _ c.2.1) (hx.orth _ _ c.2.2) (hy.orth _ _ c.2.1) (hy.orth _ _ c.2.2)
  have p8 : Par (x 8) (y 8) := par_on l.x8 m.x8
  have p12 : Par (x 12) (y 12) := par_on l.x12 m.x12
  have p15 : Par (x 15) (y 15) := par_on l.x15 m.x15
  have p7 : Par (x 7) (y 7) := par_on l.x7 m.x7
  have p11 : Par (x 11) (y 11) := par_on l.x11 m.x11
  have p9 : Par (x 9) (y 9) := par_on h9 k9
  have p13 : Par (x 13) (y 13) := par_on h13 k13
  have p10 : Par (x 10) (y 10) := par_on h10 k10
  have p14 : Par (x 14) (y 14) := par_on h14 k14
  have p5 : Par (x 5) (y 5) := S p7 p10 (by decide +kernel)
  have p6 : Par (x 6) (y 6) := S p11 p14 (by decide +kernel)
  have p0 : Par (x 0) (y 0) := S p5 p6 (by decide +kernel)
  have p1 : Par (x 1) (y 1) := S p7 p8 (by decide +kernel)
  have p2 : Par (x 2) (y 2) := S p9 p10 (by decide +kernel)
  have p3 : Par (x 3) (y 3) := S p11 p12 (by decide +kernel)
  have p4 : Par (x 4) (y 4) := S p13 p14 (by decide +kernel)
  intro v; fin_cases v <;> assumption

/-- Turning the names of the axes. -/
theorem turn : ∃ ψ : E ≃ₗᵢ[ℝ] E, ∀ {v : E} {a b c : ℝ}, On v a b c → On (ψ v) b c a := by
  refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm, fun {v a b c} ⟨s, s0, h0, h1, h2⟩ => ⟨s, s0, ?_, ?_, ?_⟩⟩
  · rw [← h1]; rfl
  · rw [← h2]; rfl
  · rw [← h0]; rfl

theorem On.rescale {v : E} {a b c a' b' c' : ℝ} (h : On v a b c) (s : ℝ) (s0 : s ≠ 0) (e0 : a = s * a') (e1 : b = s * b') (e2 : c = s * c') : On v a' b' c' := by
  obtain ⟨k, k0, h0, h1, h2⟩ := h
  exact ⟨k * s, mul_ne_zero k0 s0, by rw [h0, e0]; ring, by rw [h1, e1]; ring, by rw [h2, e2]; ring⟩

/-- **Every placement is one of the family.** -/
theorem to_model {y : Fin 16 → E} (hy : Placed nine y) : ∃ (r u : ℝ) (φ : E ≃ₗᵢ[ℝ] E), Par2 r u ∧ ∀ v, Par (φ (y v)) (model r u v) := by
  obtain ⟨φ, a, b, a0, b0, h15, h8, h12, h7, h11⟩ := normal hy.rays (i := 15) (j := 8) (k := 12) (p := 7) (q := 11) (hy.orth _ _ (by decide +kernel)) (hy.orth _ _ (by decide +kernel)) (hy.orth _ _ (by decide +kernel))
    (hy.orth _ _ (by decide +kernel)) (hy.orth _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ψ, T⟩ := turn
  have l : Lines a⁻¹ b⁻¹ fun v => (φ.trans ψ) (y v) := ⟨T h8, T h12, T h15, On.rescale (T h7) a a0.ne' (by ring) (by ring) (mul_inv_cancel₀ a0.ne').symm, On.rescale (T h11) b b0.ne' (by ring) (by ring) (mul_inv_cancel₀ b0.ne').symm⟩
  have hz := Placed.map hy (φ.trans ψ)
  have r0 := inv_pos.2 a0; have u0 := inv_pos.2 b0
  have p := (curve_of hz r0 u0 l).1
  exact ⟨_, _, _, p, follow hz (model_placed p) r0 u0 l (model_seeded p).lines⟩

/-- **057zzbk, section 2.** -/
theorem placements : Placements := by
  refine ⟨fun r u h => ⟨_, model_seeded h⟩, fun r u x r0 u0 h => ?_, fun y hy => ?_⟩
  · obtain ⟨p, c⟩ := curve_of h.toPlaced r0 u0 h.lines
    have f := follow h.toPlaced (model_placed p) r0 u0 h.lines (model_seeded p).lines
    exact ⟨p.ne, c.1, c.2.1, c.2.2.1, c.2.2.2, fun v w vw => ((f v).zero (f w)).trans (model_iff p v w vw)⟩
  · obtain ⟨r, u, φ, h, p⟩ := to_model hy
    have m := model_seeded h
    obtain ⟨a, a0, e7⟩ := p 7; obtain ⟨b, b0, e8⟩ := p 8; obtain ⟨c, c0, e11⟩ := p 11; obtain ⟨d, d0, e12⟩ := p 12; obtain ⟨e, -, e15⟩ := p 15
    rw [m.x7] at e7; rw [m.x8] at e8; rw [m.x11] at e11; rw [m.x12] at e12; rw [m.x15] at e15
    refine ⟨r, u, _, h, m, ⟨φ, p⟩, ?_, ?_, ?_, ?_⟩
    · rw [← φ.inner_map_map, e7, e12, inner3]; simp [a0, d0]
    · rw [← φ.inner_map_map, ← φ.inner_map_map (y 7) (y 12), ← φ.norm_map (y 12), ← φ.norm_map (y 15), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, e7, e12, e15, inner3, inner3, inner3, inner3]; simp; ring
    · rw [← φ.inner_map_map, e11, e8, inner3]; simp [c0, b0]
    · rw [← φ.inner_map_map, ← φ.inner_map_map (y 11) (y 8), ← φ.norm_map (y 8), ← φ.norm_map (y 15), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, e11, e8, e15, inner3, inner3, inner3, inner3]; simp; ring

/-- The right angles of any placement. -/
theorem placed_iff {y : Fin 16 → E} (hy : Placed nine y) : ∃ r u, Par2 r u ∧ ∀ v w, v ≠ w → (⟪y v, y w⟫_ℝ = 0 ↔ near nine v w = true ∨ Cond r u (v, w) ∨ Cond r u (w, v)) := by
  obtain ⟨r, u, φ, h, p⟩ := to_model hy
  exact ⟨r, u, h, fun v w vw => by rw [← model_iff h v w vw, ← (p v).zero (p w), φ.inner_map_map]⟩

/-- A nonzero vector at right angles to three vectors: their determinant is zero. -/
theorem det_zero {z a b c : E} (z0 : z ≠ 0) (ha : ⟪z, a⟫_ℝ = 0) (hb : ⟪z, b⟫_ℝ = 0) (hc : ⟪z, c⟫_ℝ = 0) :
    (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2 = 0 := by
  rw [inner3] at ha hb hc
  by_contra k
  refine z0 (ext3 ?_ ?_ ?_)
  · exact (mul_eq_zero.1 (by linear_combination (b 1 * c 2 - b 2 * c 1) * ha + (c 1 * a 2 - c 2 * a 1) * hb + (a 1 * b 2 - a 2 * b 1) * hc : z 0 * _ = 0)).resolve_right k
  · exact (mul_eq_zero.1 (by linear_combination (b 2 * c 0 - b 0 * c 2) * ha + (c 2 * a 0 - c 0 * a 2) * hb + (a 2 * b 0 - a 0 * b 2) * hc : z 1 * _ = 0)).resolve_right k
  · exact (mul_eq_zero.1 (by linear_combination (b 0 * c 1 - b 1 * c 0) * ha + (c 0 * a 1 - c 1 * a 0) * hb + (a 0 * b 1 - a 1 * b 0) * hc : z 2 * _ = 0)).resolve_right k

/-- **At most one further right angle, and its completion.** -/
theorem oneExtra : OneExtra := fun y hy => by
  obtain ⟨r, u, φ, h, p⟩ := to_model hy
  have A : ∀ v w, v ≠ w → (⟪y v, y w⟫_ℝ = 0 ↔ near nine v w = true ∨ Cond r u (v, w) ∨ Cond r u (w, v)) := fun v w vw => by rw [← model_iff h v w vw, ← (p v).zero (p w), φ.inner_map_map]
  have C : ∀ {v w}, v < w → ⟪y v, y w⟫_ℝ = 0 → near nine v w = false → Cond r u (v, w) := fun {v w} l z n => by
    rcases (A v w l.ne).1 z with k | k | k
    · rw [n] at k; exact absurd k (by decide)
    · exact k
    · exact absurd (pairs_lt _ (cond_pairs k)).1 (not_lt.2 l.le)
  refine ⟨fun v w v' w' l l' z z' n n' => Prod.mk.inj (cond_unique h (C l z n) (C l' z' n')), ?_⟩
  have key : ∀ {v w}, v < w → ⟪y v, y w⟫_ℝ = 0 → near nine v w = false → ∀ z : E, z ≠ 0 → ⟪z, y v⟫_ℝ = 0 → ⟪z, y w⟫_ℝ = 0 → ∀ k, k ≠ v → k ≠ w → ⟪z, y k⟫_ℝ ≠ 0 := fun {v w} l o n z z0 z1 z2 k kv kw z3 => by
    obtain ⟨e, he, rfl, rfl, rfl⟩ := comp_all _ (cond_pairs (C l o n)) k kv kw
    obtain ⟨c1, c2⟩ := comp_ok e he
    have P : ∀ {v}, ⟪z, y v⟫_ℝ = 0 → ⟪φ z, model r u v⟫_ℝ = 0 := fun {v} q =>
      (Par.zero (⟨1, one_ne_zero, (one_smul _ _).symm⟩ : Par (φ z) (φ z)) (p v)).1 (by rw [φ.inner_map_map]; exact q)
    have d := det_zero (by simpa using z0 : φ z ≠ 0) (P z1) (P z2) (P z3)
    have val : ev2 r u (dot2 (cross2 (coord e.1) (coord e.2.1)) (coord e.2.2.1)) = 0 := by
      rw [← d]; simp only [dot2, cross2, ev2_add, ev2_mul, ev2_neg, Matrix.cons_val]; simp [model]; ring
    rw [ev2_same c1, ev2_mul] at val
    exact mul_ne_zero (by simpa [ev2, ev] using c2) (prod2_ne good _ (good_ne h)) val
  intro v w vw o n z z0 z1 z2 k kv kw
  rcases lt_or_gt_of_ne vw with l | l
  · exact key l o n z z0 z1 z2 k kv kw
  · exact key l (by rw [real_inner_comm]; exact o) (by rw [near_symm]; exact n) z z0 z2 z1 k kw kv

end Tetrahedra
